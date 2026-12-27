/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lattice isomorphisms of torsion-free groups (Kourovka Notebook Problem 5.69)

Kourovka Notebook, Archive of Solved Problems, Problem 5.69 (B. V. Yakovlev): is every lattice
isomorphism between torsion-free groups having no non-trivial cyclic normal subgroups induced by a
group isomorphism?
-/

module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExt.GroupTheory.LatticeIsomorphismTorsionFreeKourovka5Problem69Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.69 (B. V.
Yakovlev). UnsolvedMath record UM-00700347 (`KOU-5.69`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

A lattice isomorphism is an order isomorphism `Subgroup G ≃o Subgroup H` of subgroup lattices; it is
induced by `f : G ≃* H` when it maps every `K` to `f(K)`. Torsion-free is written `∀ g, g ≠ 1 → ¬
IsOfFinOrder g`. A non-trivial cyclic normal subgroup is `⟨g⟩` normal with `g ≠ 1`.
-/

/-- Kourovka 5.69 (B. V. Yakovlev): every isomorphism `Subgroup G ≃o Subgroup H` of subgroup
lattices of torsion-free groups having no non-trivial cyclic normal subgroups is induced by a group
isomorphism `G ≃* H`. -/
def latticeIsomorphismInduced : Prop :=
  ∀ (G H : Type) [Group G] [Group H],
    (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) → (∀ h : H, h ≠ 1 → ¬ IsOfFinOrder h) →
    (∀ g : G, (Subgroup.zpowers g).Normal → g = 1) →
    (∀ h : H, (Subgroup.zpowers h).Normal → h = 1) →
    ∀ φ : Subgroup G ≃o Subgroup H, ∃ f : G ≃* H, ∀ K : Subgroup G, φ K = K.map f.toMonoidHom

/-!
In the semidirect product of the rationals by the integers, the unit shift acts by
doubling. We apply conjugation by this shift to subgroups of translations and fix
all other subgroups. An inducing automorphism would fix every element of shift one
and hence the unit translation, whose cyclic subgroup is sent to its subgroup of squares.
-/

private def dilation : Multiplicative ℤ →* MulAut (Multiplicative ℚ) where
  toFun n :=
    { toFun x := Multiplicative.ofAdd (2 ^ n.toAdd * x.toAdd)
      invFun x := Multiplicative.ofAdd ((2 ^ n.toAdd)⁻¹ * x.toAdd)
      left_inv x := by simp [inv_mul_cancel_left₀ (zpow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))]
      right_inv x := by simp [mul_inv_cancel_left₀ (zpow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))]
      map_mul' x y := by simp [mul_add] }
  map_one' := MulEquiv.ext fun x => by
    change Multiplicative.ofAdd (2 ^ (0 : ℤ) * x.toAdd) = x
    simp
  map_mul' n m := MulEquiv.ext fun x => by
    change (2 : ℚ) ^ (n.toAdd + m.toAdd) * x.toAdd = 2 ^ n.toAdd * (2 ^ m.toAdd * x.toAdd)
    rw [zpow_add₀ (by norm_num), mul_assoc]

private abbrev G := Multiplicative ℚ ⋊[dilation] Multiplicative ℤ
private abbrev shift : G →* Multiplicative ℤ := SemidirectProduct.rightHom
private abbrev translations := shift.ker
private def s : G := SemidirectProduct.inr (Multiplicative.ofAdd 1)
private def u : G := SemidirectProduct.inl (Multiplicative.ofAdd 1)

private theorem torsionFree (g : G) (hg : g ≠ 1) : ¬ IsOfFinOrder g := by
  intro h
  obtain ⟨n, hn, hp⟩ := h.exists_pow_eq_one
  have ht : g ∈ translations := by
    apply (pow_eq_one_iff_left hn.ne').mp
    rw [← map_pow, hp, map_one]
  rw [translations, shift, ← SemidirectProduct.range_inl_eq_ker_rightHom] at ht
  obtain ⟨x, rfl⟩ := ht
  rw [← map_pow, ← map_one (SemidirectProduct.inl (φ := dilation))] at hp
  have hx := (pow_eq_one_iff_left hn.ne').mp (SemidirectProduct.inl_injective hp)
  exact hg (by rw [hx, map_one])

-- On translations, a shift of n acts by raising to 2^n. A nonidentity translation
-- distinguishes the shifts, since integer powers of two are strictly increasing.
private theorem conj_eq_pow (g : G) {t : G} (ht : t ∈ translations) (n : ℕ) :
    g * t * g⁻¹ = t ^ (2 ^ n : ℕ) ↔ t = 1 ∨ (shift g).toAdd = n := by
  rw [translations, shift, ← SemidirectProduct.range_inl_eq_ker_rightHom] at ht
  obtain ⟨x, rfl⟩ := ht
  rw [mul_inv_eq_iff_eq_mul, ← map_pow, ← map_one (SemidirectProduct.inl (φ := dilation)),
    SemidirectProduct.inl_inj, SemidirectProduct.ext_iff]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply,
    mul_one, one_mul, and_true, mul_comm g.left, mul_left_inj]
  rw [← Multiplicative.toAdd.injective.eq_iff, ← Multiplicative.toAdd.injective.eq_iff (a := x)]
  change (2 : ℚ) ^ (shift g).toAdd * x.toAdd = ((x ^ (2 ^ n : ℕ)).toAdd) ↔
    x.toAdd = 0 ∨ (shift g).toAdd = n
  rw [toAdd_pow, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
    mul_eq_mul_right_iff, (zpow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective.eq_iff,
    or_comm]

private theorem eq_of_mem_zpowers {g y : G} (hg : shift g ≠ 1)
    (hy : y ∈ Subgroup.zpowers g) (he : shift y = shift g) : y = g := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  rw [map_zpow] at he
  have hk : k = 1 := IsMulTorsionFree.zpow_right_injective hg (he.trans (zpow_one _).symm)
  rw [hk, zpow_one]

private theorem u_ne_one : u ≠ 1 := by
  intro h
  have h' : (1 : ℚ) = 0 := congrArg (fun x : G => x.left.toAdd) h
  exact one_ne_zero h'

/-- By `conj_eq_pow` at shift one, conjugating a translation by `s` squares it. -/
private theorem conj_s {t : G} (ht : t ∈ translations) : (MulAut.conj s) t = t ^ 2 :=
  (conj_eq_pow s ht 1).mpr (.inr rfl)

private theorem normal_cyclic (g : G) (hn : (Subgroup.zpowers g).Normal) : g = 1 := by
  have ht : g ∈ translations := by
    change shift g = 1
    by_contra hg
    -- Conjugation by u preserves the shift, hence must fix g in its cyclic subgroup.
    have hc := eq_of_mem_zpowers hg (hn.conj_mem g (Subgroup.mem_zpowers g) u)
      (by rw [map_mul, map_mul, map_inv, show shift u = 1 from rfl, one_mul, inv_one, mul_one])
    have hh : g * u * g⁻¹ = u := by
      rw [mul_inv_eq_iff_eq_mul] at hc ⊢
      exact hc.symm
    have hz := ((conj_eq_pow g (t := u) rfl 0).mp (by simpa using hh)).resolve_left u_ne_one
    exact hg (Multiplicative.toAdd.injective hz)
  -- A normal cyclic group of translations would equal the subgroup of its squares.
  by_contra hg
  have he := Subgroup.normal_iff_map_conj_eq.mp hn s
  rw [MonoidHom.map_zpowers, MonoidHom.coe_ofClass, conj_s ht] at he
  have hm : g ∈ Subgroup.zpowers (g ^ 2) := he.symm ▸ Subgroup.mem_zpowers g
  rw [mem_zpowers_pow_iff, orderOf_eq_zero_iff.mpr (torsionFree g hg)] at hm
  norm_num at hm

private theorem fixed_intersection (K : Subgroup G) (hK : ¬ K ≤ translations) :
    (MulAut.conj s).mapSubgroup (translations ⊓ K) = translations ⊓ K := by
  -- Replacing a witness by its inverse if needed gives a positive shift n + 1.
  obtain ⟨g, hg, hpos⟩ : ∃ g ∈ K, 0 < (shift g).toAdd := by
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (show ¬ (K : Set G) ⊆ translations from hK)
    have hne : (shift x).toAdd ≠ 0 := fun h => hx' (Multiplicative.toAdd.injective h)
    rcases lt_or_gt_of_ne hne with hn | hp
    · exact ⟨x⁻¹, K.inv_mem hx, by simpa using hn⟩
    · exact ⟨x, hx, hp⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (shift g).toAdd = ↑(n + 1 : ℕ) :=
    ⟨(shift g).toAdd.toNat - 1, by omega⟩
  apply le_antisymm
  · rintro _ ⟨t, ht, rfl⟩
    change (MulAut.conj s) t ∈ translations ⊓ K
    rw [conj_s ht.1]
    exact (translations ⊓ K).pow_mem ht 2
  · intro t ht
    -- Conjugation by g⁻¹ supplies a 2^(n+1)-st root in the intersection.
    let z := g⁻¹ * t * g
    have hz : z ∈ translations ⊓ K := by
      refine ⟨?_, K.mul_mem (K.mul_mem (K.inv_mem hg) ht.2) hg⟩
      change shift (g⁻¹ * t * g) = 1
      rw [map_mul, map_mul, map_inv, show shift t = 1 from ht.1, mul_one, inv_mul_cancel]
    have hp := (conj_eq_pow g hz.1 (n + 1)).mpr (.inr hn)
    have hy := (translations ⊓ K).pow_mem hz (2 ^ n)
    refine ⟨z ^ (2 ^ n), hy, ?_⟩
    change (MulAut.conj s) (z ^ (2 ^ n)) = t
    rw [conj_s hy.1, ← pow_mul, ← pow_succ, ← hp]
    simp [z, mul_assoc]

-- Use conjugation only on the lower interval of translations. In a comparison
-- across its boundary, only the intersection with the translations matters.
private noncomputable def patch : Subgroup G ≃o Subgroup G := by
  classical
  let e := (MulAut.conj s).mapSubgroup
  have he : e translations = translations := Subgroup.Normal.map_conj_eq translations s
  have le (A : Subgroup G) : e A ≤ translations ↔ A ≤ translations := by
    simpa only [he] using e.le_iff_le (x := A) (y := translations)
  have le' (A : Subgroup G) : e.symm A ≤ translations ↔ A ≤ translations := by
    simpa using (le (e.symm A)).symm
  refine
    { toFun := fun A => if A ≤ translations then e A else A
      invFun := fun A => if A ≤ translations then e.symm A else A
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }
  · intro A
    by_cases hA : A ≤ translations <;> simp [hA, le]
  · intro A
    by_cases hA : A ≤ translations <;> simp [hA, le']
  · intro A K
    change (if A ≤ translations then e A else A) ≤
      (if K ≤ translations then e K else K) ↔ A ≤ K
    by_cases hA : A ≤ translations <;> by_cases hK : K ≤ translations <;>
      simp only [hA, hK, ite_true, ite_false, OrderIso.le_iff_le]
    · have hi := e.le_iff_le (x := A) (y := translations ⊓ K)
      rw [show e (translations ⊓ K) = _ from fixed_intersection K hK,
        le_inf_iff, le_inf_iff, le] at hi
      simpa only [hA, true_and] using hi
    · exact iff_of_false (fun h => hA (h.trans ((le K).mpr hK))) (fun h => hA (h.trans hK))

/--
Resolved false: the Kourovka Archive answers 5.69 "No", citing Olshanskii (1979): some isomorphism
of subgroup lattices between torsion-free groups without non-trivial cyclic normal subgroups is not
induced by any group isomorphism. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems
in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved
Problems, Problem 5.69 (B. V. Yakovlev); resolution: A. Yu. Olshanskii, Groups with cyclic
subgroups, C. R. Acad. Bulgare Sci. 32 (1979), 1165-1166, Kourovka Archive, Problem 5.69: No
(Olshanskii), https://arxiv.org/abs/1401.0300v49.
-/
public theorem latticeIsomorphismInduced_refuted : ¬ latticeIsomorphismInduced := by
  classical
  intro h
  obtain ⟨f, hf⟩ := h G G torsionFree torsionFree normal_cyclic normal_cyclic patch
  have hp (K : Subgroup G) :
      patch K = if K ≤ translations then K.map (MulAut.conj s) else K := rfl
  have hmem (g : G) : f g ∈ patch (Subgroup.zpowers g) := by
    rw [hf]
    exact Subgroup.mem_map_of_mem f.toMonoidHom (Subgroup.mem_zpowers g)
  -- The image of the unit translation is a nonidentity power of u².
  have hu : u ∈ translations := rfl
  have hfu := hmem u
  rw [hp, ite_eq_left (Subgroup.zpowers_le.mpr hu), MonoidHom.map_zpowers,
    MonoidHom.coe_ofClass, conj_s hu] at hfu
  have ht := Subgroup.zpowers_le.mpr (translations.pow_mem hu 2) hfu
  have hne : f u ≠ 1 := fun he => u_ne_one (f.injective (he.trans (map_one f).symm))
  -- Each element of shift one must stay in its cyclic subgroup. Its action on
  -- f u determines its shift, hence determines the element within that subgroup.
  have fixed (g : G) (hg : (shift g).toAdd = 1) : f g = g := by
    have hg' : shift g ≠ 1 := by
      intro he
      rw [he, toAdd_one] at hg
      exact zero_ne_one hg
    have hm := hmem g
    rw [hp, ite_eq_right (mt Subgroup.zpowers_le.mp hg')] at hm
    apply eq_of_mem_zpowers hg' hm
    have hc := congrArg f ((conj_eq_pow g hu 1).mpr (.inr hg))
    rw [map_mul, map_mul, map_inv, map_pow] at hc
    apply Multiplicative.toAdd.injective
    rw [hg]
    exact ((conj_eq_pow (f g) ht 1).mp hc).resolve_left hne
  have he := fixed (u * s) (by rw [map_mul, show shift u = 1 from hu, one_mul]; rfl)
  rw [map_mul, fixed s rfl, mul_left_inj] at he
  rw [he, mem_zpowers_pow_iff, orderOf_eq_zero_iff.mpr (torsionFree u u_ne_one)] at hfu
  norm_num at hfu

end MathlibExt.GroupTheory.LatticeIsomorphismTorsionFreeKourovka5Problem69Wanted
