/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import MathlibExt.GroupTheory.FreeSolubleGroup
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A nonseparable subgroup of a free soluble group (Kourovka Notebook Problem 2.19)

Let `t, b, p` be the standard generators of `F₃ / F₃⁽³⁾`. The word `v = [[t⁻¹,b],[t,p]]` lies
in the second derived subgroup, which is abelian. Generate a subgroup by `t`, `b`, the discrepancy
between `t v t⁻¹` and `v²`, and the commutator of `b` and `v`. Every finite-index overgroup then
contains the commutator of `b` and `t⁻¹ v t`: the forward orbit under conjugation by `t` suffices
to test this backward step.

To see that the subgroup itself misses this element, use a wreath product over the rational
affine group. There `v` becomes a linear function, conjugation by `t` doubles its argument,
and taking a commutator with `b` takes a forward difference. The generators have integral lamp
values, but the backward step gives the constant function `1/2`.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.19 (M. I.
Kargapolov) (not read; unverified). UnsolvedMath record UM-00700095 (`KOU-2.19`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0 (not read; unverified). The proof is derived here.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeSolubleSubgroupSeparableKourovka2Problem19Wanted

open MathlibExt.GroupTheory.FreeSolubleNormalClosureConjugacyKourovka1Problem89Wanted
  (FreeSolubleGroup)

/-- `H` is finitely separable: every element outside `H` lies outside some subgroup of finite index
containing `H` (so `H` is an intersection of subgroups of finite index). -/
def IsFinitelySeparable {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ g ∉ H, ∃ K : Subgroup G, H ≤ K ∧ K.FiniteIndex ∧ g ∉ K

/-- The assertion in Kourovka 2.19 (M. I. Kargapolov): for all natural numbers `r` and `l`, every
finitely generated subgroup of the free soluble group `F_r / F_r^{(l)}` is finitely separable.
Here `F_r` is free of rank `r` and `F_r^{(l)}` is the `l`-th term of its derived series. -/
def freeSolubleFGSubgroupsSeparable : Prop :=
  ∀ (r l : ℕ) (H : Subgroup (FreeSolubleGroup r l)), H.FG → IsFinitelySeparable H

open Subgroup
open scoped commutatorElement

section FiniteIndex

variable {G : Type*} [Group G] {K : Subgroup G} {t b v : G}

-- For b in K, the test [b,x] ∈ K depends only on the right coset Kx.
private lemma transfer (hb : b ∈ K) {x y : G} (hx : ⁅b, x⁆ ∈ K) (hy : y * x⁻¹ ∈ K) :
    ⁅b, y⁆ ∈ K := by
  have he : ⁅b, y⁆ = b * (y * x⁻¹) * b⁻¹ * ⁅b, x⁆ * (y * x⁻¹)⁻¹ := by
    simp only [commutatorElement_def]; group
  rw [he]
  exact K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem hb hy) (K.inv_mem hb)) hx) (K.inv_mem hy)

private lemma backward_step (hG : Subgroup.derivedSeries G 3 = ⊥)
    (hv : v ∈ Subgroup.derivedSeries G 2) (hK : K.FiniteIndex) (ht : t ∈ K) (hb : b ∈ K)
    (hd : t * v * t⁻¹ * (v ^ 2)⁻¹ ∈ K) (hc : ⁅b, v⁆ ∈ K) : ⁅b, t⁻¹ * v * t⁆ ∈ K := by
  have forward (n : ℕ) : ⁅b, t ^ n * v * (t ^ n)⁻¹⁆ ∈ K := by
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      let x := t ^ n * v * (t ^ n)⁻¹
      have hx : x ∈ Subgroup.derivedSeries G 2 := Normal.conj_mem _ hv _
      have hbx : ⁅b, x⁆ ∈ Subgroup.derivedSeries G 2 :=
        commutator_le_right ⊤ _ (commutator_mem_commutator (mem_top b) hx)
      have hcomm : Commute x ⁅b, x⁆ := commutatorElement_eq_one_iff_commute.mp
        (mem_bot.mp (hG.le (commutator_mem_commutator hx hbx)))
      apply transfer hb (x := x ^ 2)
      · rw [← hcomm.commutatorElement_pow_right]; exact K.pow_mem ih 2
      · have he : t ^ (n + 1) * v * (t ^ (n + 1))⁻¹ * (x ^ 2)⁻¹ =
            t ^ n * (t * v * t⁻¹ * (v ^ 2)⁻¹) * (t ^ n)⁻¹ := by
          dsimp [x]; rw [conj_pow, pow_succ]; group
        rw [he]
        exact K.mul_mem (K.mul_mem (K.pow_mem ht n) hd) (K.inv_mem (K.pow_mem ht n))
  -- Some positive power of v t v⁻¹ belongs to K, even though K need not be normal.
  obtain ⟨n, hn, -, hp⟩ := exists_pow_mem_of_index_ne_zero hK.index_ne_zero (v * t * v⁻¹)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply transfer hb (forward m)
  rw [conj_pow] at hp
  rw [show t⁻¹ * v * t * (t ^ m * v * (t ^ m)⁻¹)⁻¹ =
    t⁻¹ * (v * t ^ (m + 1) * v⁻¹) * (t ^ m)⁻¹ by rw [pow_succ']; group]
  exact K.mul_mem (K.mul_mem (K.inv_mem ht) hp) (K.inv_mem (K.pow_mem ht m))

end FiniteIndex

open Multiplicative (ofAdd toAdd)
open RegularWreathProduct

private def dilation : ℚˣ →* MulAut (Multiplicative ℚ) :=
  (MulAutMultiplicative ℚ).symm.toMonoidHom.comp (DistribMulAction.toAddAut ℚˣ ℚ)

private abbrev Aff := Multiplicative ℚ ⋊[dilation] ℚˣ
private abbrev W := Multiplicative ℚ ≀ᵣ Aff

private lemma aff_two : Subgroup.derivedSeries Aff 2 = ⊥ := by
  have h : Subgroup.derivedSeries Aff 1 ≤ (SemidirectProduct.inl : Multiplicative ℚ →* Aff).range :=
    SemidirectProduct.range_inl_eq_ker_rightHom.ge.trans' <|
      Group.Abelianization.commutator_le_ker SemidirectProduct.rightHom
  apply le_bot_iff.mp
  apply commutator_le.mpr
  intro x hx y hy
  obtain ⟨u, rfl⟩ := h hx
  obtain ⟨v, rfl⟩ := h hy
  rw [mem_bot, ← map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm u v),
    map_one]

private lemma wreath_three : Subgroup.derivedSeries W 3 = ⊥ := by
  have h (x : W) (hx : x ∈ Subgroup.derivedSeries W 2) : x.right = 1 :=
    mem_bot.mp (aff_two.le (Subgroup.map_derivedSeries_le_derivedSeries rightHom 2
      (mem_map_of_mem rightHom hx)))
  apply le_bot_iff.mp
  apply commutator_le.mpr
  intro x hx y hy
  rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
  ext <;> simp [h x hx, h y hy, mul_comm]

private def double : Aff := SemidirectProduct.inr (Units.mk0 2 (by norm_num))
private def shift : Aff := SemidirectProduct.inl (ofAdd (-1))
private def coord (g : Aff) := g.left.toAdd

private lemma coord_double (g : Aff) : coord (double * g) = 2 * coord g := by
  change 0 + 2 * coord g = _
  rw [zero_add]

private lemma coord_half (g : Aff) : coord (double⁻¹ * g) = coord g / 2 := by
  have h := coord_double (double⁻¹ * g)
  rw [mul_inv_cancel_left] at h
  rw [h]; ring

private lemma coord_shift (g : Aff) : coord (shift⁻¹ * g) = coord g + 1 := by
  rw [shift, ← map_inv]
  change -(-1 : ℚ) + 1 * coord g = _
  ring

private lemma double_shift : ⁅double, shift⁆ = shift := by
  rw [commutatorElement_def, double, shift, ← map_inv, ← SemidirectProduct.inl_aut,
    ← map_inv, ← map_mul, SemidirectProduct.inl_inj]
  change (2 : ℚ) * -1 + -(-1) = -1
  norm_num

private def lamp (f : Aff → ℚ) : W := ⟨fun g => ofAdd (f g), 1⟩

private lemma conj_lamp (a : Aff) (f : Aff → ℚ) :
    inl a * lamp f * (inl a)⁻¹ = lamp (fun g => f (a⁻¹ * g)) := by
  ext <;> simp [lamp]

private lemma lamp_diff (f g : Aff → ℚ) :
    lamp f * (lamp g)⁻¹ = lamp (fun x => f x - g x) := by
  ext <;> simp [lamp, sub_eq_add_neg]

private lemma comm_lamp (a : Aff) (f : Aff → ℚ) :
    ⁅(inl a : W), lamp f⁆ = lamp (fun g => f (a⁻¹ * g) - f g) := by
  rw [commutatorElement_def, conj_lamp, lamp_diff]

private def quadratic (g : Aff) := coord g ^ 2 / 6 - coord g / 2

-- The inner difference is x(x-1)/2, whose forward difference is x.
private lemma linear_lamp :
    ⁅⁅(inl double⁻¹ : W)⁻¹, (inl shift : W)⁆, ⁅(inl double⁻¹ : W), lamp quadratic⁆⁆ =
      lamp coord := by
  rw [← map_inv, inv_inv, ← map_commutatorElement, double_shift, comm_lamp, comm_lamp]
  congr 1
  funext g
  simp only [quadratic, inv_inv, coord_double, coord_shift]
  ring

private def integral : Subgroup W where
  carrier := {w | ∀ g, ∃ n : ℤ, (w.left g).toAdd = n}
  one_mem' := fun _ => ⟨0, by rw [Int.cast_zero]; rfl⟩
  mul_mem' := by
    intro a b ha hb g
    obtain ⟨m, hm⟩ := ha g
    obtain ⟨n, hn⟩ := hb (a.right⁻¹ * g)
    exact ⟨m + n, by rw [Int.cast_add, ← hm, ← hn]; rfl⟩
  inv_mem' := by
    intro a ha g
    obtain ⟨n, hn⟩ := ha (a.right * g)
    exact ⟨-n, by rw [Int.cast_neg, ← hn]; rfl⟩

private lemma integral_inl (a : Aff) : (inl a : W) ∈ integral :=
  fun _ => ⟨0, by rw [Int.cast_zero]; rfl⟩

private lemma integral_double :
    inl double⁻¹ * lamp coord * (inl double⁻¹)⁻¹ * (lamp coord ^ 2)⁻¹ ∈ integral := by
  have he : inl double⁻¹ * lamp coord * (inl double⁻¹)⁻¹ = lamp coord ^ 2 := by
    rw [conj_lamp, pow_two]
    apply RegularWreathProduct.ext
    · funext g
      simp [lamp, coord_double, two_mul]
    · simp [lamp]
  rw [he, mul_inv_cancel]
  exact integral.one_mem

private lemma integral_shift : ⁅(inl shift : W), lamp coord⁆ ∈ integral := by
  rw [comm_lamp]
  intro g
  exact ⟨1, by change coord (shift⁻¹ * g) - coord g = (↑(1 : ℤ) : ℚ); simp [coord_shift]⟩

private lemma half_not_integral :
    ⁅(inl shift : W), (inl double⁻¹)⁻¹ * lamp coord * inl double⁻¹⁆ ∉ integral := by
  rw [← map_inv, inv_inv, map_inv, conj_lamp, comm_lamp]
  intro h
  obtain ⟨n, hn⟩ := h 1
  change coord (double⁻¹ * (shift⁻¹ * 1)) - coord (double⁻¹ * 1) = n at hn
  rw [coord_half, coord_shift, coord_half] at hn
  have he : (1 / 2 : ℚ) = n := by rw [← hn]; ring
  have : (1 : ℤ) = n * 2 := by exact_mod_cast (div_eq_iff (by norm_num : (2 : ℚ) ≠ 0)).mp he
  omega

private abbrev S := FreeSolubleGroup 3 3
private abbrev rels := Subgroup.derivedSeries (FreeGroup (Fin 3)) 3
private def gen (i : Fin 3) : S := QuotientGroup.mk' rels (FreeGroup.of i)

private lemma soluble_three : Subgroup.derivedSeries S 3 = ⊥ := by
  rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective rels)
    (f := QuotientGroup.mk' rels) 3]
  exact rels.map_eq_bot_iff.mpr (QuotientGroup.ker_mk' rels).symm.le

private def images : Fin 3 → W := ![inl double⁻¹, inl shift, lamp quadratic]

private def evaluate : S →* W :=
  let f := FreeGroup.lift images
  QuotientGroup.lift rels f (rels.map_eq_bot_iff.mp (le_bot_iff.mp
    ((Subgroup.map_derivedSeries_le_derivedSeries f 3).trans wreath_three.le)))

private lemma evaluate_gen (i : Fin 3) : evaluate (gen i) = images i := by
  change FreeGroup.lift images (FreeGroup.of i) = images i
  rw [FreeGroup.lift_apply_of]

/-- Some free soluble group of finite rank has a finitely generated subgroup that is not
finitely separable, giving a negative answer to Kourovka Problem 2.19 (M. I. Kargapolov).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.19
(M. I. Kargapolov) (not read; unverified); resolution: S. A. Agalakov, Finite separability of
groups and Lie algebras, Algebra and Logic 22 (1983), 261-268 (not read; unverified). -/
public theorem freeSolubleFGSubgroupsSeparable_refuted : ¬ freeSolubleFGSubgroupsSeparable := by
  intro h
  let t := gen 0
  let b := gen 1
  let v := ⁅⁅t⁻¹, b⁆, ⁅t, gen 2⁆⁆
  have hv : v ∈ Subgroup.derivedSeries S 2 := commutator_mem_commutator
    (commutator_mem_commutator (mem_top _) (mem_top _))
    (commutator_mem_commutator (mem_top _) (mem_top _))
  have et : evaluate t = inl double⁻¹ := evaluate_gen 0
  have eb : evaluate b = inl shift := evaluate_gen 1
  have ep : evaluate (gen 2) = lamp quadratic := by rw [evaluate_gen]; simp [images]
  have ev : evaluate v = lamp coord := by
    simp only [v, map_commutatorElement, map_inv evaluate, et, eb, ep, linear_lamp]
  let A : Set S := {t, b, t * v * t⁻¹ * (v ^ 2)⁻¹, ⁅b, v⁆}
  have hA : (closure A).FG := (Subgroup.fg_iff _).mpr ⟨A, rfl, by simp [A]⟩
  have hle : closure A ≤ integral.comap evaluate := by
    rw [closure_le]
    simp only [A, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, mem_comap,
      map_mul, map_inv evaluate, map_pow, map_commutatorElement, et, eb, ev]
    exact ⟨integral_inl _, integral_inl _, integral_double, integral_shift⟩
  have hout : ⁅b, t⁻¹ * v * t⁆ ∉ closure A := by
    intro hm
    have hi := mem_comap.mp (hle hm)
    simp only [map_commutatorElement, map_mul, map_inv evaluate, et, eb, ev,
      half_not_integral] at hi
  obtain ⟨K, hleK, hK, hmiss⟩ := h 3 3 (closure A) hA _ hout
  rw [closure_le] at hleK
  simp only [A, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe] at hleK
  exact hmiss (backward_step soluble_three hv hK hleK.1 hleK.2.1 hleK.2.2.1 hleK.2.2.2)

end MathlibExt.GroupTheory.FreeSolubleSubgroupSeparableKourovka2Problem19Wanted
