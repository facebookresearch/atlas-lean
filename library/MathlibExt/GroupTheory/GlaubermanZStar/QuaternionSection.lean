/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.SquareQuotient
public import MathlibExt.GroupTheory.GlaubermanZStar.QuaternionNormalizer

/-!
# The square quotient of a generalized quaternion Sylow subgroup

Killing fourth powers of the rotation gives the symmetry group of the square. A nonzero
value of the exceptional difference then forces the cyclic subgroup of the element to
contain the square of the rotation generator.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open Subgroup QuaternionGroup

/-- **Dihedral quotient on rotations modulo four.** For $4\mid n$, send the rotation generator
$a$ to a quarter-turn of the square and the second generator to a reflection. Thus rotation
exponents are reduced modulo four. For $n\ge1$ the source has order $4n$ and $a$ has order
$2n$. For $n=0$ the source is infinite dihedral and $a$ has infinite order.

Source: Explicit realization of the character quotient in [E. C. Dade, *Character Theory
Pertaining to Finite Simple Groups* (§6, (6.1), (6.4)–(6.7))][dade1971blocknotes]. -/
@[expose] public def quaternionSquareMap {n : ℕ} (hn : 4 ∣ n) :
    QuaternionGroup n →* DihedralGroup 4 := by
  let c := ZMod.castHom (hn.trans (dvd_mul_left n 2)) (ZMod 4)
  let F : QuaternionGroup n → DihedralGroup 4
    | a i => .r (c i)
    | xa i => .sr (c i)
  refine ⟨⟨F, ?_⟩, ?_⟩
  · change DihedralGroup.r (c 0) = 1
    rw [map_zero, DihedralGroup.r_zero]
  · rintro (i | i) (j | j) <;>
      simp only [a_mul_a, a_mul_xa, xa_mul_a, xa_mul_xa, F, DihedralGroup.r_mul_r,
        DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, map_add, map_sub,
        map_natCast, (ZMod.natCast_eq_zero_iff n 4).mpr hn, zero_add]

/-- **Surjectivity of the square quotient.** If $4\mid n$, every symmetry of the square has a
preimage: lift the rotation exponent and retain the rotation or reflection type. For $n\ge1$
the source has order $4n$ and its rotation generator has order $2n$; for $n=0$ both the source
and its rotation subgroup are infinite.

Source: Square-quotient calculation from [E. C. Dade, *Character Theory Pertaining to Finite
Simple Groups* (§6, (6.1) and (6.7))][dade1971blocknotes]. -/
public theorem quaternionSquareMap_surjective {n : ℕ} (hn : 4 ∣ n) :
    Function.Surjective (quaternionSquareMap hn) := by
  have hs := ZMod.castHom_surjective (hn.trans (dvd_mul_left n 2))
  rintro (i | i)
  · obtain ⟨u, hu⟩ := hs i
    exact ⟨a u, congrArg DihedralGroup.r hu⟩
  · obtain ⟨u, hu⟩ := hs i
    exact ⟨xa u, congrArg DihedralGroup.sr hu⟩

private theorem square_mem_of_pow {G : Type*} [Group G] {g : G} {d k : ℕ}
    (ho : orderOf g = 2 ^ d) (hk : ¬4 ∣ k) : g ^ 2 ∈ zpowers (g ^ k) := by
  by_cases hev : 2 ∣ k
  · obtain ⟨v, rfl⟩ := hev
    have hv : ¬2 ∣ v := fun h ↦ hk (by obtain ⟨w, rfl⟩ := h; exact ⟨w, by ring⟩)
    have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hv).symm.pow_right d
    have hdiv : orderOf (g ^ 2) ∣ 2 ^ d := ho ▸ orderOf_pow_dvd (x := g) 2
    rw [pow_mul, mem_zpowers_pow_iff]
    exact (hc.of_dvd_right hdiv)
  · have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hev).symm.pow_right d
    exact (zpowers (g ^ k)).pow_mem (mem_zpowers_pow_iff.mpr (ho.symm ▸ hc)) 2

/-- **Support on cyclic overgroups of the squared rotation.** In a generalized quaternion
group with rotation parameter $n=2^{m+2}$, a nonzero exceptional difference at the square
quotient image of $x$ implies that $\langle x\rangle$ contains $a^2$. Nonzero values occur
only for rotation exponents not divisible by four.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§6, (6.7) and Lemma 6.10)][dade1971blocknotes]. -/
public theorem square_difference_support (m : ℕ) (hn : 4 ∣ 2 ^ (m + 2))
    (x : QuaternionGroup (2 ^ (m + 2))) (hx : squareDifference (quaternionSquareMap hn x) ≠ 0) :
    a 2 ∈ zpowers x := by
  let n := 2 ^ (m + 2)
  let c := ZMod.castHom (hn.trans (dvd_mul_left n 2)) (ZMod 4)
  cases x with
  | xa i => exact (hx rfl).elim
  | a i =>
    have hne : c i ≠ 0 := by
      intro he
      apply hx
      change squareDifference (DihedralGroup.r (c i)) = 0
      simp [he, squareDifference]
    have hi : ¬4 ∣ i.val := fun hd ↦ hne (by
      rw [← ZMod.natCast_zmod_val i, map_natCast]
      exact (ZMod.natCast_eq_zero_iff ..).mpr hd)
    have ho : orderOf (a 1 : QuaternionGroup n) = 2 ^ ((m + 2) + 1) := by
      rw [orderOf_a_one, pow_succ']
    simpa only [a_one_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val] using square_mem_of_pow ho hi

private theorem conj_rotation {n : ℕ} (x : QuaternionGroup n) (j : ZMod (2 * n)) :
    MulAut.conj x (a j) = a j ∨ MulAut.conj x (a j) = (a j)⁻¹ := by
  cases x with
  | a i =>
    left
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    rw [a_mul_a, a_mul_a, add_comm]
  | xa i =>
    right
    have hinv : (a j)⁻¹ = a (-j) := inv_eq_of_mul_eq_one_right (by
      simp only [a_mul_a, add_neg_cancel, a_zero])
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    rw [hinv, xa_mul_a, a_mul_xa, sub_neg_eq_add]

/-- **Normalizer of an embedded rotation subgroup.** For a homomorphism $u$ from a dicyclic
group into $G$, its entire image normalizes the cyclic subgroup generated by $u(a^j)$.
Each conjugation fixes or inverts that generator.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§6, (6.1) and Lemma 6.9)][dade1971blocknotes]. -/
public theorem quaternion_normalizes_rotation {G : Type*} [Group G] {n : ℕ}
    (u : QuaternionGroup n →* G) (x : QuaternionGroup n) (j : ZMod (2 * n)) :
    u x ∈ normalizer (zpowers (u (a j)) : Set G) := by
  apply mem_normalizer_iff_map_conj_eq.mpr
  change (zpowers (u (a j))).map (MulAut.conj (u x)).toMonoidHom = _
  rw [MonoidHom.map_zpowers]
  have he : MulAut.conj (u x) (u (a j)) = u (MulAut.conj x (a j)) := by simp [MulAut.conj_apply]
  change zpowers (MulAut.conj (u x) (u (a j))) = _
  rw [he]
  rcases conj_rotation x j with h | h
  · rw [h]
  · rw [h, map_inv, zpowers_inv]

end MathlibExt.GroupTheory.GlaubermanZStar
