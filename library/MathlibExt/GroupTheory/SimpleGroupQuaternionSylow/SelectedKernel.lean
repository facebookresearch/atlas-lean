/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.SecondInvolution

/-!
# Detecting an involution by principal characters that do not vanish there

In Dade's second-involution argument some characters may vanish on one or all of the second
involutions. Discarding them need not preserve the whole block, but its remaining kernels still
exclude every such involution, by the column pairing with the identity.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open BurnsidePaqb

/-- **A detecting principal character.** At every even-order element $s$ of a finite group there
is an irreducible character $\chi$ in the principal two-block with $\chi(s)\ne0$ and
$\chi(s)\ne\chi(1)$. In particular, selecting just the characters nonzero at $s$ suffices to
exclude $s$ from their common kernel. No odd-class-size hypothesis is required.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, selected kernels after (15.14), p. 327)][dade1971simple]. -/
public theorem exists_detecting_character {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] [I.LiesOver (Ideal.span ({2} : Set ℤ))]
    (s : G) (hs : Even (orderOf s)) : ∃ c ∈ principalCongruenceClass G I,
      Irr.charFun G c s ≠ 0 ∧ Irr.charFun G c s ≠ Irr.charFun G c 1 := by
  classical
  let B := principalCongruenceClass G I
  let χ := Irr.charFun G
  let L := B.filter (fun c ↦ χ c s ≠ 0)
  let d (c : Irr G) := Module.finrank ℂ (Irr.repBundle G c).val
  by_contra hn
  have hval (c : Irr G) (hc : c ∈ L) : χ c s = χ c 1 := by
    by_contra hne
    exact hn ⟨c, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2, hne⟩
  have hsum := principal_odd_even_columns I (h := 1) (by simp) hs
  have hzero : ∑ c ∈ L, χ c 1 * χ c s = 0 := by
    refine (Finset.sum_subset (Finset.filter_subset ..) (fun c hc hnot ↦ ?_)).trans hsum
    have hc' : χ c s = 0 := by_contra fun h ↦ hnot (Finset.mem_filter.mpr ⟨hc, h⟩)
    rw [hc', mul_zero]
  have he : (∑ c ∈ L, (d c * d c : ℕ)) = 0 := by
    apply Nat.cast_injective (R := ℂ)
    simp only [Nat.cast_zero, Nat.cast_sum, Nat.cast_mul, d, ← Irr.charFun_one]
    refine (Finset.sum_congr rfl (fun c hc ↦ ?_)).trans hzero
    rw [hval c hc]
  have hm : Irr.triv G ∈ L := Finset.mem_filter.mpr ⟨trivial_mem_principalCongruenceClass G I,
    by simp [χ, Irr.charFun_triv]⟩
  have hz := Finset.single_le_sum (f := fun c ↦ d c * d c) (fun _ _ ↦ Nat.zero_le _) hm
  have hd : (d (Irr.triv G) : ℂ) = 1 := (Irr.charFun_one G _).symm.trans (Irr.charFun_triv G 1)
  have hd' : d (Irr.triv G) = 1 := by exact_mod_cast hd
  simp only [hd', one_mul, he] at hz
  omega

private noncomputable abbrev rep {G : Type} [Group G] (c : Irr G) :
    Representation ℂ G (Irr.repBundle G c).val := (Irr.repBundle G c).val.ρ

/-- **Second-involution induction with vanishing characters.** Let $t$ be an isolated involution
of a finite group $G$. Suppose $t$ normally generates $G$, involution centralizers are proper,
and a Sylow two-subgroup $P$ centralizing $t$ contains another involution. Assume $t$ is central
modulo an odd normal subgroup in each proper subgroup containing it. Then it is central modulo
one odd normal subgroup in $G$. Principal characters vanishing at some second involutions are
allowed: only characters with full norm at $t$ enter the intersection of kernels.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, proof following (15.14), p. 327)][dade1971simple]. -/
public theorem selected_kernel_induction {G : Type} [Group G] [Finite G] (t : G)
    (ht : orderOf t = 2) (hi : ∀ x : G, IsConj t x → Commute x t → x = t) (P : Sylow 2 G)
    (hP : P ≤ Subgroup.centralizer ({t} : Set G)) (hs : ∃ s ∈ P, orderOf s = 2 ∧ s ≠ t)
    (hgen : ∀ K : Subgroup G, K.Normal → t ∈ K → K = ⊤)
    (hp : ∀ w : G, orderOf w = 2 → Subgroup.centralizer {w} ≠ ⊤)
    (ih : ∀ (H : Subgroup G) (_ : H ≠ ⊤) (a : H), (a : G) = t →
      ∃ N : Subgroup H, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : H, g * a * g⁻¹ * a⁻¹ ∈ N) :
    ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N := by
  classical
  let enumeration : Fintype G := Fintype.ofFinite G
  obtain ⟨I, hmax, hover⟩ := exists_maximal_over_two
  let L := (principalCongruenceClass G I).filter fun c ↦
    ‖Irr.charFun G c t‖ = Module.finrank ℂ (Irr.repBundle G c).val
  let K : Subgroup G := ⨅ c : L, (rep c.val).asGroupHom.ker
  have hK : K.Normal := Subgroup.normal_iInf_normal fun _ ↦ inferInstance
  have hm {x : G} : x ∈ K ↔ ∀ c ∈ L, rep c x = 1 := by
    simp only [K, Subgroup.mem_iInf, Subtype.forall, MonoidHom.mem_ker, ← Units.val_inj,
      Representation.asGroupHom_apply, Units.val_one]
  have hdetect (s : G) (hsP : s ∈ P) (hs2 : orderOf s = 2) (hne : s ≠ t) : s ∉ K := by
    obtain ⟨c, hc, hn, hd⟩ := exists_detecting_character I s (by rw [hs2]; decide)
    have hnorm := full_norm_of_second_involution ht hs2 hi
      (Subgroup.mem_centralizer_singleton_iff.mp (hP hsP)).symm hne I hc hn hp ih
    intro hsk
    have htr := congrArg (LinearMap.trace ℂ (Irr.repBundle G c).val)
      (hm.mp hsk c (Finset.mem_filter.mpr ⟨hc, hnorm⟩))
    apply hd
    simpa only [Irr.charFun_eq_repBundle_char, Representation.character, map_one] using htr
  have hnt : t ∉ K := by
    intro htK
    obtain ⟨s, hsP, hs2, hne⟩ := hs
    exact hdetect s hsP hs2 hne (hgen K hK htK ▸ Subgroup.mem_top s)
  refine ⟨K, hK, ?_, fun g ↦ hm.mpr fun c hc ↦ ?_⟩
  · apply Nat.not_even_iff_odd.mp
    intro he
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 (even_iff_two_dvd.mp he)
    have hxo : orderOf (x : G) = 2 := (Subgroup.orderOf_coe x).trans hx
    obtain ⟨d, hd⟩ := conjugate_in_sylow P (x : G) hxo
    have hy : orderOf (d * (x : G) * d⁻¹) = 2 := by
      rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, hxo]
    have hk := hK.conj_mem (x : G) x.property d
    exact hdetect _ hd hy (fun e ↦ hnt (e ▸ hk)) hk
  · exact commutator_acts_trivially_of_full_norm c t (Finset.mem_filter.mp hc).2 g

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
