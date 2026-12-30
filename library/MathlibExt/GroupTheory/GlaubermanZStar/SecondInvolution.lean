/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.BlockOrthogonality
public import Mathlib.GroupTheory.Sylow
import MathlibExt.GroupTheory.GlaubermanZStar.CharacterProduct
import MathlibExt.GroupTheory.BurnsidePaqb.ScalarCenter

/-!
# Detecting involutions by principal-block kernels

Only the characters nonzero at a second involution are needed to separate it from the
identity. The trivial character prevents the orthogonality relation from being a sum
of zero terms.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open BurnsidePaqb IsLocalRing Subgroup

variable {G : Type} [Group G] [Fintype G]
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [IsLocalRing R]
    [CharP (ResidueField R) 2] [IsNoetherianRing R]

/-- **Detection at an even-order column.** For a finite group $G$, an even-order element $s$,
and a commutative Noetherian local domain $R$ of characteristic zero and residue characteristic
two with a ring map to $\mathbb C$, some ordinary irreducible character $\chi$ of the principal
block is nonzero at $s$ and its representation does not send $s$ to the identity.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, argument following (15.14), p. 327)][dade1971blocknotes]. -/
public theorem exists_detecting_character (φ : R →+* ℂ) {s : G} (hs : Even (orderOf s)) :
    ∃ i ∈ principalBlock G φ, Irr.charFun G i s ≠ 0 ∧ (Irr.repBundle G i).val.ρ s ≠ 1 := by
  classical
  by_contra! hn
  let w (i : Irr G) : ℕ := if Irr.charFun G i s = 0 then 0 else
    Module.finrank ℂ (Irr.repBundle G i).val ^ 2
  have hw (i : Irr G) (hi : i ∈ principalBlock G φ) :
      Irr.charFun G i s * Irr.charFun G i 1 = (w i : ℂ) := by
    by_cases hz : Irr.charFun G i s = 0
    · simp [w, hz]
    · have hsame : Irr.charFun G i s = Irr.charFun G i 1 := by
        simp only [Irr.charFun_eq_repBundle_char, Representation.character, hn i hi hz, map_one]
      simp only [w, ite_eq_right hz, hsame, Irr.charFun_one, Nat.cast_mul, sq]
  have hzero := sum_principal_odd_even φ hs (h := (1 : G)) (by simp)
  rw [Finset.sum_congr rfl hw, ← Nat.cast_sum, Nat.cast_eq_zero] at hzero
  let j := Irr.triv G
  have hj : (w j : ℂ) = 1 := by
    rw [← hw j (trivial_mem_principalBlock φ), Irr.charFun_triv, Irr.charFun_triv, mul_one]
  have hle := Finset.single_le_sum (f := w) (fun i _ ↦ Nat.zero_le (w i))
    (trivial_mem_principalBlock (G := G) φ)
  have hbad : w j = 0 := Nat.eq_zero_of_le_zero (hzero ▸ hle)
  rw [hbad, Nat.cast_zero] at hj
  exact zero_ne_one hj

omit [Fintype G] in
private theorem commutator_in_simple_kernel [Finite G] {t : G} (i : Irr G)
    (h : Irr.charFun G i t = Irr.charFun G i 1 ∨ Irr.charFun G i t = -Irr.charFun G i 1) (g : G) :
    g * t * g⁻¹ * t⁻¹ ∈ (Irr.repBundle G i).val.ρ.ker := by
  let instG : Fintype G := Fintype.ofFinite G
  let V := (Irr.repBundle G i).val
  have hV : CategoryTheory.Simple V := (Irr.repBundle G i).property
  let ρ : Representation ℂ G V := V.ρ
  have hir : ρ.IsIrreducible := irreducible_of_simple_fdrep G V
  have hnt : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  have hnorm : ‖ρ.character t‖ = Module.finrank ℂ V := by
    rw [show ρ.character t = Irr.charFun G i t from (Irr.charFun_eq_repBundle_char G i t).symm]
    rcases h with hp | hn
    · rw [hp, Irr.charFun_one, Complex.norm_natCast]
    · rw [hn, norm_neg, Irr.charFun_one, Complex.norm_natCast]
  have hcard := charpoly_roots_card ρ t
  obtain ⟨μ, hμ⟩ := Multiset.card_pos_iff_exists_mem.mp
    (hcard ▸ Module.finrank_pos (R := ℂ) (M := V))
  have hsc := eq_smul_one_of_all_roots_eq ρ t μ
    (fun a ha ↦ all_roots_eq_of_norm_eq ρ t hnorm a ha μ hμ)
  change ρ (g * t * g⁻¹ * t⁻¹) = 1
  have hc : ρ g * ρ t = ρ t * ρ g := by
    simp only [hsc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  rw [map_mul, map_mul, map_mul, hc, mul_assoc (ρ t), ← map_mul, mul_inv_cancel, map_one,
    mul_one, ← map_mul, mul_inv_cancel, map_one]

omit [Fintype G] in
private theorem odd_of_sylow_avoids_involutions [Finite G] (P : Sylow 2 G) (N : Subgroup G)
    [N.Normal] (hn : ∀ v ∈ P, orderOf v = 2 → v ∉ N) : Odd (Nat.card N) := by
  apply Nat.not_even_iff_odd.mp
  intro he
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' 2 (even_iff_two_dvd.mp he)
  have hvo : orderOf v.val = 2 := (Subgroup.orderOf_coe v).trans hv
  have hcyc : IsPGroup 2 (zpowers v.val) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, hvo, pow_one])
  obtain ⟨Q, hQ⟩ := hcyc.exists_le_sylow
  obtain ⟨b, hb⟩ := MulAction.exists_smul_eq G Q P
  let w := MulAut.conj b v.val
  have hw : w ∈ b • Q := (Q.equivSMul b ⟨v.val, hQ (mem_zpowers _)⟩).property
  rw [hb] at hw
  have hwo : orderOf w = 2 :=
    (orderOf_injective (MulAut.conj b).toMonoidHom (MulAut.conj b).injective v.val).trans hvo
  exact hn w hw hwo ((inferInstance : N.Normal).conj_mem v.val v.property b)

/-- **Second-involution kernel reduction.** Let $G$ be finite and normally generated by
$t$ with $t^2=1$, and suppose no distinct conjugate of $t$ commutes with it. Suppose a
Sylow $2$-subgroup containing $t$ contains another involution. Take principal-block
characters for a commutative Noetherian local domain of characteristic zero and residue
characteristic two mapped into $\mathbb C$. Assume that in every involution centralizer
containing $t$, all commutators with $t$ lie in a normal subgroup of odd order. Assume
also that for each principal-block character $\chi$, each involution $z$, and each $y$
in an odd normal subgroup of $C_G(z)$, one has $\chi(zy)=\chi(z)$. Then there exists a
normal subgroup of odd order containing every commutator with $t$. A witness is the
intersection of the kernels of the principal-block characters taking values $\pm\chi(1)$ at $t$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, Lemma 15.11 through the end of Theorem 15.1, pp. 326–327)][dade1971blocknotes]. -/
public theorem second_involution_of_restriction (φ : R →+* ℂ) {t : G} (ht : t * t = 1)
    (hiso : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t)
    (hgen : ∀ N : Subgroup G, N.Normal → t ∈ N → N = ⊤) (P : Sylow 2 G) (htP : t ∈ P)
    (hs : ∃ s ∈ P, orderOf s = 2 ∧ s ≠ t)
    (hlocal : ∀ z : G, orderOf z = 2 → ∀ hz : t ∈ centralizer ({z} : Set G),
      ∃ N : Subgroup (centralizer ({z} : Set G)), N.Normal ∧ Odd (Nat.card N) ∧
        ∀ g, g * ⟨t, hz⟩ * g⁻¹ * (⟨t, hz⟩ : centralizer ({z} : Set G))⁻¹ ∈ N)
    (hrestr : ∀ i ∈ principalBlock G φ, ∀ z : G, orderOf z = 2 →
      ∀ N : Subgroup (centralizer ({z} : Set G)), N.Normal → Odd (Nat.card N) →
        ∀ y : N, Irr.charFun G i (z * y.val.val) = Irr.charFun G i z) :
    ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N := by
  let J := {i : Irr G // i ∈ principalBlock G φ ∧
    (Irr.charFun G i t = Irr.charFun G i 1 ∨ Irr.charFun G i t = -Irr.charFun G i 1)}
  let N : Subgroup G := ⨅ i : J, (Irr.repBundle G i.val).val.ρ.ker
  have hN : N.Normal := normal_iInf_normal (fun i : J ↦ (Irr.repBundle G i.val).val.ρ.normal_ker)
  have hmiss (v : G) (hv : v ∈ P) (hvo : orderOf v = 2) (hne : v ≠ t) : v ∉ N := by
    intro hvN
    obtain ⟨i, hi, hnz, hnk⟩ := exists_detecting_character φ (hvo ▸ even_two)
    let V := (Irr.repBundle G i).val
    have hV : CategoryTheory.Simple V := (Irr.repBundle G i).property
    let ρ : Representation ℂ G V := V.ρ
    have hir : ρ.IsIrreducible := irreducible_of_simple_fdrep G V
    have hct := mem_center_iff.mp (mem_center_of_isolated ht hiso P.isPGroup htP) ⟨v, hv⟩
    have hv' := orderOf_eq_prime_iff.mp hvo
    have hrt := hrestr i hi
    simp only [Irr.charFun_eq_repBundle_char] at hnz hrt
    have hc := char_eq_degree_or_neg_of_restriction ρ ht (show v * v = 1 by simpa [sq] using hv'.1)
      hv'.2 hne (congrArg Subtype.val hct) hiso hlocal hrt hnz
    have hj : Irr.charFun G i t = Irr.charFun G i 1 ∨ Irr.charFun G i t = -Irr.charFun G i 1 := by
      simpa only [Irr.charFun_eq_repBundle_char] using hc
    exact hnk (mem_iInf.mp hvN ⟨i, hi, hj⟩)
  refine ⟨N, hN, odd_of_sylow_avoids_involutions P N (fun v hv hvo hvN ↦ ?_), fun g ↦ ?_⟩
  · by_cases hvt : v = t
    · obtain ⟨s, hsp, hso, hst⟩ := hs
      exact hmiss s hsp hso hst (hgen N hN (hvt ▸ hvN) ▸ mem_top s)
    · exact hmiss v hv hvo hvt hvN
  · exact mem_iInf.mpr fun i : J ↦ commutator_in_simple_kernel i.val i.property.2 g

end MathlibExt.GroupTheory.GlaubermanZStar
