/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.MixedClasses
public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Isolation
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.CentralizerInduction
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.SectionCharacter

/-!
# The centralizer comparison needed for quaternion products with two or more factors

A coordinate involution centralizes the full Sylow subgroup. Hence the principal character
cannot vanish there, and no restricted intersection of kernels is needed in this application.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open BurnsidePaqb

private theorem restrict_induction {G : Type} [Group G] [Finite G] {t : G} (ht : orderOf t = 2)
    (hi : ∀ v : G, IsConj t v → Commute v t → v = t)
    (ih : ∀ (K : Type) [Group K] [Finite K], Nat.card K < Nat.card G → ∀ q : K, orderOf q = 2 →
      (∀ v : K, IsConj q v → Commute v q → v = q) → ∃ N : Subgroup K, N.Normal ∧
        Odd (Nat.card N) ∧ ∀ g : K, g * q * g⁻¹ * q⁻¹ ∈ N)
    (H : Subgroup G) (hH : H ≠ ⊤) (a : H) (ha : (a : G) = t) :
    ∃ N : Subgroup H, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : H, g * a * g⁻¹ * a⁻¹ ∈ N := by
  apply ih H (by simpa only [Subgroup.card_top] using Subgroup.card_lt_of_lt hH.lt_top) a
    ((Subgroup.orderOf_coe a).symm.trans (ha ▸ ht))
  intro v hv hc
  apply Subtype.ext
  rw [ha]
  apply hi v
  · exact ha ▸ H.subtype.map_isConj hv
  · exact ha ▸ (show Commute (v : G) (a : G) from hc.map H.subtype)

/-- **Constancy on a mixed involution class.** In a finite group $G$ let $t$ be isolated and let
$s\ne t$ be an involution commuting with $t$. Assume involution centralizers are proper and that
$t$ is central modulo an odd normal subgroup in each proper subgroup containing it. Then for
every principal ordinary character $\chi$ and every conjugate $u$ of $s$ one has
$\chi(tu)=\chi(ts)$. No nonvanishing hypothesis on $\chi(s)$ is needed for constancy.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, Lemma 15.11, p. 326)][dade1971simple]. -/
public theorem mixed_constancy {G : Type} [Group G] [Fintype G] {t s : G} (ht : orderOf t = 2)
    (hs : orderOf s = 2) (hi : ∀ v : G, IsConj t v → Commute v t → v = t)
    (hst : Commute t s) (hne : s ≠ t) (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal]
    [I.LiesOver (Ideal.span ({2} : Set ℤ))] {c : Irr G} (hc : c ∈ principalCongruenceClass G I)
    (hp : ∀ w : G, orderOf w = 2 → Subgroup.centralizer {w} ≠ ⊤)
    (ih : ∀ (H : Subgroup G) (_ : H ≠ ⊤) (a : H), (a : G) = t →
      ∃ N : Subgroup H, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : H, g * a * g⁻¹ * a⁻¹ ∈ N) :
    ∀ u ∈ conjClass s, Irr.charFun G c (t * u) = Irr.charFun G c (t * s) := by
  intro u hu
  obtain ⟨w, hw, htws, N, hn, ho, p, he⟩ := mixed_centralizer_factor ht hs hi hst hne
    (mem_conjClass_iff.mp hu).symm hp ih
  obtain ⟨g, hg⟩ := isConj_iff.mp htws
  rw [he, principal_char_involution_odd_factor I w hw N ho p hc, ← hg, ← Irr.charFun_repBundle,
    FDRep.char_conj]

/-- **Full norm detected at a second involution.** Under the proper-subgroup induction hypothesis
for an isolated involution $t$, suppose all involution centralizers are proper. Let $s\ne t$ be a
commuting involution. Each principal ordinary character $\chi$ with $\chi(s)\ne0$ satisfies
$|\chi(t)|=\chi(1)$. Characters vanishing at $s$ are not covered by this implication.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, equation (15.14), p. 327)][dade1971simple]. -/
public theorem full_norm_of_second_involution {G : Type} [Group G] [Fintype G] {t s : G}
    (ht : orderOf t = 2) (hs : orderOf s = 2) (hi : ∀ v : G, IsConj t v → Commute v t → v = t)
    (hst : Commute t s) (hne : s ≠ t) (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal]
    [I.LiesOver (Ideal.span ({2} : Set ℤ))] {c : Irr G} (hc : c ∈ principalCongruenceClass G I)
    (hn : Irr.charFun G c s ≠ 0) (hp : ∀ w : G, orderOf w = 2 → Subgroup.centralizer {w} ≠ ⊤)
    (ih : ∀ (H : Subgroup G) (_ : H ≠ ⊤) (a : H), (a : G) = t →
      ∃ N : Subgroup H, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : H, g * a * g⁻¹ * a⁻¹ ∈ N) :
    ‖Irr.charFun G c t‖ = Module.finrank ℂ (Irr.repBundle G c).val := by
  have h1 := mixed_constancy ht hs hi hst hne I hc hp ih
  have htt : t * t = 1 := (sq t) ▸ (orderOf_eq_prime_iff.mp ht).1
  have hss : s * s = 1 := (sq s) ▸ (orderOf_eq_prime_iff.mp hs).1
  have hts : orderOf (t * s) = 2 := orderOf_eq_prime (by
    rw [hst.mul_pow, sq, sq, htt, hss, one_mul]) (by
    rw [ne_eq, mul_eq_one_iff_eq_inv, inv_eq_of_mul_eq_one_right hss]; exact Ne.symm hne)
  have hts' : t * s ≠ t := by simpa using (orderOf_eq_prime_iff.mp hs).2
  have h2 := mixed_constancy ht hts hi ((Commute.refl _).mul_right hst) hts' I hc hp ih
  apply full_norm_of_mixed_classes t s c ht hn h1
  simpa only [← mul_assoc, htt, one_mul] using h2

/-- **Induction step for a quaternion product with at least two factors.** Let $G$ be finite with
Sylow subgroup $P\cong Q_8^k$, $k\ge2$, and no central involution. Assume the isolated-involution
conclusion for all finite groups of smaller order. Then $G$ has a nonidentity involution central
modulo a normal odd-order subgroup. The second factor ensures a distinct involution centralizing
$P$, on which every principal character is nonzero. No character comparison is assumed.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, Lemma 15.11 and (15.14), pp. 326–327)][dade1971simple]. -/
public theorem quaternion_product_induction_step {G : Type} [Group G] [Finite G]
    (P : Sylow 2 G) {k : ℕ} (hk : 2 ≤ k) (e : (P : Subgroup G) ≃* (Fin k → QuaternionGroup 2))
    (hp : ∀ w : G, orderOf w = 2 → Subgroup.centralizer {w} ≠ ⊤)
    (ih : ∀ (K : Type) [Group K] [Finite K], Nat.card K < Nat.card G → ∀ q : K, orderOf q = 2 →
      (∀ v : K, IsConj q v → Commute v q → v = q) → ∃ N : Subgroup K, N.Normal ∧
        Odd (Nat.card N) ∧ ∀ g : K, g * q * g⁻¹ * q⁻¹ ∈ N) :
    ∃ t : G, orderOf t = 2 ∧ ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧
      ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N := by
  let enumeration : Fintype G := Fintype.ofFinite G
  obtain ⟨I, hmax, hover⟩ := exists_maximal_over_two
  obtain ⟨t, s, ht, hs, hne, hst, hcentral, hi⟩ := exists_quaternion_mixed_pair P hk e
  refine ⟨(t : G), ht, central_mod_odd_of_full_norm I (t : G) (fun c hc ↦ ?_)⟩
  exact full_norm_of_second_involution ht hs hi hst hne I hc
    (character_ne_zero_of_centralizes_sylow I hc P hcentral) hp (restrict_induction ht hi ih)

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
