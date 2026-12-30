/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BurnsidePaqb.CharacterOrthogonality
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Products
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Central-character congruences at two

Reducing integral class scalars modulo a maximal ideal above two describes membership
in the principal block. On a class of odd size this criterion excludes a zero character value.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open BurnsidePaqb

/-- **Central characters congruent to the trivial one.** Given a finite group $G$ and an ideal $I$
of the algebraic integers in $\mathbb C$, take the ordinary irreducible characters $\chi$ for which
$|C|\chi(g)/\chi(1)-|C|$ belongs to $I$ for every $g\in G$ with conjugacy class $C$. If $I$ is a
maximal ideal above a prime $p$, this is the principal $p$-block; the defining congruence also
makes sense for an arbitrary ideal.

Source: [T. Breuer, *CTBlocks*, character-theoretic setup (§3.2-1)][breuerCTBlocks]. -/
@[expose] public noncomputable def principalCongruenceClass (G : Type) [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) : Finset (Irr G) := by
  classical
  exact Finset.univ.filter fun c ↦ ∀ g : G, ∃ z : integralClosure ℤ ℂ, z ∈ I ∧
    (z : ℂ) = (conjClass g).card * Irr.charFun G c g / Irr.charFun G c 1 - (conjClass g).card

/-- **A residue prime above two.** The ring of algebraic integers in $\mathbb C$ has a maximal
ideal whose intersection with $\mathbb Z$ is $2\mathbb Z$. This supplies the modulus used in the
central-character criterion, by lying over.

Source: [T. Breuer, *Blocks of Character Tables* (§3.2-1, choice of modulus)][breuerCTBlocks]. -/
public theorem exists_maximal_over_two : ∃ M : Ideal (integralClosure ℤ ℂ),
    M.IsMaximal ∧ M.LiesOver (Ideal.span ({2} : Set ℤ)) := by
  have htwo : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hmax : (Ideal.span ({2} : Set ℤ)).IsMaximal :=
    (Ideal.irreducible_iff_isMaximal_span_singleton two_ne_zero).mp htwo.irreducible
  exact Ideal.exists_maximal_ideal_liesOver_of_isIntegral _

/-- **The trivial character satisfies the principal congruence.** For every finite group $G$ and
every ideal $I$ of the complex algebraic integers, the ordinary trivial character has class scalar
$|C|$ on each conjugacy class $C$, so belongs to the congruence class defined by these scalars.

Source: [T. Breuer, *Blocks of Character Tables* (§3.2-1)][breuerCTBlocks]. -/
public theorem trivial_mem_principalCongruenceClass (G : Type) [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) : Irr.triv G ∈ principalCongruenceClass G I := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun g ↦ ⟨0, I.zero_mem, ?_⟩⟩
  simp [Irr.charFun_triv]

-- For a maximal ideal above two, the central-character criterion implies nonvanishing on
-- every conjugacy class of odd cardinality.
private theorem character_ne_zero_of_odd_class {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.LiesOver (Ideal.span ({2} : Set ℤ))] {c : Irr G}
    (hc : c ∈ principalCongruenceClass G I) {g : G} (hg : Odd (conjClass g).card) :
    Irr.charFun G c g ≠ 0 := by
  classical
  intro hzero
  obtain ⟨z, hz, hval⟩ := (Finset.mem_filter.mp hc).2 g
  have he : z = -((conjClass g).card : integralClosure ℤ ℂ) := by
    apply Subtype.ext
    simpa [hzero] using hval
  have hn : ((conjClass g).card : integralClosure ℤ ℂ) ∈ I := I.neg_mem_iff.mp (he ▸ hz)
  have hdiv : (2 : ℤ) ∣ (conjClass g).card := Ideal.mem_span_singleton.mp
    ((Ideal.mem_of_liesOver I (Ideal.span ({2} : Set ℤ)) _).mpr (by simpa using hn))
  exact (Nat.not_even_iff_odd.mpr hg) (even_iff_two_dvd.mpr (by exact_mod_cast hdiv))

private theorem class_card_odd_of_centralizes_sylow {G : Type} [Group G] [Fintype G] {t : G}
    (P : Sylow 2 G) (hPC : P ≤ Subgroup.centralizer ({t} : Set G)) : Odd (conjClass t).card := by
  classical
  have hc : (conjClass t).card = (Subgroup.centralizer {t}).index := by
    apply Nat.mul_right_cancel (m := Fintype.card (Subgroup.centralizer {t})) Fintype.card_pos
    rw [conjClass_card_mul_centralizer_card]
    simpa only [Nat.card_eq_fintype_card] using (Subgroup.centralizer {t}).index_mul_card.symm
  rw [hc, ← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact fun hd ↦ P.not_dvd_index (hd.trans (Subgroup.index_dvd_of_le hPC))

/-- **Nonvanishing on elements centralizing a Sylow two-subgroup.** In a finite group $G$ let $s$
commute with every element of some Sylow $2$-subgroup. For an ideal above two, every irreducible
ordinary character whose central character is congruent to the trivial one modulo that ideal is
nonzero at $s$. No order hypothesis on $s$ is needed: its conjugacy class has odd size.

Source: [P. Flavell and G. R. Robinson, *Fixed Points of Coprime Automorphisms and Generalizations
of Glauberman's $Z^*$-Theorem* (principal-block congruence, p. 717)][flavellrobinson2000fixed]. -/
public theorem character_ne_zero_of_centralizes_sylow {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.LiesOver (Ideal.span ({2} : Set ℤ))] {c : Irr G}
    (hc : c ∈ principalCongruenceClass G I) {s : G} (P : Sylow 2 G)
    (h : P ≤ Subgroup.centralizer ({s} : Set G)) : Irr.charFun G c s ≠ 0 :=
  character_ne_zero_of_odd_class I hc (class_card_odd_of_centralizes_sylow P h)

private theorem odd_class_of_isolated {G : Type} [Group G] [Fintype G] {t : G}
    (ht : orderOf t = 2) (hi : ∀ u : G, IsConj t u → Commute u t → u = t) :
    Odd (conjClass t).card := by
  classical
  have hp : IsPGroup 2 (Subgroup.zpowers t) :=
    IsPGroup.of_card ((Nat.card_zpowers t).trans (ht.trans (pow_one 2).symm))
  obtain ⟨P, hP⟩ := hp.exists_le_sylow
  have htP : t ∈ P := hP (Subgroup.mem_zpowers t)
  have hPC : P ≤ Subgroup.centralizer {t} := by
    intro g hg
    let w : (P : Subgroup G) := ⟨g * t * g⁻¹ * t,
      P.mul_mem (P.mul_mem (P.mul_mem hg htP) (P.inv_mem hg)) htP⟩
    have ho : Odd (orderOf (w : G)) := odd_order_product_of_isolated ht (isConj_iff.mpr ⟨g, rfl⟩) hi
    have hw : w = 1 := by
      by_contra hn
      rw [orderOf_submonoid] at ho
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (P.isPGroup.dvd_orderOf hn))
    have he : g * t * g⁻¹ * t = 1 := congrArg (P : Subgroup G).subtype hw
    rw [mul_eq_one_iff_eq_inv, inv_eq_self_of_orderOf_eq_two ht, mul_inv_eq_iff_eq_mul] at he
    exact Subgroup.mem_centralizer_singleton_iff.mpr he
  exact class_card_odd_of_centralizes_sylow P hPC

/-- **Principal characters do not vanish on an isolated involution.** Let $G$ be a finite group,
$t$ an involution with no distinct commuting conjugate, and $I$ an ideal of the algebraic integers
in $\mathbb C$ lying over $(2)$. If an ordinary irreducible character $\chi$ has the same central
character as the trivial character modulo $I$, then $\chi(t)\ne 0$.

Source: [P. Flavell and G. R. Robinson, *Fixed Points of Coprime Automorphisms and
Generalizations of Glauberman's $Z^*$-Theorem*
(principal-block congruence, p. 717)][flavellrobinson2000fixed]. -/
public theorem character_ne_zero_of_isolated {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.LiesOver (Ideal.span ({2} : Set ℤ))] {c : Irr G}
    (hc : c ∈ principalCongruenceClass G I) {t : G} (ht : orderOf t = 2)
    (hi : ∀ u : G, IsConj t u → Commute u t → u = t) : Irr.charFun G c t ≠ 0 :=
  character_ne_zero_of_odd_class I hc (odd_class_of_isolated ht hi)

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
