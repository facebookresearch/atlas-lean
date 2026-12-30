/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PronormalSubgroup
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.GroupTheory.DicksonPGL2Wild

/-!
# Hall maximal subgroups and pronormal second maximal subgroups (Kourovka Notebook Problem 19.109)

V. I. Zenkov asked whether two conditions on a non-abelian finite simple group `G` are equivalent:

* the order of each maximal subgroup of `G` is coprime to its index;
* each subgroup covered by a maximal subgroup of `G` is pronormal in `G`.

They are not (`maximalHallIffSecondMaximalPronormal_refuted`). The counterexample in this file is
`PSL₂(17)`, of order `2448`: it satisfies the second condition, and it has a maximal subgroup of
order `136` and index `18`. The Kourovka Archive records another counterexample, `SL₂(2¹¹)`, due to
V. N. Tyutyanov (not read; unverified).

Maximal subgroups are the coatoms of the lattice of subgroups, and pronormal subgroups are those of
`MathlibExt.GroupTheory.PronormalSubgroup`.

## References

* E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory: The Kourovka
  Notebook*, 21st issue (2026), Archive of Solved Problems, Problem 19.109 (V. I. Zenkov) (not
  read; unverified). UnsolvedMath record UM-00701657 (`KOU-19.109`), dataset ulamai/UnsolvedMath
  v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.HallMaximalPronormalSecondMaximalKourovka19Problem109Wanted

/-- **Hall subgroup (Kourovka Problem 19.109).** A subgroup $H$ of a group $G$ is a Hall subgroup
when its order $|H|$ is coprime to its index $|G : H|$, where an infinite order or index is
counted as $0$. -/
def IsHallSubgroup {G : Type} [Group G] (H : Subgroup G) : Prop :=
  (Nat.card H).Coprime H.index

/-- **Second maximal subgroup.** A subgroup $K$ of a group $G$ is second maximal when it is covered
by some maximal subgroup $M$ of $G$ in the lattice of subgroups: $K < M$, and no subgroup $L$ of
$G$ satisfies $K < L < M$. -/
def IsSecondMaximal {G : Type} [Group G] (K : Subgroup G) : Prop :=
  ∃ M : Subgroup G, IsCoatom M ∧ K < M ∧ ∀ L : Subgroup G, K < L → ¬ L < M

/-- **Zenkov's question on Hall maximal subgroups (Kourovka Problem 19.109).** The proposition that
the following two conditions are equivalent for each non-abelian finite simple group $G$.

- The order $|M|$ of each maximal subgroup $M$ of $G$ is coprime to its index $|G : M|$.
- Each second maximal subgroup $K$ of $G$, that is, each subgroup covered by a maximal subgroup of
  $G$, is pronormal: for every $g \in G$ some element $x$ of $\langle K, gKg^{-1} \rangle$
  satisfies $xKx^{-1} = gKg^{-1}$. -/
def maximalHallIffSecondMaximalPronormal : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G → (∃ a b : G, a * b ≠ b * a) →
    ((∀ M : Subgroup G, IsCoatom M → IsHallSubgroup M) ↔
      ∀ K : Subgroup G, IsSecondMaximal K → IsPronormal K)

namespace Counterexample

open Subgroup
open scoped MatrixGroups Pointwise

/-! ### Conjugate subgroups of a finite group -/

section FiniteGroup

variable {G : Type*} [Group G]

/-- `H` and `gHg⁻¹` are conjugate by an element of the subgroup they generate. -/
private def ConjInJoin (H : Subgroup G) (g : G) : Prop :=
  ∃ x ∈ H ⊔ MulAut.conj g • H, MulAut.conj x • H = MulAut.conj g • H

private lemma mem_normalizer_iff_smul {H : Subgroup G} {g : G} :
    g ∈ normalizer (H : Set G) ↔ MulAut.conj g • H = H :=
  mem_normalizer_iff_map_conj_eq

private lemma card_conj_smul (g : G) (H : Subgroup G) :
    Nat.card (MulAut.conj g • H : Subgroup G) = Nat.card H :=
  (Nat.card_congr (equivSMul (MulAut.conj g) H).toEquiv).symm

private lemma conj_smul_le {H L : Subgroup G} (hHL : H ≤ L) {g : G} (hg : g ∈ L) :
    MulAut.conj g • H ≤ L :=
  conj_smul_le_of_le hHL ⟨g, hg⟩

private lemma conjInJoin_of_eq {K : Subgroup G} {g : G} (h : MulAut.conj g • K = K) :
    ConjInJoin K g :=
  ⟨1, one_mem _, by rw [map_one, one_smul, h]⟩

private lemma conjInJoin_of_covBy [Finite G] {K D : Subgroup G} (hKD : K ⋖ D) {g : G}
    (hg : g ∈ D) : ConjInJoin K g := by
  rcases hKD.eq_or_eq le_sup_left (sup_le hKD.le (conj_smul_le hKD.le hg)) with h | h
  · exact conjInJoin_of_eq (eq_of_le_of_card_ge (le_sup_right.trans h.le) (card_conj_smul g K).ge)
  · exact ⟨g, h.ge hg, rfl⟩

private lemma conjInJoin_of_mul {K : Subgroup G} {g y z : G} (hy : y ∈ K ⊔ MulAut.conj g • K)
    (hz : z ∈ K ⊔ MulAut.conj g • K) (h : MulAut.conj (y * g) • K = MulAut.conj z • K) :
    ConjInJoin K g := by
  refine ⟨y⁻¹ * z, mul_mem (inv_mem hy) hz, ?_⟩
  rw [map_mul, mul_smul, ← h, ← mul_smul, ← map_mul, inv_mul_cancel_left]

/-- If a `p`-subgroup `K` and `gKg⁻¹` lie in `L`, then some conjugate of `gKg⁻¹` in `L` lies in a
common `p`-subgroup with `K`. -/
private lemma exists_sylow_conj [Finite G] {p : ℕ} [Fact p.Prime] {K L : Subgroup G}
    (hK : IsPGroup p K) {g : G} (hKL : K ≤ L) (hgL : MulAut.conj g • K ≤ L) :
    ∃ Q : Subgroup G, IsPGroup p Q ∧ K ≤ Q ∧ ∃ y ∈ L, MulAut.conj (y * g) • K ≤ Q := by
  obtain ⟨Q, hQ⟩ := (hK.comap_of_injective L.subtype L.subtype_injective).exists_le_sylow
  obtain ⟨Q', hQ'⟩ := ((hK.of_equiv (equivSMul (MulAut.conj g) K)).comap_of_injective
    L.subtype L.subtype_injective).exists_le_sylow
  obtain ⟨y, hy⟩ := MulAction.exists_smul_eq L Q' Q
  refine ⟨(Q : Subgroup L).map L.subtype, Q.isPGroup.map _, fun k hk => ?_, y, y.2, ?_⟩
  · exact ⟨⟨k, hKL hk⟩, hQ hk, rfl⟩
  · rw [map_mul, mul_smul]
    rintro _ ⟨k, hk, rfl⟩
    have := smul_mem_pointwise_smul _ (MulAut.conj y) _
      (hQ' (show (⟨k, hgL hk⟩ : L) ∈ _ from hk))
    rw [← Sylow.coe_subgroup_smul, hy] at this
    exact ⟨_, this, rfl⟩

private lemma exists_conj_eq_of_isCyclic [Finite G] {p : ℕ} [Fact p.Prime]
    (hcyc : ∀ Q : Subgroup G, IsPGroup p Q → IsCyclic Q) {C K : Subgroup G} (hCK : C ≤ K)
    (hC : IsPGroup p C) (g : G) :
    ∃ y ∈ K ⊔ MulAut.conj g • K, MulAut.conj (y * g) • C = C := by
  obtain ⟨Q, hQ, hCQ, y, hy, hyQ⟩ := exists_sylow_conj hC (hCK.trans le_sup_left)
    ((pointwise_smul_le_pointwise_smul_iff.2 hCK).trans (le_sup_right (a := K)))
  refine ⟨y, hy, ?_⟩
  have := hcyc Q hQ
  have h := (IsCyclic.subgroup_eq_iff_card_eq (H := (MulAut.conj (y * g) • C).subgroupOf Q)
    (K := C.subgroupOf Q)).2 (by
      rw [Nat.card_congr (subgroupOfEquivOfLe hyQ).toEquiv,
        Nat.card_congr (subgroupOfEquivOfLe hCQ).toEquiv, card_conj_smul])
  rwa [subgroupOf_inj, inf_of_le_left hyQ, inf_of_le_left hCQ] at h

private lemma le_normalizer_of_card_eq_two_mul [Finite G] {H K : Subgroup G} (hHK : H ≤ K)
    (h : Nat.card K = 2 * Nat.card H) : K ≤ normalizer (H : Set G) := by
  refine (normal_subgroupOf_iff_le_normalizer hHK).1 (normal_of_index_eq_two ?_)
  have := (H.subgroupOf K).card_mul_index
  rw [Nat.card_congr (subgroupOfEquivOfLe hHK).toEquiv, h, mul_comm 2] at this
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this

/-- A cyclic or dihedral group has an element that generates a subgroup of index at most `2` and
is centralized or inverted by every element. -/
private lemma exists_rotation {L : Subgroup G}
    (hL : IsCyclic L ∨ ∃ n, Nonempty (L ≃* DihedralGroup n)) :
    ∃ r ∈ L, (Nat.card L = orderOf r ∨ Nat.card L = 2 * orderOf r) ∧
      ∀ x ∈ L, x * r * x⁻¹ = r ∨ x * r * x⁻¹ = r⁻¹ := by
  rcases hL with h | ⟨n, ⟨e⟩⟩
  · obtain ⟨r, hr⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := L)
    refine ⟨r, r.2, Or.inl (by rw [← hr, orderOf_coe]), fun x hx => Or.inl ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    exact congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : L) r)
  · refine ⟨e.symm (.r 1), (e.symm _).2, Or.inr ?_, fun x hx => ?_⟩
    · rw [orderOf_coe, MulEquiv.orderOf_eq, DihedralGroup.orderOf_r_one, Nat.card_congr e.toEquiv,
        DihedralGroup.nat_card]
    · have key : ∀ y : DihedralGroup n, y * .r 1 * y⁻¹ = .r 1 ∨ y * .r 1 * y⁻¹ = (.r 1)⁻¹ := by
        rintro (i | i) <;> simp
      refine (key (e ⟨x, hx⟩)).imp (fun h => ?_) fun h => ?_ <;>
        simpa [-DihedralGroup.inv_r] using congrArg (fun y => (e.symm y : G)) h

private lemma normalizer_ne_top [IsSimpleGroup G] {N : Subgroup G} (hN : N ≠ ⊥) (hN' : N ≠ ⊤) :
    normalizer (N : Set G) ≠ ⊤ := fun h =>
  (normalizer_eq_top_iff.1 h).eq_bot_or_eq_top.elim hN hN'

private lemma eq_normalizer_of_isCoatom [IsSimpleGroup G] {M N : Subgroup G} (hM : IsCoatom M)
    (hN : Nat.card N ≠ 1) (hNM : N ≤ M) (hMN : M ≤ normalizer (N : Set G)) :
    M = normalizer (N : Set G) :=
  ((hM.le_iff.1 hMN).resolve_left (normalizer_ne_top (fun h => hN (h ▸ card_bot))
    (ne_top_of_le_ne_top hM.1 hNM))).symm

end FiniteGroup

/-! ### The group `PSL₂(17)` -/

/-- The group `PSL₂(17)`. -/
private def G : Type := PSL(2, ZMod 17)

private instance instGroupG : Group G := inferInstanceAs (Group PSL(2, ZMod 17))

private instance instFiniteG : Finite G := inferInstanceAs (Finite PSL(2, ZMod 17))

private lemma prime_seventeen : Nat.Prime 17 := by norm_num

private instance instFactPrimeSeventeen : Fact (Nat.Prime 17) := ⟨prime_seventeen⟩

private instance instIsSimpleGroupG : IsSimpleGroup G :=
  Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (F := ZMod 17) (by simp)

private lemma card_G : Nat.card G = 2448 :=
  (MetaMathlibExt.Dickson.card_projectiveSpecialLinearGroup_fin_two 17 (ZMod 17)
    (by norm_num)).trans (by norm_num [ZMod.card])

/-- The quotient map from `SL₂(17)` to `PSL₂(17)`. -/
private def toG : SL(2, ZMod 17) →* G := QuotientGroup.mk' (center SL(2, ZMod 17))

private lemma toG_eq_one_iff {A : SL(2, ZMod 17)} :
    toG A = 1 ↔ ∃ r : ZMod 17, (A : Matrix (Fin 2) (Fin 2) (ZMod 17)) = r • 1 := by
  refine (QuotientGroup.eq_one_iff A).trans ⟨fun h => ?_, fun ⟨r, hr⟩ => ?_⟩
  · obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h
    exact ⟨r, by rw [← hr, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
  · exact mem_center_iff.2 fun B => Subtype.ext (by simp [hr])

/-- `PSL₂(17)` has no element of order `6`. -/
private lemma orderOf_ne_six (x : G) : orderOf x ≠ 6 := by
  intro hx
  obtain ⟨A, rfl⟩ : ∃ A, toG A = x := QuotientGroup.mk'_surjective _ x
  have hpow {n : ℕ} (hn : ∃ r : ZMod 17, A.1 ^ n = r • 1) : 6 ∣ n := by
    rwa [← A.coe_pow, ← toG_eq_one_iff, map_pow, ← orderOf_dvd_iff_pow_eq_one, hx] at hn
  obtain ⟨r, hr⟩ := toG_eq_one_iff.1 ((map_pow toG A 6).trans (hx ▸ pow_orderOf_eq_one _))
  rw [A.coe_pow] at hr
  -- express the powers of the matrix `B` through its trace `t`
  have hdet : A.1.det = 1 := A.2
  generalize A.1 = B at hpow hr hdet
  set t := B.trace with ht
  have h2 : B ^ 2 = t • B - 1 := by
    have h : B ^ 2 - t • B + 1 = 0 := by
      simpa [Matrix.charpoly_fin_two, hdet, Algebra.smul_def] using B.aeval_self_charpoly
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← h]
    abel
  have h3 : B ^ 3 = (t ^ 2 - 1) • B - t • 1 := by
    rw [pow_succ, h2, sub_mul, smul_mul_assoc, ← sq, h2, one_mul]
    module
  have h6 : B ^ 6 = (t * (t ^ 2 - 1) * (t ^ 2 - 3)) • B + (t ^ 2 - (t ^ 2 - 1) ^ 2) • 1 := by
    rw [show 6 = 3 * 2 by norm_num, pow_mul, h3, sq, sub_mul, mul_sub, mul_sub, smul_mul_smul_comm,
      ← sq B, h2, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, one_mul, one_mul,
      mul_one]
    module
  by_cases hp : t * (t ^ 2 - 1) * (t ^ 2 - 3) = 0
  · -- `3` is not a square modulo `17`
    have key : ∀ t : ZMod 17, t * (t ^ 2 - 1) * (t ^ 2 - 3) = 0 → t = 0 ∨ t ^ 2 = 1 := by decide
    rcases key t hp with h | h
    · exact absurd (hpow (n := 2) ⟨-1, by simp [h2, h]⟩) (by norm_num)
    · exact absurd (hpow (n := 3) ⟨-t, by simp [h3, h]⟩) (by norm_num)
  · refine absurd (hpow (n := 1) ⟨(t * (t ^ 2 - 1) * (t ^ 2 - 3))⁻¹ *
      (r - (t ^ 2 - (t ^ 2 - 1) ^ 2)), ?_⟩) (by norm_num)
    rw [pow_one, mul_smul, eq_inv_smul_iff₀ hp, sub_smul, ← hr]
    exact eq_sub_of_add_eq h6.symm

/-- Dickson's list of the subgroups of order prime to `17`. -/
private lemma cases_of_not_dvd_card (L : Subgroup G) (hL : ¬ 17 ∣ Nat.card L) :
    (IsCyclic L ∨ ∃ n, Nonempty (L ≃* DihedralGroup n)) ∨
      (Nat.card L = 12 ∧ Nonempty (L ≃* alternatingGroup (Fin 4))) ∨
      (Nat.card L = 24 ∧ Nonempty (L ≃* Equiv.Perm (Fin 4))) := by
  have : Fact (2 < 17) := ⟨by norm_num⟩
  let φ : G →* MetaMathlibExt.Dickson.PGL 17 :=
    (Matrix.ProjGenLinGroup.map (algebraMap (ZMod 17) (MetaMathlibExt.Dickson.K 17))).comp
      (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 17))
  have hφ : Function.Injective φ :=
    (MetaMathlibExt.Dickson.projGenLinGroup_map_injective _
      (algebraMap (ZMod 17) (MetaMathlibExt.Dickson.K 17)).injective).comp
      Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  let e : L ≃* L.map φ := L.equivMapOfInjective φ hφ
  have hcard : Nat.card (L.map φ) = Nat.card L := Nat.card_congr e.symm.toEquiv
  have : Finite (L.map φ) := Finite.of_equiv _ e.toEquiv
  rcases subsingleton_or_nontrivial L with h | h
  · exact Or.inl (Or.inl inferInstance)
  rcases MetaMathlibExt.Dickson.classification_tame 17 (L.map φ) (hcard ▸ hL)
    e.symm.toEquiv.nontrivial with h | ⟨n, -, ⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact Or.inl (Or.inl (isCyclic_of_injective e.toMonoidHom e.injective))
  · exact Or.inl (Or.inr ⟨n, ⟨e.trans f⟩⟩)
  · refine Or.inr (Or.inl ⟨(Nat.card_congr (e.trans f).toEquiv).trans ?_, ⟨e.trans f⟩⟩)
    rw [nat_card_alternatingGroup, Nat.card_fin]
    rfl
  · refine Or.inr (Or.inr ⟨(Nat.card_congr (e.trans f).toEquiv).trans ?_, ⟨e.trans f⟩⟩)
    rw [Nat.card_perm, Nat.card_fin]
    rfl
  · have h := L.card_subgroup_dvd_card
    rw [Nat.card_congr (e.trans f).toEquiv, card_G, nat_card_alternatingGroup] at h
    norm_num [Nat.factorial] at h

/-! ### Orders of subgroups and normalizers -/

/-- A proper subgroup has order at most `144`. -/
private lemma card_le {H : Subgroup G} (hH : H ≠ ⊤) : Nat.card H ≤ 144 := by
  have hcore : H.normalCore = ⊥ := (normalCore_normal H).eq_bot_or_eq_top.resolve_right
    fun h => hH (top_le_iff.1 (h.ge.trans H.normalCore_le))
  have hdvd := H.index_normalCore_dvd_factorial_index
  rw [hcore, index_bot, card_G] at hdvd
  have h17 : 17 ≤ H.index :=
    prime_seventeen.dvd_factorial.1 ((show 17 ∣ 2448 by norm_num).trans hdvd)
  have hmul := H.card_mul_index
  rw [card_G] at hmul
  nlinarith

private lemma normalizer_ne_top_of_card {N : Subgroup G} {n : ℕ} (hN : Nat.card N = n)
    (h1 : n ≠ 1) (h2 : n ≠ 2448) : normalizer (N : Set G) ≠ ⊤ :=
  normalizer_ne_top (fun h => h1 (by rw [← hN, h, card_bot]))
    (fun h => h2 (by rw [← hN, h, card_top, card_G]))

/-- A proper subgroup contains at most one subgroup of order `17`. -/
private lemma eq_of_card_seventeen {H U V : Subgroup G} (hH : H ≠ ⊤) (hUH : U ≤ H) (hVH : V ≤ H)
    (hU : Nat.card U = 17) (hV : Nat.card V = 17) : V = U := by
  by_contra hne
  have hdisj : Disjoint U V := by
    rw [disjoint_iff]
    rcases (Nat.dvd_prime prime_seventeen).1 (hU ▸ card_dvd_of_le (inf_le_left (a := U) (b := V)))
      with h | h
    · exact card_eq_one.1 h
    · have := eq_of_le_of_card_ge inf_le_left (hU.trans h.symm).le
      exact absurd (eq_of_le_of_card_ge (inf_eq_left.1 this) (hV.trans hU.symm).le).symm hne
  have hinj : Function.Injective fun p : U × V =>
      (⟨p.1 * p.2, mul_mem (hUH p.1.2) (hVH p.2.2)⟩ : H) := fun p q hpq =>
    mul_injective_of_disjoint hdisj (congrArg Subtype.val hpq)
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, hU, hV] at this
  have := card_le hH
  omega

/-- A proper subgroup normalizes each of its subgroups of order `17`. -/
private lemma le_normalizer_of_card_seventeen {H U : Subgroup G} (hH : H ≠ ⊤) (hUH : U ≤ H)
    (hU : Nat.card U = 17) : H ≤ normalizer (U : Set G) := fun h hh =>
  mem_normalizer_iff_smul.2
    (eq_of_card_seventeen hH hUH (conj_smul_le hUH hh) hU ((card_conj_smul h U).trans hU))

private lemma card_normalizer_seventeen {U : Subgroup G} (hU : Nat.card U = 17) :
    Nat.card (normalizer (U : Set G)) = 136 := by
  have h := Sylow.card_normalizer_modEq_card (p := 17) (n := 1) (H := U) hU
  have := card_le (normalizer_ne_top_of_card hU (by norm_num) (by norm_num))
  rw [card_G, Nat.ModEq] at h
  omega

/-- The subgroups whose order is divisible by `3` and prime to `17`. -/
private lemma cases_of_three_dvd_card {L : Subgroup G} (h17 : ¬ 17 ∣ Nat.card L)
    (h3 : 3 ∣ Nat.card L) :
    ((Nat.card L = 3 ∨ Nat.card L = 6 ∨ Nat.card L = 9 ∨ Nat.card L = 18) ∧
        ∃ C ≤ L, Nat.card C = 3 ∧ L ≤ normalizer (C : Set G)) ∨
      (Nat.card L = 12 ∧ Nonempty (L ≃* alternatingGroup (Fin 4))) ∨
      (Nat.card L = 24 ∧ Nonempty (L ≃* Equiv.Perm (Fin 4))) := by
  refine (cases_of_not_dvd_card L h17).imp_left fun h => ?_
  obtain ⟨r, hrL, hcard, hconj⟩ := exists_rotation h
  have hr0 : orderOf r ≠ 0 := (orderOf_pos r).ne'
  have hr3 : 3 ∣ orderOf r := by omega
  have hr6 : ¬ 6 ∣ orderOf r := fun h6 => orderOf_ne_six _ (orderOf_pow_orderOf_div hr0 h6)
  have hr9 : orderOf r ≤ 9 := by
    refine Nat.le_of_dvd (by norm_num) (Nat.Coprime.dvd_of_dvd_mul_right (n := 2 ^ 4 * 17) ?_
      (card_G ▸ orderOf_dvd_natCard r))
    refine (Nat.Coprime.pow_right 4 ?_).mul_right ?_
    · exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)).symm
    · exact ((Nat.Prime.coprime_iff_not_dvd prime_seventeen).2 (by omega)).symm
  refine ⟨by omega, zpowers (r ^ (orderOf r / 3)), zpowers_le.2 (pow_mem hrL _), ?_, fun x hx => ?_⟩
  · rw [Nat.card_zpowers, orderOf_pow_orderOf_div hr0 hr3]
  · rw [mem_normalizer_iff_smul]
    refine (MonoidHom.map_zpowers (MulAut.conj x).toMonoidHom _).trans ?_
    change zpowers (MulAut.conj x (r ^ _)) = _
    rw [map_pow, MulAut.conj_apply]
    rcases hconj x hx with h | h
    · rw [h]
    · rw [h, inv_pow, zpowers_inv]

private lemma card_normalizer_three {C : Subgroup G} (hC : Nat.card C = 3) :
    Nat.card (normalizer (C : Set G)) = 9 ∨ Nat.card (normalizer (C : Set G)) = 18 := by
  have h := Sylow.card_normalizer_modEq_card (p := 3) (n := 1) (H := C) hC
  have hle := card_le (normalizer_ne_top_of_card hC (by norm_num) (by norm_num))
  have hpos : 0 < Nat.card (normalizer (C : Set G)) := Nat.card_pos
  rw [card_G, Nat.ModEq] at h
  have := cases_of_three_dvd_card (L := normalizer (C : Set G)) (by omega) (by omega)
  omega

private lemma isCyclic_of_isPGroup_three (Q : Subgroup G) (hQ : IsPGroup 3 Q) : IsCyclic Q := by
  obtain ⟨k, hk⟩ := hQ.exists_card_eq
  have h2 : ¬ 2 ∣ Nat.card Q := fun h =>
    absurd (Nat.prime_two.dvd_of_dvd_pow (hk ▸ h)) (by norm_num)
  have h17 : ¬ 17 ∣ Nat.card Q := fun h =>
    absurd (prime_seventeen.dvd_of_dvd_pow (hk ▸ h)) (by norm_num)
  rcases cases_of_not_dvd_card Q h17 with (h | ⟨n, ⟨e⟩⟩) | h | h
  · exact h
  · exact absurd ⟨n, (Nat.card_congr e.toEquiv).trans DihedralGroup.nat_card⟩ h2
  all_goals omega

private lemma card_dvd_sixteen {P : Subgroup G} (hP : IsPGroup 2 P) : Nat.card P ∣ 16 := by
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  refine Nat.Coprime.dvd_of_dvd_mul_right (n := 153) ?_
    (P.card_subgroup_dvd_card.trans (by norm_num [card_G]))
  exact hk ▸ Nat.Coprime.pow_left k (by norm_num)

private lemma normalizer_eq_of_card_sixteen {Q : Subgroup G} (hQ : Nat.card Q = 16) :
    normalizer (Q : Set G) = Q := by
  have hle := card_le (normalizer_ne_top_of_card hQ (by norm_num) (by norm_num))
  have hpos : 0 < Nat.card (normalizer (Q : Set G)) := Nat.card_pos
  obtain ⟨a, ha⟩ : 16 ∣ Nat.card (normalizer (Q : Set G)) := hQ ▸ card_dvd_of_le le_normalizer
  have hdvd := card_G ▸ (normalizer (Q : Set G)).card_subgroup_dvd_card
  refine (eq_of_le_of_card_ge le_normalizer ?_).symm
  by_cases h3 : 3 ∣ Nat.card (normalizer (Q : Set G))
  · have := cases_of_three_dvd_card (by omega) h3
    omega
  · rw [ha] at hdvd h3 hle ⊢
    have : a ≤ 9 := by omega
    interval_cases a <;> omega

/-- A subgroup isomorphic to `A₄` is not maximal. -/
private lemma not_isCoatom_of_mulEquiv {M : Subgroup G} (e : M ≃* alternatingGroup (Fin 4))
    (h12 : Nat.card M = 12) : ¬ IsCoatom M := fun hM => by
  have h4 : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  have hnormal := alternatingGroup.normal_kleinFour h4
  let V := (alternatingGroup.kleinFour (Fin 4)).map e.symm.toMonoidHom
  have hV : Nat.card (V.map M.subtype) = 2 ^ 2 := by
    rw [card_map_of_injective M.subtype_injective, card_map_of_injective e.symm.injective]
    exact alternatingGroup.kleinFour_card_of_card_eq_four h4
  have hN : M ≤ normalizer (V.map M.subtype : Set G) := by
    rw [← normal_subgroupOf_iff_le_normalizer (map_subtype_le V), subgroupOf,
      comap_map_eq_self_of_injective M.subtype_injective]
    exact hnormal.map _ e.symm.surjective
  have h8 := Sylow.prime_pow_dvd_card_normalizer (p := 2) (n := 2) (by rw [card_G]; norm_num) hV
  rw [← eq_normalizer_of_isCoatom hM (by rw [hV]; norm_num) (map_subtype_le V) hN, h12] at h8
  norm_num at h8

/-! ### Subgroups of a given order -/

private lemma conjInJoin_of_card_dvd_nine {K : Subgroup G} (hK : Nat.card K ∣ 9) (g : G) :
    ConjInJoin K g := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (m := 2) Nat.prime_three).1 hK
  obtain ⟨y, hy, h⟩ := exists_conj_eq_of_isCyclic isCyclic_of_isPGroup_three le_rfl
    (IsPGroup.of_card hk) g
  exact conjInJoin_of_mul hy (one_mem _) (by rw [h, map_one, one_smul])

private lemma conjInJoin_of_card_eq_six {K : Subgroup G} (hK : Nat.card K = 6) (g : G) :
    ConjInJoin K g := by
  obtain ⟨C, hC, hCK⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_three (n := 1) K
    (by rw [hK]; norm_num)
  have hKN : K ≤ normalizer (C : Set G) := le_normalizer_of_card_eq_two_mul hCK (by omega)
  have hN : Nat.card (normalizer (C : Set G)) = 18 := by
    have h6 : 6 ∣ Nat.card (normalizer (C : Set G)) := hK ▸ card_dvd_of_le hKN
    have := card_normalizer_three hC
    omega
  have hcov : K ⋖ normalizer (C : Set G) := by
    refine covBy_of_eq_or_eq (lt_of_le_of_ne hKN fun h => ?_) fun L hKL hLN => ?_
    · rw [← h] at hN
      omega
    · have h6 : 6 ∣ Nat.card L := hK ▸ card_dvd_of_le hKL
      have h18 : Nat.card L ∣ 18 := hN ▸ card_dvd_of_le hLN
      have h : Nat.card L ≤ 6 ∨ 18 ≤ Nat.card L := by
        have := Nat.le_of_dvd (by norm_num) h18
        interval_cases Nat.card L <;> omega
      exact h.imp (fun h => (eq_of_le_of_card_ge hKL (by omega)).symm)
        fun h => eq_of_le_of_card_ge hLN (by omega)
  obtain ⟨y, hy, hyC⟩ := exists_conj_eq_of_isCyclic isCyclic_of_isPGroup_three hCK
    (IsPGroup.of_card hC) g
  obtain ⟨z, hz, hzK⟩ := conjInJoin_of_covBy hcov (mem_normalizer_iff_smul.2 hyC)
  have hle : K ⊔ MulAut.conj (y * g) • K ≤ K ⊔ MulAut.conj g • K := by
    rw [map_mul, mul_smul]
    exact sup_le le_sup_left (conj_smul_le le_sup_right hy)
  exact conjInJoin_of_mul hy (hle hz) hzK.symm

/-- Distinct subgroups of order `8` of a Sylow `2`-subgroup are not conjugate. -/
private lemma conj_smul_eq_of_card_eq_eight {K Q : Subgroup G} (hQ : Nat.card Q = 16)
    (hK : Nat.card K = 8) (hKQ : K ≤ Q) {h : G} (hhQ : MulAut.conj h • K ≤ Q) :
    MulAut.conj h • K = K := by
  have hN : Q ≤ normalizer (K : Set G) := le_normalizer_of_card_eq_two_mul hKQ (by omega)
  have hN' : Q ≤ normalizer ((MulAut.conj h • K : Subgroup G) : Set G) :=
    le_normalizer_of_card_eq_two_mul hhQ (by rw [card_conj_smul]; omega)
  have hN'' : MulAut.conj h • Q ≤ normalizer ((MulAut.conj h • K : Subgroup G) : Set G) := by
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_normalizer_iff_smul]
    change MulAut.conj (h * q * h⁻¹) • MulAut.conj h • K = _
    rw [← mul_smul, ← map_mul, inv_mul_cancel_right, map_mul, mul_smul,
      mem_normalizer_iff_smul.1 (hN hq)]
  obtain ⟨P, hP, hQP, n, hn, hnP⟩ :=
    exists_sylow_conj (p := 2) (IsPGroup.of_card (n := 4) hQ) hN' hN''
  have hP16 := Nat.le_of_dvd (by norm_num) (card_dvd_sixteen hP)
  have hPQ := eq_of_le_of_card_ge hQP (by omega)
  have hnQ := eq_of_le_of_card_ge hnP (by rw [card_conj_smul]; omega)
  have hnh : n * h ∈ Q := by
    rw [← normalizer_eq_of_card_sixteen hQ, mem_normalizer_iff_smul, hnQ, hPQ]
  have := mem_normalizer_iff_smul.1 (hN hnh)
  rwa [map_mul, mul_smul, mem_normalizer_iff_smul.1 hn] at this

private lemma conjInJoin_of_card_eq_eight {K : Subgroup G} (hK : Nat.card K = 8) (g : G) :
    ConjInJoin K g := by
  obtain ⟨Q, hQ, hKQ, y, hy, hyQ⟩ := exists_sylow_conj (p := 2) (IsPGroup.of_card (n := 3) hK)
    le_sup_left (le_sup_right (a := K) (b := MulAut.conj g • K))
  suffices h : MulAut.conj (y * g) • K = K from
    conjInJoin_of_mul hy (one_mem _) (by rw [h, map_one, one_smul])
  have h8 : 8 ∣ Nat.card Q := hK ▸ card_dvd_of_le hKQ
  have hle := Nat.le_of_dvd (by norm_num) (card_dvd_sixteen hQ)
  have hpos : 0 < Nat.card Q := Nat.card_pos
  obtain h | h : Nat.card Q = 8 ∨ Nat.card Q = 16 := by omega
  · have hKQ' := eq_of_le_of_card_ge hKQ (by omega)
    exact eq_of_le_of_card_ge (hyQ.trans hKQ'.ge) (card_conj_smul _ K).ge
  · exact conj_smul_eq_of_card_eq_eight h hK hKQ hyQ

private lemma conjInJoin_of_card_eq_twelve {K : Subgroup G} (hK : Nat.card K = 12) (g : G) :
    ConjInJoin K g := by
  by_cases hL : K ⊔ MulAut.conj g • K = ⊤
  · exact ⟨g, hL ▸ mem_top g, rfl⟩
  apply conjInJoin_of_eq
  have hKg : Nat.card (MulAut.conj g • K : Subgroup G) = 12 := (card_conj_smul g K).trans hK
  have hKL : K ≤ K ⊔ MulAut.conj g • K := le_sup_left
  have hgL : MulAut.conj g • K ≤ K ⊔ MulAut.conj g • K := le_sup_right
  generalize K ⊔ MulAut.conj g • K = L at hL hKL hgL
  have hle := card_le hL
  have h12 : 12 ∣ Nat.card L := hK ▸ card_dvd_of_le hKL
  have hpos : 0 < Nat.card L := Nat.card_pos
  rcases cases_of_three_dvd_card (L := L) (by omega) (by omega) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, ⟨e⟩⟩
  · omega
  · exact (eq_of_le_of_card_ge hgL (by omega)).trans (eq_of_le_of_card_ge hKL (by omega)).symm
  · have key : ∀ H ≤ L, Nat.card H = 12 →
        (H.subgroupOf L).map e.toMonoidHom = alternatingGroup (Fin 4) := fun H hHL hH => by
      apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
      have := ((H.subgroupOf L).map e.toMonoidHom).card_mul_index
      rw [card_map_of_injective e.injective, Nat.card_congr (subgroupOfEquivOfLe hHL).toEquiv, hH,
        ← Nat.card_congr e.toEquiv, h] at this
      omega
    have := map_injective e.injective ((key _ hgL hKg).trans (key _ hKL hK).symm)
    rwa [subgroupOf_inj, inf_of_le_left hgL, inf_of_le_left hKL] at this

/-! ### Second maximal subgroups -/

private lemma conjInJoin_of_card_dvd_eight {K M : Subgroup G} (hKM : K ⋖ M)
    (hK : Nat.card K ∣ 8) (hM : 8 ∣ Nat.card M) (hM' : Nat.card M ≠ 8) (g : G) :
    ConjInJoin K g := by
  obtain ⟨H, hH, hKH, hHM⟩ :=
    Sylow.exists_subgroup_card_pow_prime_le_le Nat.prime_two (n := 3) hK hM hKM.le
  rcases hKM.eq_or_eq hKH hHM with rfl | rfl
  · exact conjInJoin_of_card_eq_eight hH g
  · exact absurd hH hM'

private lemma card_ne_of_covBy {K M : Subgroup G} (hKM : K ⋖ M) : Nat.card K ≠ Nat.card M :=
  fun h => hKM.lt.ne (eq_of_le_of_card_ge hKM.le h.ge)

private lemma conjInJoin_of_seventeen_dvd {K M : Subgroup G} (hM : IsCoatom M) (hKM : K ⋖ M)
    (h17 : 17 ∣ Nat.card M) (g : G) : ConjInJoin K g := by
  have key {U : Subgroup G} (hU : Nat.card U = 17) (hUM : U ≤ M) : M = normalizer (U : Set G) :=
    eq_normalizer_of_isCoatom hM (by omega) hUM (le_normalizer_of_card_seventeen hM.1 hUM hU)
  by_cases h17' : 17 ∣ Nat.card K
  · obtain ⟨U, hU, hUK⟩ := Sylow.exists_subgroup_card_pow_prime_le prime_seventeen (n := 1) K
      (by simpa using h17')
    rw [pow_one] at hU
    by_cases hL : K ⊔ MulAut.conj g • K = ⊤
    · exact ⟨g, hL ▸ mem_top g, rfl⟩
    refine conjInJoin_of_covBy hKM ?_
    rw [key hU (hUK.trans hKM.le), mem_normalizer_iff_smul]
    exact eq_of_card_seventeen hL (hUK.trans le_sup_left)
      ((pointwise_smul_le_pointwise_smul_iff.2 hUK).trans le_sup_right) hU
      ((card_conj_smul g U).trans hU)
  · obtain ⟨U, hU, hUM⟩ := Sylow.exists_subgroup_card_pow_prime_le prime_seventeen (n := 1) M
      (by simpa using h17)
    rw [pow_one] at hU
    have hcard : Nat.card M = 136 := by rw [key hU hUM, card_normalizer_seventeen hU]
    have hdvd : Nat.card K ∣ 136 := hcard ▸ card_dvd_of_le hKM.le
    refine conjInJoin_of_card_dvd_eight hKM ?_ (by rw [hcard]; norm_num) (by omega) g
    exact Nat.Coprime.dvd_of_dvd_mul_right (n := 17)
      ((Nat.Prime.coprime_iff_not_dvd prime_seventeen).2 h17').symm hdvd

private lemma conjInJoin_of_le_normalizer {K M C : Subgroup G} (hM : IsCoatom M) (hKM : K ⋖ M)
    (hC : Nat.card C = 3) (hCM : C ≤ M) (hMC : M ≤ normalizer (C : Set G)) (g : G) :
    ConjInJoin K g := by
  have hdvd := card_dvd_of_le hKM.le
  have hne := card_ne_of_covBy hKM
  rcases eq_normalizer_of_isCoatom hM (by omega) hCM hMC ▸ card_normalizer_three hC with h | h
  · exact conjInJoin_of_card_dvd_nine (h ▸ hdvd) g
  rw [h] at hdvd hne
  have hK : Nat.card K ∣ 9 ∨ Nat.card K = 2 ∨ Nat.card K = 6 := by
    have := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases Nat.card K <;> omega
  rcases hK with hK | hK | hK
  · exact conjInJoin_of_card_dvd_nine hK g
  · -- the subgroup `KC` of order `6` lies strictly between `K` and `M`
    exfalso
    rcases hKM.eq_or_eq le_sup_left (sup_le hKM.le hCM) with h' | h'
    · have := card_dvd_of_le (le_sup_right.trans h'.le)
      rw [hC, hK] at this
      norm_num at this
    · have := Set.natCard_mul_le (s := (K : Set G)) (t := C)
      rw [← coe_mul_of_left_le_normalizer_right K C (hKM.le.trans hMC), h'] at this
      change Nat.card M ≤ Nat.card K * Nat.card C at this
      rw [h, hK, hC] at this
      norm_num at this
  · exact conjInJoin_of_card_eq_six hK g

private lemma conjInJoin_of_card_eq_twenty_four {K M : Subgroup G} (hKM : K ⋖ M)
    (hM : Nat.card M = 24) (g : G) : ConjInJoin K g := by
  have hdvd := card_dvd_of_le hKM.le
  have hne := card_ne_of_covBy hKM
  rw [hM] at hdvd hne
  have hK : Nat.card K ∣ 8 ∨ Nat.card K ∣ 9 ∨ Nat.card K = 6 ∨ Nat.card K = 12 := by
    have := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases Nat.card K <;> omega
  rcases hK with hK | hK | hK | hK
  · exact conjInJoin_of_card_dvd_eight hKM hK (by rw [hM]; norm_num) (by omega) g
  · exact conjInJoin_of_card_dvd_nine hK g
  · exact conjInJoin_of_card_eq_six hK g
  · exact conjInJoin_of_card_eq_twelve hK g

private lemma conjInJoin_of_card_dvd_sixteen {K M : Subgroup G} (hM : IsCoatom M) (hKM : K ⋖ M)
    (h16 : Nat.card M ∣ 2 ^ 4) (g : G) : ConjInJoin K g := by
  obtain ⟨P, hP, hMP, -⟩ := Sylow.exists_subgroup_card_pow_prime_le_le Nat.prime_two (L := ⊤)
    h16 (by rw [card_top, card_G]; norm_num) le_top
  obtain rfl : P = M := (hM.le_iff.1 hMP).resolve_left fun h => by
    rw [h, card_top, card_G] at hP
    norm_num at hP
  have hdvd := card_dvd_of_le hKM.le
  have hne := card_ne_of_covBy hKM
  rw [hP] at hdvd hne
  refine conjInJoin_of_card_dvd_eight hKM ?_ (by rw [hP]; norm_num) (by omega) g
  have := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases Nat.card K <;> omega

/-- The second maximal subgroups of `PSL₂(17)` are all pronormal. -/
private lemma isPronormal_of_isSecondMaximal {K : Subgroup G} (hK : IsSecondMaximal K) :
    IsPronormal K := by
  obtain ⟨M, hM, hlt, hcov⟩ := hK
  have hKM : K ⋖ M := ⟨hlt, fun L => hcov L⟩
  intro g
  change ConjInJoin K g
  by_cases h17 : 17 ∣ Nat.card M
  · exact conjInJoin_of_seventeen_dvd hM hKM h17 g
  by_cases h3 : 3 ∣ Nat.card M
  · rcases cases_of_three_dvd_card h17 h3 with ⟨-, C, hCM, hC, hMC⟩ | ⟨h12, ⟨e⟩⟩ | ⟨h24, -⟩
    · exact conjInJoin_of_le_normalizer hM hKM hC hCM hMC g
    · exact absurd hM (not_isCoatom_of_mulEquiv e h12)
    · exact conjInJoin_of_card_eq_twenty_four hKM h24 g
  · refine conjInJoin_of_card_dvd_sixteen hM hKM ?_ g
    refine Nat.Coprime.dvd_of_dvd_mul_right (n := 3 ^ 2 * 17) ?_
      (M.card_subgroup_dvd_card.trans (by norm_num [card_G]))
    exact (((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3).symm.pow_right 2).mul_right
      ((Nat.Prime.coprime_iff_not_dvd prime_seventeen).2 h17).symm

/-! ### A maximal subgroup that is not a Hall subgroup -/

private lemma exists_card_eq_seventeen : ∃ U : Subgroup G, Nat.card U = 17 :=
  Sylow.exists_subgroup_card_pow_prime 17 (n := 1) (by rw [card_G]; norm_num)

/-- `PSL₂(17)` has a maximal subgroup whose order is not coprime to its index. -/
private lemma exists_isCoatom_not_isHallSubgroup :
    ∃ M : Subgroup G, IsCoatom M ∧ ¬ IsHallSubgroup M := by
  obtain ⟨U, hU⟩ := exists_card_eq_seventeen
  refine ⟨normalizer (U : Set G),
    ⟨normalizer_ne_top_of_card hU (by norm_num) (by norm_num), fun H hH => ?_⟩, ?_⟩
  · by_contra h
    exact hH.not_ge (le_normalizer_of_card_seventeen h (le_normalizer.trans hH.le) hU)
  · have h := (normalizer (U : Set G)).card_mul_index
    rw [card_normalizer_seventeen hU, card_G] at h
    rw [IsHallSubgroup, card_normalizer_seventeen hU,
      show (normalizer (U : Set G)).index = 18 by omega]
    norm_num

private lemma exists_mul_ne_mul : ∃ a b : G, a * b ≠ b * a := by
  by_contra! h
  obtain ⟨U, hU⟩ := exists_card_eq_seventeen
  exact normalizer_ne_top_of_card hU (by norm_num) (by norm_num)
    (normalizer_eq_top_iff.2 ⟨fun u hu g => by rwa [h g u, mul_inv_cancel_right]⟩)

end Counterexample

/--
**Negative answer to Zenkov's question (Kourovka Problem 19.109).** The two conditions compared in
Zenkov's question are not equivalent for every non-abelian finite simple group $G$: it is false
that, for each such $G$, all maximal subgroups of $G$ have order coprime to their index exactly when
all subgroups covered by a maximal subgroup of $G$ are pronormal in $G$.

The group $\mathrm{PSL}_2(17)$, of order $2448$, is a counterexample (derived here): its second
maximal subgroups are all pronormal, and it has a maximal subgroup of order $136$ and index $18$.
V. N. Tyutyanov (2018) gave the counterexample $\mathrm{SL}_2(2^{11})$ (not read; unverified).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 19.109 (V. I. Zenkov) (not read;
unverified); resolution: V. N. Tyutyanov, letter of 23 November 2018, as recorded in the Kourovka
Archive, Problem 19.109 (not read; unverified).
-/
theorem maximalHallIffSecondMaximalPronormal_refuted :
    ¬ maximalHallIffSecondMaximalPronormal := by
  intro h
  obtain ⟨M, hM, hM'⟩ := Counterexample.exists_isCoatom_not_isHallSubgroup
  exact hM' ((h Counterexample.G inferInstance Counterexample.exists_mul_ne_mul).2
    (fun _ => Counterexample.isPronormal_of_isSecondMaximal) M hM)

end MathlibExt.GroupTheory.HallMaximalPronormalSecondMaximalKourovka19Problem109Wanted
