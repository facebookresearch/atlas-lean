/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Sylow
import MathlibExt.GroupTheory.AbelianSubgroupPrimeIndexNormalKourovka2Problem29

/-!
# A Sylow subgroup covered by the other Sylow subgroups (Kourovka Notebook Problem 2.30)

The translation group of the plane over `ZMod p` is Sylow in its regular wreath product with a
cyclic group of order `q ≠ p`, for `q` prime. Work in the kernel of augmentation. For each
translation `x`, mark its cyclic subgroup and a different coset with opposite signs. The resulting
base element commutes with `x` but does not normalize the translation group.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.30 (P. G.
Kontorovich, A. L. Starostin). UnsolvedMath record UM-00700105 (`KOU-2.30`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Stated for every prime `p`, as answered. "Covered" means the Sylow subgroup is contained in the
union of the other Sylow `p`-subgroups (Mathlib's `Sylow p G`).
-/

namespace MathlibExt.GroupTheory.SylowCoveredByOtherSylowsKourovka2Problem30Wanted

open RegularWreathProduct
open AbelianSubgroupPrimeIndexNormalKourovka2Problem29Wanted (wreathAugmentation)

/-- Kourovka 2.30 (P. G. Kontorovich, A. L. Starostin), in the form answered: for every prime `p`
there is a finite group with a Sylow `p`-subgroup `P` covered by the other Sylow `p`-subgroups. -/
@[expose] public def sylowCoveredByOtherSylows : Prop :=
  ∀ p : ℕ, p.Prime → ∃ (G : Type) (_ : Group G) (_ : Finite G) (P : Sylow p G),
    (P : Set G) ⊆ ⋃ (Q : Sylow p G) (_ : Q ≠ P), (Q : Set G)

private abbrev Plane (p : ℕ) := Multiplicative (ZMod p × ZMod p)
private abbrev Wreath (p q : ℕ) := Multiplicative (ZMod q) ≀ᵣ Plane p

private lemma plane_card (p : ℕ) : Nat.card (Plane p) = p ^ 2 := by
  change Nat.card (ZMod p × ZMod p) = _
  rw [Nat.card_prod, Nat.card_zmod, sq]

private lemma exists_outside_zpowers {p : ℕ} (hp : p.Prime) (x : Plane p) :
    ∃ y, y ∉ Subgroup.zpowers x := by
  have hx : x ^ p = 1 := by
    apply Multiplicative.toAdd.injective
    change p • x.toAdd = 0
    ext <;> simp [nsmul_eq_mul]
  have hle := Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hx)
  by_contra! hall
  have ht : Subgroup.zpowers x = ⊤ := top_unique fun z _ ↦ hall z
  have heq := Nat.card_zpowers x
  rw [ht, Subgroup.card_top, plane_card] at heq
  have hlt : p < p ^ 2 := by simpa [sq] using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
  exact hlt.not_ge (heq.trans_le hle)

-- The difference of the two coset indicators has sum zero, even when `x` is the identity.
private lemma marked_cosets {H : Type*} [Group H] [Fintype H] {q : ℕ}
    (hsign : (1 : ZMod q) ≠ -1) (K : Subgroup H) {x y : H} (hx : x ∈ K) (hy : y ∉ K) :
    ∃ f : H → ZMod q, (∑ t, f t) = 0 ∧ (∀ t, f (x⁻¹ * t) = f t) ∧ f 1 ≠ f y := by
  classical
  let mark (t : H) : ZMod q := if t ∈ K then 1 else 0
  refine ⟨fun t ↦ mark t - mark (t * y⁻¹), ?_, ?_, ?_⟩
  · have heq : (∑ t, mark (t * y⁻¹)) = ∑ t, mark t :=
      Fintype.sum_equiv (Equiv.mulRight y⁻¹) _ _ fun _ ↦ rfl
    rw [Finset.sum_sub_distrib, heq, sub_self]
  · intro t
    have h (z : H) : mark (x⁻¹ * z) = mark z := by
      simp only [mark, K.mul_mem_cancel_left (K.inv_mem hx)]
    simp only [mul_assoc, h]
  · have hy' : y⁻¹ ∉ K := fun h ↦ hy (K.inv_mem_iff.mp h)
    simpa [mark, hy, hy'] using hsign

private lemma translation_sylow {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    ∃ P : Sylow p (Wreath p q), P.toSubgroup = (inl : Plane p →* Wreath p q).range := by
  let i : Plane p →* Wreath p q := inl
  have hi : Function.Injective i := fun _ _ h ↦ congrArg RegularWreathProduct.right h
  have hc : Nat.card i.range = p ^ 2 :=
    (Nat.card_congr (MonoidHom.ofInjective hi).symm.toEquiv).trans (plane_card p)
  have he := i.range.index_mul_card
  rw [hc, RegularWreathProduct.card, plane_card,
    show Nat.card (Multiplicative (ZMod q)) = q from Nat.card_zmod q] at he
  have hp : p.Prime := Fact.out
  have hidx := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) he
  refine ⟨(IsPGroup.of_card hc).toSylow ?_, rfl⟩
  rw [hidx]
  exact fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : q.Prime)).mp
    (hp.dvd_of_dvd_pow h))

private def baseElement {H : Type*} [One H] {q : ℕ} (f : H → ZMod q) :
    Multiplicative (ZMod q) ≀ᵣ H := ⟨fun t ↦ Multiplicative.ofAdd (f t), 1⟩

private lemma conjugate_left {H : Type*} [Group H] {q : ℕ} (f : H → ZMod q) (z t : H) :
    ((MulAut.conj (baseElement f) (inl z)).left t).toAdd = f t - f (z⁻¹ * t) := by
  simp [MulAut.conj_apply, baseElement, sub_eq_add_neg]

/--
Resolved true: the Kourovka Archive answers 2.30 "Yes, there does, for any prime `p`", citing
Mazurov. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.30
(P. G. Kontorovich, A. L. Starostin); resolution: V. D. Mazurov, Ural. Gos. Univ. Mat. Zap. 7, no. 3
(1969/70), 129-132 (Russian), Kourovka Archive, Problem 2.30: Yes, there does, for any prime p,
https://arxiv.org/abs/1401.0300v49.
-/
public theorem sylowCoveredByOtherSylows_holds : sylowCoveredByOtherSylows := by
  classical
  intro p hp
  obtain ⟨q, hq, hpq, hsign⟩ : ∃ q : ℕ, q.Prime ∧ p ≠ q ∧ (1 : ZMod q) ≠ -1 := by
    by_cases h : p = 3
    · subst p
      exact ⟨5, by decide, by decide, by decide⟩
    · exact ⟨3, by decide, h, by decide⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨P, hP⟩ := translation_sylow hpq
  let N := (wreathAugmentation (B := Plane p) (AddMonoidHom.id (ZMod q))).ker
  have hPN : P.toSubgroup ≤ N := by
    rw [hP]
    rintro _ ⟨z, rfl⟩
    change wreathAugmentation _ (inl z) = 1
    simp
  refine ⟨N, inferInstance, inferInstance, P.subtype hPN, ?_⟩
  intro u hu
  have huP : u.val ∈ P.toSubgroup := hu
  rw [hP] at huP
  obtain ⟨x, hx⟩ := huP
  obtain ⟨y, hy⟩ := exists_outside_zpowers hp x
  obtain ⟨f, hsum, hfixed, hdiff⟩ := marked_cosets hsign _ (Subgroup.mem_zpowers x) hy
  let g : N := ⟨baseElement f, by
    change wreathAugmentation _ (baseElement f) = 1
    simp [baseElement, hsum]⟩
  let Q : Sylow p (Wreath p q) := g.val • P
  have hQN : Q.toSubgroup ≤ N := Sylow.smul_le hPN g
  have hconj (z : Plane p) : MulAut.conj (baseElement f) (inl z) ∈ Q := by
    have hz : (inl z : Wreath p q) ∈ P.toSubgroup := hP ▸ ⟨z, rfl⟩
    exact ⟨_, hz, rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨Q.subtype hQN, ?_, ?_⟩
  · intro heq
    have hz := hconj y
    rw [Sylow.subtype_injective heq] at hz
    change _ ∈ P.toSubgroup at hz
    rw [hP] at hz
    obtain ⟨z, he⟩ := hz
    have hl : ((MulAut.conj (baseElement f) (inl y)).left y).toAdd = 0 :=
      (congrArg (fun w : Wreath p q ↦ (w.left y).toAdd) he).symm
    rw [conjugate_left, inv_mul_cancel] at hl
    exact hdiff (sub_eq_zero.mp hl).symm
  · have hfix : MulAut.conj (baseElement f) (inl x) = inl x := by
      apply RegularWreathProduct.ext
      · funext t
        apply Multiplicative.toAdd.injective
        change ((MulAut.conj (baseElement f) (inl x)).left t).toAdd = 0
        rw [conjugate_left, hfixed, sub_self]
      · simp [MulAut.conj_apply, baseElement]
    change u.val ∈ Q
    rw [← hx, ← hfix]
    exact hconj x

end MathlibExt.GroupTheory.SylowCoveredByOtherSylowsKourovka2Problem30Wanted
