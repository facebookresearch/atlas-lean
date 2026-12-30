/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90.Series
public import MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90.BoundedResidues
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.GroupTheory.Torsion
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Adjoin.FG

/-! # Additive groups of modules over rings with bounded residue degrees

Each characteristic-zero domain of finite type over `ℤ` with bounded residue degrees has a
lattice whose quotient has only finitely many torsion primes. Its coordinates separate points
after clearing a power of a fixed denominator. The general case follows by a prime filtration.
-/

open MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90Wanted
open Subgroup

namespace MathlibExt.GroupTheory.Minimax

private abbrev Circle := Multiplicative (AddCircle (1 : ℚ))

private theorem circleBound (n : ℕ) (hn : n ≠ 0) :
    Finite (powMonoidHom (α := Circle) n).ker ∧
      Nat.card (powMonoidHom (α := Circle) n).ker ≤ n := by
  have hb := AddCircle.card_torsion_le_of_isSMulRegular (1 : ℚ) n hn
    (nsmul_right_injective hn)
  obtain ⟨hf, m, hm, hmn⟩ := Set.encard_le_coe_iff.mp hb
  let T := {x : AddCircle (1 : ℚ) | n • x = 0}
  have ht : Nat.card T ≤ n := by rw [Nat.card_coe_set_eq, Set.ncard_def, hm]; simpa
  exact ⟨hf.to_subtype, ht⟩

private theorem circleCyclic (x y : Circle) (hx : 0 < orderOf x) (h : orderOf y ∣ orderOf x) :
    y ∈ zpowers x := by
  obtain ⟨hf, hb⟩ := circleBound (orderOf x) hx.ne'
  have he : zpowers x = (powMonoidHom (α := Circle) (orderOf x)).ker := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr (pow_orderOf_eq_one x))
    rwa [Nat.card_zpowers]
  rw [he]
  exact orderOf_dvd_iff_pow_eq_one.mp h

private theorem properFinite {p : ℕ} (hp : p.Prime)
    (S : Subgroup (CommGroup.primaryComponent Circle p)) (hs : S ≠ ⊤) : Finite S := by
  have : Fact p.Prime := ⟨hp⟩
  let D := CommGroup.primaryComponent Circle p
  obtain ⟨x, hx⟩ : ∃ x : D, x ∉ S := by
    by_contra! h
    exact hs (top_unique fun y _ ↦ h y)
  obtain ⟨n, hn⟩ := CommGroup.mem_primaryComponent_iff_orderOf.mp x.property
  have hle : S.map D.subtype ≤ (powMonoidHom (α := Circle) (p ^ n)).ker := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨m, hm⟩ := CommGroup.mem_primaryComponent_iff_orderOf.mp y.property
    by_cases h : m ≤ n
    · exact orderOf_dvd_iff_pow_eq_one.mp (hm ▸ pow_dvd_pow p h : orderOf y.val ∣ p ^ n)
    exfalso
    have hdiv : orderOf x.val ∣ orderOf y.val := by
      rw [hm, hn]
      exact pow_dvd_pow p (le_of_not_ge h)
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp <| circleCyclic y.val x.val
      (by rw [hm]; exact pow_pos hp.pos _) hdiv
    exact hx ((show y ^ k = x from Subtype.ext hk) ▸ S.zpow_mem hy k)
  have := (circleBound (p ^ n) (pow_ne_zero _ hp.ne_zero)).1
  exact Finite.of_injective (fun y : S ↦ (⟨_, hle (mem_map_of_mem D.subtype y.property)⟩ :
    (powMonoidHom (α := Circle) (p ^ n)).ker)) fun _ _ he ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : (powMonoidHom (α := Circle) (p ^ n)).ker ↦
        z.val) he))

private theorem minProperFinite {G : Type} [Group G]
    (h : ∀ S : Subgroup G, S ≠ ⊤ → Finite S) : HasMinCondition G := by
  apply WellFounded.wellFounded_iff_has_min.mpr
  intro s hs
  by_cases he : ∃ S ∈ s, S ≠ ⊤
  · let t := {S : Subgroup G | S ∈ s ∧ S ≠ ⊤}
    obtain ⟨S, hS, hmin⟩ := (InvImage.wf (fun S : Subgroup G ↦ Nat.card S)
      (wellFounded_lt (α := ℕ))).has_min t he
    have := h S hS.2
    exact ⟨S, hS.1, fun T ht hlt ↦ hmin T ⟨ht, ne_top_of_lt hlt⟩ (card_lt_of_lt hlt)⟩
  · obtain ⟨S, hS⟩ := hs
    exact ⟨S, hS, fun T ht hlt ↦ he ⟨T, ht, ne_top_of_lt hlt⟩⟩

private theorem circleMinimax (s : ℕ) (hs : s ≠ 0) :
    IsMinimax (CommGroup.primaryComponent Circle s) := by
  induction s using Nat.recOnPrimeCoprime with
  | zero => exact (hs rfl).elim
  | prime_pow p n hp =>
    have hle : CommGroup.primaryComponent Circle (p ^ n) ≤ CommGroup.primaryComponent Circle p := by
      rintro x ⟨k, hk⟩
      exact ⟨n * k, by rwa [pow_mul p]⟩
    exact of_injective (of_chainCondition (.inr (minProperFinite (properFinite hp))))
      (inclusion hle) (inclusion_injective hle)
  | coprime a b ha hb hab ihA ihB =>
    have hle : CommGroup.primaryComponent Circle (a * b) ≤
        CommGroup.primaryComponent Circle a ⊔ CommGroup.primaryComponent Circle b := by
      rintro x ⟨n, hn⟩
      rw [mul_pow] at hn
      have hc := hab.pow n n
      have hbez := Nat.gcd_eq_gcd_ab (a ^ n) (b ^ n)
      rw [hc.gcd_eq_one, Nat.cast_one] at hbez
      have hxa : x ^ a ^ n ∈ CommGroup.primaryComponent Circle b :=
        ⟨n, by rw [← pow_mul]; exact hn⟩
      have hxb : x ^ b ^ n ∈ CommGroup.primaryComponent Circle a :=
        ⟨n, by rw [← pow_mul, Nat.mul_comm]; exact hn⟩
      rw [← zpow_one x, hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
        mul_comm]
      exact mul_mem_sup (Subgroup.zpow_mem _ hxb _) (Subgroup.zpow_mem _ hxa _)
    exact of_injective (sup (ihA (Nat.ne_zero_of_lt ha)) (ihB (Nat.ne_zero_of_lt hb)))
      (inclusion hle) (inclusion_injective hle)

private theorem separated {G H ι : Type} [Group G] [Group H]
    (s : Set ι) (hs : s.Finite) (f : ι → G →* H) (hf : ∀ i, IsMinimax (f i).range)
    (h : ∀ x, (∀ i ∈ s, f i x = 1) → x = 1) : IsMinimax G := by
  induction s, hs using Set.Finite.induction_on generalizing G with
  | empty =>
    have : Subsingleton G := ⟨fun x y ↦ (h x (by simp)).trans (h y (by simp)).symm⟩
    exact of_finite _
  | @insert i s _ _ ih =>
    apply of_kernel (f i).rangeRestrict _ (hf i)
    rw [MonoidHom.ker_rangeRestrict]
    apply ih (fun j ↦ (f j).comp (f i).ker.subtype)
    · intro j
      have hl : ((f j).comp (f i).ker.subtype).range ≤ (f j).range := by
        rintro _ ⟨x, rfl⟩
        exact ⟨x, rfl⟩
      exact of_injective (hf j) (inclusion hl) (inclusion_injective hl)
    · intro x hx
      apply Subtype.ext
      apply h
      rintro j (rfl | hj)
      · exact x.property
      · exact hx j hj

private theorem line (S : Subgroup (Multiplicative ℚ)) (s : ℕ) (hs : s ≠ 0)
    (h : ∀ x ∈ S, ∃ k : ℕ, ∃ z : ℤ, (s ^ k) • x.toAdd = (z : ℚ)) : IsMinimax S := by
  let q : ℚ →+ AddCircle (1 : ℚ) := QuotientAddGroup.mk' (AddSubgroup.zmultiples 1)
  let f := q.toMultiplicative.comp S.subtype
  have hl : f.range ≤ CommGroup.primaryComponent Circle s := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨k, z, hz⟩ := h x x.property
    refine ⟨k, ?_⟩
    change s ^ k • q x.val.toAdd = 0
    rw [← map_nsmul, hz]
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨z, by simp⟩
  have him := of_injective (circleMinimax s hs) (inclusion hl) (inclusion_injective hl)
  apply of_kernel f.rangeRestrict _ him
  rw [MonoidHom.ker_rangeRestrict]
  let z := (Int.castAddHom ℚ).toMultiplicative
  let u := S.subtype.comp f.ker.subtype
  have hker (x : f.ker) : u x ∈ z.range := by
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ) (x := x.val.val.toAdd)).mp x.property
    refine ⟨Multiplicative.ofAdd m, ?_⟩
    change (m : ℚ) = x.val.val.toAdd
    simpa using hm
  apply of_injective (image (of_fg (Multiplicative ℤ)) _ z.rangeRestrict_surjective)
    (u.codRestrict _ hker)
  exact fun _ _ he ↦ Subtype.ext (Subtype.ext (congrArg (fun y : z.range ↦ y.val) he))

variable {R : Type} [CommRing R] [Algebra.FiniteType ℤ R]

private theorem lattice [Algebra.IsAlgebraic ℤ R] :
    ∃ (S : Subalgebra ℤ R) (s : ℕ), s ≠ 0 ∧ Module.Finite ℤ S ∧
      ∀ x : R, ∃ k : ℕ, s ^ k • x ∈ S := by
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := ℤ) (A := R)
  obtain ⟨d, hd, he⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ t
  let u := (fun x : R ↦ d • x) '' (t : Set R)
  let S := Algebra.adjoin ℤ u
  have hf : Module.Finite ℤ S := by
    apply Algebra.finite_adjoin_of_finite_of_isIntegral (t.finite_toSet.image _)
    rintro _ ⟨x, hx, rfl⟩
    exact he x hx
  refine ⟨S, d.natAbs, Int.natAbs_ne_zero.mpr hd, hf, ?_⟩
  intro x
  have hx : x ∈ Algebra.adjoin ℤ (t : Set R) := by rw [ht]; exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    refine ⟨1, ?_⟩
    have hdx : d • x ∈ S := Algebra.subset_adjoin ⟨x, hx, rfl⟩
    rw [pow_one, ← Nat.cast_smul_eq_nsmul ℤ, Int.natCast_natAbs]
    rcases abs_choice d with ha | ha
    · rwa [ha]
    · rw [ha, neg_smul]; exact S.neg_mem hdx
  | algebraMap z => exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨i, hi⟩ := ihx
    obtain ⟨j, hj⟩ := ihy
    refine ⟨i + j, ?_⟩
    rw [smul_add, pow_add]
    apply S.add_mem
    · rw [Nat.mul_comm, mul_smul]; exact S.nsmul_mem hi _
    · rw [mul_smul]; exact S.nsmul_mem hj _
  | mul x y _ _ ihx ihy =>
    obtain ⟨i, hi⟩ := ihx
    obtain ⟨j, hj⟩ := ihy
    exact ⟨i + j, by rw [pow_add, ← smul_mul_smul_comm]; exact S.mul_mem hi hj⟩

private theorem domainMinimax [IsDomain R] {r : ℕ} (h : BoundedResidues R r) :
    IsMinimax (Multiplicative R) := by
  rcases finiteOrCharZero h with hf | hc
  · exact of_finite _
  have := algebraicOfBounded h
  obtain ⟨S, s, hs, hf, hS⟩ := lattice (R := R)
  let b := Module.finBasis ℤ S
  let j := S.val.toRingHom.toAddMonoidHom
  have hj : Function.Injective j := Subtype.val_injective
  choose f he using fun i ↦ (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom
    j hj ((Int.castAddHom ℚ).comp (b.coord i).toAddMonoidHom)
  have value (i) (x : S) : f i x = ((b.repr x i : ℤ) : ℚ) := DFunLike.congr_fun (he i) x
  apply separated Set.univ Set.finite_univ (fun i ↦ (f i).toMultiplicative)
  · intro i
    apply line _ s hs
    rintro _ ⟨x, rfl⟩
    obtain ⟨k, hk⟩ := hS x.toAdd
    exact ⟨k, _, (map_nsmul (f i) _ x.toAdd).symm.trans (value i ⟨_, hk⟩)⟩
  · intro x hx
    obtain ⟨k, hk⟩ := hS x.toAdd
    let y : S := ⟨_, hk⟩
    have hy : y = 0 := by
      apply b.ext_elem
      intro i
      have hz : f i x.toAdd = 0 := hx i (Set.mem_univ _)
      have hxy := value i y
      change f i (s ^ k • x.toAdd) = _ at hxy
      rw [map_nsmul, hz, smul_zero] at hxy
      rw [map_zero, Finsupp.zero_apply]
      exact_mod_cast hxy.symm
    change x.toAdd = 0
    apply (nsmul_right_inj (pow_ne_zero k hs)).mp
    rw [smul_zero]
    exact congrArg Subtype.val hy

private theorem quotientBound {M : Type} [AddCommGroup M] [Module R M] {r : ℕ}
    (h : ∀ (I : Ideal R), I.IsMaximal → Module.annihilator R M ≤ I →
      ∀ p : ℕ, p.Prime → (p : R ⧸ I) = 0 → Nat.card (R ⧸ I) ≤ p ^ r)
    (P : Ideal R) (hP : Module.annihilator R M ≤ P) : BoundedResidues (R ⧸ P) r := by
  intro I hi
  let q := Ideal.Quotient.mk P
  let J := I.comap q
  have hJ : J.IsMaximal := Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective
  have hle : P ≤ J := by
    intro x hx
    change q x ∈ I
    rw [show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact I.zero_mem
  have hfin : Algebra.FiniteType ℤ (R ⧸ P) := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ ℤ P) Ideal.Quotient.mk_surjective
  refine ⟨@finiteResidue (R ⧸ P) _ hfin I hi, ?_⟩
  intro p hp hc
  have hpJ : (p : R ⧸ J) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]
    change q (p : R) ∈ I
    rw [map_natCast, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast, hc]
  have := finiteResidue R J hJ
  exact (Nat.card_le_card_of_surjective (Ideal.quotientMap I q (show J ≤ I.comap q from le_rfl))
    (Ideal.quotientMap_surjective Ideal.Quotient.mk_surjective)).trans
      (h J hJ (hP.trans hle) p hp hpJ)

/-- Let $M$ be a finitely generated module over a commutative algebra $R$ of finite type
over $\mathbb{Z}$. If the residue fields at maximal ideals of $R$ containing the annihilator
of $M$ have uniformly bounded degrees over their prime fields, then the additive group of $M$
is minimax. -/
public theorem moduleMinimax {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {r : ℕ} (h : ∀ (I : Ideal R), I.IsMaximal → Module.annihilator R M ≤ I →
      ∀ p : ℕ, p.Prime → (p : R ⧸ I) = 0 → Nat.card (R ⧸ I) ≤ p ^ r) :
    IsMinimax (Multiplicative M) := by
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  let P := Module.annihilator R M
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R
    (motive := fun N _ _ _ ↦ P ≤ Module.annihilator R N → IsMinimax (Multiplicative N))
    (inferInstance : Module.Finite R M) ?_ ?_ ?_ le_rfl
  · intro N _ _ _ _ _
    exact of_finite _
  · intro N _ _ _ p e hp
    rw [e.annihilator_eq, Ideal.annihilator_quotient] at hp
    have : Algebra.FiniteType ℤ (R ⧸ p.asIdeal) := Algebra.FiniteType.of_surjective
      (Ideal.Quotient.mkₐ ℤ p.asIdeal) Ideal.Quotient.mk_surjective
    have hq := @domainMinimax (R ⧸ p.asIdeal) _ this _ _ (quotientBound h p.asIdeal hp)
    exact of_injective hq e.toLinearMap.toAddMonoidHom.toMultiplicative e.injective
  · intro L _ _ _ N _ _ _ Q _ _ _ f g hf hg hex ihL ihQ hn
    let u := f.toAddMonoidHom.toMultiplicative
    let v := g.toAddMonoidHom.toMultiplicative
    have he : v.ker = u.range := by
      ext x
      exact hex x.toAdd
    apply of_kernel v _ (ihQ (hn.trans (g.annihilator_le_of_surjective hg)))
    rw [he]
    exact image (ihL (hn.trans (f.annihilator_le_of_injective hf))) _ u.rangeRestrict_surjective

end MathlibExt.GroupTheory.Minimax
