/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.MaximalDistinctSumFreeSets
public import Mathlib.GroupTheory.Exponent
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import MathlibExt.Combinatorics.Additive.Kneser
import MathlibExt.Analysis.Fourier.FiniteAbelianDFT

/-!
# Maximum sizes of sum-free sets in finite abelian groups

The Diananda–Yap and Green–Ruzsa formula gives the maximum size of a sum-free set
in each of the three types of finite abelian group. Cyclic quotients supply the
lower bounds. Kneser's theorem supplies the upper bounds for types I and II.
The type III upper bound uses Fourier analysis and inequalities for densities
in cyclic quotient fibers, following Green and Ruzsa, *Sum-free sets in abelian
groups* (arXiv:math/0307142), Sections 5, 7, and 8.
-/

namespace MetaMathlibExt

open scoped Pointwise

namespace largestSumFreeCard_univ_eq

private theorem mod_three_ne_two {n : ℕ}
    (h : ∀ p : ℕ, p.Prime → p % 3 = 2 → ¬ p ∣ n) : n % 3 ≠ 2 := by
  revert h
  induction n using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    intro h
    have hpm : p % 3 ≠ 2 := fun he => h p hp he (dvd_mul_right p a)
    have ham : a % 3 ≠ 2 := ih fun q hq he hd => h q hq he (hd.trans (dvd_mul_left a p))
    rw [Nat.mul_mod]
    have hp' : p % 3 = 0 ∨ p % 3 = 1 := by omega
    have ha' : a % 3 = 0 ∨ a % 3 = 1 := by omega
    rcases hp' with hp' | hp' <;> rcases ha' with ha' | ha' <;> simp [hp', ha']

private theorem card_cyclic_preimage {G C : Type*} [AddCommGroup G] [Finite G]
    [AddCommGroup C] (f : G →+ C) (hf : Function.Surjective f) (B : Set C) :
    (f ⁻¹' B).ncard = Nat.card f.ker * B.ncard := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective f hf
  have hb : (f ⁻¹' B) = (QuotientAddGroup.mk : G → G ⧸ f.ker) ⁻¹' (e ⁻¹' B) := by
    ext x
    rfl
  rw [hb, ← Nat.card_coe_set_eq,
    Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet f.ker (e ⁻¹' B)),
    Nat.card_prod, Nat.card_coe_set_eq]
  rw [Set.ncard_congr' (e.toEquiv.subtypeEquiv (fun _ => Iff.rfl) :
    (e ⁻¹' B : Set (G ⧸ f.ker)) ≃ B)]

private theorem middle_interval (m : ℕ) [NeZero m] :
    IsSumFreeSet {z : ZMod m | m / 3 + 1 ≤ z.val ∧ z.val ≤ 2 * m / 3} := by
  intro x hx y hy hz
  change m / 3 + 1 ≤ x.val ∧ x.val ≤ 2 * m / 3 at hx
  change m / 3 + 1 ≤ y.val ∧ y.val ≤ 2 * m / 3 at hy
  change m / 3 + 1 ≤ (x + y).val ∧ (x + y).val ≤ 2 * m / 3 at hz
  by_cases h : x.val + y.val < m
  · rw [ZMod.val_add_of_lt h] at hz
    omega
  · rw [ZMod.val_add_of_le (by omega)] at hz
    omega

private theorem ncard_middle_interval (m : ℕ) [NeZero m] :
    ({z : ZMod m | m / 3 + 1 ≤ z.val ∧ z.val ≤ 2 * m / 3} : Set (ZMod m)).ncard =
      2 * m / 3 - m / 3 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let s := Finset.Icc (m / 3 + 1) (2 * m / 3)
  let f : ℕ → ZMod m := Nat.cast
  have hv (a : ℕ) (ha : a ∈ s) : (f a).val = a := by
    have := (Finset.mem_Icc.mp ha).2
    exact ZMod.val_natCast_of_lt (by omega)
  have heq : f '' (s : Set ℕ) = {z : ZMod m | m / 3 + 1 ≤ z.val ∧ z.val ≤ 2 * m / 3} := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Set.mem_ofPred_eq, hv a ha]
      exact Finset.mem_Icc.mp ha
    · intro hz
      exact ⟨z.val, Finset.mem_Icc.mpr hz, ZMod.natCast_zmod_val z⟩
  rw [← heq, Set.InjOn.ncard_image, Set.ncard_coe_finset, Nat.card_Icc]
  · omega
  · intro a ha b hb hab
    simpa only [hv a ha, hv b hb] using congrArg ZMod.val hab

private theorem sizes_bdd {G : Type*} [AddCommGroup G] [Finite G] :
    BddAbove {i : ℕ | ∃ S : Finset G, (S : Set G) ⊆ Set.univ ∧
      IsSumFreeSet (S : Set G) ∧ S.card = i} := by
  let instLocalAuto1 := Fintype.ofFinite G
  refine ⟨Fintype.card G, ?_⟩
  rintro _ ⟨S, -, -, rfl⟩
  exact S.card_le_univ

private theorem ncard_le_largest {G : Type*} [AddCommGroup G] [Finite G] {S : Set G}
    (hS : IsSumFreeSet S) : S.ncard ≤ largestSumFreeCard (Set.univ : Set G) := by
  classical
  unfold largestSumFreeCard
  have hfin := Set.toFinite S
  exact le_csSup sizes_bdd ⟨hfin.toFinset, Set.subset_univ _, by simpa [hfin.coe_toFinset] using hS,
    (Set.ncard_eq_toFinset_card S hfin).symm⟩

private theorem largest_le_of_bound {G : Type*} [AddCommGroup G] [Finite G] (b : ℚ)
    (hb : ∀ S : Finset G, IsSumFreeSet (S : Set G) → (S.card : ℚ) ≤ b) :
    (largestSumFreeCard (Set.univ : Set G) : ℚ) ≤ b := by
  classical
  let sizes := {i : ℕ | ∃ S : Finset G, (S : Set G) ⊆ Set.univ ∧
    IsSumFreeSet (S : Set G) ∧ S.card = i}
  have hn : sizes.Nonempty := ⟨0, ∅, by simp, by simpa using (isSumFreeSet_empty (G := G)),
    Finset.card_empty⟩
  obtain ⟨S, -, hS, heq⟩ := Nat.sSup_mem (s := sizes) hn sizes_bdd
  change (↑(sSup sizes) : ℚ) ≤ b
  rw [← heq]
  exact hb S hS

private theorem kneser_coset_bound {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (hS : IsSumFreeSet (S : Set G)) (hne : S.Nonempty) :
    ∃ d h b : ℕ, 0 < h ∧ Fintype.card G = d * h ∧ S.card ≤ b * h ∧ 3 * b ≤ d + 1 := by
  classical
  let T : Set G := (↑(S + S : Finset G) : Set G)
  let K := AddAction.stabilizer G T
  let q : G → G ⧸ K := QuotientAddGroup.mk
  let B := q '' (S : Set G)
  let U := q ⁻¹' B
  have hU : U = (S : Set G) + (K : Set G) := by
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      have hm : x - y ∈ K := QuotientAddGroup.eq_iff_sub_mem.mp h.symm
      exact Set.mem_add.mpr ⟨y, hy, x - y, hm, by abel⟩
    · rintro ⟨y, hy, k, hk, rfl⟩
      exact ⟨y, hy, QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa using K.neg_mem hk)⟩
  have hdisj : Disjoint U T := by
    rw [hU, Set.disjoint_left]
    rintro x ⟨a, ha, k, hk, rfl⟩ hx
    have hneg := AddAction.mem_stabilizer_iff.mp (K.neg_mem hk)
    have haT : a ∈ T := by
      have hm := Set.vadd_mem_vadd_set (a := -k) hx
      rwa [hneg, vadd_eq_add, show -k + (a + k) = a by abel] at hm
    obtain ⟨y, hy, z, hz, heq⟩ := Finset.mem_add.mp haT
    exact hS y hy z hz (heq.symm ▸ ha)
  have hUT : U.ncard + T.ncard ≤ Fintype.card G := by
    rw [← Set.ncard_union_eq hdisj, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have hUn := Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet K B)
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq, mul_comm] at hUn
  change U.ncard = B.ncard * Nat.card K at hUn
  have hSle : S.card ≤ U.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard fun x hx => ⟨x, hx, rfl⟩
  have hkn := add_kneser hne hne
  change ((S : Set G) + (K : Set G)).ncard + ((S : Set G) + (K : Set G)).ncard ≤
    (S + S).card + Nat.card K at hkn
  rw [← hU] at hkn
  have hT : T.ncard = (S + S).card := Set.ncard_coe_finset _
  have hG := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
  rw [Nat.card_eq_fintype_card] at hG
  have hK : 0 < Nat.card K := Nat.card_pos
  refine ⟨Nat.card (G ⧸ K), Nat.card K, B.ncard, hK, hG, hUn ▸ hSle, ?_⟩
  refine Nat.le_of_mul_le_mul_right ?_ hK
  rw [Nat.mul_assoc, Nat.add_mul, one_mul, ← hUn, ← hG]
  rw [← hT] at hkn
  omega

private theorem typeTwo_upper {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : ∀ p : ℕ, p.Prime → p % 3 = 2 → ¬ p ∣ Fintype.card G) :
    (largestSumFreeCard (Set.univ : Set G) : ℚ) ≤ Fintype.card G / 3 := by
  apply largest_le_of_bound
  intro S hS
  obtain rfl | hne := S.eq_empty_or_nonempty
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨d, h, b, -, hcard, hSle, hbound⟩ := kneser_coset_bound hS hne
  have hd : d % 3 ≠ 2 := mod_three_ne_two fun p hp hm hd => hG p hp hm
    (hd.trans ⟨h, hcard⟩)
  have hb : 3 * b ≤ d := by omega
  have h3 : 3 * S.card ≤ Fintype.card G := by
    rw [hcard]
    nlinarith [Nat.mul_le_mul_right h hb, Nat.mul_le_mul_left 3 hSle]
  linarith [show (3 : ℚ) * S.card ≤ Fintype.card G by exact_mod_cast h3]

private theorem typeOne_upper {G : Type*} [AddCommGroup G] [Fintype G] {p : ℕ}
    (hp : IsTypeOneGroup G p) :
    (largestSumFreeCard (Set.univ : Set G) : ℚ) ≤
      Fintype.card G * (1 / 3 + 1 / (3 * p)) := by
  apply largest_le_of_bound
  intro S hS
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.1.pos
  obtain rfl | hne := S.eq_empty_or_nonempty
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨d, h, b, -, hcard, hSle, hbound⟩ := kneser_coset_bound hS hne
  have h3 : 3 * S.card ≤ Fintype.card G + h := by
    rw [hcard]
    nlinarith [Nat.mul_le_mul_right h hbound, Nat.mul_le_mul_left 3 hSle]
  by_cases hd : p ≤ d
  · have hpH : p * h ≤ Fintype.card G := by rw [hcard]; exact Nat.mul_le_mul_right h hd
    have h3' : (3 : ℚ) * S.card ≤ (Fintype.card G : ℚ) + h := by exact_mod_cast h3
    have hpH' : (p : ℚ) * h ≤ Fintype.card G := by exact_mod_cast hpH
    calc
      (S.card : ℚ) ≤ Fintype.card G * (p + 1) / (3 * p) := by
        rw [le_div_iff₀ (by positivity : (0 : ℚ) < 3 * p)]
        nlinarith [mul_le_mul_of_nonneg_left h3' hp0.le]
      _ = Fintype.card G * (1 / 3 + 1 / (3 * p)) := by field_simp
  · have hm : d % 3 ≠ 2 := mod_three_ne_two fun q hq hm hqd => by
      have hqp := hp.2.2.2 q hq hm (hqd.trans ⟨h, hcard⟩)
      have hd0 : 0 < d := Nat.pos_of_ne_zero fun he => by
        simp [he] at hcard
      exact hd (hqp.trans (Nat.le_of_dvd hd0 hqd))
    have hb : 3 * b ≤ d := by omega
    have h3 : 3 * S.card ≤ Fintype.card G := by
      rw [hcard]
      nlinarith [Nat.mul_le_mul_right h hb, Nat.mul_le_mul_left 3 hSle]
    have h3' : (3 : ℚ) * S.card ≤ Fintype.card G := by exact_mod_cast h3
    linarith [show (0 : ℚ) ≤ Fintype.card G * (1 / (3 * p)) by positivity]

private theorem cyclic_exponent_quotient (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ f : G →+ ZMod (AddMonoid.exponent G), Function.Surjective f := by
  let A := Multiplicative G
  let K := AlgebraicClosure ℚ
  let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A K).some
  obtain ⟨a, ha⟩ := Monoid.exists_orderOf_eq_exponent (G := A) .of_finite
  let f := e.symm a
  have hf : orderOf f = Monoid.exponent A := (e.symm.orderOf_eq a).trans ha
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have he : Monoid.exponent f.range = Monoid.exponent A := by
    apply dvd_antisymm (MonoidHom.exponent_dvd f.rangeRestrict_surjective)
    rw [← hf]
    apply orderOf_dvd_of_pow_eq_one
    apply MonoidHom.ext
    intro x
    change f x ^ Monoid.exponent f.range = 1
    exact congrArg Subtype.val (Monoid.pow_exponent_eq_one (f.rangeRestrict x))
  have hm : Nat.card f.range = AddMonoid.exponent G :=
    (IsCyclic.exponent_eq_card (α := f.range)).symm.trans he
  let w : Additive f.range ≃+ ZMod (AddMonoid.exponent G) :=
    addEquivOfAddCyclicCardEq (hm.trans (Nat.card_zmod _).symm)
  exact ⟨w.toAddMonoidHom.comp f.rangeRestrict.toAdditiveRight,
    w.surjective.comp f.rangeRestrict_surjective⟩

private theorem middle_lower {G : Type*} [AddCommGroup G] [Fintype G] {m : ℕ} [NeZero m]
    (f : G →+ ZMod m) (hf : Function.Surjective f) :
    (Fintype.card G : ℚ) * ((2 * m / 3 - m / 3 : ℕ) : ℚ) / m ≤
      largestSumFreeCard (Set.univ : Set G) := by
  let B : Set (ZMod m) := {z | m / 3 + 1 ≤ z.val ∧ z.val ≤ 2 * m / 3}
  have hb : B.ncard = 2 * m / 3 - m / 3 := ncard_middle_interval m
  have hB : IsSumFreeSet (f ⁻¹' B) := by
    intro x hx y hy hxy
    change f (x + y) ∈ B at hxy
    rw [map_add] at hxy
    exact middle_interval m (f x) hx (f y) hy hxy
  have hl := ncard_le_largest hB
  rw [card_cyclic_preimage f hf B, hb] at hl
  have hc := card_cyclic_preimage f hf (Set.univ : Set (ZMod m))
  rw [Set.preimage_univ, Set.ncard_univ, Set.ncard_univ, Nat.card_eq_fintype_card,
    Nat.card_zmod] at hc
  rw [hc, Nat.cast_mul, mul_right_comm, mul_div_cancel_right₀ _ (by exact_mod_cast NeZero.ne m)]
  exact_mod_cast hl

private theorem middle_lower_of_prime_dvd {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (hd : p ∣ Fintype.card G) :
    (Fintype.card G : ℚ) * ((2 * p / 3 - p / 3 : ℕ) : ℚ) / p ≤
      largestSumFreeCard (Set.univ : Set G) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (AddMonoid.exponent G) := ⟨AddMonoid.exponent_ne_zero_of_finite⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hd
  have h : p ∣ AddMonoid.exponent G := hx ▸ AddMonoid.addOrder_dvd_exponent x
  obtain ⟨f, hf⟩ := cyclic_exponent_quotient G
  exact middle_lower ((ZMod.castHom h (ZMod p)).toAddMonoidHom.comp f)
    ((ZMod.castHom_surjective h).comp hf)

private theorem typeOne_eq {G : Type*} [AddCommGroup G] [Fintype G] {p : ℕ}
    (hp : IsTypeOneGroup G p) :
    (largestSumFreeCard (Set.univ : Set G) : ℚ) =
      Fintype.card G * (1 / 3 + 1 / (3 * p)) := by
  refine le_antisymm (typeOne_upper hp) ?_
  have hlo := middle_lower_of_prime_dvd hp.1 hp.2.2.1
  have hm := hp.2.1
  have hk : 3 * (2 * p / 3 - p / 3) = p + 1 := by omega
  have hk' : (3 : ℚ) * ((2 * p / 3 - p / 3 : ℕ) : ℚ) = p + 1 := by exact_mod_cast hk
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
  convert hlo using 1
  field_simp
  nlinarith [congrArg (fun x : ℚ => Fintype.card G * x) hk']

private theorem typeTwo_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : ∀ p : ℕ, p.Prime → p % 3 = 2 → ¬ p ∣ Fintype.card G)
    (h3 : 3 ∣ Fintype.card G) :
    (largestSumFreeCard (Set.univ : Set G) : ℚ) = Fintype.card G / 3 := by
  refine le_antisymm (typeTwo_upper hG) ?_
  simpa using middle_lower_of_prime_dvd (p := 3) (by decide) h3

private theorem typeThree_lower {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : ∀ p : ℕ, p.Prime → p % 3 = 2 → ¬ p ∣ Fintype.card G)
    (h3 : ¬ 3 ∣ Fintype.card G) :
    (Fintype.card G : ℚ) * (1 / 3 - 1 / (3 * AddMonoid.exponent G)) ≤
      largestSumFreeCard (Set.univ : Set G) := by
  let m := AddMonoid.exponent G
  have : NeZero m := ⟨AddMonoid.exponent_ne_zero_of_finite⟩
  have hd : m ∣ Fintype.card G := AddGroup.exponent_dvd_card
  have hm2 : m % 3 ≠ 2 := mod_three_ne_two fun p hp hm hpm => hG p hp hm (hpm.trans hd)
  have hm0 : m % 3 ≠ 0 := fun hm => h3 ((Nat.dvd_of_mod_eq_zero hm).trans hd)
  have hk : 3 * (2 * m / 3 - m / 3) + 1 = m := by omega
  have hk' : (3 : ℚ) * ((2 * m / 3 - m / 3 : ℕ) : ℚ) + 1 = m := by exact_mod_cast hk
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
  obtain ⟨f, hf⟩ := cyclic_exponent_quotient G
  have hlo := middle_lower (m := m) f hf
  change (Fintype.card G : ℚ) * (1 / 3 - 1 / (3 * m)) ≤ _
  convert hlo using 1
  field_simp
  nlinarith [congrArg (fun x : ℚ => Fintype.card G * x) hk']

open MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted in
private theorem exists_character_of_sumFree {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (hS : IsSumFreeSet (S : Set G)) (hSn : S.Nonempty)
    (hcard : S.card < Fintype.card G) :
    ∃ χ : AddChar G ℂ, (∑ x ∈ S, χ x).re ≤
      - (S.card : ℝ) ^ 2 / ((Fintype.card G : ℝ) - S.card) := by
  classical
  let f : G → ℂ := fun x => if x ∈ S then 1 else 0
  let F : AddChar G ℂ → ℂ := fun χ => ∑ x ∈ S, χ x
  have hF (χ : AddChar G ℂ) : dftFun f χ = F χ := by
    simp only [dftFun, f, F, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    simp
  have hF₀ : F 1 = S.card := by simp [F]
  have hun (x : G) : star (f x) * f x = f x := by by_cases h : x ∈ S <;> simp [f, h]
  have hsumf : (∑ x, f x) = (S.card : ℂ) := by
    simp [f]
  have hParseval := dft_plancherel f f
  simp only [hun, hsumf, hF] at hParseval
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hP : (∑ χ, star (F χ) * F χ) = (Fintype.card G : ℂ) * S.card := by
    calc
      _ = (Fintype.card G : ℂ) * ((Fintype.card G : ℂ)⁻¹ *
          ∑ χ, star (F χ) * F χ) := by rw [mul_inv_cancel_left₀ hn]
      _ = _ := by rw [← hParseval]
  have hTri : (∑ χ, star (F χ) * F χ * F χ) = 0 := by
    simp only [F, ← starRingEnd_apply, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun z hz => ?_
    have he : -z + y + x ≠ 0 := by
      intro h
      apply hS y hy x hx
      have e : y + x = z := by
        have h' : -z + (y + x) = 0 := by simpa only [add_assoc] using h
        exact neg_add_eq_zero.mp h' |>.symm
      exact e.symm ▸ hz
    calc
      ∑ χ : AddChar G ℂ, star (χ z) * χ y * χ x = ∑ χ : AddChar G ℂ, χ (-z + y + x) := by
        apply Finset.sum_congr rfl
        intro χ _
        rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj,
          starRingEnd_apply]
      _ = 0 := by rw [AddChar.sum_apply_eq_ite, ite_eq_right he]
  have hweight (χ : AddChar G ℂ) : star (F χ) * F χ = (Complex.normSq (F χ) : ℂ) := by
    rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
  have hmass : ∑ χ, Complex.normSq (F χ) = (Fintype.card G : ℝ) * S.card := by
    simpa only [hweight, Complex.re_sum, Complex.ofReal_re, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul] using congrArg Complex.re hP
  have hwork : ∑ χ, Complex.normSq (F χ) * (F χ).re = 0 := by
    simpa only [hweight, Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re]
      using congrArg Complex.re hTri
  have htriv : Complex.normSq (F 1) = (S.card : ℝ) ^ 2 := by
    simp [hF₀, Complex.normSq_natCast, pow_two]
  have htrivre : (F 1).re = S.card := by simp [hF₀]
  have hmass' : ∑ χ ∈ (Finset.univ.erase 1), Complex.normSq (F χ) =
      (S.card : ℝ) * ((Fintype.card G : ℝ) - S.card) := by
    have h := Finset.sum_erase_add Finset.univ (fun χ => Complex.normSq (F χ))
      (Finset.mem_univ (1 : AddChar G ℂ))
    rw [hmass, htriv] at h
    linarith
  have hwork' : ∑ χ ∈ (Finset.univ.erase 1), Complex.normSq (F χ) * (F χ).re =
      -(S.card : ℝ) ^ 3 := by
    have h := Finset.sum_erase_add Finset.univ
      (fun χ => Complex.normSq (F χ) * (F χ).re) (Finset.mem_univ (1 : AddChar G ℂ))
    rw [hwork, htriv, htrivre] at h
    linarith
  let b := - (S.card : ℝ) ^ 2 / ((Fintype.card G : ℝ) - S.card)
  change ∃ χ, (F χ).re ≤ b
  by_contra! h
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hSn.card_pos
  have hd : 0 < (Fintype.card G : ℝ) - S.card := by
    exact sub_pos.mpr (by exact_mod_cast hcard)
  have hpositive : ∃ χ ∈ (Finset.univ.erase 1), 0 < Complex.normSq (F χ) := by
    by_contra! hnpos
    have hle := Finset.sum_nonpos hnpos
    rw [hmass'] at hle
    exact (not_le_of_gt (mul_pos hSpos hd)) hle
  obtain ⟨χ, hχ, hχpos⟩ := hpositive
  have hle := Finset.sum_lt_sum
    (s := Finset.univ.erase (1 : AddChar G ℂ))
    (f := fun χ => Complex.normSq (F χ) * b)
    (g := fun χ => Complex.normSq (F χ) * (F χ).re)
    (fun χ _ => mul_le_mul_of_nonneg_left (h χ).le (Complex.normSq_nonneg _))
    ⟨χ, hχ, mul_lt_mul_of_pos_left (h χ) hχpos⟩
  rw [← Finset.sum_mul, hmass', hwork'] at hle
  have hb : (S.card : ℝ) * ((Fintype.card G : ℝ) - S.card) * b = -(S.card : ℝ) ^ 3 := by
    dsimp only [b]
    field_simp
  exact (lt_irrefl _) (hb ▸ hle)

private theorem cyclic_character {G : Type*} [AddCommGroup G] [Finite G]
    (χ : AddChar G ℂ) :
    ∃ (q : ℕ) (_ : NeZero q) (f : G →+ ZMod q), q ∣ AddMonoid.exponent G ∧
      Function.Surjective f ∧ ∀ x, (χ x).re = Real.cos (2 * Real.pi * (f x).val / q) := by
  classical
  let g := χ.toMonoidHom.toHomUnits
  have hfinite : Finite g.range := Finite.of_surjective g.rangeRestrict g.rangeRestrict_surjective
  let q := Nat.card g.range
  have hq : NeZero q := ⟨Nat.card_pos.ne'⟩
  have hex : Monoid.exponent g.range = q := IsCyclic.exponent_eq_card
  have hqG : q ∣ AddMonoid.exponent G := hex ▸ MonoidHom.exponent_dvd g.rangeRestrict_surjective
  let e : Additive g.range ≃+ ZMod q := addEquivOfAddCyclicCardEq (Nat.card_zmod q).symm
  let h : G →+ ZMod q := e.toAddMonoidHom.comp g.rangeRestrict.toAdditiveRight
  have hh : Function.Surjective h := e.surjective.comp g.rangeRestrict_surjective
  let u : AddChar (ZMod q) ℂ :=
    (Units.coeHom ℂ).compAddChar (AddChar.toMonoidHomEquiv.symm
      (g.range.subtype.comp e.symm.toAddMonoidHom.toMultiplicativeLeft))
  have hu : Function.Injective u := Units.val_injective.comp (Subtype.val_injective.comp
    e.symm.injective)
  let a := (AddChar.zmodAddEquiv (n := q)).symm u
  have ha : AddChar.zmodAddEquiv a = u := (AddChar.zmodAddEquiv (n := q)).apply_symm_apply u
  have hval (j : ZMod q) :
      u j = Complex.exp (2 * Real.pi * Complex.I * (a * j).val / q) := by
    rw [← ha]
    exact ZMod.toCircle_apply (a * j)
  have hmul : Function.Injective (fun j : ZMod q => a * j) := by
    intro x y hxy
    apply hu
    change a * x = a * y at hxy
    rw [hval, hval, hxy]
  let f : G →+ ZMod q := (AddMonoidHom.mulLeft a).comp h
  refine ⟨q, hq, f, hqG, (Finite.surjective_of_injective hmul).comp hh, ?_⟩
  intro x
  have hx : χ x = u (h x) := by
    let y : Additive g.range := g.rangeRestrict (Multiplicative.ofAdd x)
    change χ x = (((Additive.toMul (e.symm (e y)) : g.range) : ℂˣ) : ℂ)
    exact congrArg (fun z : Additive g.range => ((Additive.toMul z : g.range) : ℂˣ).val)
      (e.symm_apply_apply y).symm
  rw [hx, hval, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  change _ = (↑(2 * Real.pi * (a * h x).val / q) : ℂ) * Complex.I
  simp only [Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  ring

private theorem val_cos_shift {q : ℕ} [NeZero q] (j : ZMod q) {n : ℕ} (hn : n < q)
    (b : ℝ) :
    Real.cos (2 * Real.pi / q * (j + (n : ZMod q)).val + b) =
      Real.cos (2 * Real.pi / q * j.val + (2 * Real.pi / q * n + b)) := by
  have hv := ZMod.val_natCast_of_lt (n := q) hn
  by_cases h : j.val + n < q
  · rw [ZMod.val_add_of_lt (by rwa [hv]), hv, Nat.cast_add]
    congr 1
    ring
  · have hle : q ≤ j.val + (n : ZMod q).val := by rw [hv]; omega
    rw [ZMod.val_add_of_le hle, hv, Nat.cast_sub (by omega), Nat.cast_add]
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have he : 2 * Real.pi / q * ((j.val : ℝ) + n - q) + b =
        (2 * Real.pi / q * j.val + (2 * Real.pi / q * n + b)) - 2 * Real.pi := by
      field_simp
      ring
    rw [he, Real.cos_sub_two_pi]

private theorem cosine_average {q : ℕ} [NeZero q] (β : ZMod q → ℝ) {l : ℕ} (hl : l < q) :
    let a : ℝ := 2 * Real.pi / q
    let d := l / 2
    let r := l % 2
    let γ := fun j : ZMod q => (β (j - (d : ZMod q)) + β (j + ((d + r : ℕ) : ZMod q))) / 2
    ∑ j, γ j * Real.cos (a * j.val + a * r / 2) =
      Real.cos (a * l / 2) * ∑ j, β j * Real.cos (a * j.val) := by
  dsimp only
  let a : ℝ := 2 * Real.pi / q
  let d := l / 2
  let r := l % 2
  let e := d + r
  have hd : d < q := by dsimp [d]; omega
  have he : e < q := by dsimp [e, d, r]; omega
  have hl' : (l : ℝ) = 2 * (d : ℝ) + r := by
    exact_mod_cast (show l = 2 * d + r by dsimp [d, r]; omega)
  have hfirst : (∑ j : ZMod q, β (j - (d : ZMod q)) * Real.cos (a * j.val + a * r / 2)) =
      ∑ j : ZMod q, β j * Real.cos (a * j.val + a * l / 2) := by
    apply Finset.sum_equiv (Equiv.subRight (d : ZMod q)) (by simp)
    intro j _
    congr 1
    have h := val_cos_shift (j - (d : ZMod q)) hd (a * r / 2)
    rw [sub_add_cancel] at h
    change _ = Real.cos (a * (j - (d : ZMod q)).val + a * l / 2)
    rw [h, show a * d + a * r / 2 = a * l / 2 by rw [hl']; ring]
  have hsecond : (∑ j : ZMod q, β (j + (e : ZMod q)) * Real.cos (a * j.val + a * r / 2)) =
      ∑ j : ZMod q, β j * Real.cos (a * j.val - a * l / 2) := by
    apply Finset.sum_equiv (Equiv.addRight (e : ZMod q)) (by simp)
    intro j _
    congr 1
    have h := val_cos_shift j he (- (a * l / 2))
    change Real.cos (a * (j + (e : ZMod q)).val + -(a * l / 2)) =
      Real.cos (a * j.val + (a * e + -(a * l / 2))) at h
    rw [show a * e + -(a * l / 2) = a * r / 2 by dsimp only [e]; push_cast; rw [hl']; ring] at h
    exact h.symm
  have havg (x y z : ℝ) : ((x + y) / 2) * z = (x * z + y * z) / 2 := by ring
  change (∑ j : ZMod q, (β (j - (d : ZMod q)) + β (j + (e : ZMod q))) / 2 *
    Real.cos (a * j.val + a * r / 2)) = _
  simp only [havg, ← Finset.sum_div, Finset.sum_add_distrib, hfirst, hsecond]
  rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_add, Real.cos_add, Real.cos_sub]
  ring

private theorem capped_cosine_sum (k : ℕ) (hk : 0 < k) (q : ℕ) (hq : q = 6 * k + 1)
    [NeZero q] (γ : ZMod q → ℝ) (r : ℕ) (hr : r ≤ 1)
    (hn : ∀ j, 0 ≤ γ j) (hu : ∀ j, γ j ≤ 1 / 2)
    (hmass : (2 : ℝ) * k ≤ ∑ j, γ j) :
    -Real.sin (4 * k * Real.pi / q) / (2 * Real.sin (Real.pi / q)) ≤
      ∑ j : ZMod q, γ j * Real.cos (2 * Real.pi / q * j.val + (2 * Real.pi / q) * r / 2) := by
  classical
  let a : ℝ := 2 * Real.pi / q
  let b : ℝ := a * r / 2
  let c := -Real.cos (a * (2 * k))
  let C (j : ZMod q) := Real.cos (a * j.val + b)
  let B : Finset (ZMod q) := Finset.univ.filter fun j => k + 1 ≤ j.val ∧ j.val ≤ 5 * k
  have hq' : (q : ℝ) = 6 * k + 1 := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  have hapos : 0 < a := by dsimp [a]; positivity
  have hπ : Real.pi = a * q / 2 := by dsimp [a]; field_simp
  have hspan : a * (2 * k) ≤ Real.pi := by
    rw [hπ]
    nlinarith [mul_pos hapos hk0]
  have hspan' : Real.pi / 2 ≤ a * (2 * k) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [hπ]
    nlinarith [mul_nonneg hapos.le (sub_nonneg.mpr hk1)]
  have hc : 0 ≤ c := by
    dsimp [c]
    have hn := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ Real.pi / 2) hspan hspan'
    rwa [Real.cos_pi_div_two, ← neg_nonneg] at hn
  have hC (j : ZMod q) :
      C j = -Real.cos |a * j.val + b - Real.pi| := by
    rw [Real.cos_abs, Real.cos_sub_pi, neg_neg]
  have htest (j : ZMod q) :
      if j ∈ B then C j ≤ c else c ≤ C j := by
    have hval : (j.val : ℝ) + 1 ≤ q := by exact_mod_cast ZMod.val_lt j
    have hr0 : (0 : ℝ) ≤ r := by positivity
    have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    have habs : |a * (j.val : ℝ) + b - Real.pi| ≤ Real.pi := by
      rw [abs_le, hπ]
      dsimp only [b]
      constructor <;> nlinarith [mul_nonneg hapos.le hr0,
        mul_nonneg hapos.le (sub_nonneg.mpr hr1), mul_nonneg hapos.le (sub_nonneg.mpr hval)]
    by_cases hj : j ∈ B
    · rw [ite_eq_left hj, hC, neg_le_neg_iff]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hspan
      rw [abs_le, hπ]
      have hj' := Finset.mem_filter.mp hj |>.2
      have h1 : (k : ℝ) + 1 ≤ j.val := by exact_mod_cast hj'.1
      have h2 : (j.val : ℝ) ≤ 5 * k := by exact_mod_cast hj'.2
      dsimp only [b]
      constructor <;> nlinarith [mul_nonneg hapos.le (sub_nonneg.mpr h1),
        mul_nonneg hapos.le (sub_nonneg.mpr h2), mul_nonneg hapos.le hr0,
        mul_nonneg hapos.le (sub_nonneg.mpr hr1)]
    · rw [ite_eq_right hj, hC, neg_le_neg_iff]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) habs
      have hj' : j.val ≤ k ∨ 5 * k + 1 ≤ j.val := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        omega
      rcases hj' with h | h
      · have hj' : (j.val : ℝ) ≤ k := by exact_mod_cast h
        refine le_trans ?_ (neg_le_abs _)
        rw [hπ]
        dsimp only [b]
        nlinarith [mul_nonneg hapos.le (sub_nonneg.mpr hj'),
          mul_nonneg hapos.le (sub_nonneg.mpr hr1)]
      · have hj' : (5 : ℝ) * k + 1 ≤ j.val := by exact_mod_cast h
        refine le_trans ?_ (le_abs_self _)
        rw [hπ]
        dsimp only [b]
        nlinarith [mul_nonneg hapos.le (sub_nonneg.mpr hj'), mul_nonneg hapos.le hr0]
  let v (i : ℕ) : ZMod q := ((i + k + 1 : ℕ) : ZMod q)
  have hv (i : ℕ) (hi : i ∈ Finset.range (4 * k)) : (v i).val = i + k + 1 := by
    have := Finset.mem_range.mp hi
    exact ZMod.val_natCast_of_lt (by omega)
  have hbij : ∀ j ∈ B, ∃ i ∈ Finset.range (4 * k), v i = j := by
    intro j hj
    have hb := Finset.mem_filter.mp hj |>.2
    refine ⟨j.val - (k + 1), Finset.mem_range.mpr (by omega), ?_⟩
    dsimp only [v]
    rw [show j.val - (k + 1) + k + 1 = j.val by omega, ZMod.natCast_zmod_val]
  have hsum (F : ZMod q → ℝ) :
      ∑ j ∈ B, F j = ∑ i ∈ Finset.range (4 * k), F (v i) := by
    symm
    apply Finset.sum_bij (fun i _ => v i)
    · intro i hi
      have h := Finset.mem_range.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv i hi]; omega⟩
    · intro i hi j hj hij
      have hh := congrArg ZMod.val hij
      simp only [hv i hi, hv j hj] at hh
      omega
    · intro j hj
      obtain ⟨i, hi, heq⟩ := hbij j hj
      exact ⟨i, hi, heq⟩
    · intros
      rfl
  have hBcard : (B.card : ℝ) = 4 * k := by simpa using hsum (fun _ => 1)
  have hmin :
      ∑ j, γ j * C j ≥ (∑ j ∈ B, C j) / 2 := by
    have hx : ∀ j, (if j ∈ B then (C j - c) / 2 else 0) ≤ γ j * (C j - c) := by
      intro j
      by_cases hj : j ∈ B
      · have hh : C j ≤ c := by simpa [hj] using htest j
        simpa [hj, div_eq_mul_inv, mul_comm] using
          mul_le_mul_of_nonpos_right (hu j) (sub_nonpos.mpr hh)
      · have hh : c ≤ C j := by simpa [hj] using htest j
        simpa [hj] using mul_nonneg (hn j) (sub_nonneg.mpr hh)
    have h1 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hx j)
    rw [← Finset.sum_filter] at h1
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at h1
    simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      hBcard, mul_sub, ← Finset.sum_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_right hmass hc]
  have hs : (Real.sin (a / 2)) * (∑ j ∈ B, C j) =
      Real.sin (4 * k * a / 2) * Real.cos ((4 * k - 1) * a / 2 + (a * (k + 1) + b)) := by
    rw [hsum]
    convert Real.sin_mul_sum_cos (4 * k) a (a * (k + 1) + b) using 2
    · apply Finset.sum_congr rfl
      intro i hi
      dsimp only [C]
      rw [hv _ hi]
      push_cast
      congr 1
      ring
    all_goals rw [Nat.cast_mul, Nat.cast_ofNat]
  have ha2 : a / 2 = Real.pi / q := by dsimp [a]; ring
  have hspos : 0 < Real.sin (a / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [hπ]
    nlinarith
  have hnorm : 4 * (k : ℝ) * a / 2 = 4 * k * Real.pi / q := by dsimp [a]; ring
  have hsn : 0 ≤ Real.sin (4 * k * a / 2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    linarith
  rw [← hnorm, ← ha2]
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sin (a / 2))).mpr
  nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos
    ((4 * k - 1) * a / 2 + (a * (k + 1) + b))) hsn,
    mul_le_mul_of_nonneg_left hmin hspos.le]

private theorem divisor_mod_six {n d : ℕ} (hd : d ∣ n)
    (hG : ∀ p : ℕ, p.Prime → p % 3 = 2 → ¬ p ∣ n) (h3 : ¬ 3 ∣ n) : d % 6 = 1 := by
  have hm := mod_three_ne_two (n := d) fun p hp hr hp' => hG p hp hr (hp'.trans hd)
  have hn : ¬ 3 ∣ d := fun h => h3 (h.trans hd)
  have ho : ¬ 2 ∣ d := fun h => hG 2 Nat.prime_two rfl (h.trans hd)
  omega

private theorem card_fiberwise_triple {G C : Type*} [AddCommGroup G] [AddCommGroup C]
    [Fintype G] [DecidableEq C] (f : G →+ C) (hf : Function.Surjective f)
    (hG : ∀ p : ℕ, p.Prime → p % 3 = 2 → ¬ p ∣ Fintype.card G) (h3 : ¬ 3 ∣ Fintype.card G)
    {S : Finset G} (hS : IsSumFreeSet (S : Set G)) :
    let T (u : C) := S.filter (fun x => f x = u)
    ∀ u v, (T u).Nonempty → (T v).Nonempty → (T (u + v)).Nonempty →
      7 * ((T u).card + (T v).card + (T (u + v)).card) ≤ 8 * Nat.card f.ker := by
  classical
  let T (u : C) := S.filter (fun x => f x = u)
  dsimp only
  intro u v hu hv hw
  let M : Finset G := T u + T v
  let K := AddAction.stabilizer G (M : Set G)
  have hM (x : G) (hx : x ∈ M) : f x = u + v := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    rw [map_add, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
  obtain ⟨x, hx⟩ := hu.add hv
  have hK : K ≤ f.ker := by
    intro k hk
    have h := Set.vadd_mem_vadd_set (a := k) (show x ∈ (M : Set G) from hx)
    rw [AddAction.mem_stabilizer_iff.mp hk, vadd_eq_add] at h
    have ha : f (k + x) = u + v := hM _ h
    rw [map_add, hM x hx] at ha
    exact AddMonoidHom.mem_ker.mpr (add_right_cancel (ha.trans (zero_add _).symm))
  have hdisj : Disjoint M (T (u + v)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    exact hS a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      (Finset.mem_filter.mp hz').1
  have hKp : ¬ f.ker ≤ K := by
    intro hk
    obtain ⟨z, hz⟩ := hw
    have hmem : z - x ∈ K := hk (AddMonoidHom.mem_ker.mpr (by
      rw [map_sub, hM x hx, (Finset.mem_filter.mp hz).2, sub_self]))
    have h := Set.vadd_mem_vadd_set (a := z - x) (show x ∈ (M : Set G) from hx)
    rw [AddAction.mem_stabilizer_iff.mp hmem, vadd_eq_add, sub_add_cancel] at h
    exact Finset.disjoint_left.mp hdisj h hz
  have hidx : K.relIndex f.ker ≠ 1 := fun h => hKp (AddSubgroup.relIndex_eq_one.mp h)
  have hdvd : K.relIndex f.ker ∣ Fintype.card G := (K.relIndex_dvd_card f.ker).trans (by
    rw [← Nat.card_eq_fintype_card]
    exact ⟨f.ker.index, f.ker.index_mul_card.symm.trans (Nat.mul_comm _ _)⟩)
  have hres := divisor_mod_six hdvd hG h3
  have h7 : 7 * Nat.card K ≤ Nat.card f.ker := by
    have h := K.relIndex_mul_card f.ker
    rw [inf_of_le_left hK] at h
    rw [← h]
    exact Nat.mul_le_mul_right _ (by omega)
  have hcap : M.card + (T (u + v)).card ≤ Nat.card f.ker := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Set.ncard_coe_finset]
    have hsub : ((M ∪ T (u + v) : Finset G) : Set G) ⊆ f ⁻¹' {u + v} := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact hM y hy
      · exact (Finset.mem_filter.mp hy).2
    simpa [card_cyclic_preimage f hf] using Set.ncard_le_ncard hsub
  have hkneser := add_kneser hu hv
  have hj (j : C) : (T j).card ≤ ((T j : Set G) + (K : Set G)).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (Set.subset_add_left _ K.zero_mem)
  change ((T u : Set G) + (K : Set G)).ncard + ((T v : Set G) + (K : Set G)).ncard ≤
    M.card + Nat.card K at hkneser
  change 7 * ((T u).card + (T v).card + (T (u + v)).card) ≤ 8 * Nat.card f.ker
  have hju := hj u
  have hjv := hj v
  omega

private theorem card_fiberwise_shift {G C : Type*} [AddCommGroup G] [AddCommGroup C] [Finite G]
    [DecidableEq C] (f : G →+ C) (hf : Function.Surjective f) {S : Finset G}
    (hS : IsSumFreeSet (S : Set G)) :
    let T (u : C) := S.filter (fun x => f x = u)
    ∀ u v, (T u).Nonempty → (T v).card + (T (v + u)).card ≤ Nat.card f.ker := by
  classical
  let T (u : C) := S.filter (fun x => f x = u)
  dsimp only
  intro u v hu
  obtain ⟨x, hx⟩ := hu
  let e : G ↪ G := (Equiv.addRight x).toEmbedding
  let U := (T v).map e
  have hd : Disjoint U (T (v + u)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    exact hS y (Finset.mem_filter.mp hy).1 x (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hz').1
  have hsub : ((U ∪ T (v + u) : Finset G) : Set G) ⊆ f ⁻¹' {v + u} := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
      change f (y + x) = v + u
      rw [map_add, (Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hx).2]
    · exact (Finset.mem_filter.mp hz).2
  have h := Set.ncard_le_ncard hsub
  rw [card_cyclic_preimage f hf, Set.ncard_singleton, mul_one, Set.ncard_coe_finset,
    Finset.card_union_of_disjoint hd, Finset.card_map] at h
  exact h

private theorem card_fiberwise_le {G C : Type*} [AddCommGroup G] [AddCommGroup C] [Finite G]
    [DecidableEq C] (f : G →+ C) (hf : Function.Surjective f) (S : Finset G) :
    ∀ u, (S.filter (fun x => f x = u)).card ≤ Nat.card f.ker := by
  classical
  intro u
  rw [← Set.ncard_coe_finset, ← mul_one (Nat.card f.ker), ← Set.ncard_singleton u,
    ← card_cyclic_preimage f hf]
  exact Set.ncard_le_ncard fun x hx => (Finset.mem_filter.mp hx).2

private theorem profile_middle_bound {q k : ℕ} [NeZero q] (hq : q = 6 * k + 1)
    (β : ZMod q → ℝ) (hzero : ∀ j, j.val ≤ k ∨ 5 * k < j.val → β j = 0)
    (hdouble : ∀ j, β j + β (j + j) ≤ 1) : (∑ j, β j) ≤ 2 * k := by
  classical
  let V (i : ℕ) : ZMod q := if i < k then ((i + k + 1 : ℕ) : ZMod q)
    else ((i + 3 * k + 1 : ℕ) : ZMod q)
  let p (a : ℕ × Bool) := if a.2 then V a.1 + V a.1 else V a.1
  let I := (Finset.range (2 * k)) ×ˢ (Finset.univ : Finset Bool)
  let B := (Finset.univ : Finset (ZMod q)).filter fun j => k + 1 ≤ j.val ∧ j.val ≤ 5 * k
  have hval (i : ℕ) (hi : i < 2 * k) :
      (V i).val = if i < k then i + k + 1 else i + 3 * k + 1 := by
    dsimp only [V]
    split <;> rw [ZMod.val_natCast_of_lt (by omega)]
  have hval2 (i : ℕ) (hi : i < 2 * k) :
      (V i + V i).val = if i < k then 2 * (i + k + 1) else 2 * i + 1 := by
    split
    · rw [ZMod.val_add_of_lt (by rw [hval i hi, ite_eq_left ‹i < k›]; omega),
        hval i hi, ite_eq_left ‹i < k›]
      omega
    · rw [ZMod.val_add_of_le (by rw [hval i hi, ite_eq_right ‹¬ i < k›]; omega),
        hval i hi, ite_eq_right ‹¬ i < k›]
      omega
  have hv (i : ℕ) (hi : i < 2 * k) :
      k + 1 ≤ (V i).val ∧ (V i).val ≤ 5 * k := by rw [hval i hi]; split <;> omega
  have hv2 (i : ℕ) (hi : i < 2 * k) :
      2 * k + 1 ≤ (V i + V i).val ∧ (V i + V i).val ≤ 4 * k := by
    rw [hval2 i hi]
    split <;> omega
  have houter (i : ℕ) (hi : i < 2 * k) :
      (V i).val ≤ 2 * k ∨ 4 * k < (V i).val := by rw [hval i hi]; split <;> omega
  have hsum : ∑ j ∈ B, β j = ∑ a ∈ I, β (p a) := by
    symm
    apply Finset.sum_bij (fun a _ => p a)
    · rintro ⟨i, b⟩ hi
      have hi' := Finset.mem_range.mp (Finset.mem_product.mp hi).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases b
      · exact hv i hi'
      · have hh := hv2 i hi'
        change k + 1 ≤ (V i + V i).val ∧ (V i + V i).val ≤ 5 * k
        omega
    · rintro ⟨i, b⟩ hi ⟨j, c⟩ hj hh
      have hi' := Finset.mem_range.mp (Finset.mem_product.mp hi).1
      have hj' := Finset.mem_range.mp (Finset.mem_product.mp hj).1
      have he := congrArg ZMod.val hh
      cases b <;> cases c
      · change (V i).val = (V j).val at he
        rw [hval i hi', hval j hj'] at he
        congr 1
        split at he <;> split at he <;> omega
      · change (V i).val = (V j + V j).val at he
        have := houter i hi'
        have := hv2 j hj'
        omega
      · change (V i + V i).val = (V j).val at he
        have := hv2 i hi'
        have := houter j hj'
        omega
      · change (V i + V i).val = (V j + V j).val at he
        rw [hval2 i hi', hval2 j hj'] at he
        congr 1
        split at he <;> split at he <;> omega
    · intro z hz
      have hz' := (Finset.mem_filter.mp hz).2
      have he (i : ℕ) (b : Bool) (hi : i < 2 * k) (hv : (p (i, b)).val = z.val) :
          ∃ a, ∃ (_ : a ∈ I), p a = z := by
        refine ⟨(i, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_univ _⟩, ?_⟩
        exact (ZMod.natCast_zmod_val (p (i, b))) ▸ (ZMod.natCast_zmod_val z) ▸ congrArg
          (fun n : ℕ => (n : ZMod q)) hv
      by_cases hz₁ : z.val ≤ 2 * k
      · apply he (z.val - (k + 1)) false (by omega)
        change (V _).val = _
        rw [hval _ (by omega), ite_eq_left (by omega)]
        omega
      by_cases hz₂ : 4 * k < z.val
      · apply he (z.val - (3 * k + 1)) false (by omega)
        change (V _).val = _
        rw [hval _ (by omega), ite_eq_right (by omega)]
        omega
      by_cases hz₃ : z.val % 2 = 0
      · apply he (z.val / 2 - (k + 1)) true (by omega)
        change (V _ + V _).val = _
        rw [hval2 _ (by omega), ite_eq_left (by omega)]
        omega
      · apply he (z.val / 2) true (by omega)
        change (V _ + V _).val = _
        rw [hval2 _ (by omega), ite_eq_right (by omega)]
        omega
    · intros
      rfl
  calc
    (∑ j, β j) = ∑ j ∈ B, β j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      apply hzero
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      omega
    _ = ∑ i ∈ Finset.range (2 * k), (β (V i) + β (V i + V i)) := by
      rw [hsum, Finset.sum_product]
      simp [p, add_comm]
    _ ≤ ∑ _ ∈ Finset.range (2 * k), (1 : ℝ) := Finset.sum_le_sum fun _ _ => hdouble _
    _ = 2 * k := by simp

/-- A rational approximation to the cosine of a rational multiple of pi. -/
private def cosApprox (t : ℚ) : ℚ :=
  ∑ i ∈ Finset.range 11, (-(3.14159265 * t) ^ 2) ^ i / (2 * i).factorial

private theorem abs_cos_sub_approx (t : ℚ) (ht : |t| ≤ 1) :
    |Real.cos (Real.pi * t) - (cosApprox t : ℝ)| ≤ 1 / 1000000 := by
  let x : ℝ := 3.14159265 * t
  have ht' : |(t : ℝ)| ≤ 1 := by exact_mod_cast ht
  have hx : |x| ≤ 3.142 := by
    dsimp only [x]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3.14159265)]
    nlinarith
  have hz : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have h := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 22) (by rw [hz]; linarith)
  have hb : (|x| ^ 22 / (Nat.factorial 22 : ℝ)) * 2 ≤ 1 / 10000000 := by
    calc
      _ ≤ (3.142 : ℝ) ^ 22 / (Nat.factorial 22 : ℝ) * 2 := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have h' := (Complex.abs_re_le_norm _).trans (h.trans (hz.symm ▸ hb))
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.re_sum] at h'
  have he :
      (∑ m ∈ Finset.range 22, (((x : ℂ) * Complex.I) ^ m / m.factorial).re) =
        (cosApprox t : ℝ) := by
    have hre (n : ℕ) : ((t : ℂ) ^ n).re = (t : ℝ) ^ n := by
      rw [← Complex.ofReal_ratCast, ← Complex.ofReal_pow, Complex.ofReal_re]
    have him (n : ℕ) : ((t : ℂ) ^ n).im = 0 := by
      rw [← Complex.ofReal_ratCast, ← Complex.ofReal_pow, Complex.ofReal_im]
    push_cast [cosApprox]
    norm_num [Finset.sum_range_succ, mul_pow, Complex.I_sq, Complex.I_pow_three,
      Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_ratCast, x]
    simp only [hre, him]
    ring
  rw [he] at h'
  have hdiff := Real.abs_cos_sub_cos_le (Real.pi * (t : ℝ)) x
  have hr : |Real.pi * t - x| ≤ 1 / 10000000 := by
    dsimp only [x]
    rw [← sub_mul, abs_mul]
    have hp : |Real.pi - 3.14159265| ≤ (1 / 10000000 : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
    exact (mul_le_mul hp ht' (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  refine (abs_sub_le _ (Real.cos x) _).trans ?_
  calc
    _ ≤ (1 / 10000000 : ℝ) + 1 / 10000000 := add_le_add (hdiff.trans hr) h'
    _ ≤ _ := by norm_num

/-- A lower bound for a cosine, rounded down to a multiple of one hundred thousandth. -/
private def cosineCoefficient (q j : ℕ) : ℤ :=
  ⌊100000 * (cosApprox (2 * ((min j (q - j) : ℕ) : ℚ) / q) - 1 / 1000000)⌋

private theorem cosineCoefficient_le {q j : ℕ} (hj : j < q) :
    (cosineCoefficient q j : ℝ) / 100000 ≤ Real.cos (2 * Real.pi / q * j) := by
  let m := min j (q - j)
  let t : ℚ := 2 * (m : ℚ) / q
  have hm : 2 * m ≤ q := by dsimp only [m]; omega
  have hq : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have ht : |t| ≤ 1 := by
    rw [abs_of_nonneg (by dsimp only [t]; positivity)]
    dsimp only [t]
    rw [div_le_iff₀ hq, one_mul]
    exact_mod_cast hm
  have hbound := (abs_le.mp (abs_cos_sub_approx t ht)).1
  have hfloor : (cosineCoefficient q j : ℚ) ≤ 100000 * (cosApprox t - 1 / 1000000) :=
    Int.floor_le _
  have hfloor' : (cosineCoefficient q j : ℝ) ≤
      100000 * ((cosApprox t : ℝ) - 1 / 1000000) := by
    have h : ((cosineCoefficient q j : ℚ) : ℝ) ≤
        ((100000 * (cosApprox t - 1 / 1000000) : ℚ) : ℝ) := Rat.cast_le.mpr hfloor
    push_cast at h
    norm_num at h ⊢
    exact h
  have ht' : (t : ℝ) = 2 * (m : ℝ) / q := by dsimp only [t]; push_cast; rfl
  have he : Real.cos (Real.pi * t) = Real.cos (2 * Real.pi / q * j) := by
    rw [ht']
    by_cases h : j ≤ q - j
    · rw [show m = j from min_eq_left h]
      congr 1
      ring
    · rw [show m = q - j from min_eq_right (by omega)]
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      rw [Nat.cast_sub hj.le, show Real.pi * (2 * ((q : ℝ) - j) / q) =
        2 * Real.pi - 2 * Real.pi / q * j by field_simp, Real.cos_two_pi_sub]
  rw [← he]
  linarith

/-- The cap inequality forces this comparison between three trigonometric values. -/
private theorem cosine_necessary {q k l : ℕ} [NeZero q] (hq : q = 6 * k + 1)
    (hk : 0 < k) (hl : l ≤ k) (β : ZMod q → ℝ) (hn : ∀ j, 0 ≤ β j)
    (hmass : (2 : ℝ) * k ≤ ∑ j, β j) (hshift : ∀ j, β j + β (j + (l : ZMod q)) ≤ 1)
    (hFourier : (∑ j, β j * Real.cos (2 * Real.pi / q * j.val)) ≤
      -((2 * k : ℝ) ^ 2 / (q - 2 * k))) :
    2 * Real.sin (Real.pi / q) * Real.cos (Real.pi * l / q) *
      ((2 * k : ℝ) ^ 2 / (q - 2 * k)) ≤ Real.sin (4 * k * Real.pi / q) := by
  let d := l / 2
  let r := l % 2
  let γ (j : ZMod q) := (β (j - (d : ZMod q)) + β (j + ((d + r : ℕ) : ZMod q))) / 2
  have hγ (j : ZMod q) : 0 ≤ γ j :=
    div_nonneg (add_nonneg (hn _) (hn _)) (by norm_num)
  have hγ' (j : ZMod q) : γ j ≤ 1 / 2 := by
    have h := hshift (j - (d : ZMod q))
    have he : (j - (d : ZMod q)) + (l : ZMod q) = j + ((d + r : ℕ) : ZMod q) := by
      have hl' : l = d + (d + r) := by dsimp [d, r]; omega
      conv_lhs => rw [hl', Nat.cast_add, ← add_assoc, sub_add_cancel]
    dsimp only [γ]
    rw [he] at h
    linarith
  have hγsum : ∑ j, γ j = ∑ j, β j := by
    have hf := Equiv.sum_comp (Equiv.subRight (d : ZMod q)) β
    have hg := Equiv.sum_comp (Equiv.addRight ((d + r : ℕ) : ZMod q)) β
    change (∑ j : ZMod q, β (j - (d : ZMod q))) = _ at hf
    change (∑ j : ZMod q, β (j + ((d + r : ℕ) : ZMod q))) = _ at hg
    simp only [γ, ← Finset.sum_div, Finset.sum_add_distrib, hf, hg]
    ring
  have hcap := capped_cosine_sum k hk q hq γ r (by dsimp [r]; omega) hγ hγ'
    (by rwa [hγsum])
  have hcos := cosine_average β (show l < q by omega)
  change (∑ j : ZMod q, γ j * Real.cos (2 * Real.pi / q * j.val + (2 * Real.pi / q) * r / 2)) =
    _ at hcos
  rw [hcos, show 2 * Real.pi / (q : ℝ) * l / 2 = Real.pi * l / q by ring] at hcap
  have hq' : (q : ℝ) = 6 * k + 1 := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hs : 0 < Real.sin (Real.pi / q) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ hq0).mpr ?_)
    exact lt_mul_of_one_lt_right Real.pi_pos hq1
  have hc : 0 ≤ Real.cos (Real.pi * l / q) := by
    have hnonneg : (0 : ℝ) ≤ Real.pi * l / q := by positivity
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos])
    rw [div_le_iff₀ hq0]
    have hl' : (2 : ℝ) * l ≤ q := by exact_mod_cast (show 2 * l ≤ q by omega)
    nlinarith [mul_le_mul_of_nonneg_left hl' Real.pi_pos.le]
  have hle := hcap.trans (mul_le_mul_of_nonneg_left hFourier hc)
  have hle' := (div_le_iff₀ (show 0 < 2 * Real.sin (Real.pi / q) by positivity)).mp hle
  linarith only [hle']

private theorem large_cosine_contradiction {k q l : ℕ} [NeZero q] (hq : q = 6 * k + 1)
    (hq85 : 85 ≤ q) (hl : l ≤ k) (β : ZMod q → ℝ) (hn : ∀ j, 0 ≤ β j)
    (hmass : (2 : ℝ) * k ≤ ∑ j, β j) (hshift : ∀ j, β j + β (j + (l : ZMod q)) ≤ 1)
    (hFourier : (∑ j, β j * Real.cos (2 * Real.pi / q * j.val)) ≤
      -((2 * k : ℝ) ^ 2 / (q - 2 * k))) : False := by
  let a := Real.pi / (q : ℝ)
  have hnecessary := cosine_necessary hq (by omega) hl β hn hmass hshift hFourier
  have hq' : (q : ℝ) = 6 * k + 1 := by exact_mod_cast hq
  have hq85' : (85 : ℝ) ≤ q := by exact_mod_cast hq85
  have hq0 : (0 : ℝ) < q := by linarith
  have ha : (0 : ℝ) < a := by dsimp [a]; positivity
  have ha' : a ≤ 37 / 1000 := by
    dsimp only [a]
    rw [div_le_iff₀ hq0]
    linarith [Real.pi_lt_d4]
  have hqa : a * (q : ℝ) = Real.pi := div_mul_cancel₀ _ hq0.ne'
  have hsin : (3.14 : ℝ) ≤ q * Real.sin a := by
    have hs := Real.sin_gt_sub_cube ha
    have hsq : a * a ≤ (37 / 1000 : ℝ) * (37 / 1000) :=
      mul_le_mul ha' ha' ha.le (by norm_num)
    have hab : (9997 / 10000 : ℝ) * a ≤ Real.sin a := by
      nlinarith [mul_le_mul_of_nonneg_right hsq ha.le]
    have hh := mul_le_mul_of_nonneg_right hab hq0.le
    rw [mul_assoc, hqa] at hh
    linarith [Real.pi_gt_d4]
  have hsin0 : 0 < Real.sin a := by
    apply Real.sin_pos_of_pos_of_lt_pi ha
    linarith [Real.pi_gt_d2]
  have hrootlo : (0.866 : ℝ) ≤ Real.sqrt 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hroothi : Real.sqrt 3 / 2 ≤ (0.8661 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hl' : (l : ℝ) ≤ k := by exact_mod_cast hl
  have hcoslo : (0.866 : ℝ) ≤ Real.cos (a * l) := by
    refine hrootlo.trans ?_
    rw [← Real.cos_pi_div_six]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    rw [← hqa]
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hl')]
  have hsmall : Real.sin (4 * k * Real.pi / q) ≤ (0.8785 : ℝ) := by
    have he : 4 * k * Real.pi / q = 2 * Real.pi / 3 - 2 * a / 3 := by
      dsimp only [a]
      field_simp
      nlinarith [congrArg (fun x : ℝ => x * Real.pi) hq']
    rw [he, Real.sin_sub, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    have hs := Real.sin_le (show 0 ≤ 2 * a / 3 by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * a / 3))
      (by positivity : 0 ≤ Real.sqrt 3 / 2)]
  have hratio : (0.1617 : ℝ) * q ≤ ((2 * k : ℝ) ^ 2 / (q - 2 * k)) := by
    have hk : (14 : ℝ) ≤ k := by exact_mod_cast (show 14 ≤ k by omega)
    rw [le_div_iff₀ (by linarith : 0 < (q : ℝ) - 2 * k), hq']
    nlinarith [sq_nonneg ((k : ℝ) - 14)]
  have hcospos : 0 ≤ Real.cos (a * l) := by linarith
  have hmul := mul_le_mul hcoslo hsin (by norm_num : (0 : ℝ) ≤ 3.14) hcospos
  -- Cancel the common factor of the order before applying the numerical bounds.
  have hmul' := mul_le_mul_of_nonneg_left hratio (mul_nonneg hsin0.le hcospos)
  rw [show Real.pi * l / (q : ℝ) = a * l by dsimp [a]; ring] at hnecessary
  change 2 * Real.sin a * Real.cos (a * l) * ((2 * k : ℝ) ^ 2 / (q - 2 * k)) ≤ _ at hnecessary
  nlinarith [show (0.1617 : ℝ) * 2 * (0.866 * 3.14) ≤
    0.1617 * 2 * (Real.cos (a * l) * (q * Real.sin a)) by gcongr]

private inductive DensityBound where
  | shift (i : ℕ)
  | double (i : ℕ)
  | unit (i : ℕ)
  | zero (i : ℕ)
  | triple (i j : ℕ)

private def DensityBound.indices (q l : ℕ) : DensityBound → List ℕ
  | .shift i => [i % q, (i + l) % q]
  | .double i => [i % q, (i + i) % q]
  | .unit i | .zero i => [i % q]
  | .triple i j => [i % q, j % q, (i + j) % q]

-- All right-hand sides have the common denominator seven.
private def DensityBound.cost : DensityBound → ℕ
  | .zero _ => 0
  | .triple _ _ => 8
  | _ => 7

private def DensityBound.licensed (q : ℕ) (zeros positive : List ℕ) : DensityBound → Bool
  | .zero i => zeros.contains i
  | .triple i j =>
      positive.contains ((i + j) % q) && (i == j || positive.contains i && positive.contains j)
  | _ => true

private theorem sum_zmod_eq_range {A : Type*} [AddCommMonoid A] {q : ℕ} [NeZero q]
    (f : ZMod q → A) : ∑ j, f j = ∑ j ∈ Finset.range q, f (j : ZMod q) := by
  symm
  refine Finset.sum_bij (s := Finset.range q) (t := Finset.univ)
    (fun j _ => (j : ZMod q)) ?_ ?_ ?_ ?_
  · intros
    exact Finset.mem_univ _
  · intro i hi j hj h
    simpa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] using congrArg ZMod.val h
  · intro j _
    exact ⟨j.val, Finset.mem_range.mpr (ZMod.val_lt j), ZMod.natCast_zmod_val j⟩
  · intros
    rfl

private theorem sum_count_mul {q : ℕ} (v : ℕ → ℝ) (is : List ℕ) (h : ∀ i ∈ is, i < q) :
    ∑ j ∈ Finset.range q, (is.count j : ℝ) * v j = (is.map v).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have hi := h i List.mem_cons_self
    have he (j : ℕ) : ((i :: is).count j : ℝ) * v j =
        (if j = i then v j else 0) + (is.count j : ℝ) * v j := by
      by_cases hj : j = i <;> simp [hj, Ne.symm, add_mul, add_comm]
    simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range.mpr hi, ite_true,
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), List.map_cons, List.sum_cons]

private def densityWeight (q l : ℕ) (rows : List (ℕ × DensityBound)) (j : ℕ) : ℕ :=
  (rows.map fun (a, b) => a * (b.indices q l).count j).sum

private def densityCost (rows : List (ℕ × DensityBound)) : ℕ :=
  (rows.map fun (a, b) => a * b.cost).sum

private theorem density_weight_sum {q l : ℕ} (hq : 0 < q) (v : ℕ → ℝ)
    (rows : List (ℕ × DensityBound)) :
    ∑ j ∈ Finset.range q, (densityWeight q l rows j : ℝ) * v j =
      (rows.map fun (a, b) => (a : ℝ) * ((b.indices q l).map v).sum).sum := by
  induction rows with
  | nil => simp [densityWeight]
  | cons r rs ih =>
    obtain ⟨a, b⟩ := r
    have h (i : ℕ) (hi : i ∈ b.indices q l) : i < q := by
      cases b <;>
        simp only [DensityBound.indices, List.mem_cons, List.not_mem_nil, or_false] at hi <;>
        (rcases hi with rfl | rfl | rfl) <;> exact Nat.mod_lt _ hq
    simp only [densityWeight, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul,
      add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, sum_count_mul v _ h]
    exact congrArg ((a : ℝ) * ((b.indices q l).map v).sum + ·) ih

private theorem density_certificate_contradiction {q k l : ℕ} [NeZero q]
    (hq : q = 6 * k + 1) (β : ZMod q → ℝ) (hn : ∀ j, 0 ≤ β j) (hu : ∀ j, β j ≤ 1)
    (hm : (2 : ℝ) * k ≤ ∑ j, β j) (hstep : ∀ j, β j + β (j + (l : ZMod q)) ≤ 1)
    (hd : ∀ j, β j + β (j + j) ≤ 1)
    (ht : ∀ i j, 0 < β i → 0 < β j → 0 < β (i + j) → β i + β j + β (i + j) ≤ 8 / 7)
    (hf : (∑ j, β j * Real.cos (2 * Real.pi / q * j.val)) ≤
      -((2 * k : ℝ) ^ 2 / (q - 2 * k)))
    (zeros positive : List ℕ) (hz : ∀ i ∈ zeros, β (i : ZMod q) = 0)
    (hp : ∀ i ∈ positive, 0 < β (i : ZMod q))
    (mass : ℕ) (rows : List (ℕ × DensityBound))
    (hlegal : rows.all (fun r => r.2.licensed q zeros positive) = true)
    (hcoeff : (List.range q).all (fun j =>
      decide ((mass : ℤ) - cosineCoefficient q j ≤ densityWeight q l rows j)) = true)
    (hcost : densityCost rows * (q - 2 * k) <
      700000 * (2 * k) ^ 2 + 7 * mass * (2 * k) * (q - 2 * k)) : False := by
  have hq0 : 0 < q := by omega
  have hq' : (q : ℝ) = 6 * k + 1 := by exact_mod_cast hq
  let v (i : ℕ) := β (i : ZMod q)
  have hzmod (i : ℕ) : v (i % q) = v i := by simp [v]
  have hvadd (i j : ℕ) : v (i + j) = β ((i : ZMod q) + (j : ZMod q)) := by
    simp [v]
  have hrow (a : ℕ) (b : DensityBound) (hab : (a, b) ∈ rows) :
      7 * ((b.indices q l).map v).sum ≤ (b.cost : ℝ) := by
    have h := (List.all_eq_true.mp hlegal) (a, b) hab
    change b.licensed q zeros positive = true at h
    cases b with
    | shift i =>
      simpa [DensityBound.indices, DensityBound.cost, hzmod, hvadd, v] using
        (mul_le_mul_of_nonneg_left (hstep (i : ZMod q)) (by norm_num : (0 : ℝ) ≤ 7))
    | double i =>
      simpa [DensityBound.indices, DensityBound.cost, hzmod, hvadd, v] using
        (mul_le_mul_of_nonneg_left (hd (i : ZMod q)) (by norm_num : (0 : ℝ) ≤ 7))
    | unit i =>
      have hu' := hu (i : ZMod q)
      simp only [DensityBound.indices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, hzmod, DensityBound.cost, Nat.cast_ofNat]
      change v i ≤ 1 at hu'
      linarith
    | zero i =>
      have he := hz i (by simpa [DensityBound.licensed] using h)
      simp [DensityBound.indices, DensityBound.cost, hzmod, show v i = 0 from he]
    | triple i j =>
      simp only [DensityBound.licensed, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
        beq_iff_eq] at h
      have hpos : 0 < β ((i : ZMod q) + (j : ZMod q)) := by
        simpa only [← hvadd, ← hzmod (i + j)] using (hp _ h.1)
      have hbound : β (i : ZMod q) + β (j : ZMod q) +
          β ((i : ZMod q) + (j : ZMod q)) ≤ 8 / 7 := by
        rcases h.2 with rfl | ⟨hi, hj⟩
        · by_cases hi : 0 < β (i : ZMod q)
          · exact ht _ _ hi hi hpos
          · linarith [hu ((i : ZMod q) + (i : ZMod q))]
        · exact ht _ _ (hp i hi) (hp j hj) hpos
      simp only [DensityBound.indices, DensityBound.cost, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hzmod, hvadd, v, Nat.cast_ofNat]
      linarith
  have hsum : 7 * (∑ j ∈ Finset.range q, (densityWeight q l rows j : ℝ) * v j)
      ≤ (densityCost rows : ℝ) := by
    rw [density_weight_sum hq0]
    have hs : ∀ rs : List (ℕ × DensityBound), (∀ r ∈ rs, r ∈ rows) →
        7 * (rs.map fun (a, b) => (a : ℝ) * ((b.indices q l).map v).sum).sum ≤
          (densityCost rs : ℝ) := by
      intro rs
      induction rs with
      | nil => simp [densityCost]
      | cons r rs ih =>
        intro hr
        obtain ⟨a,b⟩ := r
        have ha := mul_le_mul_of_nonneg_left (hrow a b (hr _ List.mem_cons_self))
          (Nat.cast_nonneg (α := ℝ) a)
        have ht' := ih (fun r hr' => hr r (List.mem_cons_of_mem _ hr'))
        simp only [densityCost, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul] at *
        nlinarith only [ha, ht']
    exact hs rows (fun _ h => h)
  have hlower : (∑ j ∈ Finset.range q, ((mass : ℝ) - (cosineCoefficient q j : ℝ)) * v j) ≤
      ∑ j ∈ Finset.range q, (densityWeight q l rows j : ℝ) * v j := by
    apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_right _ (hn _)
    have h := of_decide_eq_true ((List.all_eq_true.mp hcoeff) j
      (List.mem_range.mpr (Finset.mem_range.mp hj)))
    exact_mod_cast h
  have heval :
      (∑ j ∈ Finset.range q, (cosineCoefficient q j : ℝ) * v j) ≤
        -(100000 * ((2 * k : ℝ) ^ 2 / (q - 2 * k))) := by
    rw [sum_zmod_eq_range] at hf
    have hcompare : (∑ j ∈ Finset.range q, (cosineCoefficient q j : ℝ) * v j) ≤
        ∑ j ∈ Finset.range q, 100000 * (v j * Real.cos (2 * Real.pi / q * j)) := by
      apply Finset.sum_le_sum
      intro j hj
      have he := (div_le_iff₀ (by norm_num : (0 : ℝ) < 100000)).mp
        (cosineCoefficient_le (Finset.mem_range.mp hj))
      convert mul_le_mul_of_nonneg_right he (hn (j : ZMod q)) using 1
      ring
    have hcompare' := mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 100000)
    simp only [Finset.mul_sum] at hcompare'
    rw [mul_neg] at hcompare'
    have hi (j : ℕ) (hj : j ∈ Finset.range q) :
        ((j : ZMod q).val : ℝ) = (j : ℝ) := by
      rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]
    have he : (∑ j ∈ Finset.range q, 100000 * (v j * Real.cos (2 * Real.pi / q * j))) =
        ∑ j ∈ Finset.range q,
          100000 * (β (j : ZMod q) * Real.cos (2 * Real.pi / q * (j : ZMod q).val)) := by
      exact Finset.sum_congr rfl (fun j hj => by rw [hi j hj])
    rw [he] at hcompare
    exact hcompare.trans hcompare'
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hlower
  have hm' : (2 : ℝ) * k ≤ ∑ j ∈ Finset.range q, v j := (sum_zmod_eq_range β) ▸ hm
  have hmass' := mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α := ℝ) mass)
  have hqk : 2 * k ≤ q := by omega
  have hqk' : (0 : ℝ) < q - 2 * k := by linarith
  have hcost' : (densityCost rows : ℝ) * (q - 2 * k) <
      700000 * (2 * k) ^ 2 + 7 * mass * (2 * k) * (q - 2 * k) := by
    exact_mod_cast hcost
  have hcost'' : (densityCost rows : ℝ) - 7 * mass * (2 * k) <
      700000 * (2 * k) ^ 2 / (q - 2 * k) := by
    rw [lt_div_iff₀ hqk']
    linarith only [hcost']
  rw [show (700000 : ℝ) * (2 * k) ^ 2 / (q - 2 * k) =
    7 * (100000 * ((2 * k) ^ 2 / (q - 2 * k))) by ring] at hcost''
  linarith only [hlower, hmass', heval, hsum, hcost'']

-- Below order 85, only shifts larger than this bound need a separate certificate.
private def capLimit : ℕ → ℕ
  | 31 => 3
  | 37 => 4
  | 43 => 6
  | 49 => 7
  | 61 => 9
  | 67 => 10
  | 73 => 11
  | 79 => 13
  | _ => 0

private def capTest (q k L : ℕ) : Prop :=
  let A := cosApprox (1 / 2 - 1 / (q : ℚ)) - 1 / 1000000
  let B := cosApprox ((L : ℚ) / q) - 1 / 1000000
  let C := cosApprox (1 / 2 - 4 * k / (q : ℚ)) + 1 / 1000000
  0 ≤ A ∧ 0 ≤ B ∧ C < 2 * A * B * ((2 * k : ℚ) ^ 2 / (q - 2 * k))

private theorem cap_test_false {q k l L : ℕ} (hq : q = 6 * k + 1)
    (hk : 0 < k) (hl : l ≤ L) (hL : L ≤ k) (ht : capTest q k L)
    (h : 2 * Real.sin (Real.pi / q) * Real.cos (Real.pi * l / q) *
      ((2 * k : ℝ) ^ 2 / (q - 2 * k)) ≤ Real.sin (4 * k * Real.pi / q)) : False := by
  let a : ℚ := 1 / 2 - 1 / q
  let b : ℚ := (L : ℚ) / q
  let c : ℚ := 1 / 2 - 4 * k / q
  let A := cosApprox a - 1 / 1000000
  let B := cosApprox b - 1 / 1000000
  let C := cosApprox c + 1 / 1000000
  change 0 ≤ A ∧ 0 ≤ B ∧ C < 2 * A * B * ((2 * k : ℚ) ^ 2 / (q - 2 * k)) at ht
  have hq' : (q : ℚ) = 6 * k + 1 := by exact_mod_cast hq
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hkL : (L : ℚ) ≤ k := by exact_mod_cast hL
  have ha : |a| ≤ 1 := by
    dsimp only [a]
    rw [abs_le]
    constructor
    · have h' : (1 : ℚ) / q ≤ 1 := (div_le_iff₀ hq0).mpr (by linarith)
      linarith
    · linarith [show (0 : ℚ) ≤ 1 / q by positivity]
  have hb : |b| ≤ 1 := by
    dsimp only [b]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hq0]
    linarith
  have hc : |c| ≤ 1 := by
    dsimp only [c]
    rw [abs_le]
    constructor
    · have h' : (4 : ℚ) * k / q ≤ 1 := (div_le_iff₀ hq0).mpr (by linarith)
      linarith
    · linarith [show (0 : ℚ) ≤ 4 * k / q by positivity]
  have ha' := (abs_le.mp (abs_cos_sub_approx a ha)).1
  have hb' := (abs_le.mp (abs_cos_sub_approx b hb)).1
  have hc' := (abs_le.mp (abs_cos_sub_approx c hc)).2
  have hqR : (q : ℝ) = 6 * k + 1 := by exact_mod_cast hq
  have hqR0 : (0 : ℝ) < q := by exact_mod_cast hq0
  have hcosa : Real.cos (Real.pi * a) = Real.sin (Real.pi / q) := by
    rw [← Real.cos_pi_div_two_sub]
    congr 1
    dsimp only [a]
    push_cast
    ring
  have hcosc : Real.cos (Real.pi * c) = Real.sin (4 * k * Real.pi / q) := by
    rw [← Real.cos_pi_div_two_sub]
    congr 1
    dsimp only [c]
    push_cast
    ring
  have hcosb : Real.cos (Real.pi * b) = Real.cos (Real.pi * L / q) := by
    congr 1
    dsimp only [b]
    push_cast
    ring
  have hlR : (l : ℝ) ≤ L := by exact_mod_cast hl
  have hLR : (L : ℝ) ≤ k := by exact_mod_cast hL
  have hmon : Real.cos (Real.pi * L / q) ≤ Real.cos (Real.pi * l / q) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ hqR0]
      exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlR Real.pi_pos.le) hqR0.le
  have hA : (A : ℝ) ≤ Real.sin (Real.pi / q) := by
    rw [hcosa] at ha'
    dsimp only [A]
    push_cast
    norm_num
    linarith only [ha']
  have hB : (B : ℝ) ≤ Real.cos (Real.pi * l / q) := by
    refine le_trans ?_ hmon
    rw [hcosb] at hb'
    dsimp only [B]
    push_cast
    norm_num
    linarith only [hb']
  have hC : Real.sin (4 * k * Real.pi / q) ≤ (C : ℝ) := by
    rw [hcosc] at hc'
    dsimp only [C]
    push_cast
    norm_num
    linarith only [hc']
  have hA0 : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast ht.1
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast ht.2.1
  have hh : (C : ℝ) < 2 * (A : ℝ) * (B : ℝ) * ((2 * k : ℝ) ^ 2 / (q - 2 * k)) := by
    have h' := Rat.cast_lt (K := ℝ).mpr ht.2.2
    push_cast at h'
    exact h'
  have hr : (0 : ℝ) ≤ (2 * k : ℝ) ^ 2 / (q - 2 * k) :=
    div_nonneg (sq_nonneg _) (by linarith)
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hle := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hA h2) hB hB0
      (mul_nonneg h2 (hA0.trans hA))) hr
  exact (not_lt_of_ge (h.trans hC)) (hh.trans_le hle)

-- The first component weights the negative mass bound. Each row has a nonnegative
-- integer weight. The checker above verifies the support conditions, coefficient
-- domination, and strict inequality against the required Fourier coefficient.
private def densityCertificate : ℕ → ℕ → ℕ → ℕ × List (ℕ × DensityBound)
  | 7, 1, 8 => (62348, [
      (110145, .shift 3), (42301, .shift 4), (42301, .double 5), (84601, .zero 2)])
  | 7, 1, 9 => (45591, [
      (67844, .shift 4), (67844, .double 2), (135688, .zero 3)])
  | 7, 1, 10 => (45591, [
      (67844, .shift 2), (67844, .double 5), (135688, .zero 4)])
  | 7, 1, 11 => (62348, [
      (42301, .shift 2), (110145, .shift 3), (42301, .double 2), (84601, .zero 5)])
  | 7, 1, 1 => (9899999, [
      (10000000, .zero 1), (10000000, .zero 6), (3333334, .triple 0 3), (3333334, .triple 0 4),
      (3333334, .triple 0 5), (3333334, .triple 2 2), (3333334, .triple 2 3)])
  | 7, 1, 2 => (9899999, [
      (10000000, .zero 0), (10000000, .zero 6), (1666667, .triple 1 2), (3333334, .triple 1 3),
      (5000000, .triple 1 4), (1666667, .triple 2 2), (5000000, .triple 2 3)])
  | 7, 1, 3 => (160878, [
      (98531, .zero 6), (60880, .triple 0 4), (67844, .triple 1 3), (183132, .triple 2 3),
      (30687, .triple 4 4)])
  | 7, 1, 4 => (9899999, [
      (10000000, .zero 0), (10000000, .zero 1), (6666667, .triple 2 4), (3333334, .triple 3 3),
      (3333334, .triple 4 5), (3333334, .triple 5 5)])
  | 7, 1, 5 => (160878, [
      (98531, .zero 1), (60880, .triple 0 4), (53915, .triple 2 3), (98531, .triple 3 3),
      (129217, .triple 4 5)])
  | 7, 1, 6 => (135777, [
      (35779, .zero 0), (79016, .triple 2 3), (73430, .triple 3 3), (73430, .triple 4 4),
      (79016, .triple 4 5)])
  | 7, 1, 7 => (99999, [
      (53668, .shift 3), (61126, .triple 2 3), (37651, .triple 3 3), (37651, .triple 4 4),
      (61126, .triple 4 5)])
  | 13, 1, 3 => (56806, [
      (69891, .shift 4), (61768, .shift 5), (92134, .shift 6), (61768, .shift 7),
      (47514, .shift 8), (44753, .shift 9), (22377, .double 4), (44753, .zero 3)])
  | 13, 1, 10 => (56806, [
      (44753, .shift 3), (47514, .shift 4), (61768, .shift 5), (92134, .shift 6),
      (61768, .shift 7), (69891, .shift 8), (22377, .double 9), (44753, .zero 10)])
  | 13, 1, 0 => (56806, [
      (16705, .shift 3), (75562, .shift 4), (153901, .shift 6), (75562, .shift 8),
      (16705, .shift 9), (28048, .triple 5 5), (28048, .triple 8 8)])
  | 13, 2, 3 => (56806, [
      (57255, .shift 4), (74270, .shift 5), (96646, .shift 6), (79632, .shift 7),
      (35012, .double 4), (44753, .double 5), (12636, .double 9), (44753, .zero 3)])
  | 13, 2, 10 => (56806, [
      (44753, .shift 3), (57255, .shift 4), (74270, .shift 5), (96646, .shift 6),
      (79632, .shift 7), (35012, .double 4), (12636, .double 9), (44753, .zero 10)])
  | 13, 2, 0 => (56806, [
      (92267, .shift 4), (55140, .shift 5), (55140, .shift 6), (92267, .shift 7),
      (6494, .double 3), (6494, .double 10), (38259, .triple 5 5), (38259, .triple 8 8)])
  | 19, 1, 14 => (54694, [
      (30146, .shift 4), (32807, .shift 5), (62057, .shift 6), (59036, .shift 7),
      (83607, .shift 8), (69725, .shift 9), (83607, .shift 10), (28890, .shift 11),
      (93534, .shift 12), (1331, .double 13), (30146, .double 15), (62953, .zero 14)])
  | 19, 1, 0 => (54694, [
      (62953, .shift 5), (1741, .shift 6), (112496, .shift 8), (40835, .shift 9),
      (112496, .shift 10), (92253, .shift 12), (2612, .shift 13), (30146, .double 4),
      (30171, .double 6), (30146, .double 15), (60342, .triple 7 7)])
  | 19, 2, 14 => (54694, [
      (47016, .shift 5), (94864, .shift 6), (75407, .shift 7), (17632, .shift 8),
      (77924, .shift 9), (121093, .shift 10), (64718, .shift 11), (30146, .shift 13),
      (30146, .double 4), (14607, .double 5), (1331, .double 12), (62953, .zero 14)])
  | 19, 2, 0 => (54694, [
      (94864, .shift 6), (49111, .shift 7), (17632, .shift 8), (77924, .shift 9),
      (97585, .shift 10), (64718, .shift 11), (30146, .shift 13), (30146, .double 4),
      (38115, .double 5), (24839, .double 12), (26297, .double 14), (36657, .triple 7 7)])
  | 19, 3, 14 => (54694, [
      (30146, .shift 4), (14572, .shift 5), (94864, .shift 6), (75372, .shift 7),
      (128071, .shift 8), (58467, .shift 9), (77959, .shift 10), (15575, .shift 12),
      (48382, .double 12), (16905, .double 13), (14572, .double 15), (62953, .zero 14)])
  | 19, 3, 0 => (54694, [
      (1742, .shift 5), (64259, .shift 6), (110755, .shift 8), (89073, .shift 9),
      (94864, .shift 10), (1742, .shift 11), (30146, .double 4), (58467, .double 5),
      (30606, .double 6), (2745, .double 12), (30146, .double 15), (61212, .triple 7 7)])
  | 31, 4, 0 => (47675, [
      (9043, .shift 6), (32533, .shift 7), (50790, .shift 8), (70790, .shift 9),
      (82672, .shift 10), (76353, .shift 11), (68859, .shift 12), (64320, .shift 13),
      (60418, .shift 14), (70810, .shift 15), (76353, .shift 16), (78770, .shift 17),
      (72741, .shift 18), (52741, .shift 19), (32533, .shift 20), (12945, .shift 21),
      (3902, .double 6), (1951, .double 8), (1951, .double 9)])
  | 31, 5, 0 => (35811, [
      (659, .shift 6), (40877, .shift 8), (60877, .shift 9), (59605, .shift 10),
      (55448, .shift 11), (111265, .shift 12), (82369, .shift 13), (70349, .shift 14),
      (75695, .shift 15), (79851, .shift 16), (19962, .shift 17), (40877, .shift 18),
      (20669, .shift 19), (1081, .shift 20), (423, .double 6), (20247, .double 10),
      (40916, .double 11), (20669, .double 19)])
  | 37, 5, 0 => (52430, [
      (13496, .shift 7), (31363, .shift 8), (46537, .shift 9), (65132, .shift 10),
      (81713, .shift 11), (79054, .shift 12), (77279, .shift 13), (76440, .shift 14),
      (70150, .shift 15), (61840, .shift 16), (70150, .shift 17), (74791, .shift 18),
      (75630, .shift 19), (79054, .shift 20), (81713, .shift 21), (65132, .shift 22),
      (48186, .shift 23), (31363, .shift 24), (15145, .shift 25), (1649, .double 7),
      (4901, .double 12), (1649, .double 23), (3252, .double 25)])
  | 37, 6, 0 => (45960, [
      (8306, .shift 7), (7796, .shift 8), (41716, .shift 9), (58662, .shift 10),
      (49471, .shift 11), (65579, .shift 12), (54619, .shift 13), (109991, .shift 14),
      (78421, .shift 15), (61324, .shift 16), (93263, .shift 17), (80022, .shift 18),
      (90981, .shift 19), (32744, .shift 20), (58662, .shift 21), (41716, .shift 22),
      (24893, .shift 23), (370, .double 7), (17097, .double 8), (25772, .double 11),
      (25403, .double 12), (42500, .double 13), (8675, .double 15)])
  | 43, 7, 0 => (39826, [
      (28889, .shift 10), (28946, .shift 11), (57990, .shift 12), (57266, .shift 13),
      (63908, .shift 14), (61836, .shift 15), (108518, .shift 16), (75238, .shift 17),
      (83553, .shift 18), (75238, .shift 19), (80168, .shift 20), (75653, .shift 21),
      (77725, .shift 22), (28916, .shift 23), (57990, .shift 24), (43479, .shift 25),
      (28889, .shift 26), (14533, .shift 27), (716, .shift 28), (716, .double 8),
      (14533, .double 9), (14849, .double 13), (21644, .double 14), (28350, .double 15),
      (14533, .double 27), (7827, .double 29), (14849, .double 30)])
  | 49, 8, 0 => (44374, [
      (2564, .shift 10), (28416, .shift 11), (41170, .shift 12), (47458, .shift 13),
      (59789, .shift 14), (46849, .shift 15), (68554, .shift 16), (53541, .shift 17),
      (105146, .shift 18), (72653, .shift 19), (73655, .shift 20), (87014, .shift 21),
      (79492, .shift 22), (95683, .shift 23), (75616, .shift 24), (90629, .shift 25),
      (30866, .shift 26), (66628, .shift 27), (53978, .shift 28), (41170, .shift 29),
      (8965, .shift 30), (15923, .shift 31), (3897, .shift 32), (3897, .double 9),
      (13359, .double 10), (6520, .double 13), (6839, .double 14), (32063, .double 15),
      (22075, .double 16), (48046, .double 17), (19451, .double 19)])
  | 61, 10, 0 => (45645, [
      (12792, .shift 12), (22678, .shift 13), (450, .shift 14), (34478, .shift 15),
      (22313, .shift 16), (47966, .shift 17), (73595, .shift 18), (33726, .shift 19),
      (69971, .shift 20), (77171, .shift 21), (30085, .shift 22), (68754, .shift 23),
      (123609, .shift 24), (95546, .shift 25), (112782, .shift 26), (91252, .shift 27),
      (36398, .shift 28), (96914, .shift 29), (75543, .shift 30), (68344, .shift 31),
      (83319, .shift 32), (73595, .shift 33), (39549, .shift 35), (17242, .shift 36),
      (32807, .shift 37), (22678, .shift 38), (12792, .shift 39), (3255, .shift 40),
      (3255, .double 11), (32357, .double 14), (31051, .double 16), (15609, .double 17),
      (49593, .double 19), (22673, .double 20), (63575, .double 22), (25830, .double 23),
      (8594, .double 38), (24301, .double 41), (13815, .double 45)])
  | 67, 11, 0 => (43086, [
      (17582, .shift 14), (26749, .shift 15), (26159, .shift 16), (27205, .shift 17),
      (45297, .shift 18), (45142, .shift 19), (73095, .shift 20), (53770, .shift 21),
      (67466, .shift 22), (48645, .shift 23), (95709, .shift 24), (77156, .shift 25),
      (83966, .shift 26), (79532, .shift 27), (102872, .shift 28), (89017, .shift 29),
      (92606, .shift 30), (67256, .shift 31), (78429, .shift 32), (75511, .shift 33),
      (76106, .shift 34), (46390, .shift 35), (53710, .shift 36), (53782, .shift 37),
      (54782, .shift 38), (27205, .shift 39), (36059, .shift 40), (26749, .shift 41),
      (17582, .shift 42), (8640, .shift 43), (8640, .double 13), (9900, .double 16),
      (18226, .double 17), (9485, .double 18), (28126, .double 21), (22889, .double 22),
      (35506, .double 23), (10249, .double 24), (18226, .double 25), (18889, .double 43),
      (14249, .double 45), (19385, .double 47)])
  | 73, 12, 0 => (43665, [
      (7896, .shift 14), (16056, .shift 15), (7229, .shift 16), (32927, .shift 17),
      (15840, .shift 18), (45762, .shift 19), (54893, .shift 20), (45506, .shift 21),
      (48942, .shift 22), (66805, .shift 23), (55255, .shift 24), (75481, .shift 25),
      (55059, .shift 26), (65974, .shift 27), (110847, .shift 28), (77587, .shift 29),
      (112580, .shift 30), (86906, .shift 31), (64174, .shift 32), (93656, .shift 33),
      (92417, .shift 34), (76028, .shift 35), (62644, .shift 36), (68092, .shift 37),
      (83420, .shift 38), (75385, .shift 39), (24537, .shift 40), (58671, .shift 41),
      (20088, .shift 42), (41514, .shift 43), (32927, .shift 44), (24420, .shift 45),
      (3026, .shift 46), (7896, .shift 47), (17191, .double 16), (25674, .double 18),
      (4354, .double 19), (3778, .double 20), (26443, .double 22), (16615, .double 23),
      (35906, .double 24), (42578, .double 26), (30028, .double 27), (13030, .double 29),
      (21609, .double 47), (23069, .double 49)])
  | _, _, _ => (0, [])

local macro "verify_density" h:term : tactic =>
  `(tactic|
    first
    | (intro i hi
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
       repeat' first | subst i | rcases hi with hi | hi
       all_goals first | assumption | exact le_antisymm (not_lt.mp (by assumption)) ($h _))
    | decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
-- The finite case split checks exact rational inequalities for each certificate.
private theorem small_order_contradiction (q k l : ℕ) [NeZero q]
    (hq : q = 6 * k + 1) (hq85 : q < 85) (hq5 : ¬ 5 ∣ q) (hl₀ : 1 ≤ l) (hl : l ≤ k)
    (β : ZMod q → ℝ) (hn : ∀ j, 0 ≤ β j) (hu : ∀ j, β j ≤ 1)
    (hm : (2 : ℝ) * k < ∑ j, β j)
    (hs : ∀ i j, 0 < β i → β j + β (j + i) ≤ 1)
    (ht : ∀ i j, 0 < β i → 0 < β j → 0 < β (i + j) → β i + β j + β (i + j) ≤ 8 / 7)
    (ho : ∃ j, (j.val ≤ k ∨ 5 * k < j.val) ∧ 0 < β j)
    (hstep : ∀ j, β j + β (j + (l : ZMod q)) ≤ 1)
    (hf : (∑ j, β j * Real.cos (2 * Real.pi / q * j.val)) ≤
      -((2 * k : ℝ) ^ 2 / (q - 2 * k))) : False := by
  have hd (j : ZMod q) : β j + β (j + j) ≤ 1 := by
    by_cases h : 0 < β j
    · exact hs j j h
    · linarith [hu (j + j)]
  have hcert (tag : ℕ) (zs ps : List ℕ)
      (hz : ∀ i ∈ zs, β (i : ZMod q) = 0) (hp : ∀ i ∈ ps, 0 < β (i : ZMod q))
      (hlegal : (densityCertificate q l tag).2.all
        (fun r => r.2.licensed q zs ps) = true)
      (hcoeff : (List.range q).all (fun j =>
        decide (((densityCertificate q l tag).1 : ℤ) - cosineCoefficient q j ≤
          densityWeight q l (densityCertificate q l tag).2 j)) = true)
      (hcost : densityCost (densityCertificate q l tag).2 * (q - 2 * k) <
        700000 * (2 * k) ^ 2 + 7 * (densityCertificate q l tag).1 * (2 * k) * (q - 2 * k)) :
      False :=
    density_certificate_contradiction hq β hn hu hm.le hstep hd ht hf zs ps hz hp _ _
      hlegal hcoeff hcost
  clear hd
  have hk : 0 < k := by omega
  have hk13 : k ≤ 13 := by omega
  by_cases hlim : l ≤ capLimit q
  · apply cap_test_false hq hk hlim _ _ (cosine_necessary hq hk hl β hn hm.le hstep hf)
    all_goals
      subst q
      interval_cases k <;> first
        | (simp only [capLimit] at hlim; omega)
        | (unfold capTest; decide +kernel)
        | decide +kernel
  subst q
  interval_cases k
  · have he : l = 1 := by omega
    subst l
    have outer : 0 < β 0 ∨ 0 < β 1 ∨ 0 < β 6 := by
      obtain ⟨u, hu', hpos⟩ := ho
      have hv := ZMod.val_lt u
      have hvals : u.val = 0 ∨ u.val = 1 ∨ u.val = 6 := by omega
      have he := ZMod.natCast_zmod_val u
      rcases hvals with h | h | h <;> rw [h] at he <;> subst u
      · exact Or.inl hpos
      · exact Or.inr (Or.inl hpos)
      · exact Or.inr (Or.inr hpos)
    by_cases p2 : 0 < β 2
    · by_cases p3 : 0 < β 3
      · by_cases p4 : 0 < β 4
        · by_cases p5 : 0 < β 5
          · by_cases p0 : 0 < β 0 <;> by_cases p1 : 0 < β 1 <;> by_cases p6 : 0 < β 6
            · apply hcert 7 [] [0, 1, 2, 3, 4, 5, 6] <;> verify_density hn
            · apply hcert 3 [6] [0, 1, 2, 3, 4, 5] <;> verify_density hn
            · apply hcert 5 [1] [0, 2, 3, 4, 5, 6] <;> verify_density hn
            · apply hcert 1 [1, 6] [0, 2, 3, 4, 5] <;> verify_density hn
            · apply hcert 6 [0] [1, 2, 3, 4, 5, 6] <;> verify_density hn
            · apply hcert 2 [0, 6] [1, 2, 3, 4, 5] <;> verify_density hn
            · apply hcert 4 [0, 1] [2, 3, 4, 5, 6] <;> verify_density hn
            · exact outer.elim p0 (fun h => h.elim p1 p6)
          · apply hcert 11 [5] [] <;> verify_density hn
        · apply hcert 10 [4] [] <;> verify_density hn
      · apply hcert 9 [3] [] <;> verify_density hn
    · apply hcert 8 [2] [] <;> verify_density hn
  · interval_cases l <;>
      (by_cases p3 : 0 < β 3
       · by_cases p10 : 0 < β 10
         · apply hcert 0 [] [3, 10] <;> verify_density hn
         · apply hcert 10 [10] [] <;> verify_density hn
       · apply hcert 3 [3] [] <;> verify_density hn)
  · interval_cases l <;>
      (by_cases p14 : 0 < β 14
       · apply hcert 0 [] [14] <;> verify_density hn
       · apply hcert 14 [14] [] <;> verify_density hn)
  all_goals
    first
    | (exfalso; exact hq5 (by decide))
    | (simp [capLimit] at hlim
       interval_cases l <;> (apply hcert 0 [] [] <;> verify_density hn))

private theorem typeThree_upper {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : ∀ p : ℕ, p.Prime → p % 3 = 2 → ¬ p ∣ Fintype.card G)
    (h3 : ¬ 3 ∣ Fintype.card G) :
    (largestSumFreeCard (Set.univ : Set G) : ℚ) ≤
      Fintype.card G * (1 / 3 - 1 / (3 * AddMonoid.exponent G)) := by
  classical
  apply largest_le_of_bound
  intro S hS
  by_contra! hlarge
  let m := AddMonoid.exponent G
  have hm : 0 < m := Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite
  have hmℚ : (0 : ℚ) < m := by exact_mod_cast hm
  have hb : (0 : ℚ) ≤ 1 / 3 - 1 / (3 * m) := by
    have h : (1 : ℚ) ≤ m := by exact_mod_cast hm
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hSn : S.Nonempty := Finset.card_pos.mp (by
    have hh : (0 : ℚ) < S.card := (mul_nonneg (Nat.cast_nonneg _) hb).trans_lt hlarge
    exact_mod_cast hh)
  have hSlt : S.card < Fintype.card G := by
    have hF : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun he => hS 0 (by simp [he]) 0 (by simp [he]) (by simp [he])⟩
    simpa using Finset.card_lt_card hF
  obtain ⟨χ, hχ⟩ := exists_character_of_sumFree hS hSn hSlt
  obtain ⟨q, hq0, f, hqd, hf, hφ⟩ := cyclic_character χ
  have hq : 0 < q := Nat.pos_of_ne_zero hq0.ne
  have hqle := Nat.le_of_dvd hm hqd
  have hqG := hqd.trans (AddGroup.exponent_dvd_card (G := G))
  have hqmod := divisor_mod_six hqG hG h3
  let k := q / 6
  have hqk : q = 6 * k + 1 := by omega
  let H := Nat.card f.ker
  have hH : (0 : ℝ) < H := by exact_mod_cast (Nat.card_pos (α := f.ker))
  have hqℝ : (0 : ℝ) < q := by exact_mod_cast hq
  have hmℝ : (0 : ℝ) < m := by exact_mod_cast hm
  have hqkℝ : (q : ℝ) = 6 * k + 1 := by exact_mod_cast hqk
  have hqleℝ : (q : ℝ) ≤ m := by exact_mod_cast hqle
  have hcard : Fintype.card G = H * q := by
    simpa [H, Nat.card_eq_fintype_card, ZMod.card] using
      card_cyclic_preimage f hf (Set.univ : Set (ZMod q))
  have hcardℝ : (Fintype.card G : ℝ) = H * q := by exact_mod_cast hcard
  let T (j : ZMod q) := S.filter (fun x => f x = j)
  let β (j : ZMod q) : ℝ := (T j).card / H
  have hsum : ∑ j, β j = S.card / (H : ℝ) := by
    dsimp only [β]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have ht := Finset.card_eq_sum_card_fiberwise (f := f) (s := S)
      (fun _ _ => Finset.mem_univ _)
    change S.card = ∑ j : ZMod q, (T j).card at ht
    rw [← ht]
  have hsumχ : (∑ x ∈ S, χ x).re =
      H * ∑ j, β j * Real.cos (2 * Real.pi / q * j.val) := by
    rw [Complex.re_sum]
    simp_rw [hφ]
    rw [← Finset.sum_fiberwise' S f (fun j => Real.cos (2 * Real.pi * j.val / q)),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (∑ _ ∈ T j, Real.cos (2 * Real.pi * j.val / q)) =
      (H : ℝ) * (β j * Real.cos (2 * Real.pi / q * j.val))
    simp only [Finset.sum_const, nsmul_eq_mul, β]
    have he : 2 * Real.pi * j.val / q = 2 * Real.pi / q * j.val := by ring
    rw [he, ← mul_assoc, mul_comm (H : ℝ), div_mul_cancel₀ _ hH.ne']
  rw [hsumχ, hcardℝ, neg_div] at hχ
  have hSnℝ : (0 : ℝ) < S.card := by exact_mod_cast hSn.card_pos
  have hSltℝ : (S.card : ℝ) < H * q := by
    rw [← hcardℝ]
    exact_mod_cast hSlt
  have hk : 0 < k := by
    by_contra! h
    have he : q = 1 := by omega
    have hv (j : ZMod q) : j.val = 0 := by have := ZMod.val_lt j; omega
    simp only [hv, Nat.cast_zero, mul_zero, Real.cos_zero, mul_one, hsum] at hχ
    have hn := mul_pos hH (div_pos hSnℝ hH)
    have hp : 0 < (S.card : ℝ) ^ 2 / ((H : ℝ) * q - S.card) :=
      div_pos (sq_pos_of_pos hSnℝ) (sub_pos.mpr hSltℝ)
    linarith only [hn, hp, hχ]
  have hlargeℝ : (Fintype.card G : ℝ) * (1 / 3 - 1 / (3 * m)) < S.card := by
    change (Fintype.card G : ℚ) * (1 / 3 - 1 / (3 * m)) < S.card at hlarge
    have h := Rat.cast_lt (K := ℝ).mpr hlarge
    push_cast at h
    norm_num at h ⊢
    exact h
  have hmono : (1 : ℝ) / (3 * m) ≤ 1 / (3 * q) := by
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hmass : (2 : ℝ) * k < ∑ j, β j := by
    have he : (q : ℝ) * (1 / 3 - 1 / (3 * q)) = 2 * k := by
      field_simp
      linarith
    rw [hsum, lt_div_iff₀ hH, ← he, mul_right_comm, mul_comm (q : ℝ), ← hcardℝ]
    exact (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans_lt hlargeℝ
  have hmass' : (2 : ℝ) * k * H < S.card := by
    rwa [hsum, lt_div_iff₀ hH] at hmass
  have hkℝ : (0 : ℝ) < k := by exact_mod_cast hk
  have hFourier : (∑ j, β j * Real.cos (2 * Real.pi / q * j.val)) ≤
      -((2 * k : ℝ) ^ 2 / (q - 2 * k)) := by
    have he : (0 : ℝ) < H * q - S.card := sub_pos.mpr hSltℝ
    have hd : (0 : ℝ) < (q : ℝ) - 2 * k := by linarith
    have hle : ((2 * k : ℝ) ^ 2 / (q - 2 * k)) * H ≤
        (S.card : ℝ) ^ 2 / (H * q - S.card) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hd he]
      have ha := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hkℝ) hH
      have hp := mul_le_mul_of_nonneg_right hmass'.le (add_nonneg ha.le hSnℝ.le)
      have hc := mul_le_mul_of_nonneg_right hmass'.le (mul_nonneg (sq_nonneg (2 * (k : ℝ))) hH.le)
      have hd' := mul_le_mul_of_nonneg_right (show (2 * k * H : ℝ) ^ 2 ≤ S.card ^ 2
        by nlinarith only [hp]) hd.le
      nlinarith only [hc, hd']
    have hχ' := hχ.trans (neg_le_neg hle)
    apply le_of_mul_le_mul_left _ hH
    simpa only [mul_comm (H : ℝ), neg_mul] using hχ'
  have hn (j : ZMod q) : 0 ≤ β j :=
    div_nonneg (Nat.cast_nonneg _) hH.le
  have hu (j : ZMod q) : β j ≤ 1 := by
    dsimp only [β]
    rw [div_le_iff₀ hH, one_mul]
    exact_mod_cast card_fiberwise_le f hf S j
  have hpos (j : ZMod q) : 0 < β j ↔ (T j).Nonempty := by
    dsimp only [β]
    rw [div_pos_iff_of_pos_right hH, Nat.cast_pos, Finset.card_pos]
  have hshift (i j : ZMod q) (hi : 0 < β i) : β j + β (j + i) ≤ 1 := by
    simp only [β, ← add_div, div_le_iff₀ hH, one_mul, ← Nat.cast_add]
    exact_mod_cast card_fiberwise_shift f hf hS i j ((hpos i).mp hi)
  have htriple (i j : ZMod q) (hi : 0 < β i) (hj : 0 < β j)
      (hij : 0 < β (i + j)) : β i + β j + β (i + j) ≤ 8 / 7 := by
    simp only [β, ← add_div, div_le_div_iff₀ hH (by norm_num : (0 : ℝ) < 7), ← Nat.cast_add]
    exact_mod_cast (by
      rw [mul_comm _ 7]
      exact card_fiberwise_triple f hf hG h3 hS i j
        ((hpos i).mp hi) ((hpos j).mp hj) ((hpos _).mp hij) :
      ((T i).card + (T j).card + (T (i + j)).card) * 7 ≤ 8 * H)
  have hdouble (j : ZMod q) : β j + β (j + j) ≤ 1 := by
    by_cases hj : 0 < β j
    · exact hshift j j hj
    · have h := hu (j + j)
      linarith
  have houter : ∃ j, (j.val ≤ k ∨ 5 * k < j.val) ∧ 0 < β j := by
    by_contra! h
    exact (not_lt_of_ge (profile_middle_bound hqk β
      (fun j hj => le_antisymm (h j hj) (hn j)) hdouble)) hmass
  obtain ⟨l, hl₀, hl, hstep⟩ : ∃ l : ℕ, 1 ≤ l ∧ l ≤ k ∧
      ∀ j, β j + β (j + (l : ZMod q)) ≤ 1 := by
    obtain ⟨u, hu', hβu⟩ := houter
    by_cases hz : u = 0
    · refine ⟨1, le_rfl, by omega, fun j => ?_⟩
      have h (x : ZMod q) := hshift u x hβu
      simp only [hz, add_zero] at h
      linarith only [h j, h (j + (1 : ℕ))]
    · have hu₀ : 0 < u.val := Nat.pos_of_ne_zero fun h => hz ((ZMod.val_eq_zero u).mp h)
      rcases hu' with hu' | hu'
      · refine ⟨u.val, hu₀, hu', fun j => ?_⟩
        rw [ZMod.natCast_zmod_val]
        exact hshift u j hβu
      · have hv := ZMod.val_lt u
        refine ⟨q - u.val, by omega, by omega, fun j => ?_⟩
        have h := hshift u (j + ((q - u.val : ℕ) : ZMod q)) hβu
        have he : j + ((q - u.val : ℕ) : ZMod q) + u = j := by
          rw [Nat.cast_sub hv.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
          abel
        rw [he] at h
        linarith
  by_cases hq85 : 85 ≤ q
  · exact large_cosine_contradiction hqk hq85 hl β hn hmass.le hstep hFourier
  · exact small_order_contradiction q k l hqk (by omega)
      (fun h => hG 5 (by decide) rfl (h.trans hqG)) hl₀ hl β hn hu hmass hshift htriple houter
      hstep hFourier

end largestSumFreeCard_univ_eq

/-- **Diananda–Yap and Green–Ruzsa theorem.** Let $G$ be a finite abelian group of order $n$, and
let $\mu(G)$ be the largest size of a sum-free subset of $G$. If $G$ is of type $\mathrm{I}(p)$
for a natural number $p$, then $\mu(G) = n\left(\frac{1}{3} + \frac{1}{3p}\right)$. If no prime
$q \equiv 2 \pmod 3$ divides $n$ and $3 \mid n$ (type $\mathrm{II}$), then $\mu(G) = n/3$. If no
prime $q \equiv 2 \pmod 3$ divides $n$ and $3 \nmid n$ (type $\mathrm{III}$), then
$\mu(G) = n\left(\frac{1}{3} - \frac{1}{3m}\right)$, where $m$ is the exponent of $G$.

The paper quotes this result from Diananda–Yap and Green–Ruzsa.

Source: Nathanaël Hassler and Andrew Treglown, *Notes on Sum-Free Sets in Abelian Groups*,
INTEGERS 26 (2026), Article A97, Theorem 1 (`integers-2026-A97-thm-1`), with Definition 1. -/
public theorem largestSumFreeCard_univ_eq {G : Type*} [AddCommGroup G] [Fintype G] :
    (∀ p, IsTypeOneGroup G p →
      (largestSumFreeCard (Set.univ : Set G) : ℚ) = Fintype.card G * (1 / 3 + 1 / (3 * p))) ∧
    ((∀ q : ℕ, q.Prime → q % 3 = 2 → ¬ q ∣ Fintype.card G) → 3 ∣ Fintype.card G →
      (largestSumFreeCard (Set.univ : Set G) : ℚ) = Fintype.card G / 3) ∧
    ((∀ q : ℕ, q.Prime → q % 3 = 2 → ¬ q ∣ Fintype.card G) → ¬ 3 ∣ Fintype.card G →
      (largestSumFreeCard (Set.univ : Set G) : ℚ) =
        Fintype.card G * (1 / 3 - 1 / (3 * AddMonoid.exponent G)))
    := by
  refine ⟨fun p hp => largestSumFreeCard_univ_eq.typeOne_eq hp,
    largestSumFreeCard_univ_eq.typeTwo_eq, fun hG h3 => ?_⟩
  exact le_antisymm
    (largestSumFreeCard_univ_eq.typeThree_upper hG h3)
    (largestSumFreeCard_univ_eq.typeThree_lower hG h3)

end MetaMathlibExt
