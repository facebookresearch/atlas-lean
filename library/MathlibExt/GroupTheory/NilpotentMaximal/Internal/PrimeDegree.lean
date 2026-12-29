/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.CharacterOrder
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
import MathlibExt.RepresentationTheory.CharacterInvEqConj
import Mathlib.Data.Nat.Factors
import Mathlib.GroupTheory.Sylow
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Primality of the degree under the Steinberg character hypotheses
-/

namespace NilpotentMaximal.Internal

/-! ## The odd-order elements -/

open Finset BurnsidePaqb

namespace DihedralOrder

variable {G : Type} [Group G] [Fintype G] {r s : G} {h : ℕ}

/- The indicator function of the nontrivial elements conjugate to a power of `r`. -/
noncomputable def ind (r : G) (h : ℕ) (g : G) : ℂ :=
  (2 * h : ℂ)⁻¹ * ∑ j ∈ range h, Psi r h j g

lemma ind_zpow (H : Setup r s h) {i : ℤ} (hi : ¬ (h : ℤ) ∣ i) : ind r h (r ^ i) = 1 := by
  have hh := H.pos
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  unfold ind
  simp only [Psi_zpow H]
  have h1 : ∑ j ∈ range h, theta h j i = 2 * h := by
    rw [sum_congr rfl fun (j : ℕ) _ ↦ theta_comm h (j : ℤ) i]
    exact sum_theta hh i hi
  rw [h1]
  field_simp

lemma ind_one (H : Setup r s h) : ind r h (1 : G) = 0 := by
  unfold ind
  have h1 : ∀ j ∈ range h, Psi r h j (1 : G) = 0 := by
    intro j _
    have := Psi_zpow H j 0
    rwa [zpow_zero, theta_zero] at this
  rw [sum_congr rfl h1, sum_const_zero, mul_zero]

lemma ind_isClassFun (r : G) (h : ℕ) : IsClassFun G (ind r h) := by
  intro g x
  unfold ind
  congr 1
  exact sum_congr rfl fun j _ ↦ Psi_isClassFun r h j g x

lemma ind_of_conj (H : Setup r s h) {g : G} (hg : g ≠ 1) {u : G}
    (hu : u * g * u⁻¹ ∈ Subgroup.zpowers r) : ind r h g = 1 := by
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hu
  have h1 := ind_isClassFun r h g u
  rw [← h1, ← hi]
  refine ind_zpow H fun hd ↦ hg ?_
  have h2 : r ^ i = 1 := by
    have := (H.zpow_eq_iff i 0).mpr (by simpa using hd)
    simpa using this
  rw [h2] at hi
  have : g = u⁻¹ * (u * g * u⁻¹) * u := by group
  rw [this, ← hi]; group

lemma ind_of_not_conj {g : G} (hu : ∀ u : G, u * g * u⁻¹ ∉ Subgroup.zpowers r) :
    ind r h g = 0 := by
  unfold ind Psi
  have h1 : ∀ j ∈ range h, (2 * h : ℂ)⁻¹ * ∑ u : G, Theta r h j (u * g * u⁻¹) = 0 := by
    intro j _
    rw [sum_congr rfl fun u _ ↦ Theta_of_notMem j (hu u), sum_const_zero, mul_zero]
  rw [sum_congr rfl h1, sum_const_zero, mul_zero]

lemma sum_ind_mul (H : Setup r s h) {F : G → ℂ} (hF : IsClassFun G F) :
    ∑ g, ind r h g * F g =
      (Nat.card G : ℂ) * (2 * h : ℂ)⁻¹ * ∑ i ∈ (range h).erase 0, F (r ^ i) := by
  have hh := H.pos
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h1 : ∑ g, ind r h g * F g = (2 * h : ℂ)⁻¹ * ∑ j ∈ range h, ∑ g, Psi r h j g * F g := by
    unfold ind
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [mul_assoc, sum_mul]
  rw [h1, sum_congr rfl fun (j : ℕ) _ ↦ sum_Psi_mul r h (j : ℤ) hF, ← mul_sum, sum_comm]
  have h2 : ∀ i ∈ range h, ∑ j ∈ range h, theta h j i * F (r ^ i) =
      if i = 0 then 0 else 2 * h * F (r ^ i) := by
    intro i hi
    rw [← sum_mul]
    by_cases hi0 : i = 0
    · subst hi0
      simp [theta_zero]
    · have hnd : ¬ (h : ℤ) ∣ (i : ℤ) := by
        intro hd
        have := Int.le_of_dvd (by omega) hd
        have := mem_range.mp hi
        omega
      rw [sum_congr rfl fun (j : ℕ) _ ↦ theta_comm h (j : ℤ) i, sum_theta hh _ hnd,
        ite_eq_right_iff.mpr fun h ↦ absurd h hi0]
  rw [sum_congr rfl h2, ← add_sum_erase _ _ (mem_range.mpr hh)]
  have h3 : ∑ i ∈ (range h).erase 0, (if i = 0 then 0 else 2 * h * F (r ^ i)) =
      2 * h * ∑ i ∈ (range h).erase 0, F (r ^ i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp hi).1
  rw [h3]
  simp only [ite_true, zero_add]
  field_simp

omit [Fintype G] in
/- An element without conjugates among the powers of `r` has odd order. -/
lemma Setup.odd_orderOf [Finite G] (H : Setup r s h) {g : G}
    (hu : ∀ u : G, u * g * u⁻¹ ∉ Subgroup.zpowers r) : Odd (orderOf g) := by
  by_contra hcon
  rw [Nat.not_odd_iff_even] at hcon
  obtain ⟨m, hm⟩ := hcon
  have hpos := orderOf_pos g
  have ht1 : g ^ m * g ^ m = 1 := by rw [← pow_add, ← hm, pow_orderOf_eq_one]
  have ht2 : g ^ m ≠ 1 := by
    intro h1
    have := orderOf_le_of_pow_eq_one (by omega) h1
    omega
  obtain ⟨u, hu'⟩ := isConj_iff.mp (H.involution _ ht1 ht2).symm
  have hcent : u * g * u⁻¹ ∈ Subgroup.centralizer {zz r h} := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    change r ^ (h / 2) * _ = _ * r ^ (h / 2)
    rw [← hu']
    have : g ^ m * g = g * g ^ m := by rw [← pow_succ, pow_succ']
    calc u * g ^ m * u⁻¹ * (u * g * u⁻¹) = u * (g ^ m * g) * u⁻¹ := by group
      _ = u * (g * g ^ m) * u⁻¹ := by rw [this]
      _ = _ := by group
  rcases (H.mem_centralizer _).mp hcent with h1 | h1
  · rw [one_mul] at h1
    exact hu u h1
  · obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp h1
    have hv : u * g * u⁻¹ = s * r ^ a := by rw [ha, ← mul_assoc, H.sq, one_mul]
    obtain ⟨e1, e2⟩ := H.reflection a
    obtain ⟨v, hv'⟩ := isConj_iff.mp (H.involution _ e1 e2).symm
    apply hu (v * u)
    have : v * u * g * (v * u)⁻¹ = v * (u * g * u⁻¹) * v⁻¹ := by group
    rw [this, hv, hv']
    exact Subgroup.npow_mem_zpowers r _

omit [Fintype G] in
/- An element with a conjugate among the powers of `r` has order dividing `h`. -/
lemma Setup.orderOf_dvd (H : Setup r s h) {g u : G} (hu : u * g * u⁻¹ ∈ Subgroup.zpowers r) :
    orderOf g ∣ h := by
  have h1 : orderOf (u * g * u⁻¹) = orderOf g := by
    have := orderOf_injective (MulAut.conj u).toMonoidHom (MulAut.conj u).injective g
    simpa using this
  rw [← h1, ← H.order, ← Nat.card_zpowers r]
  exact Subgroup.orderOf_dvd_natCard _ hu

open Classical in
/- The nontrivial elements of odd order. -/
noncomputable def oddSet (G : Type) [Group G] [Fintype G] : Finset G :=
  univ.filter fun g ↦ g ≠ 1 ∧ Odd (orderOf g)

lemma mem_oddSet {g : G} : g ∈ oddSet G ↔ g ≠ 1 ∧ Odd (orderOf g) := by
  classical
  simp [oddSet]

/- Sums of class functions, split according to the parity of the order. -/
lemma sum_split (H : Setup r s h) {k : ℕ} (hk : h = 2 ^ k) {F : G → ℂ} (hF : IsClassFun G F) :
    ∑ g, F g = F 1 + (Nat.card G : ℂ) * (2 * h : ℂ)⁻¹ * ∑ i ∈ (range h).erase 0, F (r ^ i) +
      ∑ g ∈ oddSet G, F g := by
  classical
  rw [← sum_ind_mul H hF]
  have h1 : ∀ g : G, F g = (if g = 1 then F 1 else 0) + ind r h g * F g +
      (if g ∈ oddSet G then F g else 0) := by
    intro g
    by_cases hg : g = 1
    · subst hg
      have : (1 : G) ∉ oddSet G := fun hcon ↦ (mem_oddSet.mp hcon).1 rfl
      rw [ind_one H]
      simp [this]
    · by_cases hc : ∃ u : G, u * g * u⁻¹ ∈ Subgroup.zpowers r
      · obtain ⟨u, hu⟩ := hc
        have : g ∉ oddSet G := by
          intro hcon
          have h2 := (mem_oddSet.mp hcon).2
          have h3 := H.orderOf_dvd hu
          rw [hk] at h3
          have h4 : Nat.Coprime (orderOf g) (2 ^ k) := Nat.Coprime.pow_right _ h2.coprime_two_right
          have h5 : orderOf g = 1 := h4.eq_one_of_dvd h3
          exact hg (orderOf_eq_one_iff.mp h5)
        rw [ind_of_conj H hg hu]
        simp [hg, this]
      · push Not at hc
        have : g ∈ oddSet G := mem_oddSet.mpr ⟨hg, H.odd_orderOf hc⟩
        rw [ind_of_not_conj hc]
        simp [hg, this]
  conv_lhs => rw [sum_congr rfl fun g _ ↦ h1 g]
  rw [sum_add_distrib, sum_add_distrib]
  congr 1
  · congr 1
    simp
  · simp

end DihedralOrder

/-! ## The zero set of the distinguished character -/

open Finset BurnsidePaqb

namespace DihedralOrder

variable {G : Type} [Group G] [Fintype G] {r s : G} {h : ℕ}

omit [Fintype G] in
/- The multiplicity of a linear character of a cyclic subgroup is a natural number. -/
lemma exists_nat_mult_of_orderOf [Finite G] (c : Irr G) (g : G) (j : ℤ) :
    ∃ m : ℕ, (orderOf g : ℂ)⁻¹ * ∑ i ∈ range (orderOf g),
      Complex.exp (2 * Real.pi * Complex.I / orderOf g) ^ ((i : ℤ) * j) *
        Irr.charFun G c (g ^ i) = m := by
  let _ : Fintype G := Fintype.ofFinite G
  have hpos := orderOf_pos g
  set ζ := Complex.exp (2 * Real.pi * Complex.I / orderOf g) with hζ
  set V := (Irr.repBundle G c).1
  let ρ : Representation ℂ G V := V.ρ
  let T : V →ₗ[ℂ] V := (ζ ^ j) • ρ g
  have hpow : ∀ i : ℕ, T ^ i = (ζ ^ ((i : ℤ) * j)) • ρ (g ^ i) := by
    intro i
    have : T ^ i = (ζ ^ j) ^ i • (ρ g) ^ i := smul_pow _ _ _
    rw [this, ← map_pow, mul_comm (i : ℤ) j, zpow_mul, zpow_natCast]
  have hT : T ^ (orderOf g) = 1 := by
    rw [hpow, hζ, zeta_zpow_h hpos, one_smul, pow_orderOf_eq_one, map_one]
  obtain ⟨m, hm⟩ := exists_nat_trace_average T hpos hT
  refine ⟨m, hm ▸ ?_⟩
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hpow, map_smul, smul_eq_mul, Irr.charFun_eq_repBundle_char]
  rfl

/-- The `Steinberg` data specify a finite group with `Setup r s h`, `h = 2 ^ k`, a sign `ε`, degree
`q = 2h + ε`, order `|G| = 2h q (h + ε)` and a nontrivial irreducible `Φ` of degree `q` with integer
values `F` equal to `ε` on nonidentity rotations. -/
public structure Steinberg (r s : G) (h k : ℕ) (ε : ℤ) (q : ℕ) (Φ : Irr G) (F : G → ℤ) : Prop where
  /-- The elements `r` and `s` satisfy the dihedral setup with rotation order `h`. -/
  setup : Setup r s h
  /-- The rotation order is `2 ^ k`. -/
  hk : h = 2 ^ k
  /-- The sign `ε` is either one or minus one. -/
  hε : ε = 1 ∨ ε = -1
  /-- The degree `q` equals `2h + ε`. -/
  hq : (q : ℤ) = 2 * h + ε
  /-- The group has order `2h q (h + ε)`. -/
  card : (Nat.card G : ℤ) = 2 * h * (q * (h + ε))
  /-- The function `F` gives the values of the character of `Φ` as integers. -/
  char : ∀ g, Irr.charFun G Φ g = F g
  /-- The value of `F` at the identity is `q`. -/
  one : F 1 = q
  /-- The value of `F` at every nonidentity rotation is `ε`. -/
  val : ∀ i : ℤ, ¬ (h : ℤ) ∣ i → F (r ^ i) = ε
  /-- The character `Φ` is not the trivial character. -/
  ne : Φ ≠ Irr.triv G

variable {k : ℕ} {ε : ℤ} {q : ℕ} {Φ : Irr G} {F : G → ℤ}

lemma Steinberg.classFun (K : Steinberg r s h k ε q Φ F) (g u : G) : F (u * g * u⁻¹) = F g := by
  have := Irr.charFun_classfun G Φ g u
  rw [K.char, K.char] at this
  exact_mod_cast this

lemma Steinberg.eps_sq (K : Steinberg r s h k ε q Φ F) : ε * ε = 1 := by
  rcases K.hε with h | h <;> rw [h] <;> norm_num

/-- Under the `Steinberg` hypotheses, the rotation order `h` is at least eight. -/
public lemma Steinberg.h8 (K : Steinberg r s h k ε q Φ F) : 8 ≤ h := K.setup.h8

/- The sum of the values and the sum of the squares over the elements of odd order. -/
lemma Steinberg.sum_odd (K : Steinberg r s h k ε q Φ F) :
    ∑ g ∈ oddSet G, F g = -q - ε * (h - 1) * (q * (h + ε)) ∧
      ∑ g ∈ oddSet G, F g ^ 2 = 2 * h * (q * (h + ε)) - q ^ 2 - (h - 1) * (q * (h + ε)) ∧
      ((oddSet G).card : ℤ) = 2 * h * (q * (h + ε)) - 1 - (h - 1) * (q * (h + ε)) := by
  classical
  have hh0 : (h : ℂ) ≠ 0 := by have := K.h8; exact_mod_cast (by omega : h ≠ 0)
  have hcard : (Nat.card G : ℂ) * (2 * h : ℂ)⁻¹ = q * (h + ε) := by
    have : (Nat.card G : ℂ) = 2 * h * (q * (h + ε)) := by exact_mod_cast K.card
    rw [this]; field_simp
  have hval : ∀ i ∈ (range h).erase 0, F (r ^ i) = ε := by
    intro i hi
    have h1 := K.val i (by
      intro hd
      have := Int.le_of_dvd (by have := (mem_erase.mp hi).1; omega) hd
      have := mem_range.mp (mem_erase.mp hi).2
      omega)
    rwa [zpow_natCast] at h1
  have hc : ((range h).erase 0).card = h - 1 := by
    rw [card_erase_of_mem (mem_range.mpr K.setup.pos), card_range]
  have hc' : (((h - 1 : ℕ) : ℤ) : ℂ) = h - 1 := by
    have : ((h - 1 : ℕ) : ℤ) = h - 1 := by have := K.h8; omega
    rw [this]; push_cast; ring
  have key : ∀ (f : ℤ → ℤ) (t : ℤ), ∑ g, f (F g) = t →
      ∑ g ∈ oddSet G, f (F g) = t - f q - (h - 1) * f ε * (q * (h + ε)) := by
    intro f t ht
    have h1 := sum_split K.setup K.hk (F := fun g ↦ (f (F g) : ℂ))
      (fun g u ↦ by simp only [K.classFun])
    have h1' : ∑ i ∈ (range h).erase 0, (f (F (r ^ i)) : ℂ) = ((h - 1 : ℕ) : ℂ) * f ε := by
      rw [← hc, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i hi ↦ by rw [hval i hi]
    rw [hcard, K.one, h1'] at h1
    have h2 : ((∑ g, f (F g) : ℤ) : ℂ) = t := by rw [ht]
    push_cast at h2
    rw [h2] at h1
    have h3 : ((h - 1 : ℕ) : ℂ) = h - 1 := by exact_mod_cast hc'
    rw [h3] at h1
    have h4 : ((∑ g ∈ oddSet G, f (F g) : ℤ) : ℂ) =
        ((t - f q - (h - 1) * f ε * (q * (h + ε)) : ℤ) : ℂ) := by
      push_cast
      linear_combination -h1
    exact_mod_cast h4
  have horth := charInner_orth G Φ (Irr.triv G)
  have hnorm := charInner_orth G Φ Φ
  have hG0 := (NeZero.ne (Nat.card G : ℂ))
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h K.ne] at horth
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hnorm
  have hinv : ∀ g : G, F g⁻¹ = F g := by
    intro g
    have h1 : (starRingEnd ℂ) (Irr.charFun G Φ g) = Irr.charFun G Φ g⁻¹ := by
      rw [Irr.charFun_eq_repBundle_char, Irr.charFun_eq_repBundle_char]
      exact (CharacterTheory.char_inv_eq_conj _ g).symm
    rw [K.char, K.char] at h1
    simp only [map_intCast] at h1
    exact_mod_cast h1.symm
  refine ⟨?_, ?_, ?_⟩
  · have h1 := key id 0 (by
      have h2 := (mul_eq_zero.mp horth).resolve_left (inv_ne_zero hG0)
      simp only [Irr.charFun_triv, mul_one, K.char] at h2
      exact_mod_cast h2)
    simp only [id] at h1
    rw [h1]; ring
  · have h1 := key (fun x ↦ x ^ 2) (Nat.card G) (by
      have h2 := (inv_mul_eq_iff_eq_mul₀ hG0).mp hnorm
      simp only [K.char, hinv, mul_one] at h2
      have h3 : ((∑ g, F g ^ 2 : ℤ) : ℂ) = ((Nat.card G : ℤ) : ℂ) := by
        push_cast
        rw [← h2]
        exact sum_congr rfl fun g _ ↦ sq _
      exact_mod_cast h3)
    rw [h1, K.card, sq ε, K.eps_sq]; ring
  · have h1 := key (fun _ ↦ 1) (Nat.card G) (by
      rw [sum_const, card_univ, Nat.card_eq_fintype_card]; simp)
    simp only [sum_const, nsmul_eq_mul, mul_one] at h1
    rw [h1, K.card]

/- On the elements of odd order the character takes only the values `0` and `-ε`. -/
lemma Steinberg.val_odd (K : Steinberg r s h k ε q Φ F) {g : G} (hg : g ∈ oddSet G) :
    F g = 0 ∨ F g = -ε := by
  obtain ⟨h1, h2, -⟩ := K.sum_odd
  have h3 : ∑ g ∈ oddSet G, F g * (F g + ε) = 0 := by
    have : ∀ g ∈ oddSet G, F g * (F g + ε) = F g ^ 2 + ε * F g := fun g _ ↦ by ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, h1, h2]
    have h4 := K.hq
    have h5 := K.eps_sq
    linear_combination (-(q * (h - 1) * (h + ε)) : ℤ) * h5 - (q : ℤ) * h4
  have h4 : ∀ g ∈ oddSet G, 0 ≤ F g * (F g + ε) := by
    intro g _
    rcases K.hε with h | h <;> rw [h]
    · rcases lt_or_ge (F g) 0 with h5 | h5 <;> nlinarith
    · rcases lt_or_ge (F g) 1 with h5 | h5 <;> nlinarith
  have h5 := (sum_eq_zero_iff_of_nonneg h4).mp h3 g hg
  rcases mul_eq_zero.mp h5 with h6 | h6
  · exact Or.inl h6
  · right; linarith

open Classical in
/- The elements of odd order where the character vanishes. -/
noncomputable def zeroSet (F : G → ℤ) : Finset G := (oddSet G).filter fun g ↦ F g = 0

lemma mem_zeroSet {g : G} : g ∈ zeroSet F ↔ g ∈ oddSet G ∧ F g = 0 := by
  classical
  simp [zeroSet]

lemma Steinberg.card_zeroSet (K : Steinberg r s h k ε q Φ F) :
    ((zeroSet F).card : ℤ) = q ^ 2 - 1 := by
  classical
  obtain ⟨h1, -, h2⟩ := K.sum_odd
  have h3 : ∀ g ∈ oddSet G, F g = -ε * (1 - if F g = 0 then 1 else 0) := by
    intro g hg
    have hε0 : ε ≠ 0 := by rcases K.hε with h | h <;> rw [h] <;> norm_num
    rcases K.val_odd hg with h | h
    · rw [h]; simp
    · rw [h, ite_eq_right_iff.mpr fun h ↦ absurd (neg_eq_zero.mp h) hε0]; ring
  rw [sum_congr rfl h3, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, h2,
    ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h1
  change -ε * (_ - ((zeroSet F).card : ℤ)) = _ at h1
  have h5 := K.eps_sq
  have h4 := K.hq
  have h6 : ((zeroSet F).card : ℤ) = 2 * q * (h + ε) - 1 - ε * q := by
    linear_combination ε * h1 +
      (2 * h * (q * (h + ε)) - 1 - (h - 1) * (q * (h + ε)) - (h - 1) * (q * (h + ε)) -
        ((zeroSet F).card : ℤ)) * h5
  rw [h6]
  linear_combination (-(q : ℤ)) * h4

end DihedralOrder

/-! ## Prime orders and character values -/

open Finset BurnsidePaqb

namespace DihedralOrder

variable {G : Type} [Group G] [Fintype G] {r s : G} {h k : ℕ} {ε : ℤ} {q : ℕ} {Φ : Irr G}
  {F : G → ℤ}

lemma pow_mem_oddSet {g : G} (hg : g ∈ oddSet G) {i : ℕ} (hi : g ^ i ≠ 1) : g ^ i ∈ oddSet G := by
  obtain ⟨h1, h2⟩ := mem_oddSet.mp hg
  exact mem_oddSet.mpr ⟨hi, h2.of_dvd_nat (orderOf_pow_dvd i)⟩

/- The character is constant on the nontrivial powers of an element of odd order. -/
lemma Steinberg.pow_eq (K : Steinberg r s h k ε q Φ F) {g : G} (hg : g ∈ oddSet G) {i : ℕ}
    (hi : g ^ i ≠ 1) : F (g ^ i) = F g := by
  obtain ⟨hg1, hg2⟩ := mem_oddSet.mp hg
  have hpos := orderOf_pos g
  have hd1 : 1 < orderOf g := by
    have : orderOf g ≠ 1 := fun h ↦ hg1 (orderOf_eq_one_iff.mp h)
    omega
  choose m hm using fun l : ℕ ↦ exists_nat_mult_of_orderOf Φ g l
  have hcyc := cyc_abstract hpos K.hε (fun i ↦ F (g ^ i)) (fun l ↦ (m l : ℤ)) (by
    intro l
    have := hm l
    simp only [K.char] at this
    rw [this]; simp) (by
    intro i hi hi0
    refine K.val_odd (pow_mem_oddSet hg fun h1 ↦ ?_)
    have h2 := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
    have h3 := mem_range.mp hi
    omega)
  have hred : g ^ i = g ^ (i % orderOf g) := (pow_mod_orderOf g i).symm
  have hi0 : i % orderOf g ≠ 0 := by
    intro h0
    rw [hred, h0, pow_zero] at hi
    exact hi rfl
  have hmem : i % orderOf g ∈ range (orderOf g) := mem_range.mpr (Nat.mod_lt _ hpos)
  have h1mem : 1 ∈ range (orderOf g) := mem_range.mpr hd1
  rw [hred]
  rcases hcyc with hc | hc
  · have e1 := hc _ hmem hi0
    have e2 := hc 1 h1mem one_ne_zero
    simp only [pow_one] at e1 e2
    rw [e1, e2]
  · have e1 := hc _ hmem hi0
    have e2 := hc 1 h1mem one_ne_zero
    simp only [pow_one] at e1 e2
    rw [e1, e2]

/- Congruence for elements of prime order. -/
lemma Steinberg.dvd_of_prime_order (K : Steinberg r s h k ε q Φ F) {p : ℕ} (hp : p.Prime)
    {g : G} (hg : g ∈ oddSet G) (hgp : orderOf g = p) : (p : ℤ) ∣ q - F g := by
  obtain ⟨m, hm⟩ := exists_nat_mult_of_orderOf Φ g 0
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hgp] at hm
  simp only [mul_zero, zpow_zero, one_mul, K.char] at hm
  have h1 : ((∑ i ∈ range p, F (g ^ i) : ℤ) : ℂ) = ((p * m : ℤ) : ℂ) := by
    push_cast
    rw [← hm]; field_simp
  have h2 : ∑ i ∈ range p, F (g ^ i) = p * m := by exact_mod_cast h1
  have h3 : ∑ i ∈ range p, F (g ^ i) = q + (p - 1) * F g := by
    rw [← add_sum_erase _ _ (mem_range.mpr hp.pos), pow_zero, K.one]
    congr 1
    have h4 : ∀ i ∈ (range p).erase 0, F (g ^ i) = F g := by
      intro i hi
      refine K.pow_eq hg fun h1 ↦ ?_
      have h5 := orderOf_dvd_of_pow_eq_one h1
      rw [hgp] at h5
      have h6 := Nat.le_of_dvd (by have := (mem_erase.mp hi).1; omega) h5
      have h7 := mem_range.mp (mem_erase.mp hi).2
      omega
    rw [sum_congr rfl h4, sum_const, card_erase_of_mem (mem_range.mpr hp.pos), card_range,
      nsmul_eq_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  exact ⟨m - F g, by rw [h2] at h3; linear_combination -h3⟩

/- A prime divisor of the group order is `2`, divides `q`, or divides `h + ε`. -/
lemma Steinberg.prime_cases (K : Steinberg r s h k ε q Φ F) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ Nat.card G) : p = 2 ∨ p ∣ q ∨ (p : ℤ) ∣ h + ε := by
  have h1 : (p : ℤ) ∣ 2 * h * (q * (h + ε)) := by rw [← K.card]; exact_mod_cast hd
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp'.dvd_or_dvd h1 with h2 | h2
  · left
    rw [K.hk] at h2
    push_cast at h2
    rw [← pow_succ'] at h2
    have h3 : p ∣ 2 ^ (k + 1) := by exact_mod_cast h2
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h3)
  · rcases hp'.dvd_or_dvd h2 with h3 | h3
    · right; left; exact_mod_cast h3
    · right; right; exact h3

/- An odd prime dividing `h + ε` does not divide `q`. -/
lemma Steinberg.eq_neg (K : Steinberg r s h k ε q Φ F) {p : ℕ} (hp : p.Prime)
    (hd : (p : ℤ) ∣ h + ε) {g : G} (hg : g ∈ oddSet G) (hgp : orderOf g = p) : F g = -ε := by
  have h1 := K.dvd_of_prime_order hp hg hgp
  rcases K.val_odd hg with h2 | h2
  · exfalso
    rw [h2, sub_zero, K.hq] at h1
    have h3 : (p : ℤ) ∣ ε := by
      have : ε = 2 * (h + ε) - (2 * h + ε) := by ring
      rw [this]; exact dvd_sub (Dvd.dvd.mul_left hd 2) h1
    have h4 : (p : ℤ) ∣ 1 := by rw [← K.eps_sq]; exact Dvd.dvd.mul_left h3 _
    have h5 := Int.le_of_dvd one_pos h4
    have := hp.two_le
    omega
  · exact h2

lemma Steinberg.eq_zero (K : Steinberg r s h k ε q Φ F) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ q) {g : G} (hg : g ∈ oddSet G) (hgp : orderOf g = p) : F g = 0 := by
  have h1 := K.dvd_of_prime_order hp hg hgp
  rcases K.val_odd hg with h2 | h2
  · exact h2
  · exfalso
    rw [h2, sub_neg_eq_add] at h1
    have h3 : (p : ℤ) ∣ ε := by
      have h4 : (p : ℤ) ∣ q := by exact_mod_cast hd
      have : ε = (q + ε) - q := by ring
      rw [this]; exact dvd_sub h1 h4
    have h4 : (p : ℤ) ∣ 1 := by rw [← K.eps_sq]; exact Dvd.dvd.mul_left h3 _
    have h5 := Int.le_of_dvd one_pos h4
    have := hp.two_le
    omega

/- Every prime divisor of the order of an element of `zeroSet` divides `q`. -/
lemma Steinberg.prime_dvd_of_mem (K : Steinberg r s h k ε q Φ F) {g : G} (hg : g ∈ zeroSet F)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ orderOf g) : p ∣ q := by
  obtain ⟨hg1, hg2⟩ := mem_zeroSet.mp hg
  obtain ⟨m, hm⟩ := hd
  have hpos := orderOf_pos g
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have hord : orderOf (g ^ m) = p := by
    rw [orderOf_pow' g hm0, hm, Nat.gcd_eq_right (Dvd.intro_left p rfl),
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)]
  have hne : g ^ m ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord
    exact hp.one_lt.ne hord
  have hval := K.pow_eq hg1 hne
  have hodd := pow_mem_oddSet hg1 hne
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := (mem_oddSet.mp hodd).2
    rw [hord] at this
    exact absurd this (by decide)
  rcases K.prime_cases hp (hord ▸ orderOf_dvd_natCard (g ^ m)) with h | h | h
  · exact absurd h hp2
  · exact h
  · have h1 := K.eq_neg hp h hodd hord
    rw [hval, hg2] at h1
    have hε0 : ε ≠ 0 := by rcases K.hε with h | h <;> rw [h] <;> norm_num
    exact absurd (neg_eq_zero.mp h1.symm) hε0

/- An element of odd order all of whose prime divisors divide `q` lies in `zeroSet`. -/
lemma Steinberg.mem_of_prime_dvd (K : Steinberg r s h k ε q Φ F) {g : G} (hg : g ∈ oddSet G)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ orderOf g) (hq : p ∣ q) : g ∈ zeroSet F := by
  obtain ⟨m, hm⟩ := hd
  have hpos := orderOf_pos g
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have hord : orderOf (g ^ m) = p := by
    rw [orderOf_pow' g hm0, hm, Nat.gcd_eq_right (Dvd.intro_left p rfl),
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)]
  have hne : g ^ m ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord
    exact hp.one_lt.ne hord
  refine mem_zeroSet.mpr ⟨hg, ?_⟩
  rw [← K.pow_eq hg hne]
  exact K.eq_zero hp hq (pow_mem_oddSet hg hne) hord

end DihedralOrder

/-! ## Centralizers of elements of prime order -/

open Finset BurnsidePaqb

namespace DihedralOrder

variable {G : Type} [Group G] [Fintype G] {r s : G} {h k : ℕ} {ε : ℤ} {q : ℕ} {Φ : Irr G}
  {F : G → ℤ}

/-- Under the `Steinberg` hypotheses, `n = h + ε` is a positive natural number with `|G| = 2hqn`
and `q² = 4hn + 1`. -/
public lemma Steinberg.exists_nat (K : Steinberg r s h k ε q Φ F) :
    ∃ n : ℕ, (n : ℤ) = h + ε ∧ Nat.card G = q * (2 * h * n) ∧ q ^ 2 = 4 * h * n + 1 ∧ 0 < n := by
  have h8 := K.h8
  have hn : ((h + ε).toNat : ℤ) = h + ε := Int.toNat_of_nonneg (by
    rcases K.hε with h | h <;> rw [h] <;> omega)
  refine ⟨(h + ε).toNat, hn, ?_, ?_, ?_⟩
  · have := K.card
    zify
    rw [this, hn]; ring
  · zify
    rw [hn, K.hq]
    linear_combination K.eps_sq
  · rcases K.hε with h | h <;> rw [h] <;> omega

/-- Under the `Steinberg` hypotheses, the degree `q` is odd. -/
public lemma Steinberg.odd_q (K : Steinberg r s h k ε q Φ F) : Odd q := by
  have h1 := K.hq
  have : Odd (q : ℤ) := by
    rw [h1]
    rcases K.hε with h' | h' <;> rw [h']
    · exact ⟨h, by ring⟩
    · exact ⟨h - 1, by ring⟩
  exact_mod_cast this

lemma Steinberg.eps_ne (K : Steinberg r s h k ε q Φ F) : ε ≠ 0 := by
  rcases K.hε with h | h <;> rw [h] <;> norm_num

/-- Under the `Steinberg` hypotheses, an odd-order element commuting with an involution is
trivial. -/
public lemma Steinberg.eq_one_of_commute (K : Steinberg r s h k ε q Φ F) {x y : G}
    (hx : Odd (orderOf x))
    (hy : orderOf y = 2) (hxy : x * y = y * x) : x = 1 := by
  have hy1 : y * y = 1 := by
    have := pow_orderOf_eq_one y
    rwa [hy, sq] at this
  have hy2 : y ≠ 1 := by rintro rfl; rw [orderOf_one] at hy; omega
  obtain ⟨u, hu⟩ := isConj_iff.mp (K.setup.involution y hy1 hy2).symm
  have hc : u * x * u⁻¹ ∈ Subgroup.centralizer {zz r h} := by
    rw [Subgroup.mem_centralizer_iff]
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    change r ^ (h / 2) * _ = _ * r ^ (h / 2)
    rw [← hu]
    calc u * y * u⁻¹ * (u * x * u⁻¹) = u * (y * x) * u⁻¹ := by group
      _ = u * (x * y) * u⁻¹ := by rw [hxy]
      _ = _ := by group
  have h1 := Subgroup.orderOf_dvd_natCard _ hc
  rw [K.setup.card_centralizer, ← MulAut.conj_apply, MulEquiv.orderOf_eq, K.hk, ← pow_succ'] at h1
  have h2 : Nat.Coprime (orderOf x) (2 ^ (k + 1)) := Nat.Coprime.pow_right _ hx.coprime_two_right
  exact orderOf_eq_one_iff.mp (h2.eq_one_of_dvd h1)

omit [Fintype G] in
lemma exists_pow_orderOf_eq [Finite G] {g : G} {p : ℕ} (hd : p ∣ orderOf g) :
    ∃ m : ℕ, orderOf (g ^ m) = p := by
  obtain ⟨m, hm⟩ := hd
  have hpos := orderOf_pos g
  have hm0 : m ≠ 0 := by rintro rfl; omega
  refine ⟨m, ?_⟩
  rw [orderOf_pow' g hm0, hm, Nat.gcd_eq_right (Dvd.intro_left p rfl),
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)]

omit [Fintype G] in
/-- An element of prime order is nontrivial. -/
public lemma ne_one_of_orderOf {g : G} {p : ℕ} (hp : p.Prime) (hg : orderOf g = p) : g ≠ 1 := by
  rintro rfl
  rw [orderOf_one] at hg
  exact hp.one_lt.ne hg

lemma mem_oddSet_of_prime {g : G} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hg : orderOf g = p) :
    g ∈ oddSet G := mem_oddSet.mpr ⟨ne_one_of_orderOf hp hg, hg ▸ hp.odd_of_ne_two hp2⟩

/- Elements of coprime prime orders dividing `q` and `h + ε` do not commute. -/
lemma Steinberg.not_commute (K : Steinberg r s h k ε q Φ F) {p l : ℕ} (hp : p.Prime) (hl : l.Prime)
    (hl2 : l ≠ 2) (hpq : p ∣ q) (hlq : (l : ℤ) ∣ h + ε) {x y : G} (hx : orderOf x = p)
    (hy : orderOf y = l) (hxy : Commute x y) : False := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr K.odd_q) (even_iff_two_dvd.mpr hpq)
  have hxo := mem_oddSet_of_prime hp hp2 hx
  have hyo := mem_oddSet_of_prime hl hl2 hy
  have h1 := K.eq_zero hp hpq hxo hx
  have h2 := K.eq_neg hl hlq hyo hy
  have hpl : p ≠ l := by
    rintro rfl
    have h3 := K.eq_zero hp hpq hyo hy
    rw [h2] at h3
    exact K.eps_ne (neg_eq_zero.mp h3)
  have hcop : Nat.Coprime p l := (Nat.coprime_primes hp hl).mpr hpl
  have hord : orderOf (x * y) = p * l := by
    rw [← hx, ← hy]
    exact hxy.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hy]; exact hcop)
  have hgo : x * y ∈ oddSet G := by
    refine mem_oddSet.mpr ⟨?_, ?_⟩
    · intro h3
      rw [h3, orderOf_one] at hord
      have := hp.one_lt
      have := hl.one_lt
      nlinarith
    · rw [hord]
      exact (hp.odd_of_ne_two hp2).mul (hl.odd_of_ne_two hl2)
  have e1 : (x * y) ^ l = x ^ l := by
    rw [hxy.mul_pow, ← hy, pow_orderOf_eq_one, mul_one]
  have e2 : (x * y) ^ p = y ^ p := by
    rw [hxy.mul_pow, ← hx, pow_orderOf_eq_one, one_mul]
  have n1 : x ^ l ≠ 1 := by
    intro h3
    have := orderOf_dvd_of_pow_eq_one h3
    rw [hx] at this
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).mp this)
  have n2 : y ^ p ≠ 1 := by
    intro h3
    have := orderOf_dvd_of_pow_eq_one h3
    rw [hy] at this
    exact hpl ((Nat.prime_dvd_prime_iff_eq hl hp).mp this).symm
  have f1 := K.pow_eq hgo (i := l) (by rw [e1]; exact n1)
  have f2 := K.pow_eq hgo (i := p) (by rw [e2]; exact n2)
  rw [e1, K.pow_eq hxo n1, h1] at f1
  rw [e2, K.pow_eq hyo n2, h2, ← f1] at f2
  exact K.eps_ne (neg_eq_zero.mp f2)

/- The centralizer of an element of `zeroSet` has order dividing `q`. -/
lemma Steinberg.card_centralizer_dvd (K : Steinberg r s h k ε q Φ F) {x : G} (hx : x ∈ zeroSet F) :
    Nat.card (Subgroup.centralizer {x}) ∣ q := by
  obtain ⟨n, hn, hG, -, -⟩ := K.exists_nat
  have hx1 := (mem_zeroSet.mp hx).1
  obtain ⟨hx2, hx3⟩ := mem_oddSet.mp hx1
  have hcop : Nat.Coprime (Nat.card (Subgroup.centralizer {x})) (2 * h * n) := by
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun l hl hl1 hl2 ↦ ?_)
    have : Fact l.Prime := ⟨hl⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' l hl2
    have hy' : orderOf (y : G) = l := by rw [Subgroup.orderOf_coe, hy]
    have hxy : x * (y : G) = (y : G) * x := Subgroup.mem_centralizer_iff.mp y.2 x rfl
    by_cases hl' : l = 2
    · subst hl'
      exact hx2 (K.eq_one_of_commute hx3 hy' hxy)
    · have h2 : (l : ℤ) ∣ h + ε := by
        rw [← hn]
        have h3 : l ∣ 2 * h * n := hl1
        rcases hl.dvd_mul.mp h3 with h4 | h4
        · rw [K.hk, ← pow_succ'] at h4
          exact absurd ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h4)) hl'
        · exact_mod_cast h4
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd
        (fun h ↦ hx2 (orderOf_eq_one_iff.mp h) : orderOf x ≠ 1)
      obtain ⟨m, hm⟩ := exists_pow_orderOf_eq hpd
      exact K.not_commute hp hl hl' (K.prime_dvd_of_mem hx hp hpd) h2 hm hy'
        ((show Commute x (y : G) from hxy).pow_left m)
  have h1 := Subgroup.card_subgroup_dvd_card (Subgroup.centralizer {x})
  rw [hG] at h1
  exact hcop.dvd_of_dvd_mul_right h1

lemma card_class (x : G) :
    (conjClass x).card * Nat.card (Subgroup.centralizer {x}) = Nat.card G := by
  classical
  have h1 := conjClass_card_mul_centralizer_card x
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  convert h1

lemma Steinberg.class_subset (K : Steinberg r s h k ε q Φ F) {x : G} (hx : x ∈ zeroSet F) :
    conjClass x ⊆ zeroSet F := by
  intro y hy
  obtain ⟨u, hu⟩ := isConj_iff.mp (mem_conjClass_iff.mp hy).symm
  obtain ⟨h1, h2⟩ := mem_zeroSet.mp hx
  obtain ⟨h3, h4⟩ := mem_oddSet.mp h1
  rw [← hu]
  refine mem_zeroSet.mpr ⟨mem_oddSet.mpr ⟨?_, by rwa [← MulAut.conj_apply, MulEquiv.orderOf_eq]⟩,
    by rw [K.classFun, h2]⟩
  intro h5
  apply h3
  have : x = u⁻¹ * (u * x * u⁻¹) * u := by group
  rw [this, h5]; group

lemma Steinberg.le_card_class (K : Steinberg r s h k ε q Φ F) {x : G} (hx : x ∈ zeroSet F) {n : ℕ}
    (hG : Nat.card G = q * (2 * h * n)) : 2 * h * n ≤ (conjClass x).card ∧
      ((conjClass x).card = 2 * h * n → Nat.card (Subgroup.centralizer {x}) = q) := by
  have h1 := card_class x
  obtain ⟨m, hm⟩ := K.card_centralizer_dvd hx
  have hc : 0 < Nat.card (Subgroup.centralizer {x}) := Nat.card_pos
  have h2 : (conjClass x).card = m * (2 * h * n) := by
    rw [hG, hm] at h1
    have : (conjClass x).card * Nat.card (Subgroup.centralizer {x}) =
        m * (2 * h * n) * Nat.card (Subgroup.centralizer {x}) := by rw [h1]; ring
    exact Nat.eq_of_mul_eq_mul_right hc this
  have hGpos : 0 < Nat.card G := Nat.card_pos
  have hpos : 0 < 2 * h * n := by
    rcases Nat.eq_zero_or_pos (2 * h * n) with h | h
    · rw [hG, h] at hGpos; omega
    · exact h
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hm
      have := K.odd_q
      rw [hm] at this
      exact absurd this (by decide)
    · exact h
  refine ⟨by rw [h2]; exact Nat.le_mul_of_pos_left _ hm0, fun h3 ↦ ?_⟩
  rw [h2] at h3
  have : m = 1 := by
    have : m * (2 * h * n) = 1 * (2 * h * n) := by rw [h3, one_mul]
    exact Nat.eq_of_mul_eq_mul_right hpos this
  rw [this, mul_one] at hm
  exact hm.symm

end DihedralOrder

/-! ## Primality of the degree -/

open Finset BurnsidePaqb

namespace DihedralOrder

/- For `n ≥ 4` and an odd prime `p`, if `p ^ m` equals `2 ^ n + 1` or `2 ^ n - 1` then `m = 1`. -/
lemma pow_arith {p m n : ℕ} (hp : p.Prime) (hodd : Odd p) (hn : 4 ≤ n)
    (h : p ^ m = 2 ^ n + 1 ∨ p ^ m + 1 = 2 ^ n) : m = 1 := by
  have h2n : 16 ≤ 2 ^ n := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases hodd with ⟨a, ha⟩
    omega
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [pow_zero] at h
    rcases h with h | h <;> omega
  -- an odd divisor of a power of two is one
  have hoddone : ∀ a b : ℕ, Odd a → a * b = 2 ^ n → a = 1 := by
    intro a b ha hab
    have h1 : a ∣ 2 ^ n := ⟨b, hab.symm⟩
    exact (Nat.Coprime.pow_right n ha.coprime_two_right).eq_one_of_dvd h1
  rcases Nat.even_or_odd m with ⟨c, hc⟩ | hmodd
  · exfalso
    have hc0 : c ≠ 0 := by omega
    set a := p ^ c with ha
    have hao : Odd a := hodd.pow
    have ha3 : 3 ≤ a := le_trans hp3 (Nat.le_self_pow hc0 p)
    have hpm : p ^ m = a * a := by rw [hc, pow_add]
    rw [hpm] at h
    rcases h with h | h
    · -- `(a - 1) (a + 1)` is a power of two
      have h1 : (a - 1) * (a + 1) = 2 ^ n := by
        obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        rw [hb] at h ⊢
        simp only [Nat.add_sub_cancel]
        nlinarith
      obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨_, h1.symm⟩
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (⟨a - 1, by rw [← h1]; ring⟩ :
        a + 1 ∣ 2 ^ n)
      have h2 : 2 ^ j = 2 ^ i + 2 := by omega
      have hi1 : i ≤ 1 := by
        by_contra hcon
        have h4 : 4 ∣ 2 ^ i := by
          rw [show 4 = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)
        have h5 : 2 ≤ j := by
          by_contra h6
          have : 2 ^ j ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
          have : 0 < 2 ^ i := by positivity
          omega
        have h6 : 4 ∣ 2 ^ j := by
          rw [show 4 = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 h5
        omega
      have h3 : 2 ^ i ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hi1
      have h4 : a ≤ 3 := by omega
      have h5 : a = 3 := by omega
      rw [h5] at h
      omega
    · -- `a ^ 2 + 1` is not divisible by four
      obtain ⟨b, hb⟩ := hao
      have h1 : 4 ∣ 2 ^ n := by
        rw [show 4 = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)
      rw [← h, hb] at h1
      have h2 : (2 * b + 1) * (2 * b + 1) + 1 = 4 * (b * b + b) + 2 := by ring
      rw [h2] at h1
      omega
  · -- odd exponent: use the geometric sum
    have hsumodd : Odd (∑ i ∈ range m, p ^ i) := by
      have h1 : ∀ m : ℕ, (∑ i ∈ range m, p ^ i) % 2 = m % 2 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (hodd.pow (n := m))]
          omega
      rw [Nat.odd_iff, h1]
      exact Nat.odd_iff.mp hmodd
    by_contra hm1
    have hm3 : 3 ≤ m := by
      rcases hmodd with ⟨a, ha⟩; omega
    rcases h with h | h
    · have h1 : (∑ i ∈ range m, p ^ i) * (p - 1) = 2 ^ n := by
        rw [Nat.geomSum_eq hp.two_le, Nat.div_mul_cancel (Nat.sub_one_dvd_pow_sub_one p m), h]
        omega
      have h2 := hoddone _ _ hsumodd h1
      have h3 : p ^ 1 ≤ ∑ i ∈ range m, p ^ i :=
        single_le_sum (f := fun i ↦ p ^ i) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega))
      rw [h2, pow_one] at h3
      omega
    · -- `p ^ m + 1 = (p + 1) * c` with `c` odd
      obtain ⟨c, hc⟩ : p + 1 ∣ p ^ m + 1 := by
        have := Odd.nat_add_dvd_pow_add_pow p 1 hmodd
        simpa using this
      have hcodd : Odd c := by
        obtain ⟨t, ht⟩ := hmodd
        by_contra hcon
        rw [Nat.not_odd_iff_even] at hcon
        obtain ⟨d, hd⟩ := hcon
        -- modulo `2 (p + 1)`
        have h3 : (2 * (p + 1) : ℤ) ∣ p ^ m + 1 := by
          refine ⟨d, ?_⟩
          have : ((p ^ m + 1 : ℕ) : ℤ) = ((p + 1) * c : ℕ) := by rw [hc]
          push_cast at this
          rw [this, hd]; push_cast; ring
        have h4 : (2 * (p + 1) : ℤ) ∣ (p : ℤ) ^ 2 - 1 := by
          obtain ⟨e, he⟩ := hodd
          refine ⟨e, ?_⟩
          rw [he]; push_cast; ring
        have h5 : (2 * (p + 1) : ℤ) ∣ (p : ℤ) ^ (2 * t) - 1 := by
          rw [pow_mul]
          exact h4.trans (sub_one_dvd_pow_sub_one _ _)
        have h6 : (2 * (p + 1) : ℤ) ∣ p + 1 := by
          have : (p + 1 : ℤ) = (p ^ m + 1) - p * (p ^ (2 * t) - 1) := by
            rw [ht]; ring
          have h7 := dvd_sub h3 (Dvd.dvd.mul_left h5 (p : ℤ))
          rwa [← this] at h7
        have := Int.le_of_dvd (by positivity) h6
        omega
      have h2 := hoddone c (p + 1) hcodd (by rw [mul_comm, ← hc, h])
      rw [h2, mul_one] at hc
      have h3 : p ^ 1 < p ^ m := Nat.pow_lt_pow_right hp.one_lt (by omega)
      rw [pow_one] at h3
      omega

variable {G : Type} [Group G] [Fintype G] {r s : G} {h k : ℕ} {ε : ℤ} {q : ℕ} {Φ : Irr G}
  {F : G → ℤ}

lemma Steinberg.mem_of_order (K : Steinberg r s h k ε q Φ F) {x : G} {p : ℕ} (hp : p.Prime)
    (hpq : p ∣ q) (hx : orderOf x = p) : x ∈ zeroSet F := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr K.odd_q) (even_iff_two_dvd.mpr hpq)
  exact K.mem_of_prime_dvd (mem_oddSet_of_prime hp hp2 hx) hp (hx ▸ dvd_rfl) hpq

/- The number `q` has only one prime divisor. -/
lemma Steinberg.unique_prime (K : Steinberg r s h k ε q Φ F) {p₁ p₂ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (h₁ : p₁ ∣ q) (h₂ : p₂ ∣ q) : p₁ = p₂ := by
  classical
  by_contra hne
  obtain ⟨n, hn, hG, hq2, -⟩ := K.exists_nat
  have : Fact p₁.Prime := ⟨hp₁⟩
  have : Fact p₂.Prime := ⟨hp₂⟩
  have hd₁ : p₁ ∣ Nat.card G := by rw [hG]; exact Dvd.dvd.mul_right h₁ _
  have hd₂ : p₂ ∣ Nat.card G := by rw [hG]; exact Dvd.dvd.mul_right h₂ _
  obtain ⟨x₁, hx₁⟩ := exists_prime_orderOf_dvd_card' p₁ hd₁
  obtain ⟨x₂, hx₂⟩ := exists_prime_orderOf_dvd_card' p₂ hd₂
  have hm₁ := K.mem_of_order hp₁ h₁ hx₁
  have hm₂ := K.mem_of_order hp₂ h₂ hx₂
  have hordc : ∀ {x y : G}, y ∈ conjClass x → orderOf y = orderOf x := by
    intro x y hy
    obtain ⟨u, hu⟩ := isConj_iff.mp (mem_conjClass_iff.mp hy).symm
    rw [← hu, ← MulAut.conj_apply, MulEquiv.orderOf_eq]
  have hdisj : Disjoint (conjClass x₁) (conjClass x₂) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have e1 := hordc hy1
    have e2 := hordc hy2
    rw [hx₁] at e1
    rw [hx₂] at e2
    exact hne (e1.symm.trans e2)
  have hsub : conjClass x₁ ∪ conjClass x₂ ⊆ zeroSet F :=
    union_subset (K.class_subset hm₁) (K.class_subset hm₂)
  have hcz : (zeroSet F).card = 4 * h * n := by
    have := K.card_zeroSet
    zify
    rw [this]
    have h5 : (q : ℤ) ^ 2 = 4 * h * n + 1 := by exact_mod_cast hq2
    rw [h5]; ring
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hcz] at hle
  obtain ⟨g1, g2⟩ := K.le_card_class hm₁ hG
  obtain ⟨g3, _⟩ := K.le_card_class hm₂ hG
  have hassoc : 4 * h * n = 2 * h * n + 2 * h * n := by ring
  have hc1 : (conjClass x₁).card = 2 * h * n := by omega
  have hc2 : (conjClass x₂).card = 2 * h * n := by omega
  have heq : conjClass x₁ ∪ conjClass x₂ = zeroSet F :=
    eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdisj, hcz]; omega)
  have hC := g2 hc1
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.centralizer {x₁}) p₂
    (by rw [hC]; exact h₂)
  have hy' : orderOf (y : G) = p₂ := by rw [Subgroup.orderOf_coe, hy]
  have hxy : Commute x₁ (y : G) := Subgroup.mem_centralizer_iff.mp y.2 x₁ rfl
  have hord : orderOf (x₁ * (y : G)) = p₁ * p₂ := by
    rw [← hx₁, ← hy']
    exact hxy.orderOf_mul_eq_mul_orderOf_of_coprime (by
      rw [hx₁, hy']; exact (Nat.coprime_primes hp₁ hp₂).mpr hne)
  have hodd : x₁ * (y : G) ∈ oddSet G := by
    refine mem_oddSet.mpr ⟨?_, ?_⟩
    · intro h3
      rw [h3, orderOf_one] at hord
      have := hp₁.one_lt
      have := hp₂.one_lt
      nlinarith
    · rw [hord]
      exact (K.odd_q.of_dvd_nat h₁).mul (K.odd_q.of_dvd_nat h₂)
  have hz := K.mem_of_prime_dvd hodd hp₁ (by rw [hord]; exact dvd_mul_right _ _) h₁
  rw [← heq, mem_union] at hz
  have := hp₁.one_lt
  have := hp₂.one_lt
  rcases hz with hz | hz
  · have := hordc hz
    rw [hord, hx₁] at this
    nlinarith
  · have := hordc hz
    rw [hord, hx₂] at this
    nlinarith

/-- Under the `Steinberg` hypotheses, the degree `q` is prime. -/
public theorem Steinberg.prime_q (K : Steinberg r s h k ε q Φ F) : q.Prime := by
  have h8 := K.h8
  have hq1 : q ≠ 1 := by
    intro h1
    have := K.hq
    rw [h1] at this
    rcases K.hε with h' | h' <;> rw [h'] at this <;> push_cast at this <;> omega
  have hq0 : q ≠ 0 := by
    intro h1
    have := K.odd_q
    rw [h1] at this
    exact absurd this (by decide)
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hq0 (fun {d} hd hdq ↦
    K.unique_prime hd hp hdq hpq)
  set m := q.primeFactorsList.length with hm
  have hk3 : 3 ≤ k := by
    by_contra hcon
    have h1 := K.hk
    have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h1 : m = 1 := by
    refine pow_arith (n := k + 1) hp (K.odd_q.of_dvd_nat hpq) (by omega) ?_
    have h2 := K.hq
    have h3 : h * 2 = 2 ^ (k + 1) := by rw [pow_succ, ← K.hk]
    rcases K.hε with h' | h'
    · left; rw [h'] at h2; omega
    · right; rw [h'] at h2; omega
  rw [h1, pow_one] at hpow
  rw [hpow]
  exact hp

end DihedralOrder

/-! ## Counting Sylow subgroups -/

open Finset BurnsidePaqb

namespace DihedralOrder

variable {G : Type} [Group G] [Fintype G] {r s : G} {h k : ℕ} {ε : ℤ} {q : ℕ} {Φ : Irr G}
  {F : G → ℤ}

/-- Under the `Steinberg` hypotheses with `q` prime, each Sylow `q`-subgroup has order `q`. -/
public lemma Steinberg.card_sylow (K : Steinberg r s h k ε q Φ F) [hqf : Fact q.Prime]
    (P : Sylow q G) :
    Nat.card P = q := by
  obtain ⟨n, hn, hG, hq2, hn0⟩ := K.exists_nat
  have h8 := K.h8
  have h1 : ¬ q ∣ 2 * h * n := by
    intro hd
    have h2 : q ∣ 4 * h * n := by
      have : 4 * h * n = 2 * (2 * h * n) := by ring
      rw [this]; exact Dvd.dvd.mul_left hd 2
    have h3 : q ∣ 1 := by
      rw [← Nat.dvd_add_right h2, ← hq2, sq]
      exact dvd_mul_right _ _
    exact hqf.out.one_lt.ne' (Nat.dvd_one.mp h3)
  have h2 : (Nat.card G).factorization q = 1 := by
    have h3 : 2 * h * n ≠ 0 := by positivity
    rw [hG, Nat.factorization_mul hqf.out.ne_zero h3, Finsupp.add_apply,
      hqf.out.factorization_self, Nat.factorization_eq_zero_of_not_dvd h1]
  have h3 := P.card_eq_multiplicity
  rw [h2, pow_one] at h3
  exact h3

/- An element of `zeroSet` has order `q`. -/
lemma Steinberg.orderOf_mem (K : Steinberg r s h k ε q Φ F) [hqf : Fact q.Prime] {x : G} :
    x ∈ zeroSet F ↔ orderOf x = q := by
  constructor
  · intro hx
    have h1 : orderOf x ∣ q := by
      have h2 := K.card_centralizer_dvd hx
      have h3 : x ∈ Subgroup.centralizer {x} := by
        rw [Subgroup.mem_centralizer_iff]
        rintro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
      exact (Subgroup.orderOf_dvd_natCard _ h3).trans h2
    rcases (Nat.dvd_prime hqf.out).mp h1 with h2 | h2
    · exact absurd (orderOf_eq_one_iff.mp h2) (mem_oddSet.mp (mem_zeroSet.mp hx).1).1
    · exact h2
  · intro hx
    exact K.mem_of_order hqf.out dvd_rfl hx

/- Two Sylow `q`-subgroups with a common nontrivial element are equal. -/
lemma Steinberg.sylow_eq (K : Steinberg r s h k ε q Φ F) [hqf : Fact q.Prime] {P Q : Sylow q G}
    {x : G} (hx : x ≠ 1) (hP : x ∈ P) (hQ : x ∈ Q) : P = Q := by
  have hord : ∀ R : Sylow q G, x ∈ R → (R : Subgroup G) = Subgroup.zpowers x := by
    intro R hR
    have h1 : orderOf x ∣ q := by
      rw [← K.card_sylow R]
      exact Subgroup.orderOf_dvd_natCard (R : Subgroup G) hR
    have h2 : orderOf x = q := by
      rcases (Nat.dvd_prime hqf.out).mp h1 with h2 | h2
      · exact absurd (orderOf_eq_one_iff.mp h2) hx
      · exact h2
    symm
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hR) ?_
    rw [Nat.card_zpowers, h2]
    exact (K.card_sylow R).le
  exact Sylow.ext ((hord P hP).trans (hord Q hQ).symm)

/-- Under the `Steinberg` hypotheses with `q` prime, there are `q + 1` Sylow `q`-subgroups. -/
public lemma Steinberg.card_sylows (K : Steinberg r s h k ε q Φ F) [hqf : Fact q.Prime] :
    Nat.card (Sylow q G) = q + 1 := by
  classical
  have : Fintype (Sylow q G) := Fintype.ofFinite _
  have h1 : ∑ P : Sylow q G, ((zeroSet F).filter fun x ↦ x ∈ P).card = (zeroSet F).card := by
    have h2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (univ : Finset (Sylow q G))) (t := zeroSet F) (fun P x ↦ x ∈ P)
    unfold bipartiteAbove bipartiteBelow at h2
    rw [h2, card_eq_sum_ones]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [card_eq_one]
    have hx1 := (mem_oddSet.mp (mem_zeroSet.mp hx).1).1
    have hpg : IsPGroup q (Subgroup.zpowers x) := by
      refine IsPGroup.of_card (n := 1) ?_
      rw [Nat.card_zpowers, K.orderOf_mem.mp hx, pow_one]
    obtain ⟨P, hP⟩ := hpg.exists_le_sylow
    have hxP : x ∈ P := hP (Subgroup.mem_zpowers x)
    refine ⟨P, ?_⟩
    ext Q
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hQ; exact K.sylow_eq hx1 hQ hxP
    · rintro rfl; exact hxP
  have h2 : ∀ P : Sylow q G, ((zeroSet F).filter fun x ↦ x ∈ P).card = q - 1 := by
    intro P
    have h3 : (zeroSet F).filter (fun x ↦ x ∈ P) = (univ.filter fun x ↦ x ∈ P).erase 1 := by
      ext x
      simp only [mem_filter, mem_erase, mem_univ, true_and]
      constructor
      · rintro ⟨h4, h5⟩
        exact ⟨(mem_oddSet.mp (mem_zeroSet.mp h4).1).1, h5⟩
      · rintro ⟨h4, h5⟩
        refine ⟨K.orderOf_mem.mpr ?_, h5⟩
        have h6 : orderOf x ∣ q := by
          rw [← K.card_sylow P]
          exact Subgroup.orderOf_dvd_natCard (P : Subgroup G) h5
        rcases (Nat.dvd_prime hqf.out).mp h6 with h7 | h7
        · exact absurd (orderOf_eq_one_iff.mp h7) h4
        · exact h7
    rw [h3, card_erase_of_mem (by simp [one_mem]), ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    congr 1
    exact K.card_sylow P
  rw [sum_congr rfl fun P _ ↦ h2 P, sum_const, card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card] at h1
  have h3 := K.card_zeroSet
  have hq1 := hqf.out.one_lt
  have h4 : Nat.card (Sylow q G) * (q - 1) = (q + 1) * (q - 1) := by
    rw [h1]
    zify [hq1.le]
    rw [h3]; ring
  exact Nat.eq_of_mul_eq_mul_right (by omega) h4

/-- Under the `Steinberg` hypotheses with `q` prime, a nonidentity element of a Sylow `q`-subgroup
fixes no other Sylow `q`-subgroup by conjugation. -/
public lemma Steinberg.eq_of_smul (K : Steinberg r s h k ε q Φ F) [hqf : Fact q.Prime]
    {P Q : Sylow q G}
    {x : G} (hx : x ≠ 1) (hP : x ∈ P) (hQ : x • Q = Q) : P = Q := by
  have h1 : x ∈ Subgroup.normalizer ((Q : Subgroup G) : Set G) := by
    rwa [Sylow.smul_eq_iff_mem_normalizer] at hQ
  have hx1 : x ∈ zeroSet F := by
    refine K.orderOf_mem.mpr ?_
    have h6 : orderOf x ∣ q := by
      rw [← K.card_sylow P]
      exact Subgroup.orderOf_dvd_natCard (P : Subgroup G) hP
    rcases (Nat.dvd_prime hqf.out).mp h6 with h7 | h7
    · exact absurd (orderOf_eq_one_iff.mp h7) hx
    · exact h7
  have hpg : IsPGroup q (Subgroup.zpowers x) := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_zpowers, K.orderOf_mem.mp hx1, pow_one]
  have h2 := hpg.inf_normalizer_sylow Q
  have h3 : x ∈ (Subgroup.zpowers x ⊓ (Q : Subgroup G) : Subgroup G) := by
    rw [← h2]
    exact ⟨Subgroup.mem_zpowers x, h1⟩
  exact K.sylow_eq hx hP h3.2

end DihedralOrder

end NilpotentMaximal.Internal
