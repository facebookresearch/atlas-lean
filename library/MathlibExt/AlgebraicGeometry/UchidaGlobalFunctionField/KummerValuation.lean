/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Valuation subrings in a Kummer extension

Let `ℓ` be a prime and `A` a valuation subring of a field `E` such that `1 + x` is an `ℓ`-th power
for every nonzero `x` of the maximal ideal of `A`, and let `α ^ ℓ` be an element of `E` that is not
an `ℓ`-th power in `E`. Then any two valuation subrings of a field containing `E` and `α` that lie
over `A` agree on the elements `∑ i < ℓ, a i * α ^ i` with `a i ∈ E`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

variable {E L : Type*} [Field E] [Field L] [Algebra E L]

private theorem mem_of_pow_mem (B : ValuationSubring L) {n : ℕ} (hn : n ≠ 0) {t : L}
    (ht : t ^ n ∈ B) : t ∈ B := by
  rcases B.mem_or_inv_mem t with h | h
  · exact h
  · rcases eq_or_ne t 0 with rfl | ht0
    · exact zero_mem B
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have he : t = t ^ (m + 1) * t⁻¹ ^ m := by
        rw [inv_pow, pow_succ, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ ht0), one_mul]
      rw [he]
      exact mul_mem ht (pow_mem h _)

private theorem mem_iff_algebraMap_mem (B : ValuationSubring L) {A : ValuationSubring E}
    (hB : B.comap (algebraMap E L) = A) (e : E) : e ∈ A ↔ algebraMap E L e ∈ B := by
  rw [← hB]
  rfl

private theorem valuation_ne_of_ramified {ℓ : ℕ} (hℓ : ℓ.Prime) (B : ValuationSubring L)
    {A : ValuationSubring E} (hB : B.comap (algebraMap E L) = A) {α : L} {x : E}
    (hx : α ^ ℓ = algebraMap E L x)
    (hram : ∀ y : E, y ≠ 0 → ¬ (x / y ^ ℓ ∈ A ∧ y ^ ℓ / x ∈ A))
    {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) {i j : ℕ} (hij : i < j) (hjℓ : j < ℓ) :
    B.valuation (algebraMap E L a * α ^ i) ≠ B.valuation (algebraMap E L b * α ^ j) := by
  intro heq
  set w := B.valuation
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hram 1 one_ne_zero (by simp)
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hℓ.ne_zero, eq_comm, map_eq_zero] at hx
    exact hx0 hx
  have hfa : algebraMap E L a ≠ 0 := (map_ne_zero _).mpr ha
  have hfb : algebraMap E L b ≠ 0 := (map_ne_zero _).mpr hb
  have hfx : algebraMap E L x ≠ 0 := (map_ne_zero _).mpr hx0
  -- `ε = (b / a) α ^ (j - i)` has valuation one
  set k := j - i with hk
  set ε : L := algebraMap E L (b / a) * α ^ k with hε
  have hεw : w ε = 1 := by
    have hαi : α ^ j = α ^ i * α ^ k := by rw [← pow_add, hk, Nat.add_sub_cancel' hij.le]
    have h1 : algebraMap E L b * α ^ j = algebraMap E L a * α ^ i * ε := by
      rw [hε, hαi, map_div₀]
      field_simp
    rw [h1, map_mul] at heq
    have hne : w (algebraMap E L a * α ^ i) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (mul_ne_zero hfa (pow_ne_zero _ hα0))
    exact (mul_eq_left₀ hne).mp heq.symm
  -- `k` is invertible modulo `ℓ`
  have hcop : Nat.Coprime k ℓ := by
    rw [Nat.coprime_comm, hℓ.coprime_iff_not_dvd]
    intro hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hℓ.one_lt
  obtain ⟨n, hkm⟩ : ∃ n, k * m = ℓ * n + 1 := ⟨k * m / ℓ, by
    have := Nat.div_add_mod (k * m) ℓ
    rw [hm] at this
    omega⟩
  -- `α = ε ^ m * e₀` with `e₀ ∈ E`
  set e₀ : E := (a / b) ^ m / x ^ n with he₀
  have he₀0 : e₀ ≠ 0 := div_ne_zero (pow_ne_zero _ (div_ne_zero ha hb)) (pow_ne_zero _ hx0)
  have hαe : α = ε ^ m * algebraMap E L e₀ := by
    have hαkm : α ^ (k * m) = algebraMap E L x ^ n * α := by
      rw [hkm, pow_succ, pow_mul, hx]
    rw [hε, mul_pow, ← pow_mul, hαkm, he₀]
    simp only [map_div₀, map_pow]
    field_simp
    rw [← mul_pow, div_mul_div_comm, mul_comm (algebraMap E L b) (algebraMap E L a),
      div_self (mul_ne_zero hfa hfb), one_pow]
  have hwα : w α = w (algebraMap E L e₀) := by
    rw [hαe, map_mul, map_pow, hεw, one_pow, one_mul]
  -- so `x / e₀ ^ ℓ` is a unit of `A`
  have hwx : w (algebraMap E L x) = w (algebraMap E L (e₀ ^ ℓ)) := by
    rw [← hx, map_pow, hwα, map_pow, map_pow]
  have hfe : algebraMap E L (e₀ ^ ℓ) ≠ 0 := (map_ne_zero _).mpr (pow_ne_zero _ he₀0)
  have hwe : w (algebraMap E L (e₀ ^ ℓ)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hfe
  apply hram e₀ he₀0
  constructor
  · rw [mem_iff_algebraMap_mem B hB, ← B.valuation_le_one_iff, map_div₀, map_div₀, hwx,
      div_self hwe]
  · rw [mem_iff_algebraMap_mem B hB, ← B.valuation_le_one_iff, map_div₀, map_div₀, hwx,
      div_self hwe]

private theorem mem_iff_of_ramified {ℓ : ℕ} (hℓ : ℓ.Prime) (B : ValuationSubring L)
    {A : ValuationSubring E} (hB : B.comap (algebraMap E L) = A) {α : L} {x : E}
    (hx : α ^ ℓ = algebraMap E L x)
    (hram : ∀ y : E, y ≠ 0 → ¬ (x / y ^ ℓ ∈ A ∧ y ^ ℓ / x ∈ A)) (a : ℕ → E) :
    (∑ i ∈ Finset.range ℓ, algebraMap E L (a i) * α ^ i) ∈ B ↔
      ∀ i < ℓ, a i ^ ℓ * x ^ i ∈ A := by
  classical
  set t : ℕ → L := fun i => algebraMap E L (a i) * α ^ i with ht
  have hterm : ∀ i, t i ∈ B ↔ a i ^ ℓ * x ^ i ∈ A := fun i => by
    have htpow : t i ^ ℓ = algebraMap E L (a i ^ ℓ * x ^ i) := by
      rw [ht]
      dsimp only
      rw [mul_pow, ← pow_mul, mul_comm i ℓ, pow_mul, hx, map_mul, map_pow, map_pow]
    rw [mem_iff_algebraMap_mem B hB, ← htpow]
    exact ⟨fun h => pow_mem h _, mem_of_pow_mem B hℓ.ne_zero⟩
  refine ⟨fun hz i hi => (hterm i).mp ?_, fun h =>
    sum_mem fun i hi => (hterm i).mpr (h i (Finset.mem_range.mp hi))⟩
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.range ℓ)
    (fun i => B.valuation (t i)) ⟨0, Finset.mem_range.mpr hℓ.pos⟩
  have hij := hjmax i (Finset.mem_range.mpr hi)
  rw [← B.valuation_le_one_iff]
  by_cases h0 : t j = 0
  · rw [h0, map_zero] at hij
    exact hij.trans zero_le
  have haj : a j ≠ 0 := fun h => h0 (by simp [ht, h])
  have hsum : B.valuation (∑ i ∈ Finset.range ℓ, t i) = B.valuation (t j) := by
    refine Valuation.map_sum_eq_of_lt _ hj fun i' hi' => ?_
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi'
    refine lt_of_le_of_ne (hjmax i' hi'.1) ?_
    by_cases hi0 : t i' = 0
    · rw [hi0, map_zero]
      exact ((Valuation.ne_zero_iff _).mpr h0).symm
    have hai : a i' ≠ 0 := fun h => hi0 (by simp [ht, h])
    rcases lt_or_gt_of_ne hi'.2 with hlt | hlt
    · exact valuation_ne_of_ramified hℓ B hB hx hram hai haj hlt (Finset.mem_range.mp hj)
    · exact (valuation_ne_of_ramified hℓ B hB hx hram haj hai hlt
        (Finset.mem_range.mp hi'.1)).symm
  have hz' := (B.valuation_le_one_iff _).mpr hz
  rw [hsum] at hz'
  exact hij.trans hz'

open Polynomial in
private theorem valuation_lt_one_of_residue {ℓ : ℕ} (hℓ : ℓ.Prime) (B : ValuationSubring L)
    {A : ValuationSubring E} (hB : B.comap (algebraMap E L) = A) {β : L} {u : E}
    (hu : β ^ ℓ = algebraMap E L u) (huA : u ∈ A)
    (hres : ∀ c ∈ A, B.valuation (algebraMap E L (u - c ^ ℓ)) = 1)
    (c : ℕ → E) (hc : ∀ i < ℓ, c i ∈ A)
    (hsum : B.valuation (∑ i ∈ Finset.range ℓ, algebraMap E L (c i) * β ^ i) < 1) :
    ∀ i < ℓ, B.valuation (algebraMap E L (c i)) < 1 := by
  classical
  have hmemA := mem_iff_algebraMap_mem B hB
  have hβB : β ∈ B := mem_of_pow_mem B hℓ.ne_zero (hu ▸ (hmemA u).mp huA)
  let ι : A →+* B := (algebraMap E L).restrict A B fun a ha => (hmemA a).mp ha
  have hι : ∀ a : A, ((ι a : B) : L) = algebraMap E L a := fun _ => rfl
  have hιloc : IsLocalHom ι := by
    refine ⟨fun a ha => ?_⟩
    have ha0 : (a : E) ≠ 0 := by
      rintro h0
      have : ι a = 0 := Subtype.ext (by rw [hι, h0, map_zero]; rfl)
      rw [this] at ha
      exact not_isUnit_zero ha
    have hw : B.valuation (algebraMap E L a) = 1 := by
      rw [← hι]
      exact (B.valuation_eq_one_iff _).mp ha
    have hinv : (a : E)⁻¹ ∈ A := by
      rw [hmemA, ← B.valuation_le_one_iff, map_inv₀, map_inv₀, hw, inv_one]
    exact IsUnit.of_mul_eq_one (⟨_, hinv⟩ : A) (Subtype.ext (mul_inv_cancel₀ ha0))
  -- residues of elements of `A`
  have hres0 : ∀ a : A, IsLocalRing.residue A a = 0 ↔
      B.valuation (algebraMap E L a) < 1 := by
    intro a
    rw [IsLocalRing.residue_eq_zero_iff, ← hι, ← B.valuation_lt_one_iff,
      IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      mem_nonunits_iff]
    exact ⟨fun h h' => h (isUnit_of_map_unit ι a h'), fun h h' => h (h'.map ι)⟩
  let : Algebra (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) :=
    (IsLocalRing.ResidueField.map ι).toAlgebra
  set β' : B := ⟨β, hβB⟩
  set u' : A := ⟨u, huA⟩
  set γ := IsLocalRing.residue B β'
  set ū := IsLocalRing.residue A u'
  have hγ : γ ^ ℓ = algebraMap _ _ ū := by
    change γ ^ ℓ = IsLocalRing.ResidueField.map ι ū
    rw [IsLocalRing.ResidueField.map_residue, ← map_pow]
    congr 1
    exact Subtype.ext hu
  have hirr : Irreducible (X ^ ℓ - C ū) := by
    refine irreducible_X_pow_sub_C_of_prime hℓ fun b hb => ?_
    obtain ⟨c', rfl⟩ := IsLocalRing.residue_surjective b
    have h0 : IsLocalRing.residue A (u' - c' ^ ℓ) = 0 := by
      rw [map_sub, map_pow, hb, sub_self]
    rw [hres0] at h0
    have h1 := hres c' c'.2
    change B.valuation (algebraMap E L ((u' : E) - (c' : E) ^ ℓ)) = 1 at h1
    change B.valuation (algebraMap E L ((u' : E) - (c' : E) ^ ℓ)) < 1 at h0
    rw [h1] at h0
    exact lt_irrefl _ h0
  have hmin : X ^ ℓ - C ū = minpoly (IsLocalRing.ResidueField A) γ :=
    minpoly.eq_of_irreducible_of_monic hirr (by simp [hγ]) (monic_X_pow_sub_C ū hℓ.ne_zero)
  -- the polynomial `P = ∑ c̄ i X ^ i`
  let cA : ℕ → A := fun i => if h : i < ℓ then ⟨c i, hc i h⟩ else 0
  have hcA : ∀ i ∈ Finset.range ℓ, ((cA i : A) : E) = c i := fun i hi => by
    simp [cA, Finset.mem_range.mp hi]
  set P : (IsLocalRing.ResidueField A)[X] :=
    ∑ i ∈ Finset.range ℓ, C (IsLocalRing.residue A (cA i)) * X ^ i
  have hPcoeff : ∀ m, P.coeff m = if m ∈ Finset.range ℓ then IsLocalRing.residue A (cA m)
      else 0 := fun m => by
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    exact Finset.sum_ite_eq (Finset.range ℓ) m _
  have hPdeg : P.degree < ℓ := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    simp [hPcoeff, Finset.mem_range, not_lt.mpr hm]
  have hPeval : aeval γ P = 0 := by
    have hsumB : (∑ i ∈ Finset.range ℓ, ι (cA i) * β' ^ i : B) ∈
        IsLocalRing.maximalIdeal B := by
      rw [B.valuation_lt_one_iff]
      convert hsum using 2
      push_cast
      exact Finset.sum_congr rfl fun i hi => by rw [hι, hcA i hi]
    rw [← IsLocalRing.residue_eq_zero_iff] at hsumB
    rw [← hsumB]
    simp only [P, map_sum, map_mul, aeval_C, aeval_X, map_pow, RingHom.algebraMap_toAlgebra,
      IsLocalRing.ResidueField.map_residue]
    rfl
  intro i hi
  by_contra hci
  have hci' : IsLocalRing.residue A (cA i) ≠ 0 := by
    rw [Ne, hres0, hcA i (Finset.mem_range.mpr hi)]
    exact hci
  have hP0 : P ≠ 0 := by
    intro h0
    have := hPcoeff i
    simp only [h0, coeff_zero, Finset.mem_range, hi, ↓reduceIte] at this
    exact hci' this.symm
  have hle := minpoly.degree_le_of_ne_zero (IsLocalRing.ResidueField A) γ hP0 hPeval
  rw [← hmin, degree_X_pow_sub_C hℓ.pos] at hle
  exact absurd (hle.trans_lt hPdeg) (lt_irrefl _)

private theorem mem_iff_of_unramified {ℓ : ℕ} (hℓ : ℓ.Prime) (B : ValuationSubring L)
    {A : ValuationSubring E} (hB : B.comap (algebraMap E L) = A) {β : L} {u : E}
    (hu : β ^ ℓ = algebraMap E L u) (huA : u ∈ A)
    (hres : ∀ c ∈ A, B.valuation (algebraMap E L (u - c ^ ℓ)) = 1) (b : ℕ → E) :
    (∑ i ∈ Finset.range ℓ, algebraMap E L (b i) * β ^ i) ∈ B ↔ ∀ i < ℓ, b i ∈ A := by
  classical
  have hmemA := mem_iff_algebraMap_mem B hB
  have hβB : β ∈ B := mem_of_pow_mem B hℓ.ne_zero (hu ▸ (hmemA u).mp huA)
  refine ⟨fun hz => ?_, fun h => sum_mem fun i hi =>
    mul_mem ((hmemA _).mp (h i (Finset.mem_range.mp hi))) (pow_mem hβB _)⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hi₀, hbi₀⟩ := hcon
  set w := B.valuation
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.range ℓ)
    (fun i => w (algebraMap E L (b i))) ⟨0, Finset.mem_range.mpr hℓ.pos⟩
  have hj1 : 1 < w (algebraMap E L (b j)) := by
    have h1 : 1 < w (algebraMap E L (b i₀)) := by
      rw [← not_le, B.valuation_le_one_iff, ← hmemA]
      exact hbi₀
    exact h1.trans_le (hjmax i₀ (Finset.mem_range.mpr hi₀))
  have hwj0 : w (algebraMap E L (b j)) ≠ 0 := (zero_lt_one.trans hj1).ne'
  have hbj0 : b j ≠ 0 := by
    rintro h
    rw [h, map_zero, map_zero] at hwj0
    exact hwj0 rfl
  set c : ℕ → E := fun i => b i / b j with hcdef
  have hc : ∀ i < ℓ, c i ∈ A := fun i hi => by
    rw [hmemA, ← B.valuation_le_one_iff, hcdef, map_div₀, map_div₀]
    exact div_le_one_of_le₀ (hjmax i (Finset.mem_range.mpr hi)) zero_le
  have hsum : w (∑ i ∈ Finset.range ℓ, algebraMap E L (c i) * β ^ i) < 1 := by
    have he : ∑ i ∈ Finset.range ℓ, algebraMap E L (c i) * β ^ i =
        (∑ i ∈ Finset.range ℓ, algebraMap E L (b i) * β ^ i) * (algebraMap E L (b j))⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcdef, map_div₀]
      ring
    rw [he, map_mul, map_inv₀]
    have hz1 := (B.valuation_le_one_iff _).mpr hz
    calc w (∑ i ∈ Finset.range ℓ, algebraMap E L (b i) * β ^ i) * (w (algebraMap E L (b j)))⁻¹
        ≤ 1 * (w (algebraMap E L (b j)))⁻¹ := by gcongr
      _ < 1 := by rw [one_mul]; exact inv_lt_one_of_one_lt₀ hj1
  have := valuation_lt_one_of_residue hℓ B hB hu huA hres c hc hsum j (Finset.mem_range.mp hj)
  simp only [hcdef, div_self hbj0, map_one, lt_self_iff_false] at this

-- Let `ℓ` be a prime such that `1 + x` is an `ℓ`-th power in `E` for every nonzero `x` of the
-- maximal ideal of `A`, and let `α ^ ℓ` be an element of `E` that is not an `ℓ`-th power in `E`.
-- Then valuation subrings lying over `A` agree on the sums `∑ i < ℓ, a i * α ^ i` with `a i ∈ E`.
theorem mem_iff_mem_of_kummer {ℓ : ℕ} (hℓ : ℓ.Prime) {A : ValuationSubring E}
    (hA : ∀ x : E, x⁻¹ ∉ A → ∃ y : E, y ^ ℓ = 1 + x) {α : L} {x : E}
    (hx : α ^ ℓ = algebraMap E L x) (hxn : ∀ y : E, y ^ ℓ ≠ x) (B₁ B₂ : ValuationSubring L)
    (h₁ : B₁.comap (algebraMap E L) = A) (h₂ : B₂.comap (algebraMap E L) = A) (a : ℕ → E) :
    (∑ i ∈ Finset.range ℓ, algebraMap E L (a i) * α ^ i) ∈ B₁ ↔
      (∑ i ∈ Finset.range ℓ, algebraMap E L (a i) * α ^ i) ∈ B₂ := by
  by_cases hram : ∀ y : E, y ≠ 0 → ¬ (x / y ^ ℓ ∈ A ∧ y ^ ℓ / x ∈ A)
  · rw [mem_iff_of_ramified hℓ B₁ h₁ hx hram, mem_iff_of_ramified hℓ B₂ h₂ hx hram]
  push Not at hram
  obtain ⟨y, hy0, hyA, hyA'⟩ := hram
  set u := x / y ^ ℓ with hudef
  set β := α / algebraMap E L y with hβdef
  have hfy : algebraMap E L y ≠ 0 := (map_ne_zero _).mpr hy0
  have hu : β ^ ℓ = algebraMap E L u := by
    rw [hβdef, hudef, div_pow, hx, map_div₀, map_pow]
  have hres : ∀ B : ValuationSubring L, B.comap (algebraMap E L) = A → ∀ c ∈ A,
      B.valuation (algebraMap E L (u - c ^ ℓ)) = 1 := by
    intro B hB c hc
    have hmemA := mem_iff_algebraMap_mem B hB
    set w := B.valuation
    have hwu : w (algebraMap E L u) = 1 := by
      have h1 : w (algebraMap E L u) ≤ 1 := (B.valuation_le_one_iff _).mpr ((hmemA u).mp hyA)
      have h2 : w (algebraMap E L u⁻¹) ≤ 1 := by
        rw [B.valuation_le_one_iff, ← hmemA, hudef, inv_div]
        exact hyA'
      rw [map_inv₀, map_inv₀] at h2
      have hx0 : x ≠ 0 := fun h => hxn 0 (by rw [h, zero_pow hℓ.ne_zero])
      have hu0 : w (algebraMap E L u) ≠ 0 := (Valuation.ne_zero_iff _).mpr
        ((map_ne_zero _).mpr (div_ne_zero hx0 (pow_ne_zero _ hy0)))
      exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.mpr hu0)).mp h2)
    have hle : w (algebraMap E L (u - c ^ ℓ)) ≤ 1 :=
      (B.valuation_le_one_iff _).mpr ((hmemA _).mp (sub_mem hyA (pow_mem hc _)))
    refine le_antisymm hle (not_lt.mp fun hlt => ?_)
    have hxy : x = u * y ^ ℓ := by rw [hudef, div_mul_cancel₀ _ (pow_ne_zero _ hy0)]
    by_cases hcu : u = c ^ ℓ
    · exact hxn (c * y) (by rw [mul_pow, ← hcu, hxy])
    have hwc : w (algebraMap E L (c ^ ℓ)) = 1 := by
      have : c ^ ℓ = u + -(u - c ^ ℓ) := by ring
      rw [this, map_add, Valuation.map_add_eq_of_lt_left _ (by rwa [map_neg, Valuation.map_neg,
        hwu]), hwu]
    have hc0 : c ^ ℓ ≠ 0 := by
      intro h0
      rw [h0, map_zero, map_zero] at hwc
      exact zero_ne_one hwc
    set m := (u - c ^ ℓ) / c ^ ℓ with hmdef
    have hm0 : m ≠ 0 := div_ne_zero (sub_ne_zero.mpr hcu) hc0
    have hwm : w (algebraMap E L m) < 1 := by
      rw [hmdef, map_div₀, map_div₀, hwc, div_one]
      exact hlt
    have hmA : m⁻¹ ∉ A := by
      rw [hmemA, ← B.valuation_le_one_iff, map_inv₀, map_inv₀, not_le]
      exact one_lt_inv_iff₀.mpr ⟨(Valuation.pos_iff _).mpr ((map_ne_zero _).mpr hm0), hwm⟩
    obtain ⟨z, hz⟩ := hA m hmA
    apply hxn (z * c * y)
    rw [mul_pow, mul_pow, hz, hxy, hmdef]
    field_simp
    ring
  have hsum : ∑ i ∈ Finset.range ℓ, algebraMap E L (a i) * α ^ i =
      ∑ i ∈ Finset.range ℓ, algebraMap E L (a i * y ^ i) * β ^ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hβdef, map_mul, map_pow, div_pow]
    field_simp
  rw [hsum, mem_iff_of_unramified hℓ B₁ h₁ hu hyA (hres B₁ h₁),
    mem_iff_of_unramified hℓ B₂ h₂ hu hyA (hres B₂ h₂)]

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
