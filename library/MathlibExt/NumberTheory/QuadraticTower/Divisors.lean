/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Units

/-!
# Finite sets of places and principal divisors
-/

public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset
open scoped nonZeroDivisors Pointwise

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

@[expose] def ord (v : PrimeAt K) (x : Kˣ) : ℤ := -WithZero.log (v.valuation K (x : K))

private theorem val_ne (v : PrimeAt K) (x : Kˣ) : v.valuation K (x : K) ≠ 0 :=
  by simp [_root_.Units.ne_zero]

theorem val_ord (v : PrimeAt K) (x : Kˣ) : v.valuation K (x : K) = WithZero.exp (-ord v x) := by
  rw [ord, neg_neg, WithZero.exp_log (val_ne _ _)]

theorem ord_zero_iff (v : PrimeAt K) (x : Kˣ) : ord v x = 0 ↔ v.valuation K (x : K) = 1 := by
  rw [val_ord, WithZero.exp_eq_one, neg_eq_zero]

@[simp] theorem ord_mul (v : PrimeAt K) (x y : Kˣ) : ord v (x * y) = ord v x + ord v y := by
  simp [ord, WithZero.log_mul, _root_.Units.ne_zero, add_comm]

@[simp] theorem ord_div (v : PrimeAt K) (x y : Kˣ) : ord v (x / y) = ord v x - ord v y := by
  simp [ord, WithZero.log_div, _root_.Units.ne_zero, sub_eq_add_neg, add_comm]

@[simp] theorem ord_one (v : PrimeAt K) : ord v 1 = 0 := by simp [ord]

@[simp] theorem ord_pow (v : PrimeAt K) (x : Kˣ) (n : ℕ) : ord v (x ^ n) = n * ord v x := by
  simp [ord, WithZero.log_pow]

@[simp] private theorem ord_zpow (v : PrimeAt K) (x : Kˣ) (n : ℤ) : ord v
    (x ^ n) = n * ord v x := by
  simp [ord, WithZero.log_zpow]

theorem ord_prod (v : PrimeAt K) {ι : Type*} (s : Finset ι) (x : ι → Kˣ) :
    ord v (∏ i ∈ s, x i) = ∑ i ∈ s, ord v (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha, sum_insert ha, ord_mul, ih]

theorem mem_SU_iff {S : Finset (PrimeAt K)} {x : Kˣ} :
    x ∈ SU S ↔ ∀ v ∉ S, ord v x = 0 := by simp only [mem_SU, ord_zero_iff]

theorem su_mono {S T : Finset (PrimeAt K)} (h : S ⊆ T) : SU S ≤ SU T :=
  fun _ hx v hv => hx v (fun vs => hv (h vs))

theorem su_of_sq {S : Finset (PrimeAt K)} {x : Kˣ} (h : x ^ 2 ∈ SU S) : x ∈ SU S := by
  refine mem_SU_iff.mpr fun v hv => ?_
  have := mem_SU_iff.mp h v hv
  rw [ord_pow] at this
  omega

theorem exists_ord_eq (v : PrimeAt K) (n : ℤ) : ∃ x : Kˣ, ord v x = n := by
  obtain ⟨x, hx⟩ := v.valuation_surjective K (WithZero.exp (-n))
  have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact WithZero.coe_ne_zero hx.symm
  refine ⟨_root_.Units.mk0 x hx0, ?_⟩
  simp [ord, hx]

theorem finite_ord (x : Kˣ) : {v : PrimeAt K | ord v x ≠ 0}.Finite := by
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective (𝓞 K) (x : K)
  have ha : a ≠ 0 := by intro h; apply x.ne_zero; rw [← he, h, map_zero, zero_div]
  have hf (z : 𝓞 K) (hz : z ≠ 0) := Ideal.finite_factors
    (show Ideal.span {z} ≠ 0 by rwa [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot])
  apply ((hf a ha).union (hf b (nonZeroDivisors.ne_zero hb))).subset
  intro v hv
  by_contra hn
  apply hv
  rw [ord_zero_iff, ← he, map_div₀]
  have hv1 (z : 𝓞 K) (h : ¬v.asIdeal ∣ Ideal.span {z}) :
      v.valuation K (algebraMap (𝓞 K) K z) = 1 := by
    rwa [v.valuation_eq_one_iff_notMem, ← v.asIdeal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
  rw [hv1 a (fun h => hn (Or.inl h)), hv1 b (fun h => hn (Or.inr h)), div_one]

open Classical in
@[expose] def Large (S : Finset (PrimeAt K)) : Prop :=
  ∀ v : PrimeAt K, ∃ x : Kˣ, ∀ w ∉ S, ord w x = if w = v then 1 else 0

theorem Large.mono {S T : Finset (PrimeAt K)} (h : Large S) (hst : S ⊆ T) : Large T := by
  intro v
  obtain ⟨x, hx⟩ := h v
  exact ⟨x, fun w hw => hx w (fun ws => hw (hst ws))⟩

open Classical in
theorem mult_primeAt (v w : PrimeAt K) :
    multiplicity w.asIdeal v.asIdeal = if w = v then 1 else 0 := by
  split_ifs with h
  · subst v; exact multiplicity_self (FiniteMultiplicity.of_prime_left w.prime w.ne_bot)
  · rw [multiplicity_eq_zero (FiniteMultiplicity.of_prime_left w.prime v.ne_bot)]
    intro hd
    exact h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top
      (Ideal.le_of_dvd hd)).symm)

theorem exists_large (K : Type*) [Field K] [NumberField K] : ∃ S : Finset (PrimeAt K), Large S := by
  choose I hI using (ClassGroup.mk0_surjective (R := 𝓞 K))
  have hf := Set.finite_iUnion fun c => Ideal.finite_factors (nonZeroDivisors.ne_zero (I c).2)
  refine ⟨hf.toFinset, fun v => ?_⟩
  let P : (Ideal (𝓞 K))⁰ := ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  let c := (ClassGroup.mk0 P)⁻¹
  obtain ⟨a, ha, he⟩ := (ClassGroup.mk0_eq_mk0_inv_iff (I := P) (J := I c)).mp
    (by rw [hI]; exact (inv_inv _).symm)
  refine ⟨_root_.Units.mk0 (algebraMap (𝓞 K) K a) (by simpa using ha), fun w hw => ?_⟩
  have hn : ¬w.asIdeal ∣ (I c).val := fun h => hw (hf.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨c, h⟩))
  change -WithZero.log (w.valuation K (algebraMap (𝓞 K) K a)) = _
  rw [HeightOneSpectrum.valuation_of_algebraMap, w.intValuation_eq_exp_neg_multiplicity ha,
    WithZero.log_exp, neg_neg, ← he,
    multiplicity_mul w.prime (FiniteMultiplicity.of_prime_left w.prime
      (mul_ne_zero (nonZeroDivisors.ne_zero P.2) (nonZeroDivisors.ne_zero (I c).2))),
    (multiplicity_eq_zero (FiniteMultiplicity.of_prime_left w.prime
      (nonZeroDivisors.ne_zero (I c).2))).mpr hn, add_zero, show P.val = v.asIdeal from rfl,
    mult_primeAt]
  split <;> rfl

theorem Large.principal {S : Finset (PrimeAt K)} (h : Large S) (d : PrimeAt K → ℤ)
    (hd : {v | d v ≠ 0}.Finite) : ∃ x : Kˣ, ∀ w ∉ S, ord w x = d w := by
  classical
  choose u hu using h
  refine ⟨∏ v ∈ hd.toFinset, u v ^ d v, fun w hw => ?_⟩
  rw [ord_prod]
  simp_rw [ord_zpow, fun v => hu v w hw, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  split_ifs with he
  · rfl
  · exact (not_not.mp (mt hd.mem_toFinset.mpr he)).symm

section Extension

variable [Algebra K L]

abbrev incl (K L : Type*) [Field K] [Field L] [Algebra K L] : Kˣ →* Lˣ :=
  _root_.Units.map (algebraMap K L).toMonoidHom

theorem incl_inj (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Function.Injective (incl K L) := _root_.Units.map_injective (algebraMap K L).injective

abbrev below (K : Type*) [Field K] [Algebra K L] (w : PrimeAt L) : PrimeAt K :=
  w.under (𝓞 K)

omit [NumberField K] [NumberField L] in
theorem over_iff (v : PrimeAt K) (w : PrimeAt L) :
    below K w = v ↔ w.asIdeal.LiesOver v.asIdeal := by
  rw [HeightOneSpectrum.ext_iff]
  exact ⟨fun h => ⟨h.symm⟩, fun h => h.over.symm⟩

omit [NumberField K] in
theorem exists_fibre (L : Type*) [Field L] [Algebra K L] (v : PrimeAt K) :
    ∃ w : PrimeAt L, below K w = v := by
  obtain ⟨⟨w, hw, hwv⟩⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 L)
  exact ⟨⟨w, hw, Ideal.ne_bot_of_mem_primesOver v.ne_bot ⟨hw, hwv⟩⟩,
    HeightOneSpectrum.ext hwv.over.symm⟩

private theorem finite_fibre (L : Type*) [Field L] [NumberField L] [Algebra K L] (v : PrimeAt K) :
    {w : PrimeAt L | below K w = v}.Finite := by
  have hf := Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot (S := 𝓞 L) v.ne_bot)
  apply hf.subset
  intro w hw
  have h := (over_iff v w).mp hw
  exact (Ideal.liesOver_iff_dvd_map w.isPrime.ne_top).mp h

def fibre (L : Type*) [Field L] [NumberField L] [Algebra K L] (v : PrimeAt K) :
    Finset (PrimeAt L) :=
  (finite_fibre L v).toFinset

@[simp] theorem mem_over {v : PrimeAt K} {w : PrimeAt L} : w ∈ fibre L v ↔ below K w = v :=
  Set.Finite.mem_toFinset _

open Classical in
@[expose] def above (L : Type*) [Field L] [NumberField L] [Algebra K L] (S : Finset (PrimeAt K)) :=
  S.biUnion (fibre L)

@[simp] theorem mem_above {S : Finset (PrimeAt K)} {w : PrimeAt L} :
    w ∈ above L S ↔ below K w ∈ S := by simp [above]

theorem card_above (L : Type*) [Field L] [NumberField L] [Algebra K L] (S : Finset (PrimeAt K)) :
    #(above L S) = ∑ v ∈ S, #(fibre L v) := by
  classical
  apply card_biUnion
  intro v _ u _ h
  exact disjoint_left.mpr fun _ hw hw' => h ((mem_over.mp hw).symm.trans (mem_over.mp hw'))

theorem ram_pos (K : Type*) [Field K] [Algebra K L] (w : PrimeAt L) :
    0 < w.asIdeal.ramificationIdx (𝓞 K) :=
  by
    have : w.asIdeal.LiesOver (below K w).asIdeal := ⟨rfl⟩
    exact Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal (below K w).ne_bot

theorem ord_incl (w : PrimeAt L) (x : Kˣ) :
    ord w (incl K L x) = w.asIdeal.ramificationIdx (𝓞 K) * ord (below K w) x := by
  have : w.asIdeal.LiesOver (below K w).asIdeal := ⟨rfl⟩
  change -WithZero.log (w.valuation L (algebraMap K L x)) = _
  rw [← HeightOneSpectrum.valuation_liesOver L (below K w) w, WithZero.log_pow, nsmul_eq_mul,
    ord, mul_neg]

theorem incl_mem_SU {S : Finset (PrimeAt K)} (x : Kˣ) : incl K L x ∈ SU (above L S) ↔ x ∈ SU S := by
  rw [mem_SU_iff, mem_SU_iff]
  constructor
  · intro h v hv
    obtain ⟨w, hw⟩ := exists_fibre L v
    have he := h w (by simpa [hw] using hv)
    rw [ord_incl, hw, mul_eq_zero] at he
    exact he.resolve_left (by exact_mod_cast (ram_pos K w).ne')
  · intro h w hw
    rw [ord_incl, h (below K w) (mt mem_above.mpr hw), mul_zero]

end Extension

end NumberField.QuadraticTower.Internal
