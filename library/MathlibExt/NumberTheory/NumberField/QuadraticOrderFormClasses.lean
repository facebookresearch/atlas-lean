/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FormClassCorrespondence
public import MathlibExt.NumberTheory.NumberField.OrderClassGroup
public import MathlibExt.NumberTheory.NumberField.OrderOfConductor
public import Mathlib.NumberTheory.NumberField.ClassNumber
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

/-!
# The Gauss class number is the order of the class group of `ℤ + f𝒪_K`

Let `K` be an imaginary quadratic field with an embedding `σ : K →+* ℂ`, let `D < 0` and
`δ ∈ K` with `δ² = D`, `σ δ = i √|D|`, and assume that the ring of integers is
`𝒪_K = ℤ + ℤ (D + δ) / 2`. For a positive integer `f`, let `O = ℤ + f𝒪_K`
(`NumberField.orderOfConductor K f`). We prove:

* `NumberField.natCard_classGroup_orderOfConductor_eq_gaussClassNumber`: the class group of `O`
  (invertible fractional ideals modulo principal ones) has `h(f²D)` elements, where `h` is the
  Gauss class number `MetaMathlibExt.gaussClassNumber`;
* `NumberField.natCard_classGroup_integralClosure_eq_gaussClassNumber`: the case `f = 1`,
  `#Cl(𝒪_K) = h(D)`.

The proof sends an invertible fractional ideal `𝔟` of `O` to the lattice `σ(𝔟) ⊂ ℂ`. This lattice
is a proper ideal of the order `σ(O) = ℤ + ℤ (f²D + √(f²D)) / 2`; two ideals are equivalent
exactly when their lattices are homothetic, and every proper ideal of `σ(O)` is homothetic to the
image of the explicit invertible ideal `ℤa + ℤ(-b + fδ)/2` of a primitive form `(a, b, c)` of
discriminant `f²D`. The count of homothety classes is then
`BinaryQuadraticForm.formClasses_equiv_properIdealClasses`.

Sources: Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT, Fall 2023, Lecture 17, Lemma 17.9,
Theorem 17.10, Corollary 17.11 and Theorem 17.18; K. Conrad, *The conductor ideal of an order*,
Example 2.1 and Corollary 4.4.
-/

namespace NumberField

open Complex PeriodPair
open scoped Pointwise nonZeroDivisors

variable {K : Type*} [Field K]

section Generic

variable {O : Subalgebra ℤ K} [IsFractionRing O K]

/-- The fractional ideal `x𝔟`, as a set, is `x • 𝔟`. -/
private theorem coe_spanSingleton_mul (x : K) (I : FractionalIdeal O⁰ K) :
    ((FractionalIdeal.spanSingleton O⁰ x * I : FractionalIdeal O⁰ K) : Set K) =
      x • (I : Set K) := by
  ext y
  rw [SetLike.mem_coe, FractionalIdeal.mem_singleton_mul, Set.mem_smul_set]
  constructor
  · rintro ⟨y', hy', rfl⟩
    exact ⟨y', hy', rfl⟩
  · rintro ⟨y', hy', rfl⟩
    exact ⟨y', hy', rfl⟩

omit [IsFractionRing O K] in
/-- An invertible fractional ideal has a nonzero element. -/
private theorem exists_mem_ne_zero (I : (FractionalIdeal O⁰ K)ˣ) :
    ∃ x ∈ (I : FractionalIdeal O⁰ K), x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot (FractionalIdeal.coeToSubmodule_ne_bot.mpr I.ne_zero)

/-- Two invertible fractional ideals have the same class exactly when `𝔟' = x𝔟` with `x ≠ 0`. -/
private theorem classGroup_mk_eq_mk_iff (I J : (FractionalIdeal O⁰ K)ˣ) :
    ClassGroup.mk K I = ClassGroup.mk K J ↔
      ∃ x : K, x ≠ 0 ∧ (J : FractionalIdeal O⁰ K) =
        FractionalIdeal.spanSingleton O⁰ x * I := by
  constructor
  · intro h
    have h1 : ClassGroup.mk K (J * I⁻¹) = 1 := by
      rw [map_mul, map_inv, h, mul_inv_cancel]
    obtain ⟨⟨x, hx⟩⟩ := ClassGroup.mk_eq_one_iff.mp h1
    have hJI : ((J * I⁻¹ : (FractionalIdeal O⁰ K)ˣ) : FractionalIdeal O⁰ K) =
        FractionalIdeal.spanSingleton O⁰ x := by
      apply FractionalIdeal.coeToSubmodule_injective
      dsimp only
      rw [FractionalIdeal.coeToSubmodule_spanSingleton]
      exact hx
    have hJ : (J : FractionalIdeal O⁰ K) = FractionalIdeal.spanSingleton O⁰ x * I := by
      rw [← hJI, ← Units.val_mul, inv_mul_cancel_right]
    refine ⟨x, ?_, hJ⟩
    rintro rfl
    apply J.ne_zero
    rw [hJ, map_zero, zero_mul]
  · rintro ⟨x, hx, hJ⟩
    have hJ' : J = toPrincipalIdeal O K (Units.mk0 x hx) * I := by
      ext1
      rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, hJ]
    have h1 : ClassGroup.mk K (toPrincipalIdeal O K (Units.mk0 x hx)) = 1 := by
      refine ClassGroup.mk_eq_one_iff.mpr ⟨⟨x, ?_⟩⟩
      rw [coe_toPrincipalIdeal, Units.val_mk0, FractionalIdeal.coeToSubmodule_spanSingleton]
    rw [hJ', map_mul, h1, one_mul]

variable (σ : K →+* ℂ)

/-- Lattices `σ(𝔟)` and `σ(𝔟')` of invertible fractional ideals are homothetic exactly when `𝔟`
and `𝔟'` have the same class: a homothety factor lies in `σ(K)`. -/
private theorem isHomothetic_iff_classGroup_mk_eq (I J : (FractionalIdeal O⁰ K)ˣ)
    {L M : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' ((I : FractionalIdeal O⁰ K) : Set K))
    (hM : (M.lattice : Set ℂ) = σ '' ((J : FractionalIdeal O⁰ K) : Set K)) :
    L.IsHomothetic M ↔ ClassGroup.mk K I = ClassGroup.mk K J := by
  rw [classGroup_mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    rw [hL, hM] at h
    obtain ⟨i, hi, hi0⟩ := exists_mem_ne_zero I
    have hmem : c * σ i ∈ σ '' ((J : FractionalIdeal O⁰ K) : Set K) := by
      rw [h]
      exact Set.smul_mem_smul_set (Set.mem_image_of_mem σ hi)
    obtain ⟨j, -, hj⟩ := hmem
    have hσi : σ i ≠ 0 := (map_ne_zero σ).mpr hi0
    have hcx : σ (j / i) = c := by rw [map_div₀, hj, mul_div_cancel_right₀ _ hσi]
    refine ⟨j / i, fun h0 => hc (by rw [← hcx, h0, map_zero]), ?_⟩
    apply SetLike.coe_injective
    rw [coe_spanSingleton_mul]
    apply Set.image_injective.mpr σ.injective
    rw [Set.image_smul_distrib, hcx]
    exact h
  · rintro ⟨x, hx, hJ⟩
    refine ⟨σ x, (map_ne_zero σ).mpr hx, ?_⟩
    rw [hL, hM, hJ, coe_spanSingleton_mul, Set.image_smul_distrib]

/-- The lattice `σ(𝔟)` of an invertible fractional ideal `𝔟` of `O` is a proper ideal of `σ(O)`:
its multiplier ring is `σ(O)`, as invertibility gives `{x : x𝔟 ⊆ 𝔟} = O`. -/
private theorem isProperIdeal_of_lattice_eq (I : (FractionalIdeal O⁰ K)ˣ) {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' ((I : FractionalIdeal O⁰ K) : Set K)) :
    L.IsProperIdeal (O.toSubring.map σ) := by
  have hmem : ∀ z, z ∈ L.lattice ↔ z ∈ σ '' ((I : FractionalIdeal O⁰ K) : Set K) := fun z => by
    rw [← hL, SetLike.mem_coe]
  change L.endomorphismRing = _
  ext l
  rw [mem_endomorphismRing, Subring.mem_map]
  constructor
  · intro hl
    obtain ⟨i, hi, hi0⟩ := exists_mem_ne_zero I
    obtain ⟨j, -, hj⟩ := (hmem _).mp (hl (σ i) ((hmem _).mpr ⟨i, hi, rfl⟩))
    have hσi : σ i ≠ 0 := (map_ne_zero σ).mpr hi0
    have hσμ : σ (j / i) = l := by rw [map_div₀, hj, mul_div_cancel_right₀ _ hσi]
    have hμ : ∀ y ∈ (I : FractionalIdeal O⁰ K), j / i * y ∈ (I : FractionalIdeal O⁰ K) := by
      intro y hy
      obtain ⟨y', hy', e⟩ := (hmem _).mp (hl (σ y) ((hmem _).mpr ⟨y, hy, rfl⟩))
      have : y' = j / i * y := σ.injective (by rw [e, map_mul, hσμ])
      exact this ▸ hy'
    have hle : FractionalIdeal.spanSingleton O⁰ (j / i) * (I : FractionalIdeal O⁰ K) ≤ I := by
      intro y hy
      obtain ⟨y', hy', rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hy
      exact hμ y' hy'
    have h1 : FractionalIdeal.spanSingleton O⁰ (j / i) ≤ 1 :=
      calc FractionalIdeal.spanSingleton O⁰ (j / i)
          = FractionalIdeal.spanSingleton O⁰ (j / i) * ↑I * ↑I⁻¹ := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ ≤ ↑I * ↑I⁻¹ := mul_le_mul_left hle _
        _ = 1 := Units.mul_inv I
    obtain ⟨x', hx'⟩ :=
      (FractionalIdeal.mem_one_iff _).mp (h1 (FractionalIdeal.mem_spanSingleton_self _ _))
    refine ⟨j / i, ?_, hσμ⟩
    rw [Subalgebra.mem_toSubring, ← hx']
    exact x'.2
  · rintro ⟨o, ho, rfl⟩ z hz
    rw [hmem] at hz ⊢
    obtain ⟨i, hi, rfl⟩ := hz
    refine ⟨o * i, ?_, map_mul σ o i⟩
    have h := Submodule.smul_mem (I : FractionalIdeal O⁰ K).coeToSubmodule (⟨o, ho⟩ : O) hi
    exact h

/-- Two complex numbers `cω₁` and `cω₂`, with `c ≠ 0`, `ω₁` real and nonzero and `ω₂` not real,
are linearly independent over `ℝ`. -/
private theorem linearIndependent_mul_pair {c ω₁ ω₂ : ℂ} (hc : c ≠ 0) (h₁ : ω₁.im = 0)
    (h₁' : ω₁ ≠ 0) (h₂ : ω₂.im ≠ 0) : LinearIndependent ℝ ![c * ω₁, c * ω₂] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  rw [real_smul, real_smul] at h
  have h' : (s : ℂ) * ω₁ + t * ω₂ = 0 := by
    have : c * ((s : ℂ) * ω₁ + t * ω₂) = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left hc
  have him := congrArg Complex.im h'
  simp only [add_im, mul_im, ofReal_re, ofReal_im, h₁, zero_mul, mul_zero, add_zero,
    zero_im, zero_add] at him
  have ht : t = 0 := (mul_eq_zero.mp him).resolve_right h₂
  subst ht
  simp only [ofReal_zero, zero_mul, add_zero, mul_eq_zero, ofReal_eq_zero] at h'
  exact ⟨h'.resolve_right h₁', rfl⟩

omit [IsFractionRing O K] in
/-- **Hermite normal form.** If `O = ℤ + ℤw` with `σ w` not real, a submodule `N` of `K` contained
in `O` and containing a nonzero integer is `ℤa + ℤβ` with `a ≠ 0` an integer and `σ β` not
real. -/
private theorem exists_basis_of_le {w : K} (hw : ∀ x : K, x ∈ O ↔ ∃ m n : ℤ, x = m + n * w)
    (hσw : (σ w).im ≠ 0) (N : Submodule O K) (hNO : ∀ x ∈ N, x ∈ O) {n₀ : ℤ} (hn₀ : n₀ ≠ 0)
    (hn₀N : (n₀ : K) ∈ N) :
    ∃ a : ℤ, a ≠ 0 ∧ ∃ β : K, (σ β).im ≠ 0 ∧
      ∀ x : K, x ∈ N ↔ ∃ u v : ℤ, x = u * a + v * β := by
  have hwO : w ∈ O := (hw w).mpr ⟨0, 1, by simp⟩
  have hint : ∀ (k : ℤ) {x : K}, x ∈ N → (k : K) * x ∈ N := fun k x hx => by
    rw [← zsmul_eq_mul]
    exact zsmul_mem hx k
  have hwN : ∀ {x : K}, x ∈ N → w * x ∈ N := fun hx => N.smul_mem (⟨w, hwO⟩ : O) hx
  let A : Ideal ℤ :=
    { carrier := {m | (m : K) ∈ N}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Int.cast_add] at ha hb ⊢
        exact N.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c {m} hm => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Int.cast_mul] at hm ⊢
        exact hint c hm }
  let G : Ideal ℤ :=
    { carrier := {n | ∃ m : ℤ, (m : K) + n * w ∈ N}
      add_mem' := by
        rintro a b ⟨m, hm⟩ ⟨m', hm'⟩
        refine ⟨m + m', ?_⟩
        have := N.add_mem hm hm'
        push_cast
        convert this using 1
        ring
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c n ⟨m, hm⟩
        refine ⟨c * m, ?_⟩
        have := hint c hm
        simp only [smul_eq_mul, Int.cast_mul]
        convert this using 1
        ring }
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal A).principal
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal G).principal
  have hA : ∀ m : ℤ, (m : K) ∈ N ↔ ∃ k : ℤ, k * a = m := fun m => by
    change m ∈ A ↔ _
    rw [ha, Submodule.mem_span_singleton]
    simp only [smul_eq_mul]
  have hG : ∀ n : ℤ, (∃ m : ℤ, (m : K) + n * w ∈ N) ↔ ∃ k : ℤ, k * g = n := fun n => by
    change n ∈ G ↔ _
    rw [hg, Submodule.mem_span_singleton]
    simp only [smul_eq_mul]
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := (hA n₀).mp hn₀N
    rw [mul_zero] at hk
    exact hn₀ hk.symm
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := (hG n₀).mp ⟨0, by rw [Int.cast_zero, zero_add, mul_comm]; exact hwN hn₀N⟩
    rw [mul_zero] at hk
    exact hn₀ hk.symm
  obtain ⟨m₀, hm₀⟩ := (hG g).mpr ⟨1, one_mul g⟩
  refine ⟨a, ha0, m₀ + g * w, ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · simp only [map_add, map_intCast, map_mul, add_im, intCast_im, mul_im, intCast_re, zero_mul,
      add_zero, zero_add]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hg0) hσw
  · obtain ⟨m, n, rfl⟩ := (hw x).mp (hNO x hx)
    obtain ⟨k, rfl⟩ := (hG n).mp ⟨m, hx⟩
    obtain ⟨l, hl⟩ := (hA (m - k * m₀)).mp (by
      have := N.sub_mem hx (hint k hm₀)
      convert this using 1
      push_cast
      ring)
    refine ⟨l, k, ?_⟩
    have hl' : (l : K) * a = m - k * m₀ := by
      have := congrArg (Int.cast : ℤ → K) hl
      push_cast at this
      exact this
    push_cast
    linear_combination -hl'
  · rintro ⟨u, v, rfl⟩
    exact N.add_mem (hint u ((hA a).mpr ⟨1, one_mul a⟩)) (hint v hm₀)

/-- The lattice of an invertible fractional ideal: if `O = ℤ + ℤw` is an order with `σ w` not
real, then for every invertible fractional ideal `𝔟` of `O` the set `σ(𝔟)` is the lattice of a
period pair. -/
private theorem exists_periodPair_of_unit [NumberField K] (hO : IsOrder K O) {w : K}
    (hw : ∀ x : K, x ∈ O ↔ ∃ m n : ℤ, x = m + n * w) (hσw : (σ w).im ≠ 0)
    (I : (FractionalIdeal O⁰ K)ˣ) :
    ∃ L : PeriodPair, (L.lattice : Set ℂ) = σ '' ((I : FractionalIdeal O⁰ K) : Set K) := by
  obtain ⟨d, hd, hdI⟩ := (I : FractionalIdeal O⁰ K).isFractional
  have hd0 : (d : K) ≠ 0 := fun h => nonZeroDivisors.ne_zero hd (Subtype.ext h)
  have hσd : σ d ≠ 0 := (map_ne_zero σ).mpr hd0
  set N : FractionalIdeal O⁰ K := FractionalIdeal.spanSingleton O⁰ (d : K) * I with hNdef
  have hN : ∀ y, y ∈ N ↔ ∃ y' ∈ (I : FractionalIdeal O⁰ K), y = d * y' := fun y =>
    FractionalIdeal.mem_singleton_mul
  have hNO : ∀ y ∈ (N : Submodule O K), y ∈ O := by
    intro y hy
    obtain ⟨y', hy', rfl⟩ := (hN y).mp hy
    obtain ⟨r, hr⟩ := hdI y' hy'
    have e : algebraMap O K r = (d : K) * y' := hr.trans (Algebra.smul_def d y')
    rw [← e]
    exact r.2
  obtain ⟨i, hi, hi0⟩ := exists_mem_ne_zero I
  have hβ : (⟨d * i, hNO _ ((hN _).mpr ⟨i, hi, rfl⟩)⟩ : O) ≠ 0 := fun h =>
    mul_ne_zero hd0 hi0 (congrArg Subtype.val h)
  obtain ⟨m, hm, hmβ⟩ := hO.exists_natCast_mem_span_singleton hβ
  obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton'.mp hmβ
  have hγK : (γ : K) * (d * i) = (m : K) := by
    have := congrArg Subtype.val hγ
    simpa using this
  have hmN : (((m : ℤ)) : K) ∈ (N : Submodule O K) := by
    rw [Int.cast_natCast]
    refine (hN _).mpr ⟨γ * i, ?_, by rw [← hγK]; ring⟩
    exact Submodule.smul_mem (I : FractionalIdeal O⁰ K).coeToSubmodule γ hi
  obtain ⟨a, ha0, β, hβ, hNab⟩ :=
    exists_basis_of_le σ hw hσw (N : Submodule O K) hNO (by exact_mod_cast hm.ne') hmN
  refine ⟨⟨(σ d)⁻¹ * a, (σ d)⁻¹ * σ β, linearIndependent_mul_pair (inv_ne_zero hσd)
    (by simp) (by exact_mod_cast ha0) hβ⟩, ?_⟩
  ext z
  rw [SetLike.mem_coe, mem_lattice]
  constructor
  · rintro ⟨u, v, rfl⟩
    obtain ⟨y, hy, hyeq⟩ := (hN _).mp ((hNab ((u : K) * a + v * β)).mpr ⟨u, v, rfl⟩)
    refine ⟨y, hy, ?_⟩
    have : σ y = (σ d)⁻¹ * σ ((u : K) * a + v * β) := by
      rw [hyeq, map_mul, inv_mul_cancel_left₀ hσd]
    rw [this]
    simp only [map_add, map_mul, map_intCast]
    ring
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, v, huv⟩ := (hNab (d * y)).mp ((hN _).mpr ⟨y, hy, rfl⟩)
    refine ⟨u, v, ?_⟩
    have : σ y = (σ d)⁻¹ * σ (d * y) := by rw [map_mul, inv_mul_cancel_left₀ hσd]
    rw [this, huv]
    simp only [map_add, map_mul, map_intCast]
    ring

end Generic

/-- `√|f²D| = f √|D|`. -/
private theorem sqrt_abs_sq_mul (f : ℕ) (D : ℤ) :
    Real.sqrt |(((f : ℤ) ^ 2 * D : ℤ) : ℝ)| = f * Real.sqrt |(D : ℝ)| := by
  push_cast
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (f : ℝ) ^ 2),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- A complex number `x + iy` with `x, y` real vanishes only if `x = y = 0`. -/
private theorem eq_zero_of_ofReal_add_I_mul {x y : ℝ} (h : (x : ℂ) + Complex.I * y = 0) :
    x = 0 ∧ y = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
    add_zero, zero_re, add_im, mul_im, one_mul, zero_add, zero_im] at h1 h2
  exact ⟨h1, h2⟩

-- The statement and proof are copied from the private `bezout_three` of
-- `MathlibExt/NumberTheory/QuadraticForms/ProperIdealConj.lean`.
/-- Bézout's identity for three integers with `gcd(a, b, c) = 1`. -/
private theorem bezout_three {a b c : ℤ} (hprim : Int.gcd (Int.gcd a b : ℤ) c = 1) :
    ∃ s₁ s₂ s₃ : ℤ, a * s₁ + b * s₂ + c * s₃ = 1 := by
  have h1 := Int.gcd_eq_gcd_ab (Int.gcd a b : ℤ) c
  have h2 := Int.gcd_eq_gcd_ab a b
  rw [hprim] at h1
  refine ⟨a.gcdA b * (Int.gcd a b : ℤ).gcdA c, a.gcdB b * (Int.gcd a b : ℤ).gcdA c,
    (Int.gcd a b : ℤ).gcdB c, ?_⟩
  have h1' : (1 : ℤ) = (Int.gcd a b : ℤ) * (Int.gcd a b : ℤ).gcdA c +
      c * (Int.gcd a b : ℤ).gcdB c := by exact_mod_cast h1
  linear_combination -h1' - ((Int.gcd a b : ℤ).gcdA c) * h2

/-- If `D < 0`, `D % 4 ∈ {0, 1}` and `f > 0`, then `f²D` is an imaginary quadratic
discriminant. -/
private theorem isImaginaryQuadraticDiscriminant_sq_mul {D : ℤ} (hD : D < 0)
    (hD4 : D % 4 = 0 ∨ D % 4 = 1) (f : ℕ) (hf : 0 < f) :
    ImaginaryQuadraticDiscriminant.IsImaginaryQuadraticDiscriminant ((f : ℤ) ^ 2 * D) := by
  refine ⟨mul_neg_of_pos_of_neg (pow_pos (by exact_mod_cast hf) 2) hD, ?_⟩
  obtain ⟨p, hp | hp⟩ := Nat.even_or_odd' f
  · obtain ⟨X, hX⟩ : ∃ X : ℤ, (f : ℤ) ^ 2 * D = 4 * X :=
      ⟨p ^ 2 * D, by rw [hp]; push_cast; ring⟩
    omega
  · obtain ⟨q, r, rfl, hr⟩ : ∃ q r : ℤ, D = 4 * q + r ∧ (r = 0 ∨ r = 1) :=
      ⟨D / 4, D % 4, by omega, hD4⟩
    obtain ⟨X, hX⟩ : ∃ X : ℤ, (f : ℤ) ^ 2 * (4 * q + r) = 4 * X + r :=
      ⟨(p ^ 2 + p) * (4 * q + r) + q, by rw [hp]; push_cast; ring⟩
    omega

section Quadratic

variable [NumberField K]

/-- With `𝒪_K = ℤ + ℤ(D + δ)/2`, the subring `ℤ + f𝒪_K` is `ℤ + ℤ f(D + δ)/2` (for `f = 0` it
is `ℤ`). -/
private theorem mem_orderOfConductor_iff {D : ℤ} {δ : K}
    (h𝒪 : ∀ x : K, x ∈ integralClosure ℤ K ↔ ∃ a b : ℤ, x = a + b * ((D + δ) / 2)) (f : ℕ)
    (x : K) : x ∈ orderOfConductor K f ↔ ∃ m n : ℤ, x = m + n * (f * ((D + δ) / 2)) := by
  rw [mem_orderOfConductor]
  constructor
  · rintro ⟨m, y, hy, rfl⟩
    obtain ⟨a, b, rfl⟩ := (h𝒪 y).mp hy
    exact ⟨m + f * a, b, by push_cast; ring⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n * ((D + δ) / 2), (h𝒪 _).mpr ⟨0, n, by push_cast; ring⟩, by ring⟩

/-- `σ((D + δ)/2) = (D + i√|D|)/2`, for the choice of sign `σ δ = i√|D|`. -/
private theorem map_half_add (σ : K →+* ℂ) {D : ℤ} {δ : K}
    (hσ : σ δ = Complex.I * (Real.sqrt |(D : ℝ)| : ℂ)) :
    σ ((D + δ) / 2) = (D + Complex.I * (Real.sqrt |(D : ℝ)| : ℂ)) / 2 := by
  rw [map_div₀, map_add, map_intCast, hσ, map_ofNat]

/-- `D ≡ 0, 1 (mod 4)` when `δ² = D`, `D < 0` and `𝒪_K = ℤ + ℤ(D + δ)/2`: the square of
`(D + δ)/2` is `D (D + δ)/2 + (D - D²)/4`. -/
private theorem emod_four_of_integralClosure (σ : K →+* ℂ) {D : ℤ} (hD : D < 0) {δ : K}
    (hδ : δ ^ 2 = D) (hσ : σ δ = Complex.I * (Real.sqrt |(D : ℝ)| : ℂ))
    (h𝒪 : ∀ x : K, x ∈ integralClosure ℤ K ↔ ∃ a b : ℤ, x = a + b * ((D + δ) / 2)) :
    D % 4 = 0 ∨ D % 4 = 1 := by
  have hωO : ((D + δ) / 2 : K) ∈ integralClosure ℤ K := (h𝒪 _).mpr ⟨0, 1, by push_cast; ring⟩
  obtain ⟨a₀, b₀, hab⟩ := (h𝒪 _).mp (mul_mem hωO hωO)
  have hK : ((b₀ : K) - D) * ((D + δ) / 2) - (((D : K) - D ^ 2) / 4 - a₀) = 0 := by
    linear_combination (1 / 4 : K) * hδ - hab
  have hC := congrArg σ hK
  simp only [map_sub, map_mul, map_div₀, map_add, map_intCast, map_pow, map_ofNat, hσ,
    map_zero] at hC
  set s := Real.sqrt |(D : ℝ)| with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast hD.ne))
  obtain ⟨hre, him⟩ := eq_zero_of_ofReal_add_I_mul
    (x := ((b₀ : ℝ) - D) * D / 2 - (((D : ℝ) - D ^ 2) / 4 - a₀)) (y := ((b₀ : ℝ) - D) * s / 2)
    (by push_cast; linear_combination hC)
  have hb : (b₀ : ℝ) = D := by
    have : ((b₀ : ℝ) - D) * s = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_right hspos.ne']
  rw [hb] at hre
  have h4 : D - D ^ 2 = 4 * a₀ := by
    have : ((D - D ^ 2 : ℤ) : ℝ) = ((4 * a₀ : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨q, r, rfl, hr0, hr4⟩ : ∃ q r : ℤ, D = 4 * q + r ∧ 0 ≤ r ∧ r < 4 :=
    ⟨D / 4, D % 4, by omega, by omega, by omega⟩
  obtain ⟨X, hX⟩ : ∃ X : ℤ, r - r * r = 4 * X :=
    ⟨a₀ - q + 2 * q * r + 4 * q ^ 2, by linear_combination h4⟩
  interval_cases r <;> omega

/-- `σ(ℤ + f𝒪_K)` is `ℤ + ℤ(Δ + √Δ)/2` with `Δ = f²D` and `√Δ = i√|Δ|` (for `f > 0` the order of
discriminant `Δ`; for `f = 0` it is `ℤ`). -/
private theorem coe_map_orderOfConductor (σ : K →+* ℂ) {D : ℤ} {δ : K}
    (hσ : σ δ = Complex.I * (Real.sqrt |(D : ℝ)| : ℂ))
    (h𝒪 : ∀ x : K, x ∈ integralClosure ℤ K ↔ ∃ a b : ℤ, x = a + b * ((D + δ) / 2)) (f : ℕ) :
    (((orderOfConductor K f).toSubring.map σ : Subring ℂ) : Set ℂ) =
      {z | ∃ m n : ℤ, z = m + n * (((((f : ℤ) ^ 2 * D : ℤ) : ℂ) +
        Complex.I * (Real.sqrt |(((f : ℤ) ^ 2 * D : ℤ) : ℝ)| : ℂ)) / 2)} := by
  obtain ⟨r', hr'⟩ := Int.even_mul_succ_self ((f : ℤ) - 1)
  have hr'C : ((f : ℂ) - 1) * ((f : ℂ) - 1 + 1) = r' + r' := by exact_mod_cast hr'
  rw [sqrt_abs_sq_mul]
  ext z
  rw [Subring.coe_map, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨m, n, rfl⟩ := (mem_orderOfConductor_iff h𝒪 f x).mp hx
    refine ⟨m - n * r' * D, n, ?_⟩
    simp only [map_add, map_mul, map_intCast, map_natCast, map_half_add σ hσ]
    push_cast
    linear_combination (-(n : ℂ) * D / 2) * hr'C
  · rintro ⟨m, n, rfl⟩
    refine ⟨(m + n * r' * D : ℤ) + n * (f * ((D + δ) / 2)),
      (mem_orderOfConductor_iff h𝒪 f _).mpr ⟨m + n * r' * D, n, rfl⟩, ?_⟩
    simp only [map_add, map_mul, map_intCast, map_natCast, map_half_add σ hσ]
    push_cast
    linear_combination (-(n : ℂ) * D / 2) * hr'C

/-- **Every proper ideal of `σ(O)` is homothetic to the lattice of an invertible ideal of `O`.**
By the form correspondence, a proper ideal is homothetic to `ℤa + ℤ(-b + √Δ)/2` for a primitive
form `(a, b, c)` of discriminant `Δ = f²D`; this is `σ` of `𝔞 = Oa + O(-b + fδ)/2`, and
`𝔞 · a⁻¹(Oa + O(-b - fδ)/2) = O`. -/
private theorem exists_unit_isHomothetic (σ : K →+* ℂ) {D : ℤ} (hD : D < 0) {δ : K}
    (hδ : δ ^ 2 = D) (hσ : σ δ = Complex.I * (Real.sqrt |(D : ℝ)| : ℂ))
    (h𝒪 : ∀ x : K, x ∈ integralClosure ℤ K ↔ ∃ a b : ℤ, x = a + b * ((D + δ) / 2))
    (f : ℕ) (hf : 0 < f)
    (hDisc : ImaginaryQuadraticDiscriminant.IsImaginaryQuadraticDiscriminant ((f : ℤ) ^ 2 * D))
    (hset : (((orderOfConductor K f).toSubring.map σ : Subring ℂ) : Set ℂ) =
      {z | ∃ m n : ℤ, z = m + n * (((((f : ℤ) ^ 2 * D : ℤ) : ℂ) +
        Complex.I * (Real.sqrt |(((f : ℤ) ^ 2 * D : ℤ) : ℝ)| : ℂ)) / 2)})
    {L : PeriodPair} (hL : L.IsProperIdeal ((orderOfConductor K f).toSubring.map σ)) :
    ∃ (U : (FractionalIdeal (orderOfConductor K f)⁰ K)ˣ) (M : PeriodPair),
      (M.lattice : Set ℂ) = σ '' ((U : FractionalIdeal (orderOfConductor K f)⁰ K) : Set K) ∧
        M.IsHomothetic L := by
  have hO := isOrder_orderOfConductor (K := K) f hf
  have := hO.isFractionRing
  obtain ⟨hprop, ⟨e, he⟩, -⟩ :=
    BinaryQuadraticForm.formClasses_equiv_properIdealClasses hDisc hset
  obtain ⟨q, hq⟩ := e.surjective (Quot.mk _ ⟨L, hL⟩)
  induction q using Quot.ind with | mk F => ?_
  obtain ⟨⟨a, b, c⟩, hprim, ha, hdisc⟩ := F
  have hd : b ^ 2 - 4 * a * c = (f : ℤ) ^ 2 * D := hdisc
  set s := Real.sqrt |(D : ℝ)| with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast hD.ne))
  obtain ⟨w₂, hw₂⟩ : ∃ w₂ : ℂ,
      w₂ = (-(b : ℂ) + Complex.I * (Real.sqrt |(((f : ℤ) ^ 2 * D : ℤ) : ℝ)| : ℂ)) / 2 :=
    ⟨_, rfl⟩
  have hw₂' : w₂ = ((-(b : ℝ) / 2 : ℝ) : ℂ) + Complex.I * ((f * s / 2 : ℝ) : ℂ) := by
    rw [hw₂, sqrt_abs_sq_mul]
    push_cast
    ring
  have hw₂im : w₂.im ≠ 0 := by
    rw [hw₂']
    simp only [add_im, ofReal_im, mul_im, I_re, ofReal_re, zero_mul, I_im, one_mul, zero_add]
    have hf' : (0 : ℝ) < f := by exact_mod_cast hf
    positivity
  let Lf : PeriodPair := ⟨1 * (a : ℂ), 1 * w₂, linearIndependent_mul_pair one_ne_zero
    (by simp) (by exact_mod_cast ha.ne') hw₂im⟩
  have hω₁ : Lf.ω₁ = a := one_mul _
  have hω₂ : Lf.ω₂ = w₂ := one_mul _
  have hLf := hprop (a, b, c) Lf hprim ha hdisc hω₁ (hω₂.trans hw₂)
  have h1 := he ⟨(a, b, c), hprim, ha, hdisc⟩ Lf hLf hω₁ (hω₂.trans hw₂)
  have eqvL : Equivalence (fun L L' : {L : PeriodPair //
      L.IsProperIdeal ((orderOfConductor K f).toSubring.map σ)} => L.1.IsHomothetic L'.1) :=
    ⟨fun L => IsHomothetic.refl _, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  have hhom : Lf.IsHomothetic L := eqvL.eqvGen_iff.mp (Quot.eqvGen_exact (h1.symm.trans hq))
  -- parities: `fD + b = 2k`
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self b
  obtain ⟨r', hr'⟩ := Int.even_mul_succ_self ((f : ℤ) - 1)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (f : ℤ) * D + b = 2 * k :=
    ⟨r - 2 * a * c - r' * D, by linear_combination hr - hd - D * hr'⟩
  have hkK : (f : K) * D + b = 2 * k := by exact_mod_cast hk
  have hdK : (b : K) ^ 2 - 4 * a * c = (f : K) ^ 2 * D := by exact_mod_cast hd
  obtain ⟨t, htdef⟩ : ∃ t : K, t = (-(b : K) + f * δ) / 2 := ⟨_, rfl⟩
  obtain ⟨t', ht'def⟩ : ∃ t' : K, t' = (-(b : K) - f * δ) / 2 := ⟨_, rfl⟩
  have hwt : (f : K) * ((D + δ) / 2) = t + k := by
    linear_combination (1 / 2 : K) * hkK - htdef
  have hmemO := mem_orderOfConductor_iff h𝒪 f
  have ht : t ∈ orderOfConductor K f :=
    (hmemO t).mpr ⟨-k, 1, by push_cast; linear_combination -hwt⟩
  have ht' : t' ∈ orderOfConductor K f :=
    (hmemO t').mpr ⟨f * D - k, -1, by push_cast; linear_combination hwt - hkK + htdef + ht'def⟩
  have hrel : t ^ 2 + b * t + a * c = 0 := by
    linear_combination (t + (-(b : K) + f * δ) / 2 + b) * htdef + ((f : K) ^ 2 / 4) * hδ -
      (1 / 4 : K) * hdK
  have htt' : t * t' = a * c := by
    linear_combination t' * htdef + ((-(b : K) + f * δ) / 2) * ht'def + (1 / 4 : K) * hdK -
      ((f : K) ^ 2 / 4) * hδ
  have hsum : t + t' = -b := by linear_combination htdef + ht'def
  -- the ideals `𝔞 = Oa + Ot` and `Oa + Ot'`
  have hcoe : ∀ y : K, ((FractionalIdeal.spanSingleton (orderOfConductor K f)⁰ (a : K) +
      FractionalIdeal.spanSingleton (orderOfConductor K f)⁰ y :
        FractionalIdeal (orderOfConductor K f)⁰ K) : Submodule (orderOfConductor K f) K) =
      Submodule.span (orderOfConductor K f) {(a : K), y} := fun y => by
    rw [FractionalIdeal.coeToSubmodule_add, FractionalIdeal.coeToSubmodule_spanSingleton,
      FractionalIdeal.coeToSubmodule_spanSingleton, Submodule.add_eq_sup, Submodule.span_insert]
  set I₀ : FractionalIdeal (orderOfConductor K f)⁰ K :=
    FractionalIdeal.spanSingleton _ (a : K) + FractionalIdeal.spanSingleton _ t with hI₀
  set J₀ : FractionalIdeal (orderOfConductor K f)⁰ K :=
    FractionalIdeal.spanSingleton _ (a : K) + FractionalIdeal.spanSingleton _ t' with hJ₀
  have hprod : I₀ * J₀ = FractionalIdeal.spanSingleton _ (a : K) := by
    apply FractionalIdeal.coeToSubmodule_injective
    dsimp only
    rw [FractionalIdeal.coeToSubmodule_mul, hI₀, hJ₀, hcoe, hcoe,
      FractionalIdeal.coeToSubmodule_spanSingleton, Submodule.span_mul_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
      · exact ⟨(a : orderOfConductor K f), by
          rw [Subalgebra.smul_def, smul_eq_mul]; push_cast; ring⟩
      · exact ⟨⟨t', ht'⟩, by rw [Subalgebra.smul_def, smul_eq_mul]; ring⟩
      · exact ⟨⟨t, ht⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
      · exact ⟨(c : orderOfConductor K f), by
          rw [Subalgebra.smul_def, smul_eq_mul]; beta_reduce; rw [htt']; push_cast; ring⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      obtain ⟨s₁, s₂, s₃, hs⟩ := bezout_three hprim
      have hsK : (a : K) * s₁ + b * s₂ + c * s₃ = 1 := by exact_mod_cast hs
      have mem : ∀ x ∈ ({(a : K), t} : Set K), ∀ y ∈ ({(a : K), t'} : Set K),
          x * y ∈ Submodule.span (orderOfConductor K f)
            (({(a : K), t} : Set K) * {(a : K), t'}) :=
        fun x hx y hy => Submodule.subset_span (Set.mul_mem_mul hx hy)
      have p₁ := mem _ (Set.mem_insert _ _) _ (Set.mem_insert _ _)
      have p₂ := mem _ (Set.mem_insert _ _) t' (Set.mem_insert_of_mem _ rfl)
      have p₃ := mem t (Set.mem_insert_of_mem _ rfl) _ (Set.mem_insert _ _)
      have p₄ := mem t (Set.mem_insert_of_mem _ rfl) t' (Set.mem_insert_of_mem _ rfl)
      have e : (a : K) = s₁ • ((a : K) * a) + s₂ • (-((a : K) * t' + t * a)) +
          s₃ • (t * t') := by
        simp only [zsmul_eq_mul]
        linear_combination (-(a : K)) * hsK + (s₂ : K) * a * hsum - (s₃ : K) * htt'
      have hmem := add_mem (add_mem (zsmul_mem p₁ s₁) (zsmul_mem (neg_mem (add_mem p₂ p₃)) s₂))
        (zsmul_mem p₄ s₃)
      rwa [← e] at hmem
  have hunit : I₀ * (FractionalIdeal.spanSingleton _ (a : K)⁻¹ * J₀) = 1 := by
    rw [mul_left_comm, hprod, ← map_mul, inv_mul_cancel₀ (by exact_mod_cast ha.ne'), map_one]
  refine ⟨⟨I₀, _, hunit, by rw [mul_comm]; exact hunit⟩, Lf, ?_, hhom⟩
  change (Lf.lattice : Set ℂ) = σ '' (I₀ : Set K)
  have hσt : σ t = w₂ := by
    rw [htdef, hw₂, sqrt_abs_sq_mul]
    simp only [map_div₀, map_add, map_neg, map_mul, map_intCast, map_natCast, hσ, map_ofNat]
    push_cast
    ring
  have hI₀coe : (I₀ : Submodule (orderOfConductor K f) K) =
      Submodule.span (orderOfConductor K f) {(a : K), t} := hcoe t
  ext z
  rw [SetLike.mem_coe, mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * a + n * t, ?_, ?_⟩
    · change _ ∈ (I₀ : Submodule (orderOfConductor K f) K)
      rw [hI₀coe]
      exact Submodule.mem_span_pair.mpr ⟨(m : orderOfConductor K f), (n : orderOfConductor K f),
        by rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul]; push_cast; ring⟩
    · rw [hω₁, hω₂, map_add, map_mul, map_mul, map_intCast, map_intCast, map_intCast, hσt]
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ Submodule.span (orderOfConductor K f) {(a : K), t} := by
      rw [← hI₀coe]
      exact hx
    obtain ⟨u, v, rfl⟩ := Submodule.mem_span_pair.mp hx'
    obtain ⟨m₁, n₁, hu⟩ := (hmemO u).mp u.2
    obtain ⟨m₂, n₂, hv⟩ := (hmemO v).mp v.2
    refine ⟨m₁ + n₁ * k - n₂ * c, n₁ * a + m₂ - n₂ * b + n₂ * k, ?_⟩
    have hx : u • (a : K) + v • t = ((m₁ + n₁ * k - n₂ * c : ℤ) : K) * a +
        ((n₁ * a + m₂ - n₂ * b + n₂ * k : ℤ) : K) * t := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, hu, hv]
      push_cast
      linear_combination ((n₁ : K) * a + n₂ * t) * hwt + (n₂ : K) * hrel
    rw [hx, hω₁, hω₂, map_add, map_mul, map_mul, map_intCast, map_intCast, map_intCast, hσt]

end Quadratic

/-- **The class number of the order $\mathbb{Z} + f\mathcal{O}_K$ is the Gauss class number
$h(f^2D)$.** Let $K$ be a number field with a ring homomorphism $\sigma : K \to \mathbb{C}$, let
$D < 0$ be an integer and $\delta \in K$ with $\delta^2 = D$ and $\sigma(\delta) = i\sqrt{|D|}$,
and suppose that the ring of integers (`integralClosure ℤ K`) is
$\mathcal{O}_K = \mathbb{Z} + \mathbb{Z}\,\frac{D + \delta}{2}$. Then for every positive integer
$f$ the class group of the order $O = \mathbb{Z} + f\mathcal{O}_K$
(`NumberField.orderOfConductor K f`; Mathlib's `ClassGroup`, the invertible fractional ideals of
$O$ modulo the principal ones) has $h(f^2D)$ elements, where $h$ is the Gauss class number
`MetaMathlibExt.gaussClassNumber`, the number of reduced primitive positive definite binary
quadratic forms of discriminant $f^2D$.

The hypothesis $[K : \mathbb{Q}] = 2$ of the intended statement is not needed and is dropped;
the congruence $D \equiv 0, 1 \pmod 4$, which makes $f^2D$ an imaginary quadratic discriminant, is
derived from the description of $\mathcal{O}_K$.

The proof: $\sigma(O)$ is the order $\mathbb{Z} + \mathbb{Z}\,\frac{\Delta + \sqrt{\Delta}}{2}$ of
discriminant $\Delta = f^2D$, with $\sqrt{\Delta} = i\sqrt{|\Delta|}$; the map
$\mathfrak{b} \mapsto \sigma(\mathfrak{b})$ is a bijection from $\mathrm{Cl}(O)$ onto the homothety
classes of lattices that are proper ideals of $\sigma(O)$ (a homothety between lattices in
$\sigma(K)$ has its factor in $\sigma(K)$, and every proper ideal is homothetic to the image of the
invertible ideal $\mathbb{Z}a + \mathbb{Z}\,\frac{-b + f\delta}{2}$ of a primitive form
$(a, b, c)$ of discriminant $\Delta$), and these classes are counted by
`BinaryQuadraticForm.formClasses_equiv_properIdealClasses`.

Sources: Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT, Fall 2023, Lecture 17, Lemma 17.9
(p. 4): "Then a is proper if and only if b is proper, and a is invertible if and only if b is
invertible."; Theorem 17.10 (p. 4): "Then a is proper if and only if a is invertible.";
Corollary 17.11 (p. 5): "The ideal class group cl(O) is the group of invertible fractional
O-ideals modulo its subgroup of principal fractional O-ideals"; Theorem 17.18 (p. 9): "Let D be
an imaginary quadratic discriminant. There is a unique imaginary quadratic order O with
disc(O) = D". K. Conrad, *The conductor ideal of an order*, Example 2.1 (p. 2): "The orders in K
are the rings Z + Zcw for c ≥ 1"; Corollary 4.4 (pp. 12–13): "For each order O in a quadratic
field K, a fractional O-ideal b is invertible as a fractional O-ideal if and only if
{x ∈ K : xb ⊂ b} = O." The deduction from the form correspondence is written out here. -/
theorem natCard_classGroup_orderOfConductor_eq_gaussClassNumber [NumberField K] {D : ℤ}
    (hD : D < 0) (σ : K →+* ℂ) {δ : K} (hδ : δ ^ 2 = D)
    (hσ : σ δ = Complex.I * (Real.sqrt |(D : ℝ)| : ℂ))
    (h𝒪 : ∀ x : K, x ∈ integralClosure ℤ K ↔ ∃ a b : ℤ, x = a + b * ((D + δ) / 2))
    (f : ℕ) (hf : 0 < f) :
    Nat.card (ClassGroup (orderOfConductor K f)) =
      MetaMathlibExt.gaussClassNumber ((f : ℤ) ^ 2 * D) := by
  have hO := isOrder_orderOfConductor (K := K) f hf
  have := hO.isFractionRing
  have hσw : (σ ((f : K) * ((D + δ) / 2))).im ≠ 0 := by
    rw [map_mul, map_natCast, map_half_add σ hσ]
    have hspos : 0 < Real.sqrt |(D : ℝ)| :=
      Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast hD.ne))
    have hf' : (0 : ℝ) < f := by exact_mod_cast hf
    have e : (f : ℂ) * ((D + Complex.I * (Real.sqrt |(D : ℝ)| : ℂ)) / 2) =
        ((f * D / 2 : ℝ) : ℂ) + Complex.I * ((f * Real.sqrt |(D : ℝ)| / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e]
    simp only [add_im, ofReal_im, mul_im, I_re, ofReal_re, zero_mul, I_im, one_mul, zero_add]
    positivity
  have hset := coe_map_orderOfConductor σ hσ h𝒪 f
  have hDisc := isImaginaryQuadraticDiscriminant_sq_mul hD
    (emod_four_of_integralClosure σ hD hδ hσ h𝒪) f hf
  obtain ⟨-, -, hcard⟩ := BinaryQuadraticForm.formClasses_equiv_properIdealClasses hDisc hset
  rw [← hcard]
  choose P hP using exists_periodPair_of_unit σ hO (mem_orderOfConductor_iff h𝒪 f) hσw
  have eqvL : Equivalence (fun L L' : {L : PeriodPair //
      L.IsProperIdeal ((orderOfConductor K f).toSubring.map σ)} => L.1.IsHomothetic L'.1) :=
    ⟨fun L => IsHomothetic.refl _, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  let F : (FractionalIdeal (orderOfConductor K f)⁰ K)ˣ → Quot (fun L L' : {L : PeriodPair //
      L.IsProperIdeal ((orderOfConductor K f).toSubring.map σ)} => L.1.IsHomothetic L'.1) :=
    fun U => Quot.mk _ ⟨P U, isProperIdeal_of_lattice_eq σ U (hP U)⟩
  have hF : ∀ U V, F U = F V ↔ ClassGroup.mk K U = ClassGroup.mk K V := fun U V => by
    rw [← isHomothetic_iff_classGroup_mk_eq σ U V (hP U) (hP V)]
    exact ⟨fun h => eqvL.eqvGen_iff.mp (Quot.eqvGen_exact h), fun h => Quot.sound h⟩
  have hFs : Function.Surjective F := by
    intro y
    induction y using Quot.ind with | mk L => ?_
    obtain ⟨U, M, hM, hML⟩ := exists_unit_isHomothetic σ hD hδ hσ h𝒪 f hf hDisc hset L.2
    exact ⟨U, Quot.sound
      (((isHomothetic_iff_classGroup_mk_eq σ U U (hP U) hM).mpr rfl).trans hML)⟩
  have hmk : ∀ x : ClassGroup (orderOfConductor K f), ∃ U, ClassGroup.mk K U = x :=
    ClassGroup.induction K fun U => ⟨U, rfl⟩
  choose g hg using hmk
  refine Nat.card_congr (Equiv.ofBijective (fun x => F (g x)) ⟨fun x y hxy => ?_, fun y => ?_⟩)
  · rw [← hg x, ← hg y]
    exact (hF _ _).mp hxy
  · obtain ⟨U, rfl⟩ := hFs y
    exact ⟨ClassGroup.mk K U, (hF _ _).mpr (hg _)⟩

/-- **The class number of an imaginary quadratic field is the Gauss class number $h(D)$.** Let
$K$ be a number field with a ring homomorphism $\sigma : K \to \mathbb{C}$, let $D < 0$ be an
integer and $\delta \in K$ with $\delta^2 = D$ and $\sigma(\delta) = i\sqrt{|D|}$, and suppose that
the ring of integers (`integralClosure ℤ K`) is
$\mathcal{O}_K = \mathbb{Z} + \mathbb{Z}\,\frac{D + \delta}{2}$. Then the class group of
$\mathcal{O}_K$ has $h(D)$ elements, $h$ being the Gauss class number
`MetaMathlibExt.gaussClassNumber`.

This is the case $f = 1$ of
`NumberField.natCard_classGroup_orderOfConductor_eq_gaussClassNumber`, via
`NumberField.orderOfConductor_one`; as there, the hypothesis $[K : \mathbb{Q}] = 2$ is not needed
and is dropped.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT, Fall 2023, Lecture 17,
Corollary 17.11 (p. 5): "The ideal class group cl(O) is the group of invertible fractional
O-ideals modulo its subgroup of principal fractional O-ideals", and Theorem 17.18 (p. 9), applied
to the maximal order. -/
theorem natCard_classGroup_integralClosure_eq_gaussClassNumber [NumberField K] {D : ℤ}
    (hD : D < 0) (σ : K →+* ℂ) {δ : K} (hδ : δ ^ 2 = D)
    (hσ : σ δ = Complex.I * (Real.sqrt |(D : ℝ)| : ℂ))
    (h𝒪 : ∀ x : K, x ∈ integralClosure ℤ K ↔ ∃ a b : ℤ, x = a + b * ((D + δ) / 2)) :
    Nat.card (ClassGroup (integralClosure ℤ K)) = MetaMathlibExt.gaussClassNumber D := by
  have h := natCard_classGroup_orderOfConductor_eq_gaussClassNumber hD σ hδ hσ h𝒪 1 one_pos
  rw [orderOfConductor_one] at h
  simpa using h

theorem classNumber_eq_gauss_of_discr_neg [NumberField K] (hK : Module.finrank ℚ K = 2)
    (hD : discr K < 0) : classNumber K = MetaMathlibExt.gaussClassNumber (discr K) := by
  obtain ⟨δ, hδ⟩ := exists_sq_eq_discr hK
  let σ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let s : ℂ := Complex.I * (Real.sqrt |(discr K : ℝ)| : ℂ)
  have hs : s ^ 2 = (discr K : ℂ) := by
    have hr : (Real.sqrt |(discr K : ℝ)|) ^ 2 = -(discr K : ℝ) := by
      rw [Real.sq_sqrt (abs_nonneg _), abs_of_neg (by exact_mod_cast hD)]
    simp only [s, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hr, Complex.ofReal_neg,
      Complex.ofReal_intCast, neg_mul, one_mul, neg_neg]
  have hσ : σ δ ^ 2 = s ^ 2 := by rw [hs, ← map_pow, hδ, map_intCast]
  obtain ⟨γ, hγ, hpos⟩ : ∃ γ : K, γ ^ 2 = discr K ∧ σ γ = s := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hσ with h | h
    · exact ⟨δ, hδ, h⟩
    · exact ⟨-δ, by simpa using hδ, by simp [h]⟩
  rw [classNumber, ← Nat.card_eq_fintype_card]
  exact natCard_classGroup_integralClosure_eq_gaussClassNumber hD σ hγ hpos
    (mem_integralClosure_iff_of_sq_eq_discr hK hγ)

end NumberField
