/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Tactic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Int
public import MathlibExt.Algebra.QuadraticAlgebra.SmallDiscriminant
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

/-!
# Eisenstein integers

A nonzero Eisenstein integer whose norm is a cube is a unit, times `N(μ) μ` with `N(μ)` squarefree
and prime to `6`, times a cube; and a rotation about zero of `[t₀,t₀ + L] × [-w,w]`, for
`L,w ≥ 0`, holds at most `(2 L + 2) (4 w + 2)` Eisenstein integers. The Eisenstein integers are
`QuadraticAlgebra ℤ (-1) (-1)`, with the Euclidean structure
`QuadraticAlgebra.SmallDiscriminant.euclideanDomain`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open QuadraticAlgebra

/-- The Eisenstein integers `x + y ω`, where `ω ^ 2 = -1 - ω`. -/
abbrev Eis := QuadraticAlgebra ℤ (-1) (-1)

/-- The discriminant `discr (-1) (-1) = -3` is not a square in `ℤ`. -/
local instance discrNotSquare : Fact (¬ IsSquare (discr (-1 : ℤ) (-1))) := ⟨by
  rintro ⟨r, hr⟩
  rw [discr_def] at hr
  nlinarith [sq_nonneg r]⟩

namespace Eis

/-- The norm of `a` is `a.re ^ 2 - a.re a.im + a.im ^ 2`. -/
lemma norm_eq (a : Eis) : a.norm = a.re ^ 2 - a.re * a.im + a.im ^ 2 := by
  rw [norm_def]; ring

/-- The norm of an Eisenstein integer is nonnegative. -/
lemma norm_nonneg (a : Eis) : 0 ≤ a.norm := by
  rw [norm_eq]; nlinarith [sq_nonneg (a.re - a.im), sq_nonneg a.re, sq_nonneg a.im]

/-- An Eisenstein integer has norm `0` exactly when it is `0`. -/
lemma norm_eq_zero {a : Eis} : a.norm = 0 ↔ a = 0 := by
  simpa only [mem_nonZeroDivisors_iff_ne_zero, ne_eq, not_iff_not] using
    (QuadraticAlgebra.norm_mem_nonZeroDivisors_iff (z := a))

/-- A nonzero Eisenstein integer has positive norm. -/
lemma norm_pos {a : Eis} (h : a ≠ 0) : 0 < a.norm :=
  lt_of_le_of_ne (norm_nonneg a) (fun h' ↦ h (norm_eq_zero.mp h'.symm))

/-- The norm of a product of Eisenstein integers is the product of their norms. -/
@[simp] lemma norm_mul (a b : Eis) : (a * b).norm = a.norm * b.norm := map_mul _ a b

/-- The norm of `a ^ k` is the `k`-th power of the norm of `a`. -/
@[simp] lemma norm_pow (a : Eis) (k : ℕ) : (a ^ k).norm = a.norm ^ k := map_pow _ a k

/-- The norm of an integer `n`, seen as an Eisenstein integer, is `n ^ 2`. -/
@[simp] lemma norm_intCast (n : ℤ) : (n : Eis).norm = n ^ 2 := by
  rw [QuadraticAlgebra.norm_intCast, Int.cast_id]

private lemma mul_star_eq (a : Eis) : a * star a = (a.norm : Eis) := by
  rw [← algebraMap_norm_eq_mul_star, algebraMap_int_eq, eq_intCast]

/-- An Eisenstein integer is a unit exactly when its norm is `1`. -/
lemma isUnit_iff_norm {a : Eis} : IsUnit a ↔ a.norm = 1 := by
  rw [isUnit_iff_norm_isUnit, Int.isUnit_iff]
  have := norm_nonneg a
  omega

private lemma prime_star {p : Eis} (hp : Prime p) : Prime (star p) := by
  simpa using (MulEquiv.prime_iff (starAlgEquiv : Eis ≃ₐ[ℤ] Eis).toMulEquiv).mpr hp

private lemma star_dvd_iff' {a b : Eis} : star a ∣ b ↔ a ∣ star b := by
  constructor
  · intro h; simpa using map_dvd (starAlgEquiv : Eis ≃ₐ[ℤ] Eis) h
  · intro h; simpa using map_dvd (starAlgEquiv : Eis ≃ₐ[ℤ] Eis) h

private lemma norm_ne_two (a : Eis) : a.norm ≠ 2 := by
  intro h
  have key : ∀ x y : ZMod 4, x ^ 2 - x * y + y ^ 2 ≠ 2 := by decide
  refine key a.re a.im ?_
  have h' := congrArg (Int.cast : ℤ → ZMod 4) h
  rw [norm_eq] at h'
  exact_mod_cast h'

private lemma associated_star_of_norm_three {p : Eis} (h : p.norm = 3) : Associated p (star p) := by
  have hxy : 3 ∣ p.re + p.im := by
    rw [norm_eq] at h
    have h' : (p.re + p.im) ^ 2 = 3 * (1 + p.re * p.im) := by nlinarith
    have h3 : (3 : ℤ) ∣ (p.re + p.im) ^ 2 := ⟨_, h'⟩
    exact Int.Prime.dvd_pow' (by norm_num) h3
  obtain ⟨k, hk⟩ := hxy
  set w : Eis := ⟨p.re * (k - p.im), p.im * (k - p.re)⟩ with hw
  have hsq : star p * star p = ((3 : ℤ) : Eis) * w := by
    ext
    · simp only [re_mul, re_star, im_star, hw, re_intCast, im_intCast]; linear_combination p.re * hk
    · simp only [im_mul, re_star, im_star, hw, re_intCast, im_intCast]; linear_combination p.im * hk
  have h3 : ((3 : ℤ) : Eis) = p * star p := by
    rw [mul_star_eq, h]
  have hp0 : star p ≠ 0 := by
    intro h0
    have := congrArg QuadraticAlgebra.norm h0
    rw [QuadraticAlgebra.norm_star, h] at this
    exact absurd this (by decide)
  have hcw : star p = p * w := by
    apply mul_right_cancel₀ hp0
    rw [hsq, h3]; ring
  have hwn : w.norm = 1 := by
    have := congrArg QuadraticAlgebra.norm hcw
    rw [QuadraticAlgebra.norm_star, norm_mul, h] at this
    omega
  exact ⟨(isUnit_iff_norm.mpr hwn).unit, hcw.symm⟩

/-- A prime not associated to its conjugate has a rational prime norm. -/
private lemma norm_prime_of_not_associated {p : Eis} (hp : Prime p) (hc : ¬ Associated p (star p)) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ p.norm = ℓ := by
  have hN : 1 < p.norm := by
    have h0 := norm_pos hp.ne_zero
    rcases (show p.norm = 1 ∨ 1 < p.norm by omega) with h | h
    · exact absurd (isUnit_iff_norm.mpr h) hp.not_isUnit
    · exact h
  -- p divides some rational prime dividing its norm
  obtain ⟨ℓ, hℓ, hpℓ⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ p ∣ (ℓ : Eis) := by
    have hdvd : p ∣ ((p.norm.natAbs : ℕ) : Eis) := by
      have : ((p.norm.natAbs : ℕ) : Eis) = (p.norm : Eis) := by
        ext
        · simp only [re_natCast, re_intCast, Int.cast_id]
          rw [Int.natCast_natAbs, abs_of_nonneg (norm_nonneg p)]
        · simp
      rw [this, ← mul_star_eq]; exact dvd_mul_right _ _
    have hne : p.norm.natAbs ≠ 0 := by omega
    rw [← Nat.prod_primeFactorsList hne, Nat.cast_list_prod] at hdvd
    obtain ⟨q, hq, hpq⟩ := (hp.dvd_prod_iff).mp hdvd
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hq
    exact ⟨ℓ, Nat.prime_of_mem_primeFactorsList hℓ, hpq⟩
  obtain ⟨w, hw⟩ := hpℓ
  have hnorm := congrArg QuadraticAlgebra.norm hw
  rw [norm_mul, show ((ℓ : ℕ) : Eis) = ((ℓ : ℤ) : Eis) from rfl, norm_intCast] at hnorm
  have hw0 := norm_nonneg w
  -- p.norm divides ℓ ^ 2, so it is ℓ or ℓ ^ 2
  have hdiv : p.norm ∣ (ℓ : ℤ) ^ 2 := ⟨w.norm, hnorm⟩
  have hℓ' : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow hℓ' 2).mp hdiv
  have hpos : 0 < p.norm := by omega
  rw [Int.associated_iff] at hassoc
  rcases hassoc with h | h
  · interval_cases i
    · simp at h; omega
    · exact ⟨ℓ, hℓ, by simpa using h⟩
    · exfalso
      have hw1 : w.norm = 1 := by
        have h' : p.norm = (ℓ : ℤ) ^ 2 := by simpa using h
        have hl : (0 : ℤ) < (ℓ : ℤ) ^ 2 := by have := hℓ.pos; positivity
        nlinarith
      have hu : IsUnit w := isUnit_iff_norm.mpr hw1
      apply hc
      have h1 : Associated p ((ℓ : ℕ) : Eis) := ⟨hu.unit, by rw [hw]; rfl⟩
      have h2 : Associated (star p) ((ℓ : ℕ) : Eis) := by
        have := h1.map (starAlgEquiv : Eis ≃ₐ[ℤ] Eis)
        simpa using this
      exact h1.trans h2.symm
  · have : 0 ≤ (ℓ : ℤ) ^ i := by positivity
    omega

private lemma one_lt_norm {q : Eis} (hq : Prime q) : 1 < q.norm := by
  have h0 := norm_pos hq.ne_zero
  rcases (show q.norm = 1 ∨ 1 < q.norm by omega) with h | h
  · exact absurd (isUnit_iff_norm.mpr h) hq.not_isUnit
  · exact h

private lemma intCast_dvd_of_dvd {a b : ℤ} (h : a ∣ b) : (a : Eis) ∣ (b : Eis) := by
  obtain ⟨c, rfl⟩ := h; exact ⟨c, by push_cast; ring⟩

/-- The data of the cube decomposition of `c`. -/
def CubeDecomp (c : Eis) : Prop :=
  ∃ u μ κ : Eis, IsUnit u ∧ c = u * (μ.norm : Eis) * μ * κ ^ 3 ∧ Squarefree μ.norm ∧
    ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ μ.norm → 3 < ℓ ∧ (ℓ : Eis) ∣ c

/-- A nonzero Eisenstein integer whose norm is a cube is a unit, times `N(μ) μ`, times a cube,
where `N(μ)` is squarefree and each of its prime factors is above `3` and divides the integer. -/
theorem cubeDecomp : ∀ (k : ℕ) (c : Eis), c.norm.natAbs = k → c ≠ 0 → ∀ n : ℤ,
    c.norm = n ^ 3 → CubeDecomp c := by
  let : EuclideanDomain Eis :=
    QuadraticAlgebra.SmallDiscriminant.euclideanDomain (by decide) (by decide)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro c hk hc n hn
  by_cases hu : IsUnit c
  · refine ⟨c, 1, 1, hu, by simp, by simp, fun ℓ hℓ hd ↦ ?_⟩
    rw [QuadraticAlgebra.norm_one] at hd
    have := Int.eq_one_of_dvd_one (by positivity) hd
    exact absurd (by exact_mod_cast this : ℓ = 1) hℓ.one_lt.ne'
  obtain ⟨p, hpirr, hpc⟩ := WfDvdMonoid.exists_irreducible_factor hu hc
  have hp : Prime p := hpirr.prime
  have hcn : c * star c = ((n : Eis)) ^ 3 := by rw [mul_star_eq, hn]; push_cast; ring
  have hpn : p ∣ (n : Eis) := hp.dvd_of_dvd_pow (hcn ▸ dvd_mul_of_dvd_left hpc _)
  -- pulling out a cube
  have pull : ∀ q c' : Eis, Prime q → c = q ^ 3 * c' → CubeDecomp c := by
    intro q c' hq hcq
    have hc' : c' ≠ 0 := by rintro rfl; exact hc (by simpa using hcq)
    have hnorm : c.norm = q.norm ^ 3 * c'.norm := by rw [hcq, norm_mul, norm_pow]
    have hq1 := one_lt_norm hq
    have hdvd : q.norm ∣ n :=
      (Int.pow_dvd_pow_iff (show (3 : ℕ) ≠ 0 by norm_num)).mp ⟨c'.norm, by rw [← hn, hnorm]⟩
    obtain ⟨m, hm⟩ := hdvd
    have hc'n : c'.norm = m ^ 3 := by
      have h1 : q.norm ^ 3 * c'.norm = q.norm ^ 3 * m ^ 3 := by rw [← hnorm, hn, hm]; ring
      exact mul_left_cancel₀ (by positivity) h1
    have hpos := norm_pos hc'
    have hlt : c'.norm.natAbs < k := by
      rw [← hk, hnorm]
      have : c'.norm < q.norm ^ 3 * c'.norm := by
        have : 1 < q.norm ^ 3 := one_lt_pow₀ hq1 (by norm_num)
        nlinarith
      omega
    obtain ⟨u, μ, κ, hu', he, hsq, hℓ⟩ := ih _ hlt c' rfl hc' m hc'n
    refine ⟨u, μ, q * κ, hu', by rw [hcq, he]; ring, hsq, fun ℓ hl hd ↦ ⟨(hℓ ℓ hl hd).1, ?_⟩⟩
    exact (hℓ ℓ hl hd).2.trans (by rw [hcq]; exact dvd_mul_left _ _)
  by_cases hA : Associated p (star p)
  · -- the prime is associated to its conjugate: its exponent is a multiple of three
    obtain ⟨v, hv⟩ := hA
    have self : ∀ x : Eis, p ∣ x * star x → p ∣ x := by
      intro x hx
      rcases hp.dvd_or_dvd hx with h | h
      · exact h
      · exact (dvd_mul_right p v).trans (hv ▸ star_dvd_iff'.mpr h)
    obtain ⟨c₁, rfl⟩ := hpc
    obtain ⟨n₁, hn₁⟩ := hpn
    have hp0 := hp.ne_zero
    have e1 : (v : Eis) * (c₁ * star c₁) = p * n₁ ^ 3 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
      have := hcn
      rw [star_mul', ← hv, hn₁] at this
      linear_combination this
    have h1 : p ∣ c₁ := self c₁ ((Units.dvd_mul_left).mp ⟨n₁ ^ 3, e1⟩)
    obtain ⟨c₂, rfl⟩ := h1
    have e2 : (v : Eis) ^ 2 * (c₂ * star c₂) * p = n₁ ^ 3 := by
      apply mul_left_cancel₀ (pow_ne_zero 3 hp0)
      have := hcn
      rw [star_mul', star_mul', ← hv, hn₁] at this
      linear_combination this
    have h2 : p ∣ n₁ := hp.dvd_of_dvd_pow (e2 ▸ dvd_mul_left _ _)
    obtain ⟨n₂, rfl⟩ := h2
    have e3 : (v : Eis) ^ 2 * (c₂ * star c₂) = p ^ 2 * n₂ ^ 3 := by
      apply mul_left_cancel₀ hp0
      linear_combination e2
    have h3 : p ∣ c₂ := self c₂ ((Units.dvd_mul_left (u := v ^ 2)).mp
      (by push_cast; exact ⟨p * n₂ ^ 3, by rw [e3]; ring⟩))
    obtain ⟨c₃, rfl⟩ := h3
    exact pull p c₃ hp (by ring)
  by_cases hB : star p ∣ c
  swap
  · -- the conjugate does not divide: the whole power of `p` sits in `c`
    have h3 : star p ^ 3 ∣ c * star c := by
      rw [hcn]
      exact pow_dvd_pow_of_dvd (by simpa using map_dvd (starAlgEquiv : Eis ≃ₐ[ℤ] Eis) hpn) 3
    have h4 := (prime_star hp).pow_dvd_of_dvd_mul_left 3 hB h3
    have h5 : p ^ 3 ∣ c := by simpa using map_dvd (starAlgEquiv : Eis ≃ₐ[ℤ] Eis) h4
    obtain ⟨c', hc'⟩ := h5
    exact pull p c' hp hc'
  -- both `p` and its conjugate divide `c`: their norm is a prime `ℓ > 3`
  obtain ⟨ℓ, hℓ, hpℓ⟩ := norm_prime_of_not_associated hp hA
  have hℓ3 : 3 < ℓ := by
    have h2 : ℓ ≠ 2 := fun h ↦ norm_ne_two p (by rw [hpℓ, h]; rfl)
    have h3 : ℓ ≠ 3 := fun h ↦ hA (associated_star_of_norm_three (by rw [hpℓ, h]; rfl))
    have := hℓ.two_le
    omega
  have hpp : p * star p = (ℓ : Eis) := by rw [mul_star_eq, hpℓ]; rfl
  by_cases hc3 : p ^ 3 ∣ c
  · obtain ⟨c', hc'⟩ := hc3; exact pull p c' hp hc'
  by_cases hc3' : star p ^ 3 ∣ c
  · obtain ⟨c', hc'⟩ := hc3'; exact pull (star p) c' (prime_star hp) hc'
  have hcp : ¬ star p ∣ p := fun h ↦
    hA (((prime_star hp).irreducible.associated_of_dvd hpirr h).symm)
  have split : ∀ x : Eis, p ∣ x → star p ∣ x → ∃ y, x = (ℓ : Eis) * y := by
    intro x h₁ h₂
    obtain ⟨y₁, rfl⟩ := h₁
    rcases (prime_star hp).dvd_or_dvd h₂ with h | h
    · exact absurd h hcp
    · obtain ⟨y, rfl⟩ := h; exact ⟨y, by rw [← hpp]; ring⟩
  obtain ⟨c₂, rfl⟩ := split c hpc hB
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hℓpos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
  have hcn2 : (ℓ : ℤ) ^ 2 * c₂.norm = n ^ 3 := by
    rw [← hn, norm_mul, show ((ℓ : ℕ) : Eis) = ((ℓ : ℤ) : Eis) from rfl, norm_intCast]
  have hℓn : (ℓ : ℤ) ∣ n := (Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow ⟨_, hcn2.symm.trans
      (by ring : (ℓ : ℤ) ^ 2 * c₂.norm = ℓ * (ℓ * c₂.norm))⟩
  obtain ⟨m, rfl⟩ := hℓn
  have notl : ∀ x : Eis, ¬ p ∣ x → ¬ star p ∣ x → ¬ (ℓ : ℤ) ∣ x.norm := by
    intro x h₁ h₂ h
    have h' : p ∣ x * star x := by
      rw [mul_star_eq]; exact (dvd_mul_right p (star p)).trans (hpp ▸ intCast_dvd_of_dvd h)
    rcases hp.dvd_or_dvd h' with h'' | h''
    · exact h₁ h''
    · exact h₂ (star_dvd_iff'.mpr h'')
  have finish : ∀ r c₃ : Eis, r.norm = ℓ → c₂ = r * c₃ → ¬ p ∣ c₃ →
      CubeDecomp ((ℓ : Eis) * c₂) := by
    intro r c₃ hr hc₂ h1
    have hc30 : c₃ ≠ 0 := by rintro rfl; exact hc (by rw [hc₂]; ring)
    have hn3 : c₃.norm = m ^ 3 := by
      have h' : (ℓ : ℤ) ^ 2 * (ℓ * c₃.norm) = (ℓ * m) ^ 3 := by rw [← hcn2, hc₂, norm_mul, hr]
      have e : (ℓ : ℤ) ^ 3 * c₃.norm = (ℓ : ℤ) ^ 3 * m ^ 3 := by linear_combination h'
      exact mul_left_cancel₀ (pow_ne_zero 3 hℓ0) e
    have hpos := norm_pos hc30
    have hlt : c₃.norm.natAbs < k := by
      rw [← hk, norm_mul, show ((ℓ : ℕ) : Eis) = ((ℓ : ℤ) : Eis) from rfl, norm_intCast, hc₂,
        norm_mul, hr]
      have hl1 : (1 : ℤ) < (ℓ : ℤ) ^ 3 := one_lt_pow₀ (by exact_mod_cast hℓ.one_lt) (by norm_num)
      have e : (ℓ : ℤ) ^ 2 * (ℓ * c₃.norm) = (ℓ : ℤ) ^ 3 * c₃.norm := by ring
      have : c₃.norm < (ℓ : ℤ) ^ 2 * (ℓ * c₃.norm) := by rw [e]; nlinarith
      omega
    obtain ⟨u, μ, κ, hu', he, hsq, hl⟩ := ih _ hlt c₃ rfl hc30 m hn3
    have hlμ : ¬ (ℓ : ℤ) ∣ μ.norm := fun h ↦ h1 ((dvd_mul_right p (star p)).trans
      (hpp ▸ (hl ℓ hℓ h).2))
    have hirr : Irreducible (ℓ : ℤ) := (Nat.prime_iff_prime_int.mp hℓ).irreducible
    refine ⟨u, r * μ, κ, hu', ?_, ?_, ?_⟩
    · rw [hc₂, he, norm_mul, hr]; push_cast; ring
    · rw [norm_mul, hr]
      exact squarefree_mul_iff.mpr ⟨hirr.isRelPrime_iff_not_dvd.mpr hlμ, hirr.squarefree, hsq⟩
    · intro q hq hd
      rw [norm_mul, hr] at hd
      rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hd with h | h
      · have hqℓ : q = ℓ := by
          have := (Nat.prime_dvd_prime_iff_eq hq hℓ).mp (by exact_mod_cast h)
          exact this
        subst hqℓ
        exact ⟨hℓ3, dvd_mul_right _ _⟩
      · refine ⟨(hl q hq h).1, (hl q hq h).2.trans ?_⟩
        rw [hc₂]; exact ⟨(ℓ : Eis) * r, by ring⟩
  by_cases hp2 : p ∣ c₂ <;> by_cases hq2 : star p ∣ c₂
  · -- `ℓ²` divides: impossible
    exfalso
    obtain ⟨c₃, rfl⟩ := split c₂ hp2 hq2
    have h1 : ¬ p ∣ c₃ := fun h ↦ hc3 (by
      obtain ⟨d, rfl⟩ := h; exact ⟨star p ^ 2 * d, by rw [← hpp]; ring⟩)
    have h2 : ¬ star p ∣ c₃ := fun h ↦ hc3' (by
      obtain ⟨d, rfl⟩ := h; exact ⟨p ^ 2 * d, by rw [← hpp]; ring⟩)
    have h3 := notl c₃ h1 h2
    have e : (ℓ : ℤ) ^ 4 * c₃.norm = (ℓ * m) ^ 3 := by
      rw [← hcn2, norm_mul, show ((ℓ : ℕ) : Eis) = ((ℓ : ℤ) : Eis) from rfl, norm_intCast]; ring
    have e' : (ℓ : ℤ) * c₃.norm = m ^ 3 := by
      apply mul_left_cancel₀ (pow_ne_zero 3 hℓ0); linear_combination e
    have hm : (ℓ : ℤ) ∣ m := (Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow ⟨_, e'.symm⟩
    obtain ⟨m', rfl⟩ := hm
    apply h3
    exact ⟨ℓ * m' ^ 3, by apply mul_left_cancel₀ hℓ0; linear_combination e'⟩
  · -- `c = ℓ p c₃`
    obtain ⟨c₃, rfl⟩ := hp2
    have h1 : ¬ p ∣ c₃ := fun h ↦ hc3 (by
      obtain ⟨d, rfl⟩ := h; exact ⟨star p * d, by rw [← hpp]; ring⟩)
    exact finish p c₃ hpℓ rfl h1
  · obtain ⟨c₃, rfl⟩ := hq2
    have h1 : ¬ star p ∣ c₃ := fun h ↦ hc3' (by
      obtain ⟨d, rfl⟩ := h; exact ⟨p * d, by rw [← hpp]; ring⟩)
    have h2 : ¬ p ∣ c₃ := fun h ↦ hp2 (dvd_mul_of_dvd_right h _)
    exact finish (star p) c₃ (by rw [QuadraticAlgebra.norm_star, hpℓ]) rfl h2
  · exfalso
    have h3 := notl c₂ hp2 hq2
    have e' : c₂.norm * 1 = ℓ * m ^ 3 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hℓ0); linear_combination hcn2
    exact h3 ⟨m ^ 3, by linarith⟩

/-- The primitive cube root of unity `ω = (-1 + i √3) / 2` in `ℂ`, the point `UpperHalfPlane.ρ`. -/
noncomputable def ωC : ℂ := (UpperHalfPlane.ρ : ℂ)

private lemma ωC_eq : ωC = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := rfl

/-- The embedding of the Eisenstein integers in `ℂ`. -/
noncomputable def toC (z : Eis) : ℂ := (z.re : ℂ) + (z.im : ℂ) * ωC

private lemma toC_eq_lift (z : Eis) :
    toC z = QuadraticAlgebra.lift ⟨(UpperHalfPlane.ρ : ℂ), by
      rw [← sq, UpperHalfPlane.ρ_sq]; simp; ring⟩ z := by
  simp [toC, ωC]

/-- The embedding `toC` of the Eisenstein integers in `ℂ` is multiplicative. -/
lemma toC_mul (a b : Eis) : toC (a * b) = toC a * toC b := by
  rw [toC_eq_lift, toC_eq_lift, toC_eq_lift, map_mul]

private lemma toC_re (z : Eis) : (toC z).re = z.re - z.im / 2 := by
  simp [toC, ωC_eq]; ring

/-- The imaginary part of `toC z` is `√3 / 2` times `z.im`. -/
lemma toC_im (z : Eis) : (toC z).im = Real.sqrt 3 / 2 * z.im := by
  simp [toC, ωC_eq]; ring

private lemma normSq_toC (z : Eis) : Complex.normSq (toC z) = z.norm := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Complex.normSq_apply, toC_re, toC_im]
  simp only [norm_eq]; push_cast; nlinarith [h3]

/-- The squared absolute value of `toC z` is the norm of `z`. -/
lemma norm_toC_sq (z : Eis) : ‖toC z‖ ^ 2 = z.norm := by
  rw [← Complex.normSq_eq_norm_sq, normSq_toC]

private lemma toC_sub (a b : Eis) : toC (a - b) = toC a - toC b := by
  simp [toC]; ring

private lemma one_le_norm_toC_sub {a b : Eis} (h : a ≠ b) : 1 ≤ ‖toC a - toC b‖ := by
  have h1 : (1 : ℝ) ≤ ((a - b).norm : ℝ) := by
    have := norm_pos (sub_ne_zero.mpr h); exact_mod_cast this
  rw [← toC_sub]
  have h2 := norm_toC_sq (a - b)
  nlinarith [_root_.norm_nonneg (toC (a - b))]

/-- Points of `Eis` pairwise at distance at least one, inside a box of a rotated frame. -/
lemma card_le_of_box (e : ℂ) (he : ‖e‖ = 1) (t₀ L w : ℝ) (hL : 0 ≤ L) (hw : 0 ≤ w)
    (S : Finset Eis)
    (hS : ∀ z ∈ S, t₀ ≤ (toC z * (starRingEnd ℂ) e).re ∧
      (toC z * (starRingEnd ℂ) e).re ≤ t₀ + L ∧ |(toC z * (starRingEnd ℂ) e).im| ≤ w) :
    (S.card : ℝ) ≤ (2 * L + 2) * (4 * w + 2) := by
  classical
  set f : Eis → ℂ := fun z ↦ toC z * (starRingEnd ℂ) e
  let cell : Eis → ℤ × ℤ := fun z ↦ (⌊2 * ((f z).re - t₀)⌋, ⌊2 * ((f z).im + w)⌋)
  have hinj : Set.InjOn cell S := by
    intro a ha b hb hab
    by_contra hne
    simp only [cell, Prod.mk.injEq] at hab
    have h1 : |(f a).re - (f b).re| < 1 / 2 := by
      have := Int.abs_sub_lt_one_of_floor_eq_floor hab.1
      rw [abs_lt] at this ⊢; constructor <;> linarith [this.1, this.2]
    have h2 : |(f a).im - (f b).im| < 1 / 2 := by
      have := Int.abs_sub_lt_one_of_floor_eq_floor hab.2
      rw [abs_lt] at this ⊢; constructor <;> linarith [this.1, this.2]
    have hd : ‖f a - f b‖ < 1 := by
      have hsq : ‖f a - f b‖ ^ 2 = ((f a).re - (f b).re) ^ 2 + ((f a).im - (f b).im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      have : ‖f a - f b‖ ^ 2 < 1 := by
        rw [hsq]
        have := abs_lt.mp h1; have := abs_lt.mp h2
        nlinarith [abs_nonneg ((f a).re - (f b).re), sq_abs ((f a).re - (f b).re),
          sq_abs ((f a).im - (f b).im)]
      nlinarith [_root_.norm_nonneg (f a - f b)]
    have hfab : ‖f a - f b‖ = ‖toC a - toC b‖ := by
      simp only [f, ← sub_mul, _root_.norm_mul, Complex.norm_conj, he, mul_one]
    exact absurd (one_le_norm_toC_sub hne) (by rw [← hfab]; linarith)
  have himg : (S.image cell) ⊆ (Finset.Icc 0 ⌊2 * L⌋) ×ˢ (Finset.Icc 0 ⌊4 * w⌋) := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h1, h2, h3⟩ := hS z hz
    have h3' := abs_le.mp h3
    simp only [Finset.mem_product, Finset.mem_Icc, cell]
    refine ⟨⟨Int.floor_nonneg.mpr (by simp only [f]; linarith), Int.floor_le_floor (by
      simp only [f]; linarith)⟩, ⟨Int.floor_nonneg.mpr (by simp only [f]; linarith),
      Int.floor_le_floor (by simp only [f]; linarith)⟩⟩
  have hcard := (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card himg)
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hcard
  have hA : ((⌊2 * L⌋ + 1 - 0).toNat : ℝ) ≤ 2 * L + 2 := by
    have := Int.floor_le (2 * L)
    have h0 : 0 ≤ ⌊2 * L⌋ + 1 - 0 := by
      have := Int.floor_nonneg.mpr (by linarith : 0 ≤ 2 * L); omega
    rw [show ((⌊2 * L⌋ + 1 - 0).toNat : ℝ) = ((⌊2 * L⌋ + 1 - 0 : ℤ) : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg h0]
    push_cast; linarith
  have hB : ((⌊4 * w⌋ + 1 - 0).toNat : ℝ) ≤ 4 * w + 2 := by
    have := Int.floor_le (4 * w)
    have h0 : 0 ≤ ⌊4 * w⌋ + 1 - 0 := by
      have := Int.floor_nonneg.mpr (by linarith : 0 ≤ 4 * w); omega
    rw [show ((⌊4 * w⌋ + 1 - 0).toNat : ℝ) = ((⌊4 * w⌋ + 1 - 0 : ℤ) : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg h0]
    push_cast; linarith
  calc (S.card : ℝ) ≤ (((⌊2 * L⌋ + 1 - 0).toNat * (⌊4 * w⌋ + 1 - 0).toNat : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ ≤ (2 * L + 2) * (4 * w + 2) := by
        push_cast; exact mul_le_mul hA hB (by positivity) (by positivity)

end Eis

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
