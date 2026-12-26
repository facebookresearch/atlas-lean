/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Tactic.LinearCombination

/-!
# Darboux factorization for the three-species skew-symmetric Lotka–Volterra system

System (2) of Christodoulides and Damianou has real parameters `r`, `s` and `t`, a
skew-symmetric interaction matrix and no linear terms. Its equations are

- `ẋ₁ = x₁ (r x₂ + s x₃)`
- `ẋ₂ = x₂ (−r x₁ + t x₃)`
- `ẋ₃ = x₃ (−s x₁ − t x₂)`

The variables `x₁`, `x₂` and `x₃` are `X 0`, `X 1` and `X 2` in the complex polynomial ring.
With the degree-bounded nonresonance hypotheses of Theorem 2, a nonzero homogeneous Darboux
polynomial with a homogeneous linear cofactor factors into a coordinate monomial and a polynomial
first integral.

Yiannis T. Christodoulides and Pantelis A. Damianou, *Darboux polynomials for Lotka-Volterra systems
in three dimensions*, arXiv:0810.3103v1 (2008), Theorem 2. Copied from the upstream formalization
of Christodoulides and Damianou's paper in
`FormalizedPapers.Dynamics.ChristodoulidesDamianou2008.LotkaVolterraDarboux.Main`.
The producer of the legacy Lean proof is unknown.
-/

namespace MvPolynomial

@[expose] public section

/-- The right-hand sides of Christodoulides–Damianou system (2), the three-species
skew-symmetric Lotka–Volterra system with real parameters `r`, `s` and `t`.

- `ẋ₁ = x₁ (r x₂ + s x₃)`
- `ẋ₂ = x₂ (−r x₁ + t x₃)`
- `ẋ₃ = x₃ (−s x₁ − t x₂)`

The components are indexed in the order `X 0`, `X 1`, `X 2`. -/
noncomputable def skewSymmetricLotkaVolterraVectorField (r s t : ℝ) : Fin 3 → MvPolynomial (Fin 3) ℂ :=
  ![X 0 * (C (r : ℂ) * X 1 + C (s : ℂ) * X 2), X 1 * (-C (r : ℂ) * X 0 + C (t : ℂ) * X 2),
    X 2 * (-C (s : ℂ) * X 0 - C (t : ℂ) * X 1)]

/-- The derivation on complex polynomials induced by Christodoulides–Damianou system (2),
the three-species skew-symmetric Lotka–Volterra system with real parameters `r`, `s` and `t`.

- `ẋ₁ = x₁ (r x₂ + s x₃)`
- `ẋ₂ = x₂ (−r x₁ + t x₃)`
- `ẋ₃ = x₃ (−s x₁ − t x₂)`

The derivation sends each coordinate to its corresponding right-hand side. -/
noncomputable def skewSymmetricLotkaVolterraDerivation (r s t : ℝ) :
    Derivation ℂ (MvPolynomial (Fin 3) ℂ) (MvPolynomial (Fin 3) ℂ) :=
  mkDerivation ℂ (skewSymmetricLotkaVolterraVectorField r s t)

/-- The sets of the first `m` positive integer multiples of `a` and of `b` are disjoint.
For `m = 0` the condition holds for every pair. -/
def LotkaVolterraNonresonant (m : ℕ) (a b : ℝ) : Prop :=
  ∀ p q : ℕ, 1 ≤ p → p ≤ m → 1 ≤ q → q ≤ m → (p : ℝ) * a ≠ (q : ℝ) * b

/-- The derivation of system (2) sends a coordinate variable to the corresponding component of
its vector field. -/
@[simp]
theorem skewSymmetricLotkaVolterraDerivation_X (r s t : ℝ) (i : Fin 3) :
    skewSymmetricLotkaVolterraDerivation r s t (X i) =
      skewSymmetricLotkaVolterraVectorField r s t i :=
  mkDerivation_X ℂ _ i

/-- Degree-bounded nonresonance persists when the degree bound decreases. -/
theorem LotkaVolterraNonresonant.mono {m n : ℕ} {a b : ℝ}
    (h : LotkaVolterraNonresonant m a b) (hn : n ≤ m) : LotkaVolterraNonresonant n a b := by
  intro p q hp hpn hq hqn
  exact h p q hp (hpn.trans hn) hq (hqn.trans hn)

end

noncomputable section

-- The coefficient encoding and its bridges are used in the proof of the factorization.
namespace Legacy

private abbrev Poly3 := (Fin 3 → ℕ) →₀ ℂ

private def unit (q : Fin 3) : Fin 3 → ℕ := fun p => if p = q then 1 else 0

private def shift (q : Fin 3) (a : Fin 3 → ℕ) : Fin 3 → ℕ := fun p => a p + unit q p

private def lvTerm (r s t : ℝ) (a : Fin 3 → ℕ) (c : ℂ) : Poly3 :=
  Finsupp.single (shift 0 a) ((-(r : ℂ) * (a 1 : ℂ) - (s : ℂ) * (a 2 : ℂ)) * c) +
  Finsupp.single (shift 1 a) (((r : ℂ) * (a 0 : ℂ) - (t : ℂ) * (a 2 : ℂ)) * c) +
  Finsupp.single (shift 2 a) (((s : ℂ) * (a 0 : ℂ) + (t : ℂ) * (a 1 : ℂ)) * c)

private def lvDeriv (r s t : ℝ) (f : Poly3) : Poly3 :=
  f.sum (lvTerm r s t)

private def cofTerm (α β γ : ℂ) (a : Fin 3 → ℕ) (c : ℂ) : Poly3 :=
  Finsupp.single (shift 0 a) (α * c) +
  Finsupp.single (shift 1 a) (β * c) +
  Finsupp.single (shift 2 a) (γ * c)

private def cofactorMul (α β γ : ℂ) (f : Poly3) : Poly3 :=
  f.sum (cofTerm α β γ)

private def Homogeneous (m : ℕ) (f : Poly3) : Prop :=
  ∀ a ∈ f.support, a 0 + a 1 + a 2 = m

private def FirstIntegral (r s t : ℝ) (f : Poly3) : Prop :=
  lvDeriv r s t f = 0

private def offset (i j k : ℕ) : Fin 3 → ℕ := fun p => if p = 0 then i else if p = 1 then j else k

private def monomialMul (i j k : ℕ) (f : Poly3) : Poly3 :=
  f.mapDomain fun a p => a p + offset i j k p

private def coefficient (r s t : ℝ) (q : Fin 3) (a : Fin 3 → ℕ) : ℂ :=
  if q = 0 then (-(r : ℂ) * (a 1 : ℂ) - (s : ℂ) * (a 2 : ℂ))
  else if q = 1 then ((r : ℂ) * (a 0 : ℂ) - (t : ℂ) * (a 2 : ℂ))
  else ((s : ℂ) * (a 0 : ℂ) + (t : ℂ) * (a 1 : ℂ))
private def cofactorCoefficient (α β γ : ℂ) (q : Fin 3) : ℂ := if q = 0 then α else if q = 1 then β else γ
private lemma lvTerm_apply (r s t : ℝ) (a : Fin 3 → ℕ) (c : ℂ) (x : Fin 3 → ℕ) :
    lvTerm r s t a c x = ∑ q : Fin 3, if shift q a = x then coefficient r s t q a * c else 0 := by
  classical
  rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by ext q; fin_cases q <;> simp]
  simp [lvTerm, coefficient, Finsupp.single_apply, eq_comm] <;> abel
private lemma cofTerm_apply (α β γ : ℂ) (a : Fin 3 → ℕ) (c : ℂ) (x : Fin 3 → ℕ) :
    cofTerm α β γ a c x = ∑ q : Fin 3, if shift q a = x then cofactorCoefficient α β γ q * c else 0 := by
  classical
  rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by ext q; fin_cases q <;> simp]
  simp [cofTerm, cofactorCoefficient, Finsupp.single_apply, eq_comm] <;> abel
private lemma lv_eval_unique (r s t : ℝ) (f : Poly3) (a : Fin 3 → ℕ) (q : Fin 3)
    (ha : a ∈ f.support)
    (hu : ∀ d ∈ f.support, ∀ p : Fin 3, shift p d = shift q a → d = a ∧ p = q) :
    lvDeriv r s t f (shift q a) = coefficient r s t q a * f a := by
  classical
  simp only [lvDeriv, Finsupp.sum]
  rw [Finsupp.finsetSum_apply]
  simp_rw [lvTerm_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hba
      simp only [ite_eq_right_iff]
      intro heq
      exact (hba (hu b hb q heq).1).elim
    · exact fun h => (h ha).elim
  · intro p hp hpq
    apply Finset.sum_eq_zero
    intro b hb
    simp only [ite_eq_right_iff]
    intro heq
    exact (hpq (hu b hb p heq).2).elim
  · simp

private lemma cof_eval_unique (α β γ : ℂ) (f : Poly3) (a : Fin 3 → ℕ) (q : Fin 3)
    (ha : a ∈ f.support)
    (hu : ∀ d ∈ f.support, ∀ p : Fin 3, shift p d = shift q a → d = a ∧ p = q) :
    cofactorMul α β γ f (shift q a) = cofactorCoefficient α β γ q * f a := by
  classical
  simp only [cofactorMul, Finsupp.sum]
  rw [Finsupp.finsetSum_apply]
  simp_rw [cofTerm_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hba
      simp only [ite_eq_right_iff]
      intro heq
      exact (hba (hu b hb q heq).1).elim
    · exact fun h => (h ha).elim
  · intro p hp hpq
    apply Finset.sum_eq_zero
    intro b hb
    simp only [ite_eq_right_iff]
    intro heq
    exact (hpq (hu b hb p heq).2).elim
  · simp

private lemma alpha_or_x2 (m : ℕ) (r s t : ℝ) (α β γ : ℂ) (f : Poly3)
    (hh : Homogeneous m f) (hd : lvDeriv r s t f = cofactorMul α β γ f)
    (hface : ∃ a ∈ f.support, a 1 = 0) :
    ∃ n : ℕ, n ≤ m ∧ α = -(s : ℂ) * n := by
  let face := f.support.filter (fun a => a 1 = 0)
  have hne : face.Nonempty := by
    rcases hface with ⟨a, ha, ha1⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, ha1⟩⟩
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image face (fun b => b 2) hne
  have hbf : b ∈ f.support := (Finset.mem_filter.mp hb).1
  have hb1 : b 1 = 0 := (Finset.mem_filter.mp hb).2
  have hu : ∀ d ∈ f.support, ∀ p : Fin 3, shift p d = shift 0 b → d = b ∧ p = 0 := by
    intro d hdmem p heq
    fin_cases p
    · constructor
      · funext x
        have hx := congrFun heq x
        simp [shift] at hx
        omega
      · rfl
    · have hx := congrFun heq 1
      simp [shift, unit, hb1] at hx
    · have hd1 : d 1 = 0 := by
        have hx := congrFun heq 1
        simpa [shift, unit, hb1] using hx
      have hd2 : d 2 + 1 = b 2 := by
        have hx := congrFun heq 2
        simpa [shift, unit] using hx
      have hle := hmin d (Finset.mem_filter.mpr ⟨hdmem, hd1⟩)
      omega
  have heq := congrArg (fun g : Poly3 => g (shift 0 b)) hd
  rw [lv_eval_unique r s t f b 0 hbf hu, cof_eval_unique α β γ f b 0 hbf hu] at heq
  have hbn := Finsupp.mem_support_iff.mp hbf
  have hα : α = -(s : ℂ) * (b 2 : ℂ) := by
    apply (mul_right_cancel₀ hbn)
    simpa [coefficient, cofactorCoefficient, hb1] using heq.symm
  refine ⟨b 2, ?_, ?_⟩
  · have hdg := hh b hbf
    omega
  · simpa using hα

private lemma gamma_or_x2 (m : ℕ) (r s t : ℝ) (α β γ : ℂ) (f : Poly3)
    (hh : Homogeneous m f) (hd : lvDeriv r s t f = cofactorMul α β γ f)
    (hface : ∃ a ∈ f.support, a 1 = 0) :
    ∃ n : ℕ, n ≤ m ∧ γ = (s : ℂ) * n := by
  let face := f.support.filter (fun a => a 1 = 0)
  have hne : face.Nonempty := by
    rcases hface with ⟨a, ha, ha1⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, ha1⟩⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image face (fun b => b 2) hne
  have hbf : b ∈ f.support := (Finset.mem_filter.mp hb).1
  have hb1 : b 1 = 0 := (Finset.mem_filter.mp hb).2
  have hu : ∀ d ∈ f.support, ∀ p : Fin 3, shift p d = shift 2 b → d = b ∧ p = 2 := by
    intro d hdmem p heq
    fin_cases p
    · have hd1 : d 1 = 0 := by
        have hx := congrFun heq 1
        simpa [shift, unit, hb1] using hx
      have hd2 : b 2 + 1 = d 2 := by
        have hx := congrFun heq 2
        simp [shift, unit] at hx
        omega
      have hle := hmax d (Finset.mem_filter.mpr ⟨hdmem, hd1⟩)
      omega
    · have hx := congrFun heq 1
      simp [shift, unit, hb1] at hx
    · constructor
      · funext x
        have hx := congrFun heq x
        simp [shift] at hx
        omega
      · rfl
  have heq := congrArg (fun g : Poly3 => g (shift 2 b)) hd
  rw [lv_eval_unique r s t f b 2 hbf hu, cof_eval_unique α β γ f b 2 hbf hu] at heq
  have hbn := Finsupp.mem_support_iff.mp hbf
  have hγ : γ = (s : ℂ) * (b 0 : ℂ) := by
    apply (mul_right_cancel₀ hbn)
    simpa [coefficient, cofactorCoefficient, hb1] using heq.symm
  refine ⟨b 0, ?_, ?_⟩
  · have hdg := hh b hbf
    omega
  · simpa using hγ

private lemma beta_or_x1 (m : ℕ) (r s t : ℝ) (α β γ : ℂ) (f : Poly3)
    (hh : Homogeneous m f) (hd : lvDeriv r s t f = cofactorMul α β γ f)
    (hface : ∃ a ∈ f.support, a 0 = 0) :
    ∃ n : ℕ, n ≤ m ∧ β = -(t : ℂ) * n := by
  let face := f.support.filter (fun a => a 0 = 0)
  have hne : face.Nonempty := by
    rcases hface with ⟨a, ha, ha0⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, ha0⟩⟩
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image face (fun b => b 2) hne
  have hbf : b ∈ f.support := (Finset.mem_filter.mp hb).1
  have hb0 : b 0 = 0 := (Finset.mem_filter.mp hb).2
  have hu : ∀ d ∈ f.support, ∀ p : Fin 3, shift p d = shift 1 b → d = b ∧ p = 1 := by
    intro d hdmem p heq
    fin_cases p
    · have hx := congrFun heq 0
      simp [shift, unit, hb0] at hx
    · constructor
      · funext x
        have hx := congrFun heq x
        simp [shift] at hx
        omega
      · rfl
    · have hd0 : d 0 = 0 := by
        have hx := congrFun heq 0
        simpa [shift, unit, hb0] using hx
      have hd2 : d 2 + 1 = b 2 := by
        have hx := congrFun heq 2
        simpa [shift, unit] using hx
      have hle := hmin d (Finset.mem_filter.mpr ⟨hdmem, hd0⟩)
      omega
  have heq := congrArg (fun g : Poly3 => g (shift 1 b)) hd
  rw [lv_eval_unique r s t f b 1 hbf hu, cof_eval_unique α β γ f b 1 hbf hu] at heq
  have hbn := Finsupp.mem_support_iff.mp hbf
  have hβ : β = -(t : ℂ) * (b 2 : ℂ) := by
    apply (mul_right_cancel₀ hbn)
    simpa [coefficient, cofactorCoefficient, hb0] using heq.symm
  refine ⟨b 2, ?_, ?_⟩
  · have hdg := hh b hbf
    omega
  · simpa using hβ

private lemma gamma_or_x1 (m : ℕ) (r s t : ℝ) (α β γ : ℂ) (f : Poly3)
    (hh : Homogeneous m f) (hd : lvDeriv r s t f = cofactorMul α β γ f)
    (hface : ∃ a ∈ f.support, a 0 = 0) :
    ∃ n : ℕ, n ≤ m ∧ γ = (t : ℂ) * n := by
  let face := f.support.filter (fun a => a 0 = 0)
  have hne : face.Nonempty := by
    rcases hface with ⟨a, ha, ha0⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, ha0⟩⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image face (fun b => b 2) hne
  have hbf : b ∈ f.support := (Finset.mem_filter.mp hb).1
  have hb0 : b 0 = 0 := (Finset.mem_filter.mp hb).2
  have hu : ∀ d ∈ f.support, ∀ p : Fin 3, shift p d = shift 2 b → d = b ∧ p = 2 := by
    intro d hdmem p heq
    fin_cases p
    · have hx := congrFun heq 0
      simp [shift, unit, hb0] at hx
    · have hd0 : d 0 = 0 := by
        have hx := congrFun heq 0
        simpa [shift, unit, hb0] using hx
      have hd2 : b 2 + 1 = d 2 := by
        have hx := congrFun heq 2
        simp [shift, unit] at hx
        omega
      have hle := hmax d (Finset.mem_filter.mpr ⟨hdmem, hd0⟩)
      omega
    · constructor
      · funext x
        have hx := congrFun heq x
        simp [shift] at hx
        omega
      · rfl
  have heq := congrArg (fun g : Poly3 => g (shift 2 b)) hd
  rw [lv_eval_unique r s t f b 2 hbf hu, cof_eval_unique α β γ f b 2 hbf hu] at heq
  have hbn := Finsupp.mem_support_iff.mp hbf
  have hγ : γ = (t : ℂ) * (b 1 : ℂ) := by
    apply (mul_right_cancel₀ hbn)
    simpa [coefficient, cofactorCoefficient, hb0] using heq.symm
  refine ⟨b 1, ?_, ?_⟩
  · have hdg := hh b hbf
    omega
  · simpa using hγ

private lemma alpha_or_x3 (m : ℕ) (r s t : ℝ) (α β γ : ℂ) (f : Poly3)
    (hh : Homogeneous m f) (hd : lvDeriv r s t f = cofactorMul α β γ f)
    (hface : ∃ a ∈ f.support, a 2 = 0) :
    ∃ n : ℕ, n ≤ m ∧ α = -(r : ℂ) * n := by
  let face := f.support.filter (fun a => a 2 = 0)
  have hne : face.Nonempty := by
    rcases hface with ⟨a, ha, ha2⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, ha2⟩⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image face (fun b => b 0) hne
  have hbf : b ∈ f.support := (Finset.mem_filter.mp hb).1
  have hb2 : b 2 = 0 := (Finset.mem_filter.mp hb).2
  have hu : ∀ d ∈ f.support, ∀ p : Fin 3, shift p d = shift 0 b → d = b ∧ p = 0 := by
    intro d hdmem p heq
    fin_cases p
    · constructor
      · funext x
        have hx := congrFun heq x
        simp [shift] at hx
        omega
      · rfl
    · have hd2 : d 2 = 0 := by
        have hx := congrFun heq 2
        simpa [shift, unit, hb2] using hx
      have hd0 : b 0 + 1 = d 0 := by
        have hx := congrFun heq 0
        simp [shift, unit] at hx
        omega
      have hle := hmax d (Finset.mem_filter.mpr ⟨hdmem, hd2⟩)
      omega
    · have hx := congrFun heq 2
      simp [shift, unit, hb2] at hx
  have heq := congrArg (fun g : Poly3 => g (shift 0 b)) hd
  rw [lv_eval_unique r s t f b 0 hbf hu, cof_eval_unique α β γ f b 0 hbf hu] at heq
  have hbn := Finsupp.mem_support_iff.mp hbf
  have hα : α = -(r : ℂ) * (b 1 : ℂ) := by
    apply (mul_right_cancel₀ hbn)
    simpa [coefficient, cofactorCoefficient, hb2] using heq.symm
  refine ⟨b 1, ?_, ?_⟩
  · have hdg := hh b hbf
    omega
  · simpa using hα

private lemma beta_or_x3 (m : ℕ) (r s t : ℝ) (α β γ : ℂ) (f : Poly3)
    (hh : Homogeneous m f) (hd : lvDeriv r s t f = cofactorMul α β γ f)
    (hface : ∃ a ∈ f.support, a 2 = 0) :
    ∃ n : ℕ, n ≤ m ∧ β = (r : ℂ) * n := by
  let face := f.support.filter (fun a => a 2 = 0)
  have hne : face.Nonempty := by
    rcases hface with ⟨a, ha, ha2⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, ha2⟩⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image face (fun b => b 1) hne
  have hbf : b ∈ f.support := (Finset.mem_filter.mp hb).1
  have hb2 : b 2 = 0 := (Finset.mem_filter.mp hb).2
  have hu : ∀ d ∈ f.support, ∀ p : Fin 3, shift p d = shift 1 b → d = b ∧ p = 1 := by
    intro d hdmem p heq
    fin_cases p
    · have hd2 : d 2 = 0 := by
        have hx := congrFun heq 2
        simpa [shift, unit, hb2] using hx
      have hd1 : b 1 + 1 = d 1 := by
        have hx := congrFun heq 1
        simp [shift, unit] at hx
        omega
      have hle := hmax d (Finset.mem_filter.mpr ⟨hdmem, hd2⟩)
      omega
    · constructor
      · funext x
        have hx := congrFun heq x
        simp [shift] at hx
        omega
      · rfl
    · have hx := congrFun heq 2
      simp [shift, unit, hb2] at hx
  have heq := congrArg (fun g : Poly3 => g (shift 1 b)) hd
  rw [lv_eval_unique r s t f b 1 hbf hu, cof_eval_unique α β γ f b 1 hbf hu] at heq
  have hbn := Finsupp.mem_support_iff.mp hbf
  have hβ : β = (r : ℂ) * (b 0 : ℂ) := by
    apply (mul_right_cancel₀ hbn)
    simpa [coefficient, cofactorCoefficient, hb2] using heq.symm
  refine ⟨b 0, ?_, ?_⟩
  · have hdg := hh b hbf
    omega
  · simpa using hβ

private lemma real_nat_cast_neg_eq (x y : ℝ) (a b : ℕ)
    (h : (x : ℂ) * (a : ℂ) = -(y : ℂ) * (b : ℂ)) :
    (a : ℝ) * x = (b : ℝ) * (-y) := by
  apply Complex.ofReal_injective
  simpa [mul_comm] using h
private lemma add_offset_injective (i j k : ℕ) :
    Function.Injective (fun a : Fin 3 → ℕ => fun p => a p + offset i j k p) := by
  intro a b h; funext p; exact Nat.add_right_cancel (congrFun h p)
private lemma shift_offset (q : Fin 3) (a : Fin 3 → ℕ) (i j k : ℕ) :
  shift q (fun p => a p + offset i j k p) = fun p => shift q a p + offset i j k p := by
  funext p; simp [shift]; omega
private lemma term_factor (r s t : ℝ) (i j k : ℕ) (a : Fin 3 → ℕ) (c : ℂ) :
    lvTerm r s t (fun p => a p + offset i j k p) c =
      cofTerm (-(r : ℂ) * (j : ℂ) - (s : ℂ) * (k : ℂ))
        ((r : ℂ) * (i : ℂ) - (t : ℂ) * (k : ℂ))
        ((s : ℂ) * (i : ℂ) + (t : ℂ) * (j : ℂ))
        (fun p => a p + offset i j k p) c + monomialMul i j k (lvTerm r s t a c) := by
  rw [monomialMul]
  simp only [lvTerm, cofTerm, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  rw [shift_offset, shift_offset, shift_offset]
  apply Finsupp.ext
  intro x
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> simp [offset] at * <;> ring
private lemma deriv_factor (r s t : ℝ) (i j k : ℕ) (f : Poly3) :
    lvDeriv r s t (monomialMul i j k f) =
      cofactorMul (-(r : ℂ) * (j : ℂ) - (s : ℂ) * (k : ℂ))
        ((r : ℂ) * (i : ℂ) - (t : ℂ) * (k : ℂ))
        ((s : ℂ) * (i : ℂ) + (t : ℂ) * (j : ℂ)) (monomialMul i j k f) +
      monomialMul i j k (lvDeriv r s t f) := by
  classical
  unfold lvDeriv cofactorMul monomialMul
  rw [Finsupp.sum_mapDomain_index]
  · rw [Finsupp.sum_mapDomain_index]
    · rw [Finsupp.mapDomain_sum, ← Finsupp.sum_add]
      apply Finsupp.sum_congr
      intro a ha
      exact term_factor r s t i j k a (f a)
    · intro b; simp [cofTerm]
    · intro b m₁ m₂; simp [cofTerm, mul_add]; abel
  · intro b; simp [lvTerm]
  · intro b m₁ m₂; simp [lvTerm, mul_add]; abel
private lemma cof_add (α β γ α' β' γ' : ℂ) (f : Poly3) :
  cofactorMul (α+α') (β+β') (γ+γ') f = cofactorMul α β γ f + cofactorMul α' β' γ' f := by
  classical
  unfold cofactorMul
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro a ha
  apply Finsupp.ext
  intro x
  simp [cofTerm, add_mul]
  ring

private def divideMonomial (i j k : ℕ) (f : Poly3) : Poly3 :=
  Finsupp.comapDomain (fun a p => a p + offset i j k p) f (Set.injOn_of_injective (add_offset_injective i j k))
private lemma divide_apply (i j k : ℕ) (f : Poly3) (a : Fin 3 → ℕ) :
    divideMonomial i j k f a = f (fun p => a p + offset i j k p) := by apply Finsupp.comapDomain_apply
private lemma factor_divide (i j k : ℕ) (f : Poly3)
    (hdiv : ∀ a ∈ f.support, ∀ p, offset i j k p ≤ a p) :
    f = monomialMul i j k (divideMonomial i j k f) := by
  apply Finsupp.ext
  intro a
  by_cases ha : a ∈ f.support
  · let b : Fin 3 → ℕ := fun p => a p - offset i j k p
    have hab : (fun p => b p + offset i j k p) = a := by
      funext p; exact Nat.sub_add_cancel (hdiv a ha p)
    erw [← hab, monomialMul, Finsupp.mapDomain_apply_of_injective (add_offset_injective i j k), divide_apply, hab]
  · have haf : f a = 0 := by simpa [Finsupp.mem_support_iff] using ha
    rw [haf]
    by_cases hr : a ∈ Set.range (fun b : Fin 3 → ℕ => fun p => b p + offset i j k p)
    · rcases hr with ⟨b, rfl⟩
      rw [monomialMul, Finsupp.mapDomain_apply_of_injective (add_offset_injective i j k), divide_apply]
      rw [show f (fun p => b p + offset i j k p) = 0 by
        apply not_ne_iff.mp; intro hne; apply ha; exact Finsupp.mem_support_iff.mpr hne]
    · rw [monomialMul, Finsupp.mapDomain_of_notMem_range _ _ hr]

private lemma cof_map (α β γ : ℂ) (i j k : ℕ) (f : Poly3) :
  cofactorMul α β γ (monomialMul i j k f) = monomialMul i j k (cofactorMul α β γ f) := by
  classical
  unfold cofactorMul monomialMul
  rw [Finsupp.sum_mapDomain_index]
  · rw [Finsupp.mapDomain_sum]
    apply Finsupp.sum_congr
    intro a ha
    simp only [cofTerm, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    rw [shift_offset, shift_offset, shift_offset]
  · intro b; simp [cofTerm]
  · intro b m₁ m₂; simp [cofTerm, mul_add]; abel

private lemma residual_darboux (r s t : ℝ) (α β γ : ℂ) (i j k : ℕ) (f I : Poly3)
    (hfac : f = monomialMul i j k I)
    (hd : lvDeriv r s t f = cofactorMul α β γ f) :
    lvDeriv r s t I =
      cofactorMul
        (α - (-(r : ℂ) * (j : ℂ) - (s : ℂ) * (k : ℂ)))
        (β - ((r : ℂ) * (i : ℂ) - (t : ℂ) * (k : ℂ)))
        (γ - ((s : ℂ) * (i : ℂ) + (t : ℂ) * (j : ℂ))) I := by
  rw [hfac] at hd
  rw [deriv_factor, cof_map] at hd
  have hsum :
      cofactorMul
        (-(r : ℂ) * (j : ℂ) - (s : ℂ) * (k : ℂ) +
          (α - (-(r : ℂ) * (j : ℂ) - (s : ℂ) * (k : ℂ))))
        ((r : ℂ) * (i : ℂ) - (t : ℂ) * (k : ℂ) +
          (β - ((r : ℂ) * (i : ℂ) - (t : ℂ) * (k : ℂ))))
        ((s : ℂ) * (i : ℂ) + (t : ℂ) * (j : ℂ) +
          (γ - ((s : ℂ) * (i : ℂ) + (t : ℂ) * (j : ℂ)))) I =
      cofactorMul
        (-(r : ℂ) * (j : ℂ) - (s : ℂ) * (k : ℂ))
        ((r : ℂ) * (i : ℂ) - (t : ℂ) * (k : ℂ))
        ((s : ℂ) * (i : ℂ) + (t : ℂ) * (j : ℂ)) I +
      cofactorMul
        (α - (-(r : ℂ) * (j : ℂ) - (s : ℂ) * (k : ℂ)))
        (β - ((r : ℂ) * (i : ℂ) - (t : ℂ) * (k : ℂ)))
        (γ - ((s : ℂ) * (i : ℂ) + (t : ℂ) * (j : ℂ))) I := by
    exact cof_add _ _ _ _ _ _ I
  have hmap : monomialMul i j k (lvDeriv r s t I) =
      monomialMul i j k (cofactorMul
        (α - (-(r : ℂ) * (j : ℂ) - (s : ℂ) * (k : ℂ)))
        (β - ((r : ℂ) * (i : ℂ) - (t : ℂ) * (k : ℂ)))
        (γ - ((s : ℂ) * (i : ℂ) + (t : ℂ) * (j : ℂ))) I) := by
    have hsum' : cofactorMul α β γ I = cofactorMul
        (-(r : ℂ) * (j : ℂ) - (s : ℂ) * (k : ℂ))
        ((r : ℂ) * (i : ℂ) - (t : ℂ) * (k : ℂ))
        ((s : ℂ) * (i : ℂ) + (t : ℂ) * (j : ℂ)) I + cofactorMul
        (α - (-(r : ℂ) * (j : ℂ) - (s : ℂ) * (k : ℂ)))
        (β - ((r : ℂ) * (i : ℂ) - (t : ℂ) * (k : ℂ)))
        (γ - ((s : ℂ) * (i : ℂ) + (t : ℂ) * (j : ℂ))) I := by
      convert hsum using 1
      ring_nf
    have hd' := hd
    rw [cof_map, hsum'] at hd'
    unfold monomialMul at hd' ⊢
    rw [Finsupp.mapDomain_add] at hd'
    exact add_left_cancel hd'
  exact Finsupp.mapDomain_injective (M := ℂ) (add_offset_injective i j k) hmap

private def minCoord (f : Poly3) (hf : f ≠ 0) (q : Fin 3) : ℕ :=
  (Finset.image (fun a => a q) f.support).min' (by
    rw [Finset.image_nonempty]
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    apply hf
    ext a
    by_contra hne
    have : a ∈ f.support := Finsupp.mem_support_iff.mpr hne
    simp [he] at this)

private lemma minCoord_le (f : Poly3) (hf : f ≠ 0) (q : Fin 3) (a : Fin 3 → ℕ) (ha : a ∈ f.support) :
  minCoord f hf q ≤ a q := by
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨a, ha, rfl⟩

private lemma minCoord_attained (f : Poly3) (hf : f ≠ 0) (q : Fin 3) :
  ∃ a ∈ f.support, a q = minCoord f hf q := by
  have hm := Finset.min'_mem (Finset.image (fun a => a q) f.support) (by
    rw [Finset.image_nonempty]
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    apply hf
    ext a
    by_contra hne
    have : a ∈ f.support := Finsupp.mem_support_iff.mpr hne
    simp [he] at this)
  rcases Finset.mem_image.mp hm with ⟨a, ha, h⟩
  exact ⟨a, ha, h⟩

private lemma minima_factor (f : Poly3) (hf : f ≠ 0) :
  f = monomialMul (minCoord f hf 0) (minCoord f hf 1) (minCoord f hf 2)
    (divideMonomial (minCoord f hf 0) (minCoord f hf 1) (minCoord f hf 2) f) := by
  apply factor_divide
  intro a ha p
  fin_cases p
  · simpa [offset] using minCoord_le f hf 0 a ha
  · simpa [offset] using minCoord_le f hf 1 a ha
  · simpa [offset] using minCoord_le f hf 2 a ha

private lemma residual_nonzero (f : Poly3) (hf : f ≠ 0) :
  divideMonomial (minCoord f hf 0) (minCoord f hf 1) (minCoord f hf 2) f ≠ 0 := by
  intro h
  apply hf
  rw [minima_factor f hf, h, monomialMul, Finsupp.mapDomain_zero]

private lemma residual_homogeneous (m : ℕ) (f : Poly3) (hf : f ≠ 0) (hh : Homogeneous m f) :
  Homogeneous (m - (minCoord f hf 0 + minCoord f hf 1 + minCoord f hf 2))
    (divideMonomial (minCoord f hf 0) (minCoord f hf 1) (minCoord f hf 2) f) := by
  intro a ha
  have hfa : f (fun p => a p + offset (minCoord f hf 0) (minCoord f hf 1) (minCoord f hf 2) p) ≠ 0 := by
    rw [← divide_apply]
    exact Finsupp.mem_support_iff.mp ha
  have hmem : (fun p => a p + offset (minCoord f hf 0) (minCoord f hf 1) (minCoord f hf 2) p) ∈ f.support :=
    Finsupp.mem_support_iff.mpr hfa
  have hd := hh _ hmem
  simp [offset] at hd ⊢
  omega

private lemma residual_face (f : Poly3) (hf : f ≠ 0) (q : Fin 3) :
  ∃ a ∈ (divideMonomial (minCoord f hf 0) (minCoord f hf 1) (minCoord f hf 2) f).support,
    a q = 0 := by
  obtain ⟨b, hb, hbq⟩ := minCoord_attained f hf q
  let a : Fin 3 → ℕ := fun p => b p - offset (minCoord f hf 0) (minCoord f hf 1) (minCoord f hf 2) p
  have hadd : (fun p => a p + offset (minCoord f hf 0) (minCoord f hf 1) (minCoord f hf 2) p) = b := by
    funext p
    apply Nat.sub_add_cancel
    fin_cases p
    · simpa [offset] using minCoord_le f hf 0 b hb
    · simpa [offset] using minCoord_le f hf 1 b hb
    · simpa [offset] using minCoord_le f hf 2 b hb
  refine ⟨a, ?_, ?_⟩
  · rw [Finsupp.mem_support_iff, divide_apply, hadd]
    exact Finsupp.mem_support_iff.mp hb
  · dsimp [a]
    fin_cases q <;> simp [offset] at hbq ⊢ <;> omega

private lemma residual_first_integral (m : ℕ) (r s t : ℝ) (α β γ : ℂ) (f : Poly3)
    (hf : f ≠ 0) (hh : Homogeneous m f)
    (hd : lvDeriv r s t f = cofactorMul α β γ f)
    (hcond : (s = 0 ∧ LotkaVolterraNonresonant m r (-t)) ∨
      (r ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 ∧ LotkaVolterraNonresonant m r (-t) ∧
        LotkaVolterraNonresonant m s t ∧ LotkaVolterraNonresonant m (-r) (-s))) :
    FirstIntegral r s t
      (divideMonomial (minCoord f hf 0) (minCoord f hf 1) (minCoord f hf 2) f) := by
  let i := minCoord f hf 0
  let j := minCoord f hf 1
  let k := minCoord f hf 2
  let I := divideMonomial i j k f
  have hfac : f = monomialMul i j k I := by
    exact minima_factor f hf
  have hIhom : Homogeneous (m - (i+j+k)) I := by exact residual_homogeneous m f hf hh
  have hIdar := residual_darboux r s t α β γ i j k f I hfac hd
  let α' := α - (-(r : ℂ) * (j : ℂ) - (s : ℂ) * (k : ℂ))
  let β' := β - ((r : ℂ) * (i : ℂ) - (t : ℂ) * (k : ℂ))
  let γ' := γ - ((s : ℂ) * (i : ℂ) + (t : ℂ) * (j : ℂ))
  have hface0 : ∃ a ∈ I.support, a 0 = 0 := by exact residual_face f hf 0
  have hface1 : ∃ a ∈ I.support, a 1 = 0 := by exact residual_face f hf 1
  have hface2 : ∃ a ∈ I.support, a 2 = 0 := by exact residual_face f hf 2
  have haS := alpha_or_x2 (m-(i+j+k)) r s t α' β' γ' I hIhom hIdar hface1
  have hgS := gamma_or_x2 (m-(i+j+k)) r s t α' β' γ' I hIhom hIdar hface1
  have hbT := beta_or_x1 (m-(i+j+k)) r s t α' β' γ' I hIhom hIdar hface0
  have hgT := gamma_or_x1 (m-(i+j+k)) r s t α' β' γ' I hIhom hIdar hface0
  have haR := alpha_or_x3 (m-(i+j+k)) r s t α' β' γ' I hIhom hIdar hface2
  have hbR := beta_or_x3 (m-(i+j+k)) r s t α' β' γ' I hIhom hIdar hface2
  rcases haS with ⟨aS, haSm, haS⟩
  rcases hgS with ⟨gS, hgSm, hgS⟩
  rcases hbT with ⟨bT, hbTm, hbT⟩
  rcases hgT with ⟨gT, hgTm, hgT⟩
  rcases haR with ⟨aR, haRm, haR⟩
  rcases hbR with ⟨bR, hbRm, hbR⟩
  have hdeg : m - (i+j+k) ≤ m := Nat.sub_le _ _
  rcases hcond with hcase | hcase
  · rcases hcase with ⟨hs, hnon⟩
    subst s
    have ha0 : α' = 0 := by simpa using haS
    have hg0 : γ' = 0 := by simpa using hgS
    have hb0 : β' = 0 := by
      have heq : (r : ℂ) * (bR : ℂ) = -(t : ℂ) * (bT : ℂ) := by
        calc
          (r : ℂ) * (bR : ℂ) = β' := hbR.symm
          _ = -(t : ℂ) * (bT : ℂ) := hbT
      by_cases hbR0 : bR = 0
      · simpa [hbR0] using hbR
      by_cases hbT0 : bT = 0
      · simpa [hbT0] using hbT
      exfalso
      have hreal := real_nat_cast_neg_eq r t bR bT heq
      exact hnon bR bT (by omega) (hbRm.trans hdeg) (by omega) (hbTm.trans hdeg) hreal
    rw [FirstIntegral, hIdar]
    have hz : cofactorMul α' β' γ' I = 0 := by
      rw [ha0, hb0, hg0]
      unfold cofactorMul
      apply Finsupp.ext
      intro x
      simp [Finsupp.sum_apply, cofTerm]
    exact hz
  · rcases hcase with ⟨-, -, -, hRT, hST, hRS⟩
    have ha0 : α' = 0 := by
      have heq : (s : ℂ) * (aS : ℂ) = (r : ℂ) * (aR : ℂ) := by
        calc
          (s : ℂ) * (aS : ℂ) = -α' := by rw [haS]; ring
          _ = (r : ℂ) * (aR : ℂ) := by rw [haR]; ring
      by_cases aS0 : aS = 0
      · simpa [aS0] using haS
      by_cases aR0 : aR = 0
      · simpa [aR0] using haR
      exfalso
      have hreal : (aR : ℝ) * (-r) = (aS : ℝ) * (-s) := by
        apply Complex.ofReal_injective
        simpa [mul_comm] using congrArg Neg.neg heq.symm
      exact hRS aR aS (by omega) (haRm.trans hdeg) (by omega) (haSm.trans hdeg) hreal
    have hb0 : β' = 0 := by
      have heq : (r : ℂ) * (bR : ℂ) = -(t : ℂ) * (bT : ℂ) := by
        calc
          (r : ℂ) * (bR : ℂ) = β' := hbR.symm
          _ = -(t : ℂ) * (bT : ℂ) := hbT
      by_cases bR0 : bR = 0
      · simpa [bR0] using hbR
      by_cases bT0 : bT = 0
      · simpa [bT0] using hbT
      exfalso
      have hreal := real_nat_cast_neg_eq r t bR bT heq
      exact hRT bR bT (by omega) (hbRm.trans hdeg) (by omega) (hbTm.trans hdeg) hreal
    have hg0 : γ' = 0 := by
      have heq : (s : ℂ) * (gS : ℂ) = (t : ℂ) * (gT : ℂ) := by
        calc
          (s : ℂ) * (gS : ℂ) = γ' := hgS.symm
          _ = (t : ℂ) * (gT : ℂ) := hgT
      by_cases gS0 : gS = 0
      · simpa [gS0] using hgS
      by_cases gT0 : gT = 0
      · simpa [gT0] using hgT
      exfalso
      have hreal : (gS : ℝ) * s = (gT : ℝ) * t := by
        apply Complex.ofReal_injective
        simpa [mul_comm] using heq
      exact hST gS gT (by omega) (hgSm.trans hdeg) (by omega) (hgTm.trans hdeg) hreal
    rw [FirstIntegral, hIdar]
    have hz : cofactorMul α' β' γ' I = 0 := by
      rw [ha0, hb0, hg0]
      unfold cofactorMul
      apply Finsupp.ext
      intro x
      simp [Finsupp.sum_apply, cofTerm]
    exact hz
private lemma cofactor_zero_of_nonzero (α β γ : ℂ) (f : Poly3) (hf : f ≠ 0)
    (h : cofactorMul α β γ f = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  have hs : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    apply hf
    ext a
    by_contra hne
    have ha : a ∈ f.support := Finsupp.mem_support_iff.mpr hne
    simp [he] at ha
  obtain ⟨a0, ha0, hmax0⟩ := Finset.exists_max_image f.support (fun a => a 0) hs
  obtain ⟨a1, ha1, hmax1⟩ := Finset.exists_max_image f.support (fun a => a 1) hs
  obtain ⟨a2, ha2, hmax2⟩ := Finset.exists_max_image f.support (fun a => a 2) hs
  have hu0 : ∀ d ∈ f.support, ∀ p : Fin 3, shift p d = shift 0 a0 → d = a0 ∧ p = 0 := by
    intro d hd p heq
    by_cases hp : p = 0
    · subst p; constructor
      · funext x; have hx := congrFun heq x; simp [shift] at hx; omega
      · rfl
    · have hx := congrFun heq 0
      have hp' : (0 : Fin 3) ≠ p := Ne.symm hp
      have he : d 0 = a0 0 + 1 := by simpa [shift, unit, hp, hp'] using hx
      have hle := hmax0 d hd
      omega
  have hu1 : ∀ d ∈ f.support, ∀ p : Fin 3, shift p d = shift 1 a1 → d = a1 ∧ p = 1 := by
    intro d hd p heq
    by_cases hp : p = 1
    · subst p; constructor
      · funext x; have hx := congrFun heq x; simp [shift] at hx; omega
      · rfl
    · have hx := congrFun heq 1
      have hp' : (1 : Fin 3) ≠ p := Ne.symm hp
      have he : d 1 = a1 1 + 1 := by simpa [shift, unit, hp, hp'] using hx
      have hle := hmax1 d hd
      omega
  have hu2 : ∀ d ∈ f.support, ∀ p : Fin 3, shift p d = shift 2 a2 → d = a2 ∧ p = 2 := by
    intro d hd p heq
    by_cases hp : p = 2
    · subst p; constructor
      · funext x; have hx := congrFun heq x; simp [shift] at hx; omega
      · rfl
    · have hx := congrFun heq 2
      have hp' : (2 : Fin 3) ≠ p := Ne.symm hp
      have he : d 2 = a2 2 + 1 := by simpa [shift, unit, hp, hp'] using hx
      have hle := hmax2 d hd
      omega
  have h0 := congrArg (fun g : Poly3 => g (shift 0 a0)) h
  have h1 := congrArg (fun g : Poly3 => g (shift 1 a1)) h
  have h2 := congrArg (fun g : Poly3 => g (shift 2 a2)) h
  rw [cof_eval_unique α β γ f a0 0 ha0 hu0] at h0
  rw [cof_eval_unique α β γ f a1 1 ha1 hu1] at h1
  rw [cof_eval_unique α β γ f a2 2 ha2 hu2] at h2
  have hn0 := Finsupp.mem_support_iff.mp ha0
  have hn1 := Finsupp.mem_support_iff.mp ha1
  have hn2 := Finsupp.mem_support_iff.mp ha2
  have hz0 : α = 0 := by
    rcases (by simpa [cofactorCoefficient] using h0) with hα | hf0
    · exact hα
    · exact (hn0 hf0).elim
  have hz1 : β = 0 := by
    rcases (by simpa [cofactorCoefficient] using h1) with hβ | hf1
    · exact hβ
    · exact (hn1 hf1).elim
  have hz2 : γ = 0 := by
    rcases (by simpa [cofactorCoefficient] using h2) with hγ | hf2
    · exact hγ
    · exact (hn2 hf2).elim
  exact ⟨hz0, hz1, hz2⟩
private theorem old_thm :
    ∀ (m : ℕ) (r s t : ℝ) (α β γ : ℂ) (f : Poly3),
      f ≠ 0 →
      Homogeneous m f →
      lvDeriv r s t f = cofactorMul α β γ f →
      ((s = 0 ∧ LotkaVolterraNonresonant m r (-t)) ∨
        (r ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 ∧ LotkaVolterraNonresonant m r (-t) ∧
          LotkaVolterraNonresonant m s t ∧ LotkaVolterraNonresonant m (-r) (-s))) →
      ∃ i j k : ℕ, ∃ I : Poly3,
        FirstIntegral r s t I ∧
        f = monomialMul i j k I ∧
        α = -(r : ℂ) * (j : ℂ) - (s : ℂ) * (k : ℂ) ∧
        β = (r : ℂ) * (i : ℂ) - (t : ℂ) * (k : ℂ) ∧
        γ = (s : ℂ) * (i : ℂ) + (t : ℂ) * (j : ℂ) := by
  intro m r s t α β γ f hf hh hd hcond
  let i := minCoord f hf 0
  let j := minCoord f hf 1
  let k := minCoord f hf 2
  let I := divideMonomial i j k f
  have hfirst : FirstIntegral r s t I := by
    exact residual_first_integral m r s t α β γ f hf hh hd hcond
  have hfac : f = monomialMul i j k I := by
    exact minima_factor f hf
  have hI : I ≠ 0 := by exact residual_nonzero f hf
  have hres := residual_darboux r s t α β γ i j k f I hfac hd
  have hzero : cofactorMul
      (α - (-(r : ℂ) * (j : ℂ) - (s : ℂ) * (k : ℂ)))
      (β - ((r : ℂ) * (i : ℂ) - (t : ℂ) * (k : ℂ)))
      (γ - ((s : ℂ) * (i : ℂ) + (t : ℂ) * (j : ℂ))) I = 0 := by
    rw [← hres]
    exact hfirst
  have hcoef := cofactor_zero_of_nonzero
    (α - (-(r : ℂ) * (j : ℂ) - (s : ℂ) * (k : ℂ)))
    (β - ((r : ℂ) * (i : ℂ) - (t : ℂ) * (k : ℂ)))
    (γ - ((s : ℂ) * (i : ℂ) + (t : ℂ) * (j : ℂ))) I hI hzero
  refine ⟨i, j, k, I, hfirst, hfac, ?_, ?_, ?_⟩
  · exact sub_eq_zero.mp hcoef.1
  · exact sub_eq_zero.mp hcoef.2.1
  · exact sub_eq_zero.mp hcoef.2.2

end Legacy


/-- The exponent bijection `(Fin 3 →₀ ℕ) ≃ (Fin 3 → ℕ)`. -/
private noncomputable abbrev expEquiv : (Fin 3 →₀ ℕ) ≃ (Fin 3 → ℕ) := Finsupp.equivFunOnFinite

private noncomputable def toPoly3 (f : MvPolynomial (Fin 3) ℂ) : Legacy.Poly3 :=
  Finsupp.onFinset (f.support.map expEquiv.toEmbedding) (fun a => f.coeff (expEquiv.symm a))
    (fun a ha => by
      rw [Finset.mem_map_equiv]
      exact MvPolynomial.mem_support_iff.mpr ha)

private theorem toPoly3_apply' (f : MvPolynomial (Fin 3) ℂ) (a : Fin 3 → ℕ) :
    toPoly3 f a = f.coeff (expEquiv.symm a) :=
  Finsupp.onFinset_apply

private theorem toPoly3_apply (f : MvPolynomial (Fin 3) ℂ) (d : Fin 3 →₀ ℕ) :
    toPoly3 f (expEquiv d) = f.coeff d := by
  rw [toPoly3_apply', Equiv.symm_apply_apply]

private noncomputable def ofPoly3 (g : Legacy.Poly3) : MvPolynomial (Fin 3) ℂ :=
  ∑ a ∈ g.support, MvPolynomial.monomial (expEquiv.symm a) (g a)

private theorem toPoly3_ofPoly3 (g : Legacy.Poly3) : toPoly3 (ofPoly3 g) = g := by
  classical
  ext a
  rw [toPoly3_apply', ofPoly3, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, EmbeddingLike.apply_eq_iff_eq]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

private theorem toPoly3_injective : Function.Injective toPoly3 := by
  intro f g h
  ext d
  rw [← toPoly3_apply, ← toPoly3_apply, h]

private theorem toPoly3_add (f g : MvPolynomial (Fin 3) ℂ) : toPoly3 (f + g) = toPoly3 f + toPoly3 g := by
  ext a
  simp [toPoly3_apply']

private theorem toPoly3_zero : toPoly3 0 = 0 := by
  ext a
  simp [toPoly3_apply']

private theorem toPoly3_monomial (d : Fin 3 →₀ ℕ) (c : ℂ) :
    toPoly3 (MvPolynomial.monomial d c) = Finsupp.single (expEquiv d) c := by
  classical
  ext a
  rw [toPoly3_apply', MvPolynomial.coeff_monomial, Finsupp.single_apply]
  simp only [Equiv.eq_symm_apply, eq_comm]

private theorem shift_expEquiv (q : Fin 3) (d : Fin 3 →₀ ℕ) :
    Legacy.shift q (expEquiv d) = expEquiv (d + Finsupp.single q 1) := by
  funext p
  simp [Legacy.shift, Legacy.unit, Finsupp.single_apply, eq_comm]

private theorem monomial_eq_three (d : Fin 3 →₀ ℕ) (c : ℂ) :
    monomial d c = C c * X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, mul_assoc,
    mul_assoc, mul_assoc]

private theorem lvDerivation_monomial (r s t : ℝ) (d : Fin 3 →₀ ℕ) (c : ℂ) :
    skewSymmetricLotkaVolterraDerivation r s t (monomial d c) =
      monomial (d + Finsupp.single 0 1) ((-(r : ℂ) * (d 1 : ℂ) - (s : ℂ) * (d 2 : ℂ)) * c) +
      monomial (d + Finsupp.single 1 1) (((r : ℂ) * (d 0 : ℂ) - (t : ℂ) * (d 2 : ℂ)) * c) +
      monomial (d + Finsupp.single 2 1) (((s : ℂ) * (d 0 : ℂ) + (t : ℂ) * (d 1 : ℂ)) * c) := by
  have hpow : ∀ (n : ℕ) (x : MvPolynomial (Fin 3) ℂ), (n : MvPolynomial (Fin 3) ℂ) * (x ^ (n - 1) * x) =
      n * x ^ n := by
    intro n x
    cases n with
    | zero => simp
    | succ n => simp [pow_succ]
  have hC : ∀ c : ℂ, skewSymmetricLotkaVolterraDerivation r s t (C c) = 0 :=
    fun c => (skewSymmetricLotkaVolterraDerivation r s t).map_algebraMap c
  have hX : ∀ i,
      skewSymmetricLotkaVolterraDerivation r s t (X i) = skewSymmetricLotkaVolterraVectorField r s t i :=
    skewSymmetricLotkaVolterraDerivation_X r s t
  simp only [monomial_eq_three, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  simp only [Fin.isValue, show ((1 : Fin 3) = 0) = False by decide,
    show ((2 : Fin 3) = 0) = False by decide, show ((0 : Fin 3) = 1) = False by decide,
    show ((2 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide,
    show ((1 : Fin 3) = 2) = False by decide, ite_false, ite_true]
  rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, hC, Derivation.leibniz_pow,
    Derivation.leibniz_pow, Derivation.leibniz_pow, hX, hX, hX]
  simp only [skewSymmetricLotkaVolterraVectorField, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, nsmul_eq_mul, map_mul,
    map_sub, map_neg, map_add, map_natCast]
  linear_combination (C c * X 0 ^ d 0 * X 1 ^ d 1 * (-C (s : ℂ) * X 0 - C (t : ℂ) * X 1)) * hpow (d 2) (X 2) +
    (C c * X 0 ^ d 0 * X 2 ^ d 2 * (-C (r : ℂ) * X 0 + C (t : ℂ) * X 2)) * hpow (d 1) (X 1) +
    (C c * X 1 ^ d 1 * X 2 ^ d 2 * (C (r : ℂ) * X 1 + C (s : ℂ) * X 2)) * hpow (d 0) (X 0)

private theorem lvDeriv_add (r s t : ℝ) (f g : Legacy.Poly3) :
    Legacy.lvDeriv r s t (f + g) = Legacy.lvDeriv r s t f + Legacy.lvDeriv r s t g :=
  Finsupp.sum_add_index' (fun a => by simp [Legacy.lvTerm])
    (fun a c₁ c₂ => by simp only [Legacy.lvTerm, mul_add, Finsupp.single_add]; abel)

private theorem lvDeriv_single (r s t : ℝ) (a : Fin 3 → ℕ) (c : ℂ) :
    Legacy.lvDeriv r s t (Finsupp.single a c) = Legacy.lvTerm r s t a c :=
  Finsupp.sum_single_index (by simp [Legacy.lvTerm])

private theorem cofactorMul_add (α β γ : ℂ) (f g : Legacy.Poly3) :
    Legacy.cofactorMul α β γ (f + g) = Legacy.cofactorMul α β γ f + Legacy.cofactorMul α β γ g :=
  Finsupp.sum_add_index' (fun a => by simp [Legacy.cofTerm])
    (fun a c₁ c₂ => by simp only [Legacy.cofTerm, mul_add, Finsupp.single_add]; abel)

private theorem cofactorMul_single (α β γ : ℂ) (a : Fin 3 → ℕ) (c : ℂ) :
    Legacy.cofactorMul α β γ (Finsupp.single a c) = Legacy.cofTerm α β γ a c :=
  Finsupp.sum_single_index (by simp [Legacy.cofTerm])

private theorem toPoly3_lvDerivation (r s t : ℝ) (f : MvPolynomial (Fin 3) ℂ) :
    toPoly3 (skewSymmetricLotkaVolterraDerivation r s t f) = Legacy.lvDeriv r s t (toPoly3 f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [lvDerivation_monomial, toPoly3_add, toPoly3_add, toPoly3_monomial, toPoly3_monomial,
      toPoly3_monomial, toPoly3_monomial, lvDeriv_single, Legacy.lvTerm, shift_expEquiv, shift_expEquiv,
      shift_expEquiv]
    simp [Finsupp.equivFunOnFinite_apply]
  | add f g hf hg => rw [map_add, toPoly3_add, toPoly3_add, hf, hg, lvDeriv_add]

private theorem cofactor_mul_monomial (α β γ : ℂ) (d : Fin 3 →₀ ℕ) (c : ℂ) :
    (C α * X 0 + C β * X 1 + C γ * X 2) * monomial d c =
      monomial (d + Finsupp.single 0 1) (α * c) + monomial (d + Finsupp.single 1 1) (β * c) +
        monomial (d + Finsupp.single 2 1) (γ * c) := by
  simp only [monomial_eq_three, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  simp only [Fin.isValue, show ((1 : Fin 3) = 0) = False by decide, show ((2 : Fin 3) = 0) = False by decide,
    show ((0 : Fin 3) = 1) = False by decide, show ((2 : Fin 3) = 1) = False by decide,
    show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 2) = False by decide, ite_false, ite_true,
    map_mul]
  ring

private theorem toPoly3_cofactor (α β γ : ℂ) (f : MvPolynomial (Fin 3) ℂ) :
    toPoly3 ((C α * X 0 + C β * X 1 + C γ * X 2) * f) = Legacy.cofactorMul α β γ (toPoly3 f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [cofactor_mul_monomial, toPoly3_add, toPoly3_add, toPoly3_monomial, toPoly3_monomial,
      toPoly3_monomial, toPoly3_monomial, cofactorMul_single, Legacy.cofTerm, shift_expEquiv, shift_expEquiv,
      shift_expEquiv]
  | add f g hf hg => rw [mul_add, toPoly3_add, toPoly3_add, hf, hg, cofactorMul_add]

private theorem monomial_factor_mul (i j k : ℕ) (d : Fin 3 →₀ ℕ) (c : ℂ) :
    X 0 ^ i * X 1 ^ j * X 2 ^ k * monomial d c =
      monomial (d + (Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k)) c := by
  simp only [monomial_eq_three, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  simp only [Fin.isValue, show ((1 : Fin 3) = 0) = False by decide, show ((2 : Fin 3) = 0) = False by decide,
    show ((0 : Fin 3) = 1) = False by decide, show ((2 : Fin 3) = 1) = False by decide,
    show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 2) = False by decide, ite_false, ite_true]
  ring

private theorem toPoly3_monomial_factor (i j k : ℕ) (f : MvPolynomial (Fin 3) ℂ) :
    toPoly3 (X 0 ^ i * X 1 ^ j * X 2 ^ k * f) = Legacy.monomialMul i j k (toPoly3 f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [monomial_factor_mul, toPoly3_monomial, toPoly3_monomial, Legacy.monomialMul, Finsupp.mapDomain_single]
    congr 1
    funext p
    fin_cases p <;> simp [Legacy.offset]
  | add f g hf hg => rw [mul_add, toPoly3_add, toPoly3_add, hf, hg, Legacy.monomialMul, Legacy.monomialMul,
      Legacy.monomialMul, Finsupp.mapDomain_add]

private theorem homogeneous_toPoly3 {m : ℕ} {f : MvPolynomial (Fin 3) ℂ} (hf : f.IsHomogeneous m) :
    Legacy.Homogeneous m (toPoly3 f) := by
  intro a ha
  have hd : f.coeff (expEquiv.symm a) ≠ 0 := by
    rw [← toPoly3_apply']
    exact Finsupp.mem_support_iff.mp ha
  have h := hf hd
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three] at h
  simpa using h

private theorem toPoly3_ne_zero {f : MvPolynomial (Fin 3) ℂ} (hf : f ≠ 0) : toPoly3 f ≠ 0 := by
  intro h
  exact hf (toPoly3_injective (h.trans toPoly3_zero.symm))


end

public section

/-- Let `f` be nonzero and homogeneous of degree `m`. Suppose its derivative under the
three-species skew-symmetric Lotka–Volterra system (2) equals `f` times the cofactor
`C α * X 0 + C β * X 1 + C γ * X 2`. Assume either `s = 0` and
nonresonance up to degree `m` of `r` and `-t`, or `r`, `s` and `t` are all nonzero and the pairs
`(r, -t)`, `(s, t)` and `(-r, -s)` are all nonresonant up to degree `m`. Then `f` is a
coordinate monomial with exponents `i`, `j`, `k` times a polynomial `I` of zero derivative, with
`α = -r * j - s * k`, `β = r * i - t * k` and `γ = s * i + t * j`. -/
theorem darboux_factorization_of_skewSymmetricLotkaVolterraDerivation_eq_mul
    (m : ℕ) (r s t : ℝ) (α β γ : ℂ) (f : MvPolynomial (Fin 3) ℂ)
    (hf : f ≠ 0) (hhom : f.IsHomogeneous m)
    (hD : skewSymmetricLotkaVolterraDerivation r s t f = (C α * X 0 + C β * X 1 + C γ * X 2) * f)
    (hcond : (s = 0 ∧ LotkaVolterraNonresonant m r (-t)) ∨
      (r ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 ∧ LotkaVolterraNonresonant m r (-t) ∧
          LotkaVolterraNonresonant m s t ∧ LotkaVolterraNonresonant m (-r) (-s))) :
    ∃ i j k : ℕ, ∃ I : MvPolynomial (Fin 3) ℂ,
      skewSymmetricLotkaVolterraDerivation r s t I = 0 ∧ f = X 0 ^ i * X 1 ^ j * X 2 ^ k * I ∧
      α = -(r : ℂ) * (j : ℂ) - (s : ℂ) * (k : ℂ) ∧ β = (r : ℂ) * (i : ℂ) - (t : ℂ) * (k : ℂ) ∧
      γ = (s : ℂ) * (i : ℂ) + (t : ℂ) * (j : ℂ) := by
  obtain ⟨i, j, k, I, hI, hfI, ha, hb, hc⟩ := Legacy.old_thm m r s t α β γ (toPoly3 f) (toPoly3_ne_zero hf)
    (homogeneous_toPoly3 hhom) (by rw [← toPoly3_lvDerivation, hD, toPoly3_cofactor]) hcond
  refine ⟨i, j, k, ofPoly3 I, ?_, ?_, ha, hb, hc⟩
  · apply toPoly3_injective
    rw [toPoly3_lvDerivation, toPoly3_ofPoly3, toPoly3_zero]
    exact hI
  · apply toPoly3_injective
    rw [toPoly3_monomial_factor, toPoly3_ofPoly3]
    exact hfI

end

end MvPolynomial
