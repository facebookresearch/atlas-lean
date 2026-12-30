/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Bernstein.LocalOrder

/-!
# Counting the common zeros through the resultant

Let `A` and `B` be nonempty supports, each with a unique top exponent and a unique bottom exponent,
such that some difference of exponents of `A` is not parallel to some difference of exponents of
`B`. Then, for generic coefficients, every common zero in the torus is a transversal intersection
of two curves with nonvertical tangents, and the number of common zeros is the difference between
the highest and lowest exponents in `x` of the resultant in `y`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.Bernstein

open MathlibExt.AlgebraicGeometry.BernsteinWanted
open Polynomial
open scoped Pointwise

variable {A B : Finset (Fin 2 → ℤ)}

section IncidenceGeneric

-- A pivot relation on the zero set: the coefficient of the pivot exponent is determined by the
-- others.
private theorem pivot_relation {S : Finset (Fin 2 → ℤ)} (c : S → ℂ) (p : S) (K : ℕ)
    (hK : ∀ u : S, 0 ≤ (u : Fin 2 → ℤ) 0 - (p : Fin 2 → ℤ) 0 + K ∧
      0 ≤ (u : Fin 2 → ℤ) 1 - (p : Fin 2 → ℤ) 1 + K)
    (z : ℂˣ × ℂˣ) (hz : sparseEval S c z = 0) :
    c p * ((z.1 : ℂ) * z.2) ^ K = -∑ u ∈ Finset.univ.erase p, c u *
      (z.1 : ℂ) ^ ((u : Fin 2 → ℤ) 0 - (p : Fin 2 → ℤ) 0 + K).toNat *
      (z.2 : ℂ) ^ ((u : Fin 2 → ℤ) 1 - (p : Fin 2 → ℤ) 1 + K).toNat := by
  classical
  have hmono : ∀ u : S, (z.1 : ℂ) ^ ((u : Fin 2 → ℤ) 0 - (p : Fin 2 → ℤ) 0 + K).toNat *
      (z.2 : ℂ) ^ ((u : Fin 2 → ℤ) 1 - (p : Fin 2 → ℤ) 1 + K).toNat =
      ((z.1 ^ (u : Fin 2 → ℤ) 0 * z.2 ^ (u : Fin 2 → ℤ) 1 : ℂˣ) : ℂ) *
        (((z.1 ^ (-(p : Fin 2 → ℤ) 0 + K) * z.2 ^ (-(p : Fin 2 → ℤ) 1 + K) : ℂˣ)) : ℂ) := by
    intro u
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (hK u).1, Int.toNat_of_nonneg (hK u).2]
    have e1 : (u : Fin 2 → ℤ) 0 - (p : Fin 2 → ℤ) 0 + K =
        (u : Fin 2 → ℤ) 0 + (-(p : Fin 2 → ℤ) 0 + K) := by ring
    have e2 : (u : Fin 2 → ℤ) 1 - (p : Fin 2 → ℤ) 1 + K =
        (u : Fin 2 → ℤ) 1 + (-(p : Fin 2 → ℤ) 1 + K) := by ring
    rw [e1, e2, zpow_add z.1 ((u : Fin 2 → ℤ) 0), zpow_add z.2 ((u : Fin 2 → ℤ) 1),
      mul_mul_mul_comm]
  have h := hz
  rw [sparseEval] at h
  have h2 : ∑ u : S, c u * ((z.1 : ℂ) ^ ((u : Fin 2 → ℤ) 0 - (p : Fin 2 → ℤ) 0 + K).toNat *
      (z.2 : ℂ) ^ ((u : Fin 2 → ℤ) 1 - (p : Fin 2 → ℤ) 1 + K).toNat) = 0 := by
    simp only [hmono, ← mul_assoc, ← Finset.sum_mul, h, zero_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at h2
  have hp : (z.1 : ℂ) ^ ((p : Fin 2 → ℤ) 0 - (p : Fin 2 → ℤ) 0 + K).toNat *
      (z.2 : ℂ) ^ ((p : Fin 2 → ℤ) 1 - (p : Fin 2 → ℤ) 1 + K).toNat = ((z.1 : ℂ) * z.2) ^ K := by
    simp [mul_pow]
  rw [hp] at h2
  simp only [mul_assoc] at h2 ⊢
  linear_combination h2

-- **Generic conditions at the common zeros.** A polynomial condition on the coefficients and
-- the point, homogeneous in the coefficients, holds at every common zero of a generic system once
-- it holds at some common zero of some system.
private theorem generic_zeros_ne_zero (hA : A.Nonempty) (hB : B.Nonempty)
    (E : MvPolynomial ((A ⊕ B) ⊕ Fin 2) ℂ) (d : ℕ)
    (hhom : ∀ (t : ℂ) (c : A ⊕ B → ℂ) (x y : ℂ),
      MvPolynomial.eval (Sum.elim (t • c) ![x, y]) E =
        t ^ d * MvPolynomial.eval (Sum.elim c ![x, y]) E)
    (hwit : ∃ a b, ∃ z ∈ zeroSet A B a b,
      MvPolynomial.eval (Sum.elim (Sum.elim a b) ![(z.1 : ℂ), z.2]) E ≠ 0) :
    IsGeneric A B (fun a b ↦ ∀ z ∈ zeroSet A B a b,
      MvPolynomial.eval (Sum.elim (Sum.elim a b) ![(z.1 : ℂ), z.2]) E ≠ 0) := by
  classical
  obtain ⟨up, hup⟩ := hA
  obtain ⟨vp, hvp⟩ := hB
  set pA : A := ⟨up, hup⟩
  set pB : B := ⟨vp, hvp⟩
  set M : ℕ := ∑ u ∈ A ∪ B, ((u 0).natAbs + (u 1).natAbs)
  set K : ℕ := 2 * M
  have hbound : ∀ u ∈ A ∪ B, ∀ i : Fin 2, |u i| ≤ (M : ℤ) := fun u hu i ↦ by
    have := Finset.single_le_sum (f := fun u : Fin 2 → ℤ ↦ (u 0).natAbs + (u 1).natAbs)
      (fun _ _ ↦ Nat.zero_le _) hu
    have h' : ((u 0).natAbs : ℤ) + (u 1).natAbs ≤ M := by exact_mod_cast this
    rw [Int.natCast_natAbs, Int.natCast_natAbs] at h'
    fin_cases i
    · change |u 0| ≤ (M : ℤ)
      linarith [abs_nonneg (u 1)]
    · change |u 1| ≤ (M : ℤ)
      linarith [abs_nonneg (u 0)]
  have hK : ∀ u ∈ A ∪ B, ∀ p ∈ A ∪ B, ∀ i : Fin 2, 0 ≤ u i - p i + K := fun u hu p hp i ↦ by
    have h1 := hbound u hu i
    have h2 := hbound p hp i
    have h3 := neg_abs_le (u i)
    have h4 := le_abs_self (p i)
    simp only [K]
    push_cast
    linarith
  have hKA : ∀ u : A, 0 ≤ (u : Fin 2 → ℤ) 0 - (pA : Fin 2 → ℤ) 0 + K ∧
      0 ≤ (u : Fin 2 → ℤ) 1 - (pA : Fin 2 → ℤ) 1 + K := fun u ↦
    ⟨hK _ (Finset.mem_union_left _ u.2) _ (Finset.mem_union_left _ hup) 0,
      hK _ (Finset.mem_union_left _ u.2) _ (Finset.mem_union_left _ hup) 1⟩
  have hKB : ∀ v : B, 0 ≤ (v : Fin 2 → ℤ) 0 - (pB : Fin 2 → ℤ) 0 + K ∧
      0 ≤ (v : Fin 2 → ℤ) 1 - (pB : Fin 2 → ℤ) 1 + K := fun v ↦
    ⟨hK _ (Finset.mem_union_right _ v.2) _ (Finset.mem_union_right _ hvp) 0,
      hK _ (Finset.mem_union_right _ v.2) _ (Finset.mem_union_right _ hvp) 1⟩
  set x : MvPolynomial (A ⊕ B) ℂ := MvPolynomial.X (Sum.inl pA)
  set y : MvPolynomial (A ⊕ B) ℂ := MvPolynomial.X (Sum.inr pB)
  let sub : A ⊕ B → MvPolynomial (A ⊕ B) ℂ := Sum.elim
    (fun u ↦ if u = pA then -∑ u' ∈ Finset.univ.erase pA, MvPolynomial.X (Sum.inl u') *
        x ^ ((u' : Fin 2 → ℤ) 0 - (pA : Fin 2 → ℤ) 0 + K).toNat *
        y ^ ((u' : Fin 2 → ℤ) 1 - (pA : Fin 2 → ℤ) 1 + K).toNat
      else MvPolynomial.X (Sum.inl u) * (x * y) ^ K)
    (fun v ↦ if v = pB then -∑ v' ∈ Finset.univ.erase pB, MvPolynomial.X (Sum.inr v') *
        x ^ ((v' : Fin 2 → ℤ) 0 - (pB : Fin 2 → ℤ) 0 + K).toNat *
        y ^ ((v' : Fin 2 → ℤ) 1 - (pB : Fin 2 → ℤ) 1 + K).toNat
      else MvPolynomial.X (Sum.inr v) * (x * y) ^ K)
  let q : MvPolynomial (A ⊕ B) ℂ := MvPolynomial.bind₁ (Sum.elim sub ![x, y]) E
  -- the point attached to a system and a common zero
  let pt : (A → ℂ) → (B → ℂ) → ℂˣ × ℂˣ → (A ⊕ B → ℂ) := fun a b z ↦ Sum.elim
    (fun u ↦ if u = pA then (z.1 : ℂ) else a u) (fun v ↦ if v = pB then (z.2 : ℂ) else b v)
  have hsub : ∀ a b, ∀ z ∈ zeroSet A B a b, ∀ i,
      MvPolynomial.eval (pt a b z) (sub i) = Sum.elim a b i * ((z.1 : ℂ) * z.2) ^ K := by
    intro a b z hz i
    have hx : MvPolynomial.eval (pt a b z) x = z.1 := by simp [x, pt]
    have hy : MvPolynomial.eval (pt a b z) y = z.2 := by simp [y, pt]
    rcases i with u | v
    · by_cases hu : u = pA
      · subst hu
        simp only [sub, Sum.elim_inl, ↓reduceIte, map_neg, map_sum, map_mul, map_pow, hx, hy]
        rw [pivot_relation a pA K hKA z hz.1]
        congr 1
        refine Finset.sum_congr rfl fun u' hu' ↦ ?_
        simp [pt, Finset.ne_of_mem_erase hu']
      · simp [sub, hu, pt, hx, hy]
    · by_cases hv : v = pB
      · subst hv
        simp only [sub, Sum.elim_inr, ↓reduceIte, map_neg, map_sum, map_mul, map_pow, hx, hy]
        rw [pivot_relation b pB K hKB z hz.2]
        congr 1
        refine Finset.sum_congr rfl fun v' hv' ↦ ?_
        simp [pt, Finset.ne_of_mem_erase hv']
      · simp [sub, hv, pt, hx, hy]
  have hq : ∀ a b, ∀ z ∈ zeroSet A B a b, MvPolynomial.eval (pt a b z) q =
      (((z.1 : ℂ) * z.2) ^ K) ^ d *
        MvPolynomial.eval (Sum.elim (Sum.elim a b) ![(z.1 : ℂ), z.2]) E := by
    intro a b z hz
    have hx : MvPolynomial.eval (pt a b z) x = z.1 := by simp [x, pt]
    have hy : MvPolynomial.eval (pt a b z) y = z.2 := by simp [y, pt]
    rw [← hhom]
    change MvPolynomial.eval (pt a b z) (MvPolynomial.bind₁ (Sum.elim sub ![x, y]) E) = _
    rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
    apply congrArg (fun f ↦ MvPolynomial.eval₂Hom (RingHom.id ℂ) f E)
    funext j
    rcases j with i | k
    · simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
      exact (hsub a b z hz i).trans (mul_comm _ _)
    · fin_cases k
      · simpa using hx
      · simpa using hy
  refine isGeneric_of_cover le_rfl q (x * y) ?_ sub K ?_
  · obtain ⟨a, b, z, hz, hE⟩ := hwit
    intro h0
    have := hq a b z hz
    rw [h0, map_zero] at this
    exact (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (mul_ne_zero z.1.ne_zero z.2.ne_zero))) hE)
      this.symm
  · intro a b hab
    push Not at hab
    obtain ⟨z, hz, hE⟩ := hab
    refine ⟨pt a b z, ?_, ?_, fun i ↦ ?_⟩
    · rw [hq a b z hz, hE, mul_zero]
    · simp [x, y, pt, z.1.ne_zero, z.2.ne_zero]
    · rw [hsub a b z hz i]
      simp [x, y, pt]

end IncidenceGeneric

section GoodZerosGeneric

-- The difference of two point masses on a support.
private def dlt {S : Finset (Fin 2 → ℤ)} (p q : S) : S → ℂ := fun w ↦
  if w = p then 1 else if w = q then -1 else 0

private theorem sum_dlt {S : Finset (Fin 2 → ℤ)} {p q : S} (hpq : p ≠ q) (g : S → ℂ) :
    ∑ w : S, dlt p q w * g w = g p - g q := by
  classical
  have h : ∀ w, dlt p q w * g w = (if w = p then g w else 0) - (if w = q then g w else 0) := by
    intro w
    simp only [dlt]
    by_cases hp : w = p
    · subst hp
      simp [hpq]
    · by_cases hq : w = q
      · subst hq
        simp [hp]
      · simp [hp, hq]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem sparseEval_dlt_one {S : Finset (Fin 2 → ℤ)} {p q : S} (hpq : p ≠ q) :
    sparseEval S (dlt p q) (1, 1) = 0 := by
  rw [sparseEval, sum_dlt hpq]
  simp

-- The monomial `x^(u₀ + N) y^(u₁ + N)` in the two torus variables.
private def tmono (N : ℕ) (u : Fin 2 → ℤ) {ι : Type*} : MvPolynomial (ι ⊕ Fin 2) ℂ :=
  MvPolynomial.X (Sum.inr 0) ^ (u 0 + N).toNat * MvPolynomial.X (Sum.inr 1) ^ (u 1 + N).toNat

private theorem eval_tmono {N : ℕ} {u : Fin 2 → ℤ} (hu0 : 0 ≤ u 0 + N) (hu1 : 0 ≤ u 1 + N)
    {ι : Type*} (c : ι → ℂ) (z : ℂˣ × ℂˣ) :
    MvPolynomial.eval (Sum.elim c ![(z.1 : ℂ), z.2]) (tmono N u) =
      ((z.1 ^ u 0 * z.2 ^ u 1 : ℂˣ) : ℂ) * ((z.1 : ℂ) * z.2) ^ N := by
  simp only [tmono, map_mul, map_pow, MvPolynomial.eval_X, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg hu1, zpow_add,
    zpow_add, mul_pow]
  push_cast
  simp only [zpow_natCast]
  ring

-- The polynomial `∑ c_u w(u) x^(u₀+N) y^(u₁+N)` over a support, in the coefficient variables.
private def linE {A B : Finset (Fin 2 → ℤ)} (N : ℕ) (left : Bool) (wt : (Fin 2 → ℤ) → ℂ) :
    MvPolynomial ((A ⊕ B) ⊕ Fin 2) ℂ :=
  if left then ∑ u : A, MvPolynomial.X (Sum.inl (Sum.inl u)) * MvPolynomial.C (wt u) * tmono N u
  else ∑ v : B, MvPolynomial.X (Sum.inl (Sum.inr v)) * MvPolynomial.C (wt v) * tmono N v

end GoodZerosGeneric

-- **Good zeros are generic.**
private theorem generic_goodZeros (hnd : ¬ Degenerate A B) (hA2 : ∃ u ∈ A, ∃ u' ∈ A, u 1 ≠ u' 1)
    (hB2 : ∃ v ∈ B, ∃ v' ∈ B, v 1 ≠ v' 1) : IsGeneric A B (GoodZeros A B) := by
  classical
  obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := hA2
  obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := hB2
  have hA : A.Nonempty := ⟨u₁, hu₁⟩
  have hB : B.Nonempty := ⟨v₁, hv₁⟩
  set N : ℕ := ∑ u ∈ A ∪ B, ((u 0).natAbs + (u 1).natAbs)
  have hN : ∀ u ∈ A ∪ B, 0 ≤ u 0 + N ∧ 0 ≤ u 1 + N := fun u hu ↦ by
    have := Finset.single_le_sum (f := fun u : Fin 2 → ℤ ↦ (u 0).natAbs + (u 1).natAbs)
      (fun _ _ ↦ Nat.zero_le _) hu
    have h' : ((u 0).natAbs : ℤ) + (u 1).natAbs ≤ N := by exact_mod_cast this
    rw [Int.natCast_natAbs, Int.natCast_natAbs] at h'
    constructor <;> linarith [neg_abs_le (u 0), neg_abs_le (u 1), abs_nonneg (u 0),
      abs_nonneg (u 1)]
  have hNA : ∀ u : A, 0 ≤ (u : Fin 2 → ℤ) 0 + N ∧ 0 ≤ (u : Fin 2 → ℤ) 1 + N :=
    fun u ↦ hN u (Finset.mem_union_left _ u.2)
  have hNB : ∀ v : B, 0 ≤ (v : Fin 2 → ℤ) 0 + N ∧ 0 ≤ (v : Fin 2 → ℤ) 1 + N :=
    fun v ↦ hN v (Finset.mem_union_right _ v.2)
  set Ay : MvPolynomial ((A ⊕ B) ⊕ Fin 2) ℂ := linE (A := A) (B := B) N true fun u ↦ (u 1 : ℂ)
  set Ax : MvPolynomial ((A ⊕ B) ⊕ Fin 2) ℂ := linE (A := A) (B := B) N true fun u ↦ (u 0 : ℂ)
  set By : MvPolynomial ((A ⊕ B) ⊕ Fin 2) ℂ := linE (A := A) (B := B) N false fun v ↦ (v 1 : ℂ)
  set Bx : MvPolynomial ((A ⊕ B) ⊕ Fin 2) ℂ := linE (A := A) (B := B) N false fun v ↦ (v 0 : ℂ)
  have evA : ∀ (wt : (Fin 2 → ℤ) → ℂ) (c : A ⊕ B → ℂ) (z : ℂˣ × ℂˣ),
      MvPolynomial.eval (Sum.elim c ![(z.1 : ℂ), z.2]) (linE (A := A) (B := B) N true wt) =
        ((z.1 : ℂ) * z.2) ^ N * ∑ u : A, c (Sum.inl u) * wt u *
          ((z.1 ^ (u : Fin 2 → ℤ) 0 * z.2 ^ (u : Fin 2 → ℤ) 1 : ℂˣ) : ℂ) := by
    intro wt c z
    simp only [linE, ↓reduceIte, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Sum.elim_inl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [eval_tmono (hNA u).1 (hNA u).2]
    ring
  have evB : ∀ (wt : (Fin 2 → ℤ) → ℂ) (c : A ⊕ B → ℂ) (z : ℂˣ × ℂˣ),
      MvPolynomial.eval (Sum.elim c ![(z.1 : ℂ), z.2]) (linE (A := A) (B := B) N false wt) =
        ((z.1 : ℂ) * z.2) ^ N * ∑ v : B, c (Sum.inr v) * wt v *
          ((z.1 ^ (v : Fin 2 → ℤ) 0 * z.2 ^ (v : Fin 2 → ℤ) 1 : ℂˣ) : ℂ) := by
    intro wt c z
    simp only [linE, Bool.false_eq_true, ↓reduceIte, map_sum, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Sum.elim_inl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [eval_tmono (hNB v).1 (hNB v).2]
    ring
  have homA : ∀ (wt : (Fin 2 → ℤ) → ℂ) (t : ℂ) (c : A ⊕ B → ℂ) (x y : ℂ),
      MvPolynomial.eval (Sum.elim (t • c) ![x, y]) (linE (A := A) (B := B) N true wt) =
        t * MvPolynomial.eval (Sum.elim c ![x, y]) (linE (A := A) (B := B) N true wt) := by
    intro wt t c x y
    simp only [linE, ↓reduceIte, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, tmono, map_pow, Sum.elim_inr]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  have homB : ∀ (wt : (Fin 2 → ℤ) → ℂ) (t : ℂ) (c : A ⊕ B → ℂ) (x y : ℂ),
      MvPolynomial.eval (Sum.elim (t • c) ![x, y]) (linE (A := A) (B := B) N false wt) =
        t * MvPolynomial.eval (Sum.elim c ![x, y]) (linE (A := A) (B := B) N false wt) := by
    intro wt t c x y
    simp only [linE, Bool.false_eq_true, ↓reduceIte, map_sum, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, tmono,
      map_pow, Sum.elim_inr]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  have hpos : ∀ z : ℂˣ × ℂˣ, ((z.1 : ℂ) * z.2) ^ N ≠ 0 := fun z ↦
    pow_ne_zero _ (mul_ne_zero z.1.ne_zero z.2.ne_zero)
  have hsyA : ∀ (a : A → ℂ) (b : B → ℂ) z, MvPolynomial.eval
      (Sum.elim (Sum.elim a b) ![(z.1 : ℂ), z.2]) Ay = ((z.1 : ℂ) * z.2) ^ N * sy A a z := by
    intro a b z
    rw [evA]
    simp [sy]
  have hsyB : ∀ (a : A → ℂ) (b : B → ℂ) z, MvPolynomial.eval
      (Sum.elim (Sum.elim a b) ![(z.1 : ℂ), z.2]) By = ((z.1 : ℂ) * z.2) ^ N * sy B b z := by
    intro a b z
    rw [evB]
    simp [sy]
  have hsxA : ∀ (a : A → ℂ) (b : B → ℂ) z, MvPolynomial.eval
      (Sum.elim (Sum.elim a b) ![(z.1 : ℂ), z.2]) Ax = ((z.1 : ℂ) * z.2) ^ N * sx A a z := by
    intro a b z
    rw [evA]
    simp [sx]
  have hsxB : ∀ (a : A → ℂ) (b : B → ℂ) z, MvPolynomial.eval
      (Sum.elim (Sum.elim a b) ![(z.1 : ℂ), z.2]) Bx = ((z.1 : ℂ) * z.2) ^ N * sx B b z := by
    intro a b z
    rw [evB]
    simp [sx]
  -- witnesses
  set pA₁ : A := ⟨u₁, hu₁⟩
  set pA₂ : A := ⟨u₂, hu₂⟩
  set pB₁ : B := ⟨v₁, hv₁⟩
  set pB₂ : B := ⟨v₂, hv₂⟩
  have hpA : pA₁ ≠ pA₂ := fun h ↦ hu12 (by rw [show u₁ = u₂ from congrArg Subtype.val h])
  have hpB : pB₁ ≠ pB₂ := fun h ↦ hv12 (by rw [show v₁ = v₂ from congrArg Subtype.val h])
  have hz₀ : ∀ (p q : A) (p' q' : B), p ≠ q → p' ≠ q' →
      ((1 : ℂˣ), (1 : ℂˣ)) ∈ zeroSet A B (dlt p q) (dlt p' q') := fun p q p' q' h h' ↦
    ⟨sparseEval_dlt_one h, sparseEval_dlt_one h'⟩
  have G1 := generic_zeros_ne_zero hA hB Ay 1 (fun t c x y ↦ by rw [pow_one]; exact homA _ t c x y)
    ⟨dlt pA₁ pA₂, dlt pB₁ pB₂, (1, 1), hz₀ _ _ _ _ hpA hpB, by
      rw [hsyA]
      refine mul_ne_zero (hpos _) ?_
      rw [sy]
      simp only [mul_assoc]
      rw [sum_dlt hpA]
      simp only [Units.val_one, one_zpow, mul_one]
      intro h
      apply hu12
      exact_mod_cast sub_eq_zero.mp h⟩
  have G2 := generic_zeros_ne_zero hA hB By 1 (fun t c x y ↦ by rw [pow_one]; exact homB _ t c x y)
    ⟨dlt pA₁ pA₂, dlt pB₁ pB₂, (1, 1), hz₀ _ _ _ _ hpA hpB, by
      rw [hsyB]
      refine mul_ne_zero (hpos _) ?_
      rw [sy]
      simp only [mul_assoc]
      rw [sum_dlt hpB]
      simp only [Units.val_one, one_zpow, mul_one]
      intro h
      apply hv12
      exact_mod_cast sub_eq_zero.mp h⟩
  have hnd' : ∃ u ∈ A, ∃ u' ∈ A, ∃ v ∈ B, ∃ v' ∈ B,
      (u 0 - u' 0) * (v 1 - v' 1) - (u 1 - u' 1) * (v 0 - v' 0) ≠ 0 := by
    by_contra h
    push Not at h
    exact hnd h
  obtain ⟨w₁, hw₁, w₂, hw₂, x₁, hx₁, x₂, hx₂, hdet⟩ := hnd'
  have hw : (⟨w₁, hw₁⟩ : A) ≠ ⟨w₂, hw₂⟩ := by
    intro h
    have : w₁ = w₂ := congrArg Subtype.val h
    subst this
    simp at hdet
  have hx : (⟨x₁, hx₁⟩ : B) ≠ ⟨x₂, hx₂⟩ := by
    intro h
    have : x₁ = x₂ := congrArg Subtype.val h
    subst this
    simp at hdet
  have G3 := generic_zeros_ne_zero hA hB (Ax * By - Ay * Bx) 2
    (fun t c x y ↦ by
      simp only [Ax, Ay, Bx, By, map_sub, map_mul, homA, homB]
      ring)
    ⟨dlt ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩, dlt ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩, (1, 1), hz₀ _ _ _ _ hw hx, by
      rw [map_sub, map_mul, map_mul, hsxA, hsyA, hsxB, hsyB]
      have e : ∀ (P Q R S : ℂ) (k : ℂ), k * P * (k * Q) - k * R * (k * S) =
          k ^ 2 * (P * Q - R * S) := fun P Q R S k ↦ by ring
      rw [e]
      refine mul_ne_zero (pow_ne_zero _ (hpos _)) ?_
      rw [sx, sx, sy, sy]
      simp only [mul_assoc]
      rw [sum_dlt hw, sum_dlt hw, sum_dlt hx, sum_dlt hx]
      simp only [Units.val_one, one_zpow, mul_one]
      exact_mod_cast hdet⟩
  refine ((G1.and G2).and G3).mono ?_
  rintro a b ⟨⟨h1, h2⟩, h3⟩ z hz
  refine ⟨fun h ↦ h1 z hz (by rw [hsyA, h, mul_zero]), fun h ↦ h2 z hz (by rw [hsyB, h, mul_zero]),
    fun h ↦ h3 z hz ?_⟩
  rw [map_sub, map_mul, map_mul, hsxA, hsyA, hsxB, hsyB]
  linear_combination ((z.1 : ℂ) * z.2) ^ (2 * N) * h

section Counting

-- The order of a polynomial expanded at `x`, as a power series, is its multiplicity at `x`.
private theorem order_eval₂_shift (p : ℂ[X]) (hp : p ≠ 0) (x : ℂ) :
    (p.eval₂ PowerSeries.C (PowerSeries.C x + PowerSeries.X)).order = rootMultiplicity x p := by
  obtain ⟨q, hpq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp x
  conv_lhs => rw [hpq]
  rw [eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C, add_sub_cancel_left, PowerSeries.order_mul,
    PowerSeries.order_X_pow]
  have hq0 : PowerSeries.constantCoeff
      (q.eval₂ PowerSeries.C (PowerSeries.C x + PowerSeries.X)) ≠ 0 := by
    rw [Polynomial.hom_eval₂]
    have : (PowerSeries.constantCoeff.comp PowerSeries.C : ℂ →+* ℂ) = RingHom.id ℂ := by
      ext; simp
    rw [this, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero,
      eval₂_id]
    intro h
    exact hq (dvd_iff_isRoot.mpr h)
  rw [PowerSeries.order_zero_of_isUnit (PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr hq0)), add_zero]

private theorem psiAt_toLaurent (x : ℂˣ) (p : ℂ[X]) :
    psiAt x (toLaurent p) = p.eval₂ PowerSeries.C (PowerSeries.C (x : ℂ) + PowerSeries.X) := by
  rw [psiAt, LaurentPolynomial.eval₂_toLaurent]
  rfl

private theorem coeff_of_toLaurent_eq {R : LaurentPolynomial ℂ} {n : ℕ} {f : ℂ[X]}
    (h : toLaurent f = R * LaurentPolynomial.T n) (k : ℤ) :
    (toLaurent f).coeff k = R.coeff (k - n) := by
  rw [h, LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg]

private theorem coeff_toLaurent_nat (f : ℂ[X]) (k : ℕ) :
    (toLaurent f).coeff (k : ℤ) = f.coeff k := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ k

private theorem coeff_toLaurent_neg (f : ℂ[X]) {k : ℤ} (hk : k < 0) :
    (toLaurent f).coeff k = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨m, rfl⟩
  simp only [Nat.castEmbedding_apply] at hk
  omega

-- The nonzero roots of a polynomial representative of a Laurent polynomial.
private theorem card_nonzero_roots {R : LaurentPolynomial ℂ} (hR : R ≠ 0) {n : ℕ} {f : ℂ[X]}
    (h : toLaurent f = R * LaurentPolynomial.T n) :
    ((f.roots.filter (· ≠ 0)).card : ℤ) = highExp R - lowExp R := by
  classical
  have hne : R.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    apply hR
    ext m
    simp [h0]
  have hL : lowExp R = R.coeff.support.min' hne := by simp [lowExp, hne]
  have hH : highExp R = R.coeff.support.max' hne := by simp [highExp, hne]
  have hcL : R.coeff (lowExp R) ≠ 0 := by
    rw [hL]; exact Finsupp.mem_support_iff.mp (Finset.min'_mem _ _)
  have hcH : R.coeff (highExp R) ≠ 0 := by
    rw [hH]; exact Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
  have hzero : ∀ m, m < lowExp R ∨ highExp R < m → R.coeff m = 0 := by
    intro m hm
    by_contra hc
    have hmem : m ∈ R.coeff.support := Finsupp.mem_support_iff.mpr hc
    rcases hm with hm | hm
    · exact absurd (hL ▸ Finset.min'_le _ _ hmem) (not_le.mpr hm)
    · exact absurd (hH ▸ Finset.le_max' _ _ hmem) (not_le.mpr hm)
  have hcoeff : ∀ k : ℕ, f.coeff k = R.coeff ((k : ℤ) - n) := fun k ↦ by
    rw [← coeff_toLaurent_nat, coeff_of_toLaurent_eq h]
  have hLn : 0 ≤ lowExp R + n := by
    by_contra hlt
    push Not at hlt
    have := coeff_of_toLaurent_eq h (lowExp R + n)
    rw [coeff_toLaurent_neg f hlt, add_sub_cancel_right] at this
    exact hcL this.symm
  have hf0 : f ≠ 0 := by
    intro h0
    have := hcoeff (lowExp R + n).toNat
    rw [h0, coeff_zero, Int.toNat_of_nonneg hLn, add_sub_cancel_right] at this
    exact hcL this.symm
  have hdeg : (f.natDegree : ℤ) = highExp R + n := by
    have hHn : 0 ≤ highExp R + n := by
      have : lowExp R ≤ highExp R := by rw [hL, hH]; exact Finset.min'_le_max' _ hne
      linarith
    have h1 : f.natDegree = (highExp R + n).toNat := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro k hk
        rw [hcoeff]
        apply hzero
        right
        have : ((highExp R + n).toNat : ℤ) < k := by exact_mod_cast hk
        rw [Int.toNat_of_nonneg hHn] at this
        linarith
      · rw [hcoeff, Int.toNat_of_nonneg hHn, add_sub_cancel_right]
        exact hcH
    rw [h1, Int.toNat_of_nonneg hHn]
  have htr : (f.natTrailingDegree : ℤ) = lowExp R + n := by
    have h1 : f.natTrailingDegree = (lowExp R + n).toNat := by
      apply le_antisymm
      · apply natTrailingDegree_le_of_ne_zero
        rw [hcoeff, Int.toNat_of_nonneg hLn, add_sub_cancel_right]
        exact hcL
      · apply le_natTrailingDegree hf0
        intro k hk
        rw [hcoeff]
        apply hzero
        left
        have : (k : ℤ) < ((lowExp R + n).toNat : ℤ) := by exact_mod_cast hk
        rw [Int.toNat_of_nonneg hLn] at this
        linarith
    rw [h1, Int.toNat_of_nonneg hLn]
  have hcard : Multiset.card f.roots = f.natDegree :=
    splits_iff_card_roots.mp (IsAlgClosed.splits f)
  have hsplit := Multiset.filter_add_not (fun c : ℂ ↦ c ≠ 0) f.roots
  have hzeroc : (f.roots.filter fun c ↦ ¬ c ≠ 0).card = f.natTrailingDegree := by
    simp only [ne_eq, not_not]
    rw [Multiset.filter_eq', Multiset.card_replicate, count_roots,
      rootMultiplicity_eq_natTrailingDegree']
  have := congrArg Multiset.card hsplit
  rw [Multiset.card_add, hzeroc, hcard] at this
  have h' : ((f.roots.filter (· ≠ 0)).card : ℤ) + f.natTrailingDegree = f.natDegree := by
    exact_mod_cast this
  linarith

end Counting

-- **Counting the common zeros.**
private theorem card_zeroSet_eq_width (hA : A.Nonempty) (hB : B.Nonempty) (hAe : UniqueEnds A hA)
    (hBe : UniqueEnds B hB) (a : A → ℂ) (b : B → ℂ) (ha : ∀ u, a u ≠ 0) (hb : ∀ v, b v ≠ 0)
    (hgood : GoodZeros A B a b) (hres : res A B hA hB a b ≠ 0) :
    (zeroSet A B a b).Finite ∧ ((zeroSet A B a b).ncard : ℤ) =
      highExp (res A B hA hB a b) - lowExp (res A B hA hB a b) := by
  classical
  obtain ⟨n, f, hf⟩ := LaurentPolynomial.exists_T_pow (res A B hA hB a b)
  have hT : IsUnit (LaurentPolynomial.T (n : ℤ) : LaurentPolynomial ℂ) :=
    LaurentPolynomial.isUnit_T _
  have hf0 : f ≠ 0 := by
    rintro rfl
    have h0 : res A B hA hB a b * LaurentPolynomial.T (n : ℤ) = 0 := by rw [← hf, map_zero]
    exact hres ((mul_eq_zero.mp h0).resolve_right hT.ne_zero)
  have hmult : ∀ x : ℂˣ, (zfiber A B a b x).Finite ∧
      rootMultiplicity (x : ℂ) f = (zfiber A B a b x).ncard := by
    intro x
    obtain ⟨hfin, hord⟩ := order_psiAt_res hA hB hAe hBe a b ha hb hgood x
    refine ⟨hfin, ?_⟩
    have h1 : psiAt x (toLaurent f) =
        psiAt x (res A B hA hB a b) * psiAt x (LaurentPolynomial.T (n : ℤ)) := by
      rw [hf, map_mul]
    have h2 := order_eval₂_shift f hf0 (x : ℂ)
    rw [← psiAt_toLaurent, h1, PowerSeries.order_mul, hord,
      PowerSeries.order_zero_of_isUnit (hT.map (psiAt x)), add_zero] at h2
    exact_mod_cast h2.symm
  set X0 : Set ℂˣ := {x | (x : ℂ) ∈ f.roots}
  have hX0 : X0.Finite :=
    (f.roots.toFinset.finite_toSet).preimage Units.val_injective.injOn |>.subset (by
      intro x hx
      exact Multiset.mem_toFinset.mpr hx)
  have hsub : zeroSet A B a b ⊆ ⋃ x ∈ X0, {x} ×ˢ zfiber A B a b x := by
    rintro ⟨x, y⟩ hz
    have hy : y ∈ zfiber A B a b x := hz
    have hpos : 0 < (zfiber A B a b x).ncard := (Set.ncard_pos (hmult x).1).mpr ⟨y, hy⟩
    have hroot : (x : ℂ) ∈ f.roots := by
      rw [mem_roots hf0, ← rootMultiplicity_pos hf0, (hmult x).2]
      exact hpos
    exact Set.mem_biUnion hroot (by simp [hy])
  have hfin : (zeroSet A B a b).Finite :=
    (hX0.biUnion fun x _ ↦ (Set.finite_singleton x).prod (hmult x).1).subset hsub
  refine ⟨hfin, ?_⟩
  have hsum : (zeroSet A B a b).ncard = ∑ x ∈ hX0.toFinset, (zfiber A B a b x).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (t := hX0.toFinset) (fun p hp ↦ by
        have := hsub (hfin.mem_toFinset.mp hp)
        simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff] at this
        obtain ⟨x, hx, h1, -⟩ := this
        rw [h1]
        exact hX0.mem_toFinset.mpr hx)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Set.ncard_eq_toFinset_card _ (hmult x).1]
    have : hfin.toFinset.filter (fun p ↦ p.1 = x) =
        (hmult x).1.toFinset.map ⟨fun y ↦ (x, y), fun y y' h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨x', y⟩
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_map]
      constructor
      · rintro ⟨hz, rfl⟩
        exact ⟨y, hz, rfl⟩
      · rintro ⟨y', hy', h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨hy', rfl⟩
    rw [this, Finset.card_map]
  have hsum2 : ∑ x ∈ hX0.toFinset, (zfiber A B a b x).ncard =
      Multiset.card (f.roots.filter (· ≠ 0)) := by
    rw [← Multiset.toFinset_sum_count_eq (f.roots.filter (· ≠ 0))]
    refine Finset.sum_nbij' (fun x ↦ (x : ℂ)) (fun c ↦ if h : c = 0 then 1 else Units.mk0 c h)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Set.Finite.mem_toFinset, Multiset.mem_toFinset,
        Multiset.mem_filter] at hx ⊢
      exact ⟨hx, x.ne_zero⟩
    · intro c hc
      simp only [Multiset.mem_toFinset, Multiset.mem_filter] at hc
      simp only [Set.Finite.mem_toFinset, hc.2, dite_false]
      simpa [X0] using hc.1
    · intro x _
      simp [x.ne_zero]
    · intro c hc
      simp only [Multiset.mem_toFinset, Multiset.mem_filter] at hc
      simp [hc.2]
    · intro x _
      rw [Multiset.count_filter_of_pos (p := fun c : ℂ ↦ c ≠ 0) x.ne_zero, count_roots, (hmult x).2]
  rw [hsum, hsum2]
  exact card_nonzero_roots hres hf

/-- **Number of common zeros and the resultant.** Let `A` and `B` be nonempty supports with unique
ends that are not degenerate. For generic coefficients, the two sparse Laurent polynomials have
finitely many common zeros in the torus `(ℂ^*)²`, and their number is the highest exponent minus the
lowest exponent of their resultant in `y`. -/
theorem generic_card_eq_width (A B : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAe : UniqueEnds A hA) (hBe : UniqueEnds B hB) (hnd : ¬ Degenerate A B) :
    IsGeneric A B (fun a b ↦ (zeroSet A B a b).Finite ∧
      ((zeroSet A B a b).ncard : ℤ) =
        highExp (res A B hA hB a b) - lowExp (res A B hA hB a b)) := by
  classical
  have two : ∀ (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty), UniqueEnds S hS →
      (∃ u ∈ S, ∃ u' ∈ S, u ≠ u') → ∃ u ∈ S, ∃ u' ∈ S, u 1 ≠ u' 1 := by
    intro S hS hSe ⟨u, hu, u', hu', hne⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw, hw1⟩ := exists_mem_hi hS
    have hfilt : S.filter (fun x ↦ x 1 = hi S hS) = S := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      rw [← hw1]
      exact hcon x hx w hw
    have hcard := hSe.1
    rw [hfilt] at hcard
    have : 2 ≤ S.card := by
      calc 2 = ({u, u'} : Finset (Fin 2 → ℤ)).card := (Finset.card_pair hne).symm
        _ ≤ S.card := Finset.card_le_card (by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hu
          · rw [Finset.mem_singleton.mp hx]
            exact hu')
    omega
  have hnd' : ∃ u ∈ A, ∃ u' ∈ A, ∃ v ∈ B, ∃ v' ∈ B,
      (u 0 - u' 0) * (v 1 - v' 1) - (u 1 - u' 1) * (v 0 - v' 0) ≠ 0 := by
    by_contra h
    push Not at h
    exact hnd h
  obtain ⟨u, hu, u', hu', v, hv, v', hv', hdet⟩ := hnd'
  have hA2 : ∃ u ∈ A, ∃ u' ∈ A, u 1 ≠ u' 1 := two A hA hAe ⟨u, hu, u', hu', by
    rintro rfl
    simp at hdet⟩
  have hB2 : ∃ v ∈ B, ∃ v' ∈ B, v 1 ≠ v' 1 := two B hB hBe ⟨v, hv, v', hv', by
    rintro rfl
    simp at hdet⟩
  have G0 := generic_coeffs_ne_zero A B
  refine ((G0.and (generic_goodZeros hnd hA2 hB2)).and (generic_res_low A B hA hB)).mono ?_
  rintro a b ⟨⟨⟨ha, hb⟩, hgood⟩, hres, -⟩
  exact card_zeroSet_eq_width hA hB hAe hBe a b ha hb hgood hres

end MathlibExt.AlgebraicGeometry.Bernstein
