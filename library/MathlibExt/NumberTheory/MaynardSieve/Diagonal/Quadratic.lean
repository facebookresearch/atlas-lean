/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Arith
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Basic
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Tactic

/-!
# A generic diagonalisation of Maynard's quadratic forms

The common combinatorial core of the proofs of Lemmas 5.1 and 5.2 of Maynard's paper on small
gaps between primes. A pair `(d, e)` of `k`-tuples is expanded with
one auxiliary variable `t(i, j)` for every pair of indices: on the diagonal `t(i, i)` runs over
common divisors of `dᵢ, eᵢ` with weight `h` (`h = φ` for `S₁`, `h = g` for `S₂`); off the
diagonal `t(i, j)` runs over common divisors of `dᵢ, eⱼ` with weight `μ`, which detects
`(dᵢ, eⱼ) = 1`. This writes the quadratic form as `∑_t w(t) Z(R(t)) Z(C(t))`, where `R(t)` and
`C(t)` are the row and column lcms of `t` (`sum_sum_mul_prod_sum_divisors_gcd`); in Maynard's
notation `t(i, i) = uᵢ` and `t(i, j) = s_{i,j}`.

When `Z(r) = Y(r) ∏ μ(rᵢ) / h(rᵢ)` for a supported family `Y`, the diagonal `t` give
`∑_u Y(u)² / ∏ h(uᵢ)` and the others contribute at most
`k² Y_max² T^{k - |I|} σ_D σ^{k²}` (`abs_sum_quadratic_sub_le`), where `I` is a set of indices
on which `Y` is supported at `1`.

## References

* [J. Maynard, *Small gaps between primes* (Lemmas 5.1 and 5.2)][maynard2015smallgaps]
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset

variable {k M W : ℕ}

/-- The weight of the auxiliary variable `t(i, j) = x`: `h(x)` on the diagonal, `μ(x)` off
it.

Source: derived here, after the weights `φ(uᵢ)` of (5.6), `g(uᵢ)` of (5.22) and `μ(s_{i,j})` in
[J. Maynard, *Small gaps between primes* (proofs of Lemmas 5.1 and 5.2)][maynard2015smallgaps]. -/
noncomputable def pairWeight (h : ℕ → ℝ) (p : Fin k × Fin k) (x : ℕ) : ℝ :=
  if p.1 = p.2 then h x else ((ArithmeticFunction.moebius x : ℤ) : ℝ)

/-- The row lcm `R(t)ᵢ = lcm_j t(i, j)`.

Source: derived here; for Maynard's variables (`t(i, i) = uᵢ`, `t(i, j) = s_{i,j}`), which he
restricts to be pairwise coprime, it is his `aᵢ = uᵢ ∏_{j ≠ i} s_{i,j}` of
[J. Maynard, *Small gaps between primes* (Section 5, (5.10))][maynard2015smallgaps]. -/
def rowLcm (t : Fin k × Fin k → ℕ) (i : Fin k) : ℕ :=
  univ.lcm fun j => t (i, j)

/-- The column lcm `C(t)ⱼ = lcm_i t(i, j)`.

Source: derived here; for Maynard's variables (`t(i, i) = uᵢ`, `t(i, j) = s_{i,j}`), which he
restricts to be pairwise coprime, it is his `bⱼ = uⱼ ∏_{i ≠ j} s_{i,j}` of
[J. Maynard, *Small gaps between primes* (Section 5, (5.10))][maynard2015smallgaps]. -/
def colLcm (t : Fin k × Fin k → ℕ) (j : Fin k) : ℕ :=
  univ.lcm fun i => t (i, j)

/-- The box of matrices `t : Fin k × Fin k → ℕ` with entries in `[1, M]`.

Source: derived here. -/
def pairBox (k M : ℕ) : Finset (Fin k × Fin k → ℕ) :=
  Fintype.piFinset fun _ => Icc 1 M

/-- Membership in the matrix box: every entry lies in `[1, M]`. -/
private theorem mem_pairBox {t : Fin k × Fin k → ℕ} : t ∈ pairBox k M ↔ ∀ p, 1 ≤ t p ∧ t p ≤ M := by
  simp [pairBox, Fintype.mem_piFinset]

/-- Each entry of a row divides the row lcm. -/
private theorem dvd_rowLcm (t : Fin k × Fin k → ℕ) (i j : Fin k) : t (i, j) ∣ rowLcm t i :=
  Finset.dvd_lcm (mem_univ j)

/-- Each entry of a column divides the column lcm. -/
private theorem dvd_colLcm (t : Fin k × Fin k → ℕ) (i j : Fin k) : t (i, j) ∣ colLcm t j :=
  Finset.dvd_lcm (mem_univ i)

/-- Expansion of a quadratic form in pairs of tuples over the auxiliary matrix `t`: for
`B ⊆ sieveBox k M`, any `a` and any weights `w`,
`∑_{d, e ∈ B} a_d a_e ∏_{(i,j)} ∑_{x ∣ (dᵢ, eⱼ)} w_{ij}(x) =
 ∑_{t ∈ pairBox k M} (∏ w_{ij}(t_{ij})) (∑_{d ∈ B, R(t)ᵢ ∣ dᵢ ∀ i} a_d)
 (∑_{e ∈ B, C(t)ⱼ ∣ eⱼ ∀ j} a_e)`, with `R = rowLcm` and `C = colLcm`.

Source: derived here; it generalises the expansion (5.4)–(5.6) and the exchange of summations
leading to (5.10), and their analogues (5.21)–(5.24) for Lemma 5.2, in
[J. Maynard, *Small gaps between primes* (Section 5)][maynard2015smallgaps]. -/
theorem sum_sum_mul_prod_sum_divisors_gcd (B : Finset (Fin k → ℕ)) (hB : B ⊆ sieveBox k M)
    (a : (Fin k → ℕ) → ℝ) (w : Fin k × Fin k → ℕ → ℝ) :
    ∑ d ∈ B, ∑ e ∈ B, a d * a e * ∏ p, ∑ x ∈ (Nat.gcd (d p.1) (e p.2)).divisors, w p x =
      ∑ t ∈ pairBox k M, (∏ p, w p (t p)) * (∑ d ∈ B with ∀ i, rowLcm t i ∣ d i, a d) *
        (∑ e ∈ B with ∀ j, colLcm t j ∣ e j, a e) := by
  classical
  have key : ∀ d ∈ B, ∀ e ∈ B, ∏ p, ∑ x ∈ (Nat.gcd (d p.1) (e p.2)).divisors, w p x =
      ∑ t ∈ pairBox k M, if (∀ i, rowLcm t i ∣ d i) ∧ (∀ j, colLcm t j ∣ e j) then
        ∏ p, w p (t p) else 0 := by
    intro d hd e he
    have hd' := mem_sieveBox.1 (hB hd)
    have he' := mem_sieveBox.1 (hB he)
    rw [prod_univ_sum, ← sum_filter]
    congr 1
    ext t
    simp only [Fintype.mem_piFinset, Nat.mem_divisors, Nat.dvd_gcd_iff, mem_filter, mem_pairBox,
      rowLcm, colLcm, Finset.lcm_dvd_iff, mem_univ, true_implies]
    constructor
    · intro ht
      refine ⟨fun p => ⟨Nat.pos_of_dvd_of_pos (ht p).1.1 (hd' p.1).1,
        (Nat.le_of_dvd (hd' p.1).1 (ht p).1.1).trans (hd' p.1).2⟩,
        fun i j => (ht (i, j)).1.1, fun j i => (ht (i, j)).1.2⟩
    · rintro ⟨-, h1, h2⟩ p
      refine ⟨⟨h1 p.1 p.2, h2 p.2 p.1⟩, ?_⟩
      exact Nat.gcd_ne_zero_left (by have := (hd' p.1).1; omega)
  calc ∑ d ∈ B, ∑ e ∈ B, a d * a e * ∏ p, ∑ x ∈ (Nat.gcd (d p.1) (e p.2)).divisors, w p x
      = ∑ d ∈ B, ∑ e ∈ B, ∑ t ∈ pairBox k M, (∏ p, w p (t p)) *
          (if ∀ i, rowLcm t i ∣ d i then a d else 0) *
          (if ∀ j, colLcm t j ∣ e j then a e else 0) := by
        refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
        rw [key d hd e he, mul_sum]
        refine sum_congr rfl fun t _ => ?_
        split_ifs <;> simp_all; ring
    _ = ∑ t ∈ pairBox k M, ∑ d ∈ B, ∑ e ∈ B, (∏ p, w p (t p)) *
          (if ∀ i, rowLcm t i ∣ d i then a d else 0) *
          (if ∀ j, colLcm t j ∣ e j then a e else 0) := by
        exact (sum_congr rfl fun d _ => sum_comm).trans sum_comm
    _ = _ := by
        refine sum_congr rfl fun t _ => ?_
        rw [sum_filter, sum_filter, mul_assoc, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        ring

/-- A function multiplicative over coprime pairs is multiplicative over pairwise coprime
finite products of nonzero factors (Mathlib's `ArithmeticFunction.IsMultiplicative.map_prod`
applied to `f` with its value at `0` replaced by `0`). -/
private theorem map_prod_of_coprime_mul {ι : Type*} (f : ℕ → ℝ) (h1 : f 1 = 1)
    (hmul : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b) (s : Finset ι) (t : ι → ℕ)
    (ht : ∀ i, t i ≠ 0) (hs : (s : Set ι).Pairwise (Function.onFun Nat.Coprime t)) :
    f (∏ i ∈ s, t i) = ∏ i ∈ s, f (t i) := by
  let F : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else f n, by simp⟩
  have hF : F.IsMultiplicative := by
    refine ⟨by simp [F, h1], fun {m n} hmn => ?_⟩
    rcases eq_or_ne m 0 with rfl | hm
    · simp [F]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    simp [F, hm, hn, hmul m n hmn]
  simpa [F, ht, Finset.prod_eq_zero_iff] using hF.map_prod t s hs

/-- The row lcm of a matrix that is `1` off the diagonal is its diagonal. -/
private theorem rowLcm_of_offDiag_one {t : Fin k × Fin k → ℕ} (ht : ∀ p : Fin k × Fin k, p.1 ≠ p.2 →
    t p = 1) (i : Fin k) : rowLcm t i = t (i, i) := by
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun j _ => ?_) (dvd_rowLcm t i i)
  by_cases hij : i = j
  · rw [hij]
  · rw [ht (i, j) hij]; exact one_dvd _

/-- The column lcm of a matrix that is `1` off the diagonal is its diagonal. -/
private theorem colLcm_of_offDiag_one {t : Fin k × Fin k → ℕ} (ht : ∀ p : Fin k × Fin k, p.1 ≠ p.2 →
    t p = 1) (j : Fin k) : colLcm t j = t (j, j) := by
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun i _ => ?_) (dvd_colLcm t j j)
  by_cases hij : i = j
  · rw [hij]
  · rw [ht (i, j) hij]; exact one_dvd _

/-- The factors bounding one term of the off-diagonal part, for a distinguished off-diagonal
position `ab` where the entry is not `1`. -/
private noncomputable def errFactor (h : ℕ → ℝ) (W D : ℕ) (I : Finset (Fin k))
    (ab p : Fin k × Fin k)
    (x : ℕ) : ℝ :=
  if p = ab then
    (if 2 ≤ x ∧ ∀ q ∈ x.primeFactors, D < q then
      ((ArithmeticFunction.moebius x : ℤ) : ℝ) ^ 2 / h x ^ 2 else 0)
  else if p.1 = p.2 then
    (if p.1 ∈ I then (if x = 1 then 1 else 0)
      else if Nat.Coprime x W then ((ArithmeticFunction.moebius x : ℤ) : ℝ) ^ 2 / h x else 0)
  else ((ArithmeticFunction.moebius x : ℤ) : ℝ) ^ 2 / h x ^ 2

/-- The factors `errFactor` are nonnegative when `h` is. -/
private theorem errFactor_nonneg {h : ℕ → ℝ} (hh0 : ∀ n, 0 ≤ h n) (D : ℕ) (I : Finset (Fin k))
    (ab p : Fin k × Fin k) (x : ℕ) : 0 ≤ errFactor h W D I ab p x := by
  unfold errFactor
  have := hh0 x
  split_ifs <;> positivity

section Generic

variable {D : ℕ} {h : ℕ → ℝ} {Y Z : (Fin k → ℕ) → ℝ} {I : Finset (Fin k)} {Ymax : ℝ}

/-- One off-diagonal term of the expanded quadratic form is bounded by a product of
one-variable factors. -/
private theorem abs_quadratic_term_le (hh0 : ∀ n, 0 ≤ h n) (hh1 : h 1 = 1)
    (hhmul : ∀ a b, Nat.Coprime a b → h (a * b) = h a * h b)
    (hhpos : ∀ n, n ≠ 0 → Nat.Coprime n W → 0 < h n)
    (hD : ∀ p, p.Prime → p ≤ D → p ∣ W)
    (hYsupp : ∀ r, Y r ≠ 0 → r ∈ sieveBox k M ∧ Squarefree (∏ i, r i) ∧
      Nat.Coprime (∏ i, r i) W ∧ ∀ i ∈ I, r i = 1)
    (hZ : ∀ r, Z r = Y r * ∏ i, ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / h (r i))
    (hYmax : ∀ r, |Y r| ≤ Ymax)
    {t : Fin k × Fin k → ℕ} (ht : t ∈ pairBox k M) {ab : Fin k × Fin k} (hab : ab.1 ≠ ab.2)
    (htab : t ab ≠ 1) :
    |(∏ p, pairWeight h p (t p)) * Z (rowLcm t) * Z (colLcm t)| ≤
      Ymax ^ 2 * ∏ p, errFactor h W D I ab p (t p) := by
  have hYmax0 : 0 ≤ Ymax := (abs_nonneg _).trans (hYmax 0)
  by_cases hz : (∏ p, pairWeight h p (t p)) * Z (rowLcm t) * Z (colLcm t) = 0
  · rw [hz, abs_zero]
    exact mul_nonneg (sq_nonneg _) (prod_nonneg fun p _ => errFactor_nonneg hh0 D I ab p _)
  have hZR : Z (rowLcm t) ≠ 0 := fun h0 => hz (by rw [h0]; ring)
  have hZC : Z (colLcm t) ≠ 0 := fun h0 => hz (by rw [h0]; ring)
  have hYR : Y (rowLcm t) ≠ 0 := fun h0 => hZR (by rw [hZ, h0, zero_mul])
  have hYC : Y (colLcm t) ≠ 0 := fun h0 => hZC (by rw [hZ, h0, zero_mul])
  obtain ⟨-, hRsq, hRcop, hRI⟩ := hYsupp _ hYR
  obtain ⟨-, hCsq, hCcop, -⟩ := hYsupp _ hYC
  have ht1 : ∀ p, 1 ≤ t p := fun p => (mem_pairBox.1 ht p).1
  have ht0 : ∀ p, t p ≠ 0 := fun p => by have := ht1 p; omega
  have hsq : ∀ p : Fin k × Fin k, Squarefree (t p) := fun p =>
    (squarefree_of_squarefree_prod hRsq p.1).squarefree_of_dvd (dvd_rowLcm t p.1 p.2)
  have hcop : ∀ p : Fin k × Fin k, Nat.Coprime (t p) W := fun p =>
    (Nat.coprime_fintype_prod_left_iff.mp hRcop p.1).coprime_dvd_left (dvd_rowLcm t p.1 p.2)
  have hpos : ∀ p, 0 < h (t p) := fun p => hhpos _ (ht0 p) (hcop p)
  have hrow : ∀ i, ((univ : Finset (Fin k)) : Set (Fin k)).Pairwise
      (Function.onFun Nat.Coprime fun j => t (i, j)) := fun i j _ j' _ hjj' =>
    ((coprime_apply_of_squarefree_prod hCsq hjj').coprime_dvd_left
      (dvd_colLcm t i j)).coprime_dvd_right (dvd_colLcm t i j')
  have hcol : ∀ j, ((univ : Finset (Fin k)) : Set (Fin k)).Pairwise
      (Function.onFun Nat.Coprime fun i => t (i, j)) := fun j i _ i' _ hii' =>
    ((coprime_apply_of_squarefree_prod hRsq hii').coprime_dvd_left
      (dvd_rowLcm t i j)).coprime_dvd_right (dvd_rowLcm t i' j)
  have hhR : ∀ i, h (rowLcm t i) = ∏ j, h (t (i, j)) := fun i => by
    rw [rowLcm, Finset.lcm_eq_prod (hrow i)]
    exact map_prod_of_coprime_mul h hh1 hhmul _ _ (fun j => ht0 (i, j)) (hrow i)
  have hhC : ∀ j, h (colLcm t j) = ∏ i, h (t (i, j)) := fun j => by
    rw [colLcm, Finset.lcm_eq_prod (hcol j)]
    exact map_prod_of_coprime_mul h hh1 hhmul _ _ (fun i => ht0 (i, j)) (hcol j)
  -- bound for `|Z|`
  have hZbound : ∀ r : Fin k → ℕ, (∀ i, 0 < h (r i)) →
      |Z r| ≤ Ymax * ∏ i, (h (r i))⁻¹ := fun r hr => by
    rw [hZ, abs_mul, abs_prod]
    refine mul_le_mul (hYmax r) (prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_)
      (prod_nonneg fun _ _ => abs_nonneg _) hYmax0
    rw [abs_div, abs_of_pos (hr i), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 (hr i).le)
      (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
  have hRpos : ∀ i, 0 < h (rowLcm t i) := fun i => by rw [hhR]; exact prod_pos fun j _ => hpos _
  have hCpos : ∀ j, 0 < h (colLcm t j) := fun j => by rw [hhC]; exact prod_pos fun i _ => hpos _
  have hRI' : ∀ i ∈ I, t (i, i) = 1 := fun i hi =>
    Nat.dvd_one.1 (hRI i hi ▸ dvd_rowLcm t i i)
  rw [abs_mul, abs_mul, abs_prod]
  calc (∏ p, |pairWeight h p (t p)|) * |Z (rowLcm t)| * |Z (colLcm t)|
      ≤ (∏ p, |pairWeight h p (t p)|) * (Ymax * ∏ i, (h (rowLcm t i))⁻¹) *
          (Ymax * ∏ j, (h (colLcm t j))⁻¹) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hZbound _ hRpos)
          (prod_nonneg fun _ _ => abs_nonneg _)) (hZbound _ hCpos) (abs_nonneg _) ?_
        exact mul_nonneg (prod_nonneg fun _ _ => abs_nonneg _)
          (mul_nonneg hYmax0 (prod_nonneg fun i _ => (inv_pos.2 (hRpos i)).le))
    _ = Ymax ^ 2 * ∏ p, (|pairWeight h p (t p)| * (h (t p))⁻¹ * (h (t p))⁻¹) := by
        have e1 : ∏ i, (h (rowLcm t i))⁻¹ = ∏ p, (h (t p))⁻¹ := by
          simp_rw [hhR, prod_inv_distrib]; rw [Fintype.prod_prod_type]
        have e2 : ∏ j, (h (colLcm t j))⁻¹ = ∏ p, (h (t p))⁻¹ := by
          simp_rw [hhC, prod_inv_distrib]; rw [Fintype.prod_prod_type, prod_comm]
        rw [e1, e2, prod_mul_distrib, prod_mul_distrib]
        ring
    _ ≤ Ymax ^ 2 * ∏ p, errFactor h W D I ab p (t p) := by
        refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun p _ => ?_) fun p _ => ?_)
          (sq_nonneg _)
        · have := (inv_pos.2 (hpos p)).le
          positivity
        have hp := hpos p
        unfold errFactor pairWeight
        by_cases hpab : p = ab
        · have hab' : p.1 ≠ p.2 := hpab ▸ hab
          have htab' : t p ≠ 1 := hpab ▸ htab
          have hx2 : 2 ≤ t p := by have := ht1 p; omega
          have hprimes : ∀ q ∈ (t p).primeFactors, D < q := fun q hq => by
            by_contra hle
            have hqW := hD q (Nat.prime_of_mem_primeFactors hq) (by omega)
            exact (Nat.prime_of_mem_primeFactors hq).one_lt.ne'
              (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left
                (Nat.dvd_of_mem_primeFactors hq) (hcop p)) hqW)
          rw [ite_eq_left hpab, ite_eq_left (And.intro hx2 hprimes), ite_eq_right hab',
            ← Int.cast_abs, ArithmeticFunction.abs_moebius, ← ArithmeticFunction.moebius_sq,
            Int.cast_pow]
          field_simp
          rfl
        · rw [ite_eq_right hpab]
          by_cases hdiag : p.1 = p.2
          · rw [ite_eq_left hdiag, ite_eq_left hdiag]
            by_cases hI : p.1 ∈ I
            · have h1 : t p = 1 := by
                have := hRI' p.1 hI
                rwa [show p = (p.1, p.1) from Prod.ext rfl hdiag.symm]
              rw [ite_eq_left hI, ite_eq_left h1, h1, hh1]
              simp
            · rw [ite_eq_right hI, ite_eq_left (hcop p),
                (by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hsq p) :
                  ((ArithmeticFunction.moebius _ : ℤ) : ℝ) ^ 2 = 1),
                abs_of_pos hp]
              field_simp
              rfl
          · rw [ite_eq_right hdiag, ite_eq_right hdiag, ← Int.cast_abs,
              ArithmeticFunction.abs_moebius, ← ArithmeticFunction.moebius_sq, Int.cast_pow]
            field_simp
            rfl

/-- Counting bound: a product over `Fin k × Fin k` of nonnegative factors which are at most `A`
on the diagonal outside `I`, at most `B` at one off-diagonal position `ab` and at most `S ≥ 1`
elsewhere, is at most `A^{k - |I|} B S^{k²}`. -/
private theorem prod_le_of_offDiag_bounds (I : Finset (Fin k)) (c : Fin k × Fin k → ℝ)
    {ab : Fin k × Fin k} (hab : ab.1 ≠ ab.2) {A B S : ℝ} (hc0 : ∀ p, 0 ≤ c p)
    (hA : ∀ i ∉ I, c (i, i) ≤ A) (hB : c ab ≤ B)
    (hS : ∀ p, p ≠ ab → (p.1 = p.2 → p.1 ∈ I) → c p ≤ S) (hS1 : 1 ≤ S) :
    ∏ p, c p ≤ A ^ (k - I.card) * B * S ^ (k ^ 2) := by
  classical
  set P1 : Finset (Fin k × Fin k) := Iᶜ.image fun i => (i, i) with hP1
  have hP1card : P1.card = k - I.card := by
    rw [hP1, card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h),
      card_compl, Fintype.card_fin]
  have hab1 : ab ∉ P1 := by
    rw [hP1, mem_image]
    rintro ⟨i, -, hi⟩
    exact hab (by rw [← hi])
  have h1 : ∏ p ∈ P1, c p ≤ A ^ (k - I.card) := by
    rw [← hP1card, ← prod_const]
    refine prod_le_prod₀ (fun p _ => hc0 p) fun p hp => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
    exact hA i (mem_compl.1 hi)
  have hab2 : ab ∈ univ \ P1 := mem_sdiff.2 ⟨mem_univ _, hab1⟩
  have h2 : ∏ p ∈ univ \ P1, c p ≤ B * S ^ (k ^ 2) := by
    rw [← mul_prod_erase _ _ hab2]
    refine mul_le_mul hB ?_ (prod_nonneg fun p _ => hc0 p) ((hc0 ab).trans hB)
    calc ∏ p ∈ (univ \ P1).erase ab, c p ≤ ∏ p ∈ (univ \ P1).erase ab, S := by
          refine prod_le_prod₀ (fun p _ => hc0 p) fun p hp => hS p (ne_of_mem_erase hp)
            fun hd => ?_
          by_contra hI
          have : p ∈ P1 := by
            rw [hP1, mem_image]
            exact ⟨p.1, mem_compl.2 hI, Prod.ext rfl hd⟩
          exact (mem_sdiff.1 (mem_of_mem_erase hp)).2 this
      _ = S ^ ((univ \ P1).erase ab).card := prod_const _
      _ ≤ S ^ (k ^ 2) := by
          refine pow_le_pow_right₀ hS1 ?_
          calc ((univ \ P1).erase ab).card ≤ (univ : Finset (Fin k × Fin k)).card :=
                card_le_card (subset_univ _)
            _ = k ^ 2 := by rw [card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  rw [← prod_sdiff (subset_univ P1)]
  calc (∏ p ∈ univ \ P1, c p) * ∏ p ∈ P1, c p ≤ (B * S ^ (k ^ 2)) * A ^ (k - I.card) :=
        mul_le_mul h2 h1 (prod_nonneg fun p _ => hc0 p)
          ((prod_nonneg fun p _ => hc0 p).trans h2)
    _ = A ^ (k - I.card) * B * S ^ (k ^ 2) := by ring

/-- Generic diagonalisation (the combinatorial core of Maynard's Lemmas 5.1 and 5.2). Let `h`
be nonnegative with `h(1) = 1`, multiplicative over coprime pairs and positive on nonzero integers
coprime to `W`; let `Y(r) ≠ 0` only for `r ∈ sieveBox k M` with `∏ rᵢ` squarefree and coprime
to `W` and with `rᵢ = 1` for `i ∈ I`, and let `|Y| ≤ Y_max`; let `Z(r) = Y(r) ∏ μ(rᵢ) / h(rᵢ)`;
and let every prime `p ≤ D` divide `W`. Then
`|∑_{t ∈ pairBox k M} w(t) Z(R(t)) Z(C(t)) - ∑_{u ∈ sieveBox k M} Y(u)² / ∏ h(uᵢ)|
 ≤ k² Y_max² T^{k-|I|} σ_D σ^{k²}`,
where `w(t) = ∏_{(i,j)} pairWeight h (i, j) (t(i, j))`, `R = rowLcm`, `C = colLcm`,
`T = ∑_{1 ≤ x ≤ M, (x, W) = 1} μ(x)²/h(x)`, `σ = ∑_{1 ≤ s ≤ M} μ(s)²/h(s)²` and
`σ_D = ∑_{2 ≤ s ≤ M, p ∣ s ⇒ p > D} μ(s)²/h(s)²`.

Source: [J. Maynard, *Small gaps between primes* (proofs of Lemma 5.1, (5.10)–(5.13), and
Lemma 5.2, (5.24)–(5.26))][maynard2015smallgaps], with `D` in the role of `D₀`; the explicit bound
is derived here. -/
theorem abs_sum_quadratic_sub_le (hh0 : ∀ n, 0 ≤ h n) (hh1 : h 1 = 1)
    (hhmul : ∀ a b, Nat.Coprime a b → h (a * b) = h a * h b)
    (hhpos : ∀ n, n ≠ 0 → Nat.Coprime n W → 0 < h n)
    (hD : ∀ p, p.Prime → p ≤ D → p ∣ W)
    (hYsupp : ∀ r, Y r ≠ 0 → r ∈ sieveBox k M ∧ Squarefree (∏ i, r i) ∧
      Nat.Coprime (∏ i, r i) W ∧ ∀ i ∈ I, r i = 1)
    (hZ : ∀ r, Z r = Y r * ∏ i, ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / h (r i))
    (hYmax : ∀ r, |Y r| ≤ Ymax) :
    |∑ t ∈ pairBox k M, (∏ p, pairWeight h p (t p)) * Z (rowLcm t) * Z (colLcm t) -
        ∑ u ∈ sieveBox k M, Y u ^ 2 / ∏ i, h (u i)| ≤
      (k : ℝ) ^ 2 * Ymax ^ 2 *
        (∑ x ∈ Icc 1 M with Nat.Coprime x W,
          ((ArithmeticFunction.moebius x : ℤ) : ℝ) ^ 2 / h x) ^ (k - I.card) *
        (∑ s ∈ Icc 2 M with ∀ q ∈ s.primeFactors, D < q,
          ((ArithmeticFunction.moebius s : ℤ) : ℝ) ^ 2 / h s ^ 2) *
        (∑ s ∈ Icc 1 M, ((ArithmeticFunction.moebius s : ℤ) : ℝ) ^ 2 / h s ^ 2) ^ (k ^ 2) := by
  classical
  set term : (Fin k × Fin k → ℕ) → ℝ :=
    fun t => (∏ p, pairWeight h p (t p)) * Z (rowLcm t) * Z (colLcm t) with hterm
  set T := ∑ x ∈ Icc 1 M with Nat.Coprime x W, ((ArithmeticFunction.moebius x : ℤ) : ℝ) ^ 2 / h x
  set σD := ∑ s ∈ Icc 2 M with ∀ q ∈ s.primeFactors, D < q,
    ((ArithmeticFunction.moebius s : ℤ) : ℝ) ^ 2 / h s ^ 2
  set σ := ∑ s ∈ Icc 1 M, ((ArithmeticFunction.moebius s : ℤ) : ℝ) ^ 2 / h s ^ 2
  have hYmax0 : 0 ≤ Ymax := (abs_nonneg _).trans (hYmax 0)
  have hT0 : 0 ≤ T := sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hh0 x)
  have hσD0 : 0 ≤ σD := sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hσ0 : 0 ≤ σ := sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  set diagP : (Fin k × Fin k → ℕ) → Prop := fun t => ∀ p : Fin k × Fin k, p.1 ≠ p.2 → t p = 1
  -- main term
  have hmain : ∑ t ∈ pairBox k M with diagP t, term t =
      ∑ u ∈ sieveBox k M, Y u ^ 2 / ∏ i, h (u i) := by
    refine sum_nbij' (fun t i => t (i, i)) (fun u p => if p.1 = p.2 then u p.1 else 1)
      ?_ ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_filter, mem_pairBox] at ht
      exact mem_sieveBox.2 fun i => ht.1 (i, i)
    · intro u hu
      have hu' := mem_sieveBox.1 hu
      rw [mem_filter, mem_pairBox]
      refine ⟨fun p => ?_, fun p hp => by simp [hp]⟩
      by_cases hp : p.1 = p.2
      · simp only [hp, ↓reduceIte]; exact hu' p.2
      · simp only [hp, ↓reduceIte]
        exact ⟨le_rfl, (hu' p.1).1.trans (hu' p.1).2⟩
    · intro t ht
      rw [mem_filter] at ht
      funext p
      by_cases hp : p.1 = p.2
      · obtain ⟨a, b⟩ := p
        simp only at hp
        subst hp
        simp
      · simp only [hp, ↓reduceIte]; exact (ht.2 p hp).symm
    · intro u _
      funext i
      simp
    · intro t ht
      rw [mem_filter] at ht
      set u : Fin k → ℕ := fun i => t (i, i) with hu
      have hR : rowLcm t = u := funext fun i => rowLcm_of_offDiag_one ht.2 i
      have hC : colLcm t = u := funext fun j => colLcm_of_offDiag_one ht.2 j
      have hW : ∏ p, pairWeight h p (t p) = ∏ i, h (u i) := by
        rw [Fintype.prod_prod_type]
        refine prod_congr rfl fun i _ => ?_
        rw [prod_eq_single i]
        · simp [pairWeight, hu]
        · intro j _ hji
          rw [pairWeight, ite_eq_right (Ne.symm hji), ht.2 (i, j) (Ne.symm hji)]
          simp
        · simp
      simp only [hterm, hR, hC, hW]
      by_cases hYu : Y u = 0
      · rw [hZ, hYu]; ring
      obtain ⟨hubox, husq, hucop, -⟩ := hYsupp u hYu
      have hpos : ∀ i, 0 < h (u i) := fun i =>
        hhpos _ (by have := (mem_sieveBox.1 hubox i).1; omega)
          (Nat.coprime_fintype_prod_left_iff.mp hucop i)
      rw [hZ]
      have : (∏ i, h (u i)) * (∏ i, ((ArithmeticFunction.moebius (u i) : ℤ) : ℝ) / h (u i)) ^ 2 =
          (∏ i, h (u i))⁻¹ := by
        rw [← prod_pow, ← prod_mul_distrib, ← prod_inv_distrib]
        refine prod_congr rfl fun i _ => ?_
        have := (hpos i).ne'
        have hμ := congrArg (Int.cast : ℤ → ℝ) (ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (squarefree_of_squarefree_prod husq i))
        push_cast at hμ
        rw [div_pow, hμ]
        field_simp
      calc (∏ i, h (u i)) * (Y u * ∏ i, ((ArithmeticFunction.moebius (u i) : ℤ) : ℝ) / h (u i)) *
            (Y u * ∏ i, ((ArithmeticFunction.moebius (u i) : ℤ) : ℝ) / h (u i))
          = Y u ^ 2 * ((∏ i, h (u i)) *
              (∏ i, ((ArithmeticFunction.moebius (u i) : ℤ) : ℝ) / h (u i)) ^ 2) := by ring
        _ = Y u ^ 2 / ∏ i, h (u i) := by rw [this, div_eq_mul_inv]
  -- the off-diagonal part
  set offD : Finset (Fin k × Fin k) := univ.filter fun p => p.1 ≠ p.2 with hoffD
  have herr : |∑ t ∈ pairBox k M with ¬ diagP t, term t| ≤
      ∑ ab ∈ offD, Ymax ^ 2 * ∏ p, ∑ x ∈ Icc 1 M, errFactor h W D I ab p x := by
    have hnn : ∀ (ab : Fin k × Fin k) (t : Fin k × Fin k → ℕ),
        0 ≤ Ymax ^ 2 * ∏ p, errFactor h W D I ab p (t p) := fun ab t =>
      mul_nonneg (sq_nonneg _) (prod_nonneg fun p _ => errFactor_nonneg hh0 D I ab p _)
    calc |∑ t ∈ pairBox k M with ¬ diagP t, term t|
        ≤ ∑ t ∈ pairBox k M with ¬ diagP t, |term t| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ pairBox k M with ¬ diagP t,
            ∑ ab ∈ offD, Ymax ^ 2 * ∏ p, errFactor h W D I ab p (t p) := by
          refine sum_le_sum fun t ht => ?_
          rw [mem_filter] at ht
          obtain ⟨p0, hp0⟩ : ∃ p0 : Fin k × Fin k, p0.1 ≠ p0.2 ∧ t p0 ≠ 1 := by
            by_contra hcon
            push Not at hcon
            exact ht.2 hcon
          refine (abs_quadratic_term_le hh0 hh1 hhmul hhpos hD hYsupp hZ hYmax ht.1 hp0.1
            hp0.2).trans ?_
          exact single_le_sum (f := fun ab => Ymax ^ 2 * ∏ p, errFactor h W D I ab p (t p))
            (fun ab _ => hnn ab t) (mem_filter.2 ⟨mem_univ _, hp0.1⟩)
      _ ≤ ∑ t ∈ pairBox k M, ∑ ab ∈ offD, Ymax ^ 2 * ∏ p, errFactor h W D I ab p (t p) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun t _ _ => sum_nonneg fun ab _ => hnn ab t
      _ = ∑ ab ∈ offD, Ymax ^ 2 * ∏ p, ∑ x ∈ Icc 1 M, errFactor h W D I ab p x := by
          rw [sum_comm]
          refine sum_congr rfl fun ab _ => ?_
          rw [← mul_sum, pairBox, ← prod_univ_sum]
  -- each off-diagonal position
  have hcount : ∀ ab ∈ offD, ∏ p, ∑ x ∈ Icc 1 M, errFactor h W D I ab p x ≤
      T ^ (k - I.card) * σD * σ ^ (k ^ 2) := by
    intro ab hab
    have hab' : ab.1 ≠ ab.2 := (mem_filter.1 hab).2
    rcases Nat.eq_zero_or_pos M with hM | hM
    · rw [prod_eq_zero (mem_univ ab) (by simp [hM])]
      positivity
    have hσ1 : 1 ≤ σ := by
      have := single_le_sum (f := fun s => ((ArithmeticFunction.moebius s : ℤ) : ℝ) ^ 2 / h s ^ 2)
        (fun s _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
        (mem_Icc.2 ⟨le_rfl, hM⟩ : 1 ∈ Icc 1 M)
      simpa [hh1] using this
    refine prod_le_of_offDiag_bounds I _ hab' (fun p => sum_nonneg fun x _ =>
      errFactor_nonneg hh0 D I ab p x) ?_ ?_ ?_ hσ1
    · intro i hi
      have hne : (i, i) ≠ ab := fun h => hab' (by rw [← h])
      simp only [errFactor, hne, hi, ↓reduceIte]
      rw [← sum_filter]
    · simp only [errFactor, ↓reduceIte]
      rw [← sum_filter]
      apply le_of_eq
      congr 1
      ext s
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨-, h2⟩, h3, h4⟩; exact ⟨⟨h3, h2⟩, h4⟩
      · rintro ⟨⟨h3, h2⟩, h4⟩; exact ⟨⟨by omega, h2⟩, h3, h4⟩
    · intro p hpab hpI
      simp only [errFactor, hpab, ↓reduceIte]
      by_cases hd : p.1 = p.2
      · have hI := hpI hd
        rw [hd] at hI
        simp only [hd, ↓reduceIte, hI]
        rw [sum_ite_eq']
        split_ifs <;> linarith
      · simp only [hd, ↓reduceIte]
        exact le_rfl
  -- assemble
  rw [← sum_filter_add_sum_filter_not (pairBox k M) diagP, hmain, add_sub_cancel_left]
  calc |∑ t ∈ pairBox k M with ¬ diagP t, term t|
      ≤ ∑ ab ∈ offD, Ymax ^ 2 * ∏ p, ∑ x ∈ Icc 1 M, errFactor h W D I ab p x := herr
    _ ≤ ∑ ab ∈ offD, Ymax ^ 2 * (T ^ (k - I.card) * σD * σ ^ (k ^ 2)) :=
        sum_le_sum fun ab hab => mul_le_mul_of_nonneg_left (hcount ab hab) (sq_nonneg _)
    _ = offD.card * (Ymax ^ 2 * (T ^ (k - I.card) * σD * σ ^ (k ^ 2))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) ^ 2 * (Ymax ^ 2 * (T ^ (k - I.card) * σD * σ ^ (k ^ 2))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : offD.card ≤ k ^ 2 := by
          calc offD.card ≤ (univ : Finset (Fin k × Fin k)).card := card_le_card (filter_subset _ _)
            _ = k ^ 2 := by rw [card_univ, Fintype.card_prod, Fintype.card_fin, sq]
        exact_mod_cast this
    _ = _ := by ring

end Generic

/-- Evaluation of the weight product for a pair of tuples: if `∑_{x ∣ (dᵢ, eᵢ)} h(x) = Gᵢ` for
every `i`, then `∏_{(i,j)} ∑_{x ∣ (dᵢ, eⱼ)} w_{ij}(x) = (∏ Gᵢ) · [(dᵢ, eⱼ) = 1 for all i ≠ j]`,
where `w_{ij} = pairWeight h (i, j)`.

Source: derived here; off the diagonal it is the detection of `(dᵢ, eⱼ) = 1` by
`∑_{s ∣ dᵢ, eⱼ} μ(s)` before (5.6) in
[J. Maynard, *Small gaps between primes* (Section 5)][maynard2015smallgaps]. -/
theorem prod_sum_divisors_gcd_pairWeight (h : ℕ → ℝ) (d e : Fin k → ℕ) (G : Fin k → ℝ)
    (hG : ∀ i, ∑ x ∈ (Nat.gcd (d i) (e i)).divisors, h x = G i) :
    ∏ p : Fin k × Fin k, ∑ x ∈ (Nat.gcd (d p.1) (e p.2)).divisors, pairWeight h p x =
      (∏ i, G i) * if ∀ i j, i ≠ j → Nat.Coprime (d i) (e j) then 1 else 0 := by
  have hoff : ∀ i j, i ≠ j → ∑ x ∈ (Nat.gcd (d i) (e j)).divisors, pairWeight h (i, j) x =
      if Nat.gcd (d i) (e j) = 1 then 1 else 0 := fun i j hij => by
    simp only [pairWeight, hij, ↓reduceIte]
    have hμ := congrArg (fun f : ArithmeticFunction ℝ => f (Nat.gcd (d i) (e j)))
      (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
    simp only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.intCoe_apply,
      ArithmeticFunction.one_apply] at hμ
    exact hμ
  rw [Fintype.prod_prod_type]
  by_cases hc : ∀ i j, i ≠ j → Nat.Coprime (d i) (e j)
  · rw [ite_eq_left hc, mul_one]
    refine prod_congr rfl fun i _ => ?_
    rw [← mul_prod_erase _ _ (mem_univ i), prod_eq_one fun j hj => ?_, mul_one]
    · simp only [pairWeight, ↓reduceIte]; exact hG i
    · have hij : i ≠ j := (ne_of_mem_erase hj).symm
      rw [hoff i j hij, ite_eq_left (hc i j hij)]
  · rw [ite_eq_right hc, mul_zero]
    push Not at hc
    obtain ⟨i, j, hij, hcop⟩ := hc
    refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) ?_)
    rw [hoff i j hij, ite_eq_right hcop]

end MathlibExt.NumberTheory.MaynardSieve
