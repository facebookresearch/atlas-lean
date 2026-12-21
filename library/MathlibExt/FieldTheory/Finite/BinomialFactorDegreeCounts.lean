/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.FieldTheory.Separable

/-!
# Distinct irreducible factors of a binomial over a finite field

Among the irreducible factors of $X^M-1$, those whose degree divides $d$ occur exactly once in
$X^{\gcd(M,q^d-1)}-1$. Grouping the degrees gives the root count over the degree-$d$ extension;
Möbius inversion isolates each exact degree without a squarefreeness assumption on $X^M-1$.
-/

namespace Polynomial.BinomialFactorCount

open UniqueFactorizationMonoid

variable {K : Type*} [Field K]

private noncomputable abbrev bin (K : Type*) [Field K] (M : ℕ) : K[X] := X ^ M - 1
private theorem bin_ne {M : ℕ} (hM : 0 < M) : bin K M ≠ 0 := by
  simpa only [map_one] using X_pow_sub_C_ne_zero (R := K) hM 1

private abbrev Factor (K : Type*) [Field K] (M e : ℕ) :=
  {f : K[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = e ∧ f ∣ bin K M}

private theorem divides_cut [Finite K] {M d : ℕ} (hM : 0 < M) (hd : 0 < d) {f : K[X]}
    (hf : Irreducible f) :
    f ∣ bin K (M.gcd (Nat.card K ^ d - 1)) ↔ f ∣ bin K M ∧ f.natDegree ∣ d := by
  let _ : Fact (Irreducible f) := ⟨hf⟩
  let z := AdjoinRoot.root f
  let Q := Nat.card K ^ d
  have hQ : 1 < Q := Nat.one_lt_pow hd.ne' Finite.one_lt_card
  have hb (s : ℕ) : f ∣ bin K s ↔ orderOf z ∣ s := by
    rw [orderOf_dvd_iff_pow_eq_one, ← AdjoinRoot.mk_eq_zero]
    simp only [bin, map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero]; rfl
  rw [hb, hb, Nat.dvd_gcd_iff]
  apply and_congr_right; intro h
  have hz : z ≠ 0 := by
    intro h0; have hu := orderOf_dvd_iff_pow_eq_one.mp h; rw [h0, zero_pow hM.ne'] at hu
    exact zero_ne_one hu
  rw [hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, ← AdjoinRoot.mk_eq_zero,
    map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero, orderOf_dvd_iff_pow_eq_one]
  change z ^ (Q - 1) = 1 ↔ z ^ Q = z
  have he : z ^ Q = z ^ (Q - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel hQ.le]
  rw [he]; exact (mul_eq_right₀ hz).symm

private theorem divisor_sum (K : Type*) [Field K] [Finite K] {M d : ℕ} (hM : 0 < M) (hd : 0 < d) :
    ∑ e ∈ d.divisors, e * Nat.card (Factor K M e) = M.gcd (Nat.card K ^ d - 1) := by
  classical
  let q := Nat.card K
  let g := M.gcd (q ^ d - 1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hM
  have hq : 1 < q ^ d := Nat.one_lt_pow hd.ne' Finite.one_lt_card
  have hcast : (g : K) ≠ 0 := by
    obtain ⟨v, hv⟩ := Nat.gcd_dvd_right M (q ^ d - 1)
    have h := congrArg (Nat.cast : ℕ → K) hv
    have hzero : (q : K) = 0 := by
      let _ := Fintype.ofFinite K; rw [show q = Fintype.card K from Nat.card_eq_fintype_card]
      exact Nat.cast_card_eq_zero K
    rw [Nat.cast_sub hq.le, Nat.cast_pow, hzero, zero_pow hd.ne', Nat.cast_one, Nat.cast_mul] at h
    intro hn; change ((M.gcd (q ^ d - 1) : ℕ) : K) = 0 at hn; rw [hn, zero_mul] at h
    simp at h
  let L := normalizedFactors (bin K g)
  have hnod : L.Nodup := (squarefree_iff_nodup_normalizedFactors (bin_ne hg)).mp
    (X_pow_sub_one_separable_iff.mpr hcast).squarefree
  let S : Finset K[X] := ⟨L, hnod⟩
  have mem (f : K[X]) : f ∈ S ↔ Irreducible f ∧ f.Monic ∧ f ∣ bin K g :=
    Polynomial.mem_normalizedFactors_iff (bin_ne hg)
  have he (f : K[X]) (hf : f ∈ S) :=
    (divides_cut hM hd ((mem f).mp hf).1).mp ((mem f).mp hf).2.2
  have htotal : ∑ f ∈ S, f.natDegree = g := by
    change (L.map natDegree).sum = g
    rw [sum_natDegree_normalizedFactors]
    simpa only [map_one] using natDegree_X_pow_sub_C (R := K) (n := g) 1
  refine Eq.trans ?_ htotal
  rw [← Finset.sum_fiberwise_of_maps_to (g := natDegree) (t := d.divisors)
    (fun f hf => Nat.mem_divisors.mpr ⟨(he f hf).2, hd.ne'⟩)]
  apply Finset.sum_congr rfl; intro e hed
  let F := S.filter (fun f => f.natDegree = e)
  have eqv : Factor K M e ≃ F := Equiv.subtypeEquivRight fun f => by
    change _ ↔ f ∈ S.filter _; rw [Finset.mem_filter, mem]
    constructor
    · rintro ⟨hm, hi, hdeg, hx⟩; exact ⟨⟨hi, hm, (divides_cut hM hd hi).mpr
        ⟨hx, hdeg ▸ (Nat.dvd_of_mem_divisors hed)⟩⟩, hdeg⟩
    · rintro ⟨⟨hi, hm, hx⟩, hdeg⟩; exact ⟨hm, hi, hdeg, ((divides_cut hM hd hi).mp hx).1⟩
  rw [Nat.card_congr eqv, Nat.card_eq_finsetCard, Nat.mul_comm]
  calc
    F.card * e = ∑ _f ∈ F, e := by simp
    _ = _ := Finset.sum_congr rfl fun f hf => (Finset.mem_filter.mp hf).2.symm

end Polynomial.BinomialFactorCount

namespace Polynomial

open BinomialFactorCount

/-- **Irreducible binomial factors with degree dividing a given integer.** Let $I_e$ denote the
number of distinct monic irreducible divisors of $X^M-1$ of degree $e$ over a field of order $q$.
For positive $M,d$, the sum of $e I_e$ over $e\mid d$ equals $\gcd(M,q^d-1)$, even if the
characteristic divides $M$.

Source: D. S. Kim, *A family of sequences with large size and good correlation property arising
from $M$-ary Sidelnikov sequences of period $q^d-1$*,
[arXiv:1009.1225v1 (2010)](https://arxiv.org/pdf/1009.1225v1#page=3), Proposition 2, p. 3. Kim
identifies the factors for the norm-one exponent $(q^d-1)/(q-1)$ with Frobenius orbits. The
divisor-sum identity for arbitrary positive exponents is derived here. -/
public theorem sum_degrees_irreducible_factors_X_pow_sub_one (K : Type*) [Field K] [Finite K]
    {M d : ℕ} (hM : 0 < M) (hd : 0 < d) :
    (∑ e ∈ d.divisors, e * Nat.card {f : K[X] // f.Monic ∧ Irreducible f ∧
      f.natDegree = e ∧ f ∣ X ^ M - 1}) = M.gcd (Nat.card K ^ d - 1) := divisor_sum K hM hd

/-- **Number of distinct irreducible factors of a given degree in a binomial.** Let $I_e$
count the distinct monic irreducible factors of degree $e$ in $X^M-1$ over a finite field of
order $q$. For positive $M,e$,

$$e I_e=\sum_{d\mid e}\mu(e/d)\gcd(M,q^d-1).$$

Repeated factors are counted once, including when the characteristic divides $M$.

Source: D. S. Kim, *A family of sequences with large size and good correlation property arising
from $M$-ary Sidelnikov sequences of period $q^d-1$*,
[arXiv:1009.1225v1 (2010)](https://arxiv.org/pdf/1009.1225v1#page=4), Proposition 2, p. 3, and
Theorem 6, (14), pp. 4–5. Kim counts the factors for the norm-one exponent $(q^d-1)/(q-1)$
by grouping by degree and multiplicative order. The degree-wise Möbius formula is derived here. -/
public theorem natCard_irreducible_factors_X_pow_sub_one_degree (K : Type*) [Field K] [Finite K]
    {M e : ℕ} (hM : 0 < M) (he : 0 < e) :
    (e : ℤ) * Nat.card {f : K[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = e ∧
      f ∣ X ^ M - 1} = ∑ d ∈ e.divisors,
      ArithmeticFunction.moebius (e / d) * (M.gcd (Nat.card K ^ d - 1) : ℤ) := by
  let F (d : ℕ) := (d : ℤ) * Nat.card (Factor K M d)
  let G (d : ℕ) := (M.gcd (Nat.card K ^ d - 1) : ℤ)
  have hs (d : ℕ) (hd : 0 < d) : ∑ k ∈ d.divisors, F k = G d := by
    dsimp [F, G]; exact_mod_cast divisor_sum K hM hd
  have h := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hs e he
  simp only [Int.cast_id] at h
  exact h.symm.trans
    (Nat.sum_divisorsAntidiagonal' (fun a b => ArithmeticFunction.moebius a * G b))

end Polynomial
