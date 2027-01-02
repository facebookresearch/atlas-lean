/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.RepresentationCount
import Mathlib.Data.Nat.Squarefree

/-!
# Dirichlet coefficients of the principal Epstein series

Each positive integer factors uniquely as a square times a squarefree integer. Convolving the
indicator of squares with the absolute Möbius function therefore gives the zeta function's
coefficients, so allowing imprimitive vectors recovers the full quadratic divisor sum.
-/

namespace MetaMathlibExt.StarkHeegner

open ArithmeticFunction

private def squares : ArithmeticFunction ℤ :=
  ⟨fun n ↦ if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩

private theorem squares_mul (f : ArithmeticFunction ℤ) {n : ℕ} (hn : n ≠ 0) :
    (squares * f) n = ∑ g ∈ n.divisors with g ^ 2 ∣ n, f (n / g ^ 2) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ squares a * f b)]
  calc
    _ = ∑ a ∈ n.divisors with IsSquare a, f (n / a) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j hj
      have hj0 := (Nat.pos_of_mem_divisors hj).ne'
      simp [squares, hj0, ite_mul]
    _ = _ := by
      symm
      apply Finset.sum_bij (fun g _ ↦ g ^ 2)
      · intro g hg
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hg).2, hn⟩, ?_⟩
        exact (isSquare_iff_exists_sq _).mpr ⟨g, rfl⟩
      · intro x hx y hy he
        exact Nat.pow_left_injective (by decide : 2 ≠ 0) he
      · intro b hb
        obtain ⟨hbd, hbs⟩ := Finset.mem_filter.mp hb
        obtain ⟨g, rfl⟩ := (isSquare_iff_exists_sq _).mp hbs
        have hg := Nat.dvd_of_mem_divisors hbd
        exact ⟨g, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨(dvd_pow_self g (by decide : 2 ≠ 0)).trans hg, hn⟩, hg⟩, rfl⟩
      · intro g hg
        rfl

private theorem square_scale_unique {a b g j : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hg : g ≠ 0) (hj : j ≠ 0) (he : g ^ 2 * a = j ^ 2 * b) : g = j := by
  apply Nat.eq_of_factorization_eq hg hj
  intro p
  have h := congrArg (fun z : ℕ ↦ z.factorization p) he
  simp only [Nat.factorization_mul (pow_ne_zero _ hg) ha.ne_zero,
    Nat.factorization_mul (pow_ne_zero _ hj) hb.ne_zero, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h
  have hA := ha.natFactorization_le_one p
  have hB := hb.natFactorization_le_one p
  omega

private theorem square_squarefree : squares * AbsMoebiusKronecker.absMoebius =
    (ArithmeticFunction.zeta : ArithmeticFunction ℤ) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [squares_mul _ hn, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
    ite_eq_right hn, Nat.cast_one]
  obtain ⟨a, g, ha, hg, he, hsf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hn)
  have hd : g ^ 2 ∣ n := ⟨a, he.symm⟩
  have hdiv : n / g ^ 2 = a := Nat.div_eq_of_eq_mul_left (pow_pos hg 2)
    (by rw [mul_comm]; exact he.symm)
  rw [Finset.sum_eq_single g, hdiv]
  · exact abs_moebius_eq_one_of_squarefree hsf
  · intro j hj hjg
    have hjd := (Finset.mem_filter.mp hj).2
    have hjp := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hj).1
    change |moebius (n / j ^ 2)| = 0
    apply abs_eq_zero.mpr
    apply moebius_eq_zero_of_not_squarefree
    intro hsj
    exact hjg (square_scale_unique hsj hsf hjp.ne' hg.ne' ((Nat.mul_div_cancel' hjd).trans he.symm))
  · intro h
    exact (h (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(dvd_pow_self g (by decide : 2 ≠ 0)).trans hd, hn⟩, hd⟩)).elim

/-- **Representation identity for a single ideal class.** For $n>0$ and fundamental
$D=1-4c<-4$ of class number one, the number of integral pairs representing $n$ by
$x^2+xy+cy^2$ is exactly $2\sum_{m\mid n}\chi_D(m)$, including imprimitive vectors.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§2, Lemma 17.2)][openmaths2026classnumbersi]. -/
public theorem principal_count_eq_divisor_sum {c n : ℕ} (hn : 0 < n) (hc : 1 < c)
    (hf : IsFundamentalDiscriminant (1 - 4 * (c : ℤ)))
    (hone : gaussClassNumber (1 - 4 * (c : ℤ)) = 1) :
    (Nat.card {z : ℤ × ℤ // z.1 ^ 2 + z.1 * z.2 + c * z.2 ^ 2 = n} : ℤ) =
      2 * ∑ m ∈ n.divisors, kroneckerSym (1 - 4 * (c : ℤ)) m := by
  rw [principal_representation_count hn hc hf hone, ← squares_mul _ hn.ne']
  congr 1
  rw [AbsMoebiusKronecker.nu, ← mul_assoc, square_squarefree, coe_zeta_mul_apply]
  apply Finset.sum_congr rfl
  intro j hj
  simp [toArithmeticFunction, (Nat.pos_of_mem_divisors hj).ne']

end MetaMathlibExt.StarkHeegner
