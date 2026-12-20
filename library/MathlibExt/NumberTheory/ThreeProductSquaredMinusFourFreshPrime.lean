/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Linarith

/-! # A fresh prime eleven modulo twelve in an explicit quadratic value -/

namespace MetaMathlibExt

private lemma residues {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (sq : IsSquare (3 : ZMod q)) :
    q % 12 = 1 ∨ q % 12 = 11 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have odd := hq.mod_two_eq_one_iff_ne_two.mpr (show q≠2 by omega)
  have q3 : q%3≠0 := by
    intro H; have E := (hq.dvd_iff_eq (by decide : 3≠1)).mp (Nat.dvd_of_mod_eq_zero H); omega
  have nz : (3:ZMod q)≠0 := by
    intro H; have D := (ZMod.natCast_eq_zero_iff 3 q).mp H
    have := Nat.le_of_dvd (by decide) D; omega
  have J : legendreSym q 3=1 :=
    (legendreSym.eq_one_iff q (by simpa using nz)).mpr (by simpa using sq)
  have R := legendreSym.quadratic_reciprocity' (p:=3) (q:=q) (by decide) (by omega)
  simp only [Nat.reduceDiv,Nat.cast_ofNat,one_mul,← ZMod.χ₄_eq_neg_one_pow odd] at R
  rw [J,ZMod.χ₄_nat_eq_if_mod_four,legendreSym.mod 3 (q:ℤ)] at R
  norm_num only [Nat.cast_ofNat] at R
  have H : (q:ℤ)%3=1 ∨ (q:ℤ)%3=2 := by omega
  rcases H with A|A <;> rw [A] at R <;> norm_num at R <;> split_ifs at R <;> omega

/-- **An explicit quadratic value supplies a fresh prime eleven modulo twelve.**
For a nonempty finite set of primes congruent to $11$ modulo $12$, form their product $P$.
All prime factors of $3P^2-4$ are $1$ or $11$ modulo $12$, and some factor in the latter
class lies outside the original set.

Source: K. Conrad, [*Square patterns and infinitely many primes*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/squaresandinfmanyprimes.pdf),
proof of Theorem 3.12, p. 5. -/
public theorem three_product_squared_minus_four_fresh_prime (S : Finset ℕ) (ne : S.Nonempty)
    (hS : ∀ p ∈ S, p.Prime ∧ p % 12 = 11) : let P := ∏ p ∈ S, p; let N := 3 * P ^ 2 - 4
    (∀ q : ℕ, q.Prime → q ∣ N → q % 12 = 1 ∨ q % 12 = 11) ∧
      ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q % 12 = 11 ∧ q ∉ S := by
  let P := ∏ p ∈ S, p; let N := 3*P^2-4
  have pos : 0<P := Finset.prod_pos (fun p hp ↦ (hS p hp).1.pos)
  obtain ⟨s,hs⟩ := ne
  have dvd (p : ℕ) (hp : p∈S) : p∣P := Finset.dvd_prod_of_mem id hp
  have bound := Nat.le_of_dvd pos (dvd s hs); have sm := (hS s hs).2
  have L : 11≤P := by omega
  have E : N+4=3*P^2 := Nat.sub_add_cancel (by nlinarith : 4≤3*P^2)
  have Q : P^2 ≡ 1 [MOD 12] := by
    have B : ∀ p ∈ S, p^2 ≡ 1 [MOD 12] := fun p hp ↦
      ((show p ≡ 11 [MOD 12] from (hS p hp).2).pow 2).trans (by decide)
    have H := Finset.prod_induction id (fun n : ℕ ↦ n^2 ≡ 1 [MOD 12])
      (fun a b A B ↦ by simpa only [mul_pow,mul_one] using A.mul B) (by decide) B
    exact H
  have rN : N%12=11 := by change P^2%12=1 at Q; omega
  have all (q : ℕ) (prime : q.Prime) (d : q∣N) : q%12=1 ∨ q%12=11 := by
    have q5 : 5≤q := by
      by_contra! H; have B := prime.two_le
      interval_cases q <;> omega
    let _ : Fact q.Prime := ⟨prime⟩
    have zero := (ZMod.natCast_eq_zero_iff N q).mpr d
    have F := congrArg (fun a : ℕ ↦ (a:ZMod q)) E; push_cast at F; rw [zero,zero_add] at F
    have pn : (P:ZMod q)≠0 := by
      intro Z; rw [Z] at F; norm_num at F
      have D := (ZMod.natCast_eq_zero_iff 4 q).mp F; have := Nat.le_of_dvd (by decide) D; omega
    apply residues prime q5; refine ⟨2/(P:ZMod q),?_⟩; field_simp; linear_combination -F
  refine ⟨all,?_⟩
  have no : ∀ p : ℕ, p∈S → ¬p∣N := by
    intro p hp D
    have V : p∣3*P^2 := dvd_mul_of_dvd_right (dvd_pow (dvd p hp) (by decide : 2≠0)) _
    rw [← E] at V; have B := (Nat.dvd_add_right D).mp V
    have C := Nat.le_of_dvd (by decide) B; have R := (hS p hp).2; omega
  by_contra! bad
  have prod1 (l : List ℕ) (H : ∀ x∈l, x ≡ 1 [MOD 12]) : l.prod ≡ 1 [MOD 12] := by
    induction l with
    | nil => rfl
    | cons a l ih => simpa using (H a (by simp)).mul (ih (fun x hx ↦ H x (by simp [hx])))
  have A := prod1 N.primeFactorsList (by
    intro q M; obtain ⟨p,d⟩ := (Nat.mem_primeFactorsList (by omega : N≠0)).mp M
    rcases all q p d with R|R
    · exact R
    · exact False.elim (no q (bad q p d R) d))
  rw [Nat.prod_primeFactorsList (by omega)] at A; change N%12=1 at A; omega

end MetaMathlibExt
