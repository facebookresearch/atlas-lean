/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime

/-!
# Three fibers of the explicit modular equation of level two

`ModularPolynomialData` records a polynomial and its analytic relation with the modular
function. Here we specialize the integral coefficient formula supplied by the source; we do
not construct new modular polynomial data or formalize the analytic identification.

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 20, Example 20.8.
-/

namespace ModularPolynomial

/-- **Specializations of the explicit level-two modular equation.** Let $R$ be a commutative ring
and let $F(u,v)$ be
$u^3+v^3-u^2v^2+1488(u^2v+uv^2)-162000(u^2+v^2)+40773375uv+8748000000(u+v)-157464000000000$. For
every $z\in R$, $F(z,z)=-(z-1728)(z-8000)(z+3375)^2$, $F(0,z)=(z-54000)^3$, and
$F(1728,z)=(z-1728)(z-287496)^2$. These include polynomial identities by taking $z$ to be an
indeterminate; integers are interpreted by the canonical map to $R$.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 20](https://math.mit.edu/classes/18.783/2025/LectureNotes20.pdf), Fall 2025, Example 20.8, p. 3, for the explicit equation. All three factorizations are derived here. -/
public theorem phi_two_diagonal_and_cm_fibers {R : Type*} [CommRing R] (z : R) :
    let F := fun u v : R => u ^ 3 + v ^ 3 - u ^ 2 * v ^ 2 + 1488 * (u ^ 2 * v + u * v ^ 2) -
      162000 * (u ^ 2 + v ^ 2) + 40773375 * u * v + 8748000000 * (u + v) - 157464000000000
    F z z = -(z - 1728) * (z - 8000) * (z + 3375) ^ 2 ∧
      F 0 z = (z - 54000) ^ 3 ∧ F 1728 z = (z - 1728) * (z - 287496) ^ 2 := by
  dsimp only; exact ⟨by ring, by ring, by ring⟩

/-- **Primes where diagonal roots of the level-two modular equation coincide.** For a prime $p$, the
residues $1728,8000,-3375$ in $\mathbb F_p$ are not all distinct if and only if
$p\in\{2,3,5,7,13\}$. More precisely, the three possible pairwise coincidences have prime sets
$\{2,7\}$, $\{3,7\}$ and $\{5,7,13\}$ for the pairs $(1728,8000)$, $(1728,-3375)$ and $(8000,-3375)$
respectively.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 20](https://math.mit.edu/classes/18.783/2025/LectureNotes20.pdf), Fall 2025, Example 20.8, p. 3. The exceptional characteristics are derived here by factoring the differences of the diagonal roots. -/
public theorem phi_two_diagonal_collisions (p : ℕ) (hp : p.Prime) :
    ((1728 : ZMod p) = 8000 ↔ p = 2 ∨ p = 7) ∧
    ((1728 : ZMod p) = -3375 ↔ p = 3 ∨ p = 7) ∧
    ((8000 : ZMod p) = -3375 ↔ p = 5 ∨ p = 7 ∨ p = 13) := by
  have aux (a b : ℤ) (n : ℕ) (h : b-a = n) : (a : ZMod p) = (b : ZMod p) ↔ p ∣ n := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, h]; exact_mod_cast Iff.rfl
  have h₁ := aux 1728 8000 (2^7*7^2) (by decide)
  have h₂ := aux (-3375) 1728 (3^6*7) (by decide)
  have h₃ := aux (-3375) 8000 (5^3*7*13) (by decide)
  have hq (q : ℕ) (hq : q.Prime) : p ∣ q ↔ p = q := Nat.prime_dvd_prime_iff_eq hp hq
  simp only [hp.dvd_mul, hp.prime.dvd_pow_iff_dvd (by decide : 7 ≠ 0),
    hp.prime.dvd_pow_iff_dvd (by decide : 2 ≠ 0), hp.prime.dvd_pow_iff_dvd (by decide : 6 ≠ 0),
    hp.prime.dvd_pow_iff_dvd (by decide : 3 ≠ 0), hq 2 Nat.prime_two, hq 3 Nat.prime_three,
    hq 5 (by decide), hq 7 (by decide), hq 13 (by decide), or_assoc] at h₁ h₂ h₃
  exact ⟨by simpa using h₁,by simpa [eq_comm (a := (1728 : ZMod p))] using h₂,
    by simpa [eq_comm (a := (8000 : ZMod p))] using h₃⟩

end ModularPolynomial
