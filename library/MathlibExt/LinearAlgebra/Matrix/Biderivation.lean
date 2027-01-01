/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
import MathlibExt.Algebra.Ring.LeibnizBracket

/-!
# Brackets obeying the Leibniz rule on a full matrix algebra

Let $M$ be the ring of square matrices, indexed by a finite type $\iota$ with at least two
elements, over a commutative ring $R$. Every map $B : M \times M \to M$ that obeys the Leibniz rule
in each argument is $B(x, y) = \lambda\,(xy - yx)$ for a unique $\lambda \in R$, and conversely.
No additivity hypothesis on $B$ is needed; the classification implies additivity in each argument.
For complex $n \times n$ matrices with $n \ge 2$ these maps are the biderivations.

## Main results

* `existsUnique_smul_commutator_of_leibniz`: the classification.
* `smul_commutator_leibniz`: conversely, $\lambda\,(xy - yx)$ obeys both rules, in any algebra.
* `leibniz_iff_existsUnique_smul_commutator`: the case of complex $n \times n$ matrices and
  bilinear $B$, for $n \ge 2$.
* `antisymm_of_leibniz`: such a bracket is antisymmetric.
* `isHermitian_iff_re_eq_zero`: $\lambda\,(xy - yx)$ is Hermitian for all Hermitian $x, y$ exactly
  when $\lambda$ is purely imaginary.
* `dirac_normalization`: a bracket with $xy - yx = i\hbar\,B(x, y)$ is $(i\hbar)^{-1}(xy - yx)$
  and is Hermitian on Hermitian pairs.
* `not_existsUnique_of_subsingleton`: with at most one index, commutators vanish; if the
  coefficient ring is nontrivial, a scalar representing the bracket cannot be unique.
* `leibniz_ne_one`: no such bracket of complex matrices takes the value $1$.

## Implementation notes

Write $E_{ab}$ for the matrix units and $[x, y] = xy - yx$. For each index $a$ pick an index
$b \ne a$; then $1 = \sum_a [E_{aa}, E_{ab}]\,E_{ba} = \sum_a E_{ab}\,[E_{ba}, E_{aa}]$. With the
identity $B(u_1, v_1)\,[u_2, v_2] = [u_1, v_1]\,B(u_2, v_2)$ of
`MetaMathlibExt.mul_commutator_eq_commutator_mul_of_leibniz`, the first sum gives
$B(x, y) = [x, y]\,c$ for one matrix $c$, and the second cancels a left factor $[p, q]$, so $c$
commutes with every commutator. Hence $c$ commutes with every off-diagonal matrix unit
$E_{ij} = [E_{ii}, E_{ij}]$, and Mathlib's `Matrix.mem_range_scalar_of_commute_single` makes it
scalar. No invertible commutator is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.LinearAlgebra.Matrix.Biderivation

open _root_.Matrix

variable {ι R : Type*} [Fintype ι]

/-- **Leibniz brackets on a full matrix algebra are multiples of the commutator.** Let $R$ be a
commutative ring, let $\iota$ be a finite type with at least two elements, and let $M$ be the ring
of $\iota \times \iota$ matrices over $R$. Let $B : M \times M \to M$ be any map such that
$B(xy, z) = B(x, z)\,y + x\,B(y, z)$ and $B(x, yz) = B(x, y)\,z + y\,B(x, z)$ for all
$x, y, z \in M$. Then there is a unique $\lambda \in R$ with $B(x, y) = \lambda\,(xy - yx)$ for all
$x, y \in M$. The map $B$ is not assumed to be additive.

Source: derived here, from the identity
`MetaMathlibExt.mul_commutator_eq_commutator_mul_of_leibniz` and Mathlib's
`Matrix.mem_range_scalar_of_commute_single`. -/
theorem existsUnique_smul_commutator_of_leibniz [CommRing R] [Nontrivial ι]
    (B : Matrix ι ι R → Matrix ι ι R → Matrix ι ι R)
    (hLeft : ∀ x y z, B (x * y) z = B x z * y + x * B y z)
    (hRight : ∀ x y z, B x (y * z) = B x y * z + y * B x z) :
    ∃! c : R, ∀ x y, B x y = c • (x * y - y * x) := by
  classical
  have hD := MetaMathlibExt.mul_commutator_eq_commutator_mul_of_leibniz B hLeft hRight
  choose σ hσ using fun a : ι => exists_ne a
  -- The commutators `[E_aa, E_ab] = E_ab` and `[E_ba, E_aa] = E_ba` for `b = σ a ≠ a`.
  have h₁ : ∀ a, single a a (1 : R) * single a (σ a) 1 - single a (σ a) 1 * single a a 1 =
      single a (σ a) 1 := fun a => by
    rw [single_mul_single_same, single_mul_single_of_ne (h := hσ a), mul_one, sub_zero]
  have h₂ : ∀ a, single (σ a) a (1 : R) * single a a 1 - single a a 1 * single (σ a) a 1 =
      single (σ a) a 1 := fun a => by
    rw [single_mul_single_same, single_mul_single_of_ne (h := (hσ a).symm), mul_one, sub_zero]
  -- `1` is a sum of commutators times matrices, on either side.
  have hR : ∑ a, (single a a (1 : R) * single a (σ a) 1 - single a (σ a) 1 * single a a 1) *
      single (σ a) a 1 = 1 := by
    simp_rw [h₁, single_mul_single_same, mul_one]
    exact sum_single_one
  have hL : ∑ a, single a (σ a) (1 : R) *
      (single (σ a) a 1 * single a a 1 - single a a 1 * single (σ a) a 1) = 1 := by
    simp_rw [h₂, single_mul_single_same, mul_one]
    exact sum_single_one
  -- A right factor: `B x y = [x, y] c`.
  set c : Matrix ι ι R := ∑ a, B (single a a 1) (single a (σ a) 1) * single (σ a) a 1 with hc
  have hBc : ∀ x y, B x y = (x * y - y * x) * c := by
    intro x y
    calc B x y = B x y * ∑ a, (single a a (1 : R) * single a (σ a) 1 -
          single a (σ a) 1 * single a a 1) * single (σ a) a 1 := by rw [hR, mul_one]
      _ = ∑ a, B x y * (single a a (1 : R) * single a (σ a) 1 -
          single a (σ a) 1 * single a a 1) * single (σ a) a 1 := by
        rw [Finset.mul_sum]
        simp_rw [mul_assoc]
      _ = ∑ a, (x * y - y * x) * B (single a a 1) (single a (σ a) 1) * single (σ a) a 1 := by
        simp_rw [hD]
      _ = (x * y - y * x) * c := by
        rw [hc, Finset.mul_sum]
        simp_rw [mul_assoc]
  clear_value c
  -- The factor `c` commutes with every commutator.
  have hcomm : ∀ u v, c * (u * v - v * u) = (u * v - v * u) * c := by
    intro u v
    have key : ∀ p q, (p * q - q * p) * (c * (u * v - v * u)) =
        (p * q - q * p) * ((u * v - v * u) * c) := by
      intro p q
      rw [← mul_assoc, ← hBc, hD, hBc u v]
    calc c * (u * v - v * u)
        = (∑ a, single a (σ a) (1 : R) *
            (single (σ a) a 1 * single a a 1 - single a a 1 * single (σ a) a 1)) *
            (c * (u * v - v * u)) := by rw [hL, one_mul]
      _ = (∑ a, single a (σ a) (1 : R) *
            (single (σ a) a 1 * single a a 1 - single a a 1 * single (σ a) a 1)) *
            ((u * v - v * u) * c) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_assoc, key, ← mul_assoc]
      _ = (u * v - v * u) * c := by rw [hL, one_mul]
  -- Hence `c` is a scalar matrix.
  obtain ⟨r, hr⟩ := mem_range_scalar_of_commute_single (M := c) fun i j hij => by
    have hE : single i i (1 : R) * single i j 1 - single i j 1 * single i i 1 =
        single i j 1 := by
      rw [single_mul_single_same, single_mul_single_of_ne (h := hij.symm), mul_one, sub_zero]
    have h := hcomm (single i i 1) (single i j 1)
    rw [hE] at h
    exact h.symm
  have hrep : ∀ x y, B x y = r • (x * y - y * x) := by
    intro x y
    rw [hBc, ← hr, scalar_apply, ← smul_one_eq_diagonal, Matrix.mul_smul, mul_one]
  refine ⟨r, hrep, fun s hs => ?_⟩
  -- Uniqueness: compare the `(i, j)` entries of `B E_ii E_ij = λ E_ij`.
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have h := (hs (single i i 1) (single i j 1)).symm.trans (hrep _ _)
  rw [single_mul_single_same, single_mul_single_of_ne (h := hij.symm), mul_one, sub_zero] at h
  simpa using congrFun (congrFun h i) j

/-- **Multiples of the commutator obey the Leibniz rules.** Let $A$ be an associative algebra with
identity over a commutative ring $R$, let $\lambda \in R$, and let
$B(x, y) = \lambda\,(xy - yx)$ for $x, y \in A$. Then $B(xy, z) = B(x, z)\,y + x\,B(y, z)$ and
$B(x, yz) = B(x, y)\,z + y\,B(x, z)$ for all $x, y, z \in A$.

Source: derived here. -/
theorem smul_commutator_leibniz {A : Type*} [CommRing R] [Ring A] [Algebra R A] (c : R) :
    (∀ x y z : A, c • (x * y * z - z * (x * y)) =
        c • (x * z - z * x) * y + x * (c • (y * z - z * y))) ∧
      ∀ x y z : A, c • (x * (y * z) - y * z * x) =
        c • (x * y - y * x) * z + y * (c • (x * z - z * x)) := by
  constructor <;> intro x y z <;> rw [smul_mul_assoc, mul_smul_comm, ← smul_add] <;>
    congr 1 <;> noncomm_ring

/-- **Biderivations of a full matrix algebra.** Let $n \ge 2$ and let
$B : M_n(\mathbb C) \times M_n(\mathbb C) \to M_n(\mathbb C)$ be a $\mathbb C$-bilinear map on the
complex $n \times n$ matrices. Then $B$ obeys the Leibniz rule in each argument,
$B(xy, z) = B(x, z)\,y + x\,B(y, z)$ and $B(x, yz) = B(x, y)\,z + y\,B(x, z)$ for all matrices
$x, y, z$, if and only if there is a unique $\lambda \in \mathbb C$ with
$B(x, y) = \lambda\,(xy - yx)$ for all matrices $x, y$.

This is `existsUnique_smul_commutator_of_leibniz` and `smul_commutator_leibniz` specialized to
complex $n \times n$ matrices and bilinear maps.

Source: derived here; background: [C. Martín González, J. Repka and J. Sánchez-Ortega,
*Automorphisms, σ-biderivations and σ-commuting maps of triangular algebras*
(arXiv:1312.3980v2, Section 1) (not read; unverified)][martingonzalez2013biderivations]. -/
theorem leibniz_iff_existsUnique_smul_commutator {n : ℕ} (hn : 2 ≤ n)
    (B : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
      Matrix (Fin n) (Fin n) ℂ) :
    ((∀ x y z, B (x * y) z = B x z * y + x * B y z) ∧
        ∀ x y z, B x (y * z) = B x y * z + y * B x z) ↔
      ∃! c : ℂ, ∀ x y, B x y = c • (x * y - y * x) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  refine ⟨fun h => existsUnique_smul_commutator_of_leibniz (fun x y => B x y) h.1 h.2, ?_⟩
  rintro ⟨c, hc, -⟩
  obtain ⟨h₁, h₂⟩ := smul_commutator_leibniz (A := Matrix (Fin n) (Fin n) ℂ) c
  exact ⟨fun x y z => by simp only [hc]; exact h₁ x y z,
    fun x y z => by simp only [hc]; exact h₂ x y z⟩

/-- **Leibniz brackets on a full matrix algebra are antisymmetric.** Let $R$ be a commutative ring,
let $\iota$ be a finite type with at least two elements, and let $B$ be any map on the
$\iota \times \iota$ matrices over $R$ such that $B(xy, z) = B(x, z)\,y + x\,B(y, z)$ and
$B(x, yz) = B(x, y)\,z + y\,B(x, z)$ for all matrices $x, y, z$. Then $B(x, y) = -B(y, x)$ for all
matrices $x, y$.

This follows from `existsUnique_smul_commutator_of_leibniz`: $B(x, y) = \lambda\,(xy - yx)$ and
$xy - yx = -(yx - xy)$.

Source: derived here. -/
theorem antisymm_of_leibniz [CommRing R] [Nontrivial ι]
    (B : Matrix ι ι R → Matrix ι ι R → Matrix ι ι R)
    (hLeft : ∀ x y z, B (x * y) z = B x z * y + x * B y z)
    (hRight : ∀ x y z, B x (y * z) = B x y * z + y * B x z) (x y : Matrix ι ι R) :
    B x y = -B y x := by
  obtain ⟨c, hc, -⟩ := existsUnique_smul_commutator_of_leibniz B hLeft hRight
  rw [hc, hc, ← smul_neg, neg_sub]

-- A multiple of the commutator by a purely imaginary number is Hermitian on Hermitian pairs.
private theorem isHermitian_smul_commutator {c : ℂ} (hc : c.re = 0) {x y : Matrix ι ι ℂ}
    (hx : x.IsHermitian) (hy : y.IsHermitian) : (c • (x * y - y * x)).IsHermitian := by
  have hstar : star c = -c := by
    apply Complex.ext <;> simp [hc]
  rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    hx.eq, hy.eq, hstar, neg_smul, ← smul_neg, neg_sub]

/-- **Hermitian values of a multiple of the commutator.** Let $\iota$ be a finite type with at
least two elements, let $\lambda \in \mathbb C$, and let $B$ be a map on the complex
$\iota \times \iota$ matrices with $B(x, y) = \lambda\,(xy - yx)$ for all matrices $x, y$. Then
$B(x, y)$ is Hermitian for all Hermitian matrices $x, y$ if and only if $\lambda$ is purely
imaginary, $\operatorname{Re} \lambda = 0$, that is $\lambda \in i\mathbb R$.

Source: derived here. -/
theorem isHermitian_iff_re_eq_zero [Nontrivial ι]
    (B : Matrix ι ι ℂ → Matrix ι ι ℂ → Matrix ι ι ℂ) (c : ℂ)
    (hB : ∀ x y, B x y = c • (x * y - y * x)) :
    (∀ x y : Matrix ι ι ℂ, x.IsHermitian → y.IsHermitian → (B x y).IsHermitian) ↔ c.re = 0 := by
  refine ⟨fun h => ?_, fun hc x y hx hy => hB x y ▸ isHermitian_smul_commutator hc hx hy⟩
  -- Test on `x = E_ii` and `y = E_ij + E_ji`, where `xy - yx = E_ij - E_ji`.
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hx : (single i i (1 : ℂ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_single, star_one]
  have hy : (single i j (1 : ℂ) + single j i 1).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_single, conjTranspose_single, star_one,
      add_comm]
  have h' := congrFun (congrFun (h _ _ hx hy) i) j
  rw [hB, conjTranspose_apply] at h'
  simp [mul_add, add_mul, hij, hij.symm, Complex.ext_iff] at h'
  linarith

/-- **Dirac's normalization of a bracket.** Let $\iota$ be a finite type, let $\hbar$ be a nonzero
real number, and let $B$ be a map on the complex $\iota \times \iota$ matrices with
$xy - yx = i\hbar\,B(x, y)$ for all matrices $x, y$. Then $B(x, y) = \lambda\,(xy - yx)$ for all
$x, y$ with $\lambda = 1/(i\hbar)$, and $B(x, y)$ is Hermitian for all Hermitian matrices $x, y$.

Source: derived here. -/
theorem dirac_normalization {ħ : ℝ} (hħ : ħ ≠ 0)
    (B : Matrix ι ι ℂ → Matrix ι ι ℂ → Matrix ι ι ℂ)
    (hB : ∀ x y, x * y - y * x = (Complex.I * ħ) • B x y) :
    (∀ x y, B x y = (Complex.I * ħ)⁻¹ • (x * y - y * x)) ∧
      ∀ x y : Matrix ι ι ℂ, x.IsHermitian → y.IsHermitian → (B x y).IsHermitian := by
  have hne : Complex.I * ħ ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
  have hrep : ∀ x y, B x y = (Complex.I * ħ)⁻¹ • (x * y - y * x) := fun x y => by
    rw [hB, smul_smul, inv_mul_cancel₀ hne, one_smul]
  refine ⟨hrep, fun x y hx hy => hrep x y ▸ isHermitian_smul_commutator ?_ hx hy⟩
  simp [Complex.inv_re]

/-- **The constant is not unique for matrices of size at most one.** Let $R$ be a nontrivial
commutative ring, that is $0 \ne 1$ in $R$, and let $\iota$ be a finite type with at most one
element. On the $\iota \times \iota$ matrices over $R$, every commutator $xy - yx$ vanishes.
Hence, for every map $B$ on these matrices: if $B(x, y) = \lambda\,(xy - yx)$ for some
$\lambda \in R$ and all $x, y$, then $B = 0$; and there is no unique $\lambda \in R$ with
$B(x, y) = \lambda\,(xy - yx)$ for all $x, y$.

Source: derived here. -/
theorem not_existsUnique_of_subsingleton [CommRing R] [Nontrivial R] [Subsingleton ι]
    (B : Matrix ι ι R → Matrix ι ι R → Matrix ι ι R) :
    (∀ x y : Matrix ι ι R, x * y - y * x = 0) ∧
      ((∃ c : R, ∀ x y, B x y = c • (x * y - y * x)) → ∀ x y, B x y = 0) ∧
      ¬∃! c : R, ∀ x y, B x y = c • (x * y - y * x) := by
  have hcomm : ∀ x y : Matrix ι ι R, x * y - y * x = 0 := by
    intro x y
    ext i j
    obtain rfl := Subsingleton.elim i j
    simp [Matrix.mul_apply, Fintype.sum_subsingleton _ i, mul_comm]
  refine ⟨hcomm, fun ⟨c, hc⟩ x y => by rw [hc, hcomm, smul_zero], ?_⟩
  rintro ⟨c, hc, huniq⟩
  have h0 : ∀ d : R, ∀ x y, B x y = d • (x * y - y * x) := fun d x y => by
    rw [hc, hcomm, smul_zero, smul_zero]
  exact zero_ne_one ((huniq 0 (h0 0)).trans (huniq 1 (h0 1)).symm)

/-- **No Leibniz bracket of complex matrices takes the value one.** Let $\iota$ be a finite type
with at least two elements and let $B$ be any map on the complex $\iota \times \iota$ matrices such
that $B(xy, z) = B(x, z)\,y + x\,B(y, z)$ and $B(x, yz) = B(x, y)\,z + y\,B(x, z)$ for all matrices
$x, y, z$. Then $B(q, p) \ne 1$ for all matrices $q, p$: no such bracket gives the canonical value
$B(q, p) = 1$ to a pair $q, p$.

Source: derived here, from `existsUnique_smul_commutator_of_leibniz` and the vanishing trace of a
commutator, Mathlib's `Matrix.trace_mul_comm`. -/
theorem leibniz_ne_one [DecidableEq ι] [Nontrivial ι]
    (B : Matrix ι ι ℂ → Matrix ι ι ℂ → Matrix ι ι ℂ)
    (hLeft : ∀ x y z, B (x * y) z = B x z * y + x * B y z)
    (hRight : ∀ x y z, B x (y * z) = B x y * z + y * B x z) (q p : Matrix ι ι ℂ) :
    B q p ≠ 1 := by
  obtain ⟨c, hc, -⟩ := existsUnique_smul_commutator_of_leibniz B hLeft hRight
  intro h
  have htr := congrArg trace h
  rw [hc, trace_smul, trace_sub, trace_mul_comm, sub_self, smul_zero, trace_one] at htr
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero htr.symm

end MathlibExt.LinearAlgebra.Matrix.Biderivation
