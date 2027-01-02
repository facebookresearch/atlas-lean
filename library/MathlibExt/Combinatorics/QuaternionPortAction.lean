/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import MathlibExt.Combinatorics.RotationMap
import Mathlib.Tactic

/-!
# Quaternion ports on the projective line

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.27, p. 104. Vadhan describes a prime-parameter graph and states its degree
and Ramanujan bound. Here the port action, poles and reverse labels are derived algebraically with
explicit hypotheses. No general count of representations or spectral estimate is claimed.
-/

open Finset Matrix Quaternion
open scoped OnePoint

namespace MathlibExt.Combinatorics.QuaternionPortAction

/-- **Normalized integral ports of norm $p$.** Enumerate all integer quaternions of squared
norm $p$ with positive odd real part and even imaginary components. The finite search box
has radius $\lfloor\sqrt p\rfloor$. This enumeration is defined for every natural $p$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.27, p. 104, uses these tuples for a prime $p≡1\pmod 4$. Their finite
enumeration here does not assume a formula for their number. -/
@[expose] public def ports (p : ℕ) : Finset (Quaternion ℤ) :=
  let tuple : ((ℤ × ℤ) × (ℤ × ℤ)) ↪ Quaternion ℤ :=
    ⟨fun s ↦ ⟨s.1.1, s.1.2, s.2.1, s.2.2⟩, by
      rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨e, f⟩, g, h⟩ he; cases he; rfl⟩
  let s := Icc (-(p.sqrt : ℤ)) p.sqrt
  (((s ×ˢ s) ×ˢ (s ×ˢ s)).map tuple).filter fun u ↦
    u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = p ∧ 0 < u.re ∧
    u.re % 2 = 1 ∧ u.imI % 2 = 0 ∧ u.imJ % 2 = 0 ∧ u.imK % 2 = 0

/-- **Completeness of the port enumeration.** Membership for an integer quaternion is
exactly the norm, sign and parity condition; the coordinate box excludes no such tuple.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.27, p. 104, describes the labels by these integer conditions. Here the
equivalence is with membership in a concrete finite set. -/
public theorem mem_ports_iff (p : ℕ) (u : Quaternion ℤ) : u ∈ ports p ↔
    normSq u = p ∧ 0 < u.re ∧ u.re % 2 = 1 ∧ u.imI % 2 = 0 ∧ u.imJ % 2 = 0 ∧ u.imK % 2 = 0 := by
  rw [ports, mem_filter, normSq_def']; refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  have bound (x : ℤ) (hx : x ^ 2 ≤ p) : x ∈ Icc (-(p.sqrt : ℤ)) p.sqrt := by
    have hnat : x.natAbs * x.natAbs ≤ p := by
      rw [← sq]; exact_mod_cast (by simpa [Int.natAbs_sq] using hx : (x.natAbs : ℤ) ^ 2 ≤ p)
    have h' : |x| ≤ (p.sqrt : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast Nat.le_sqrt.mpr hnat
    exact mem_Icc.mpr (abs_le.mp h')
  apply mem_map.mpr; refine ⟨((u.re, u.imI), (u.imJ, u.imK)), ?_, rfl⟩
  simp only [mem_product]; have hn := h.1
  exact ⟨⟨bound _ (by nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]),
    bound _ (by nlinarith [sq_nonneg u.re, sq_nonneg u.imJ, sq_nonneg u.imK])⟩,
    bound _ (by nlinarith [sq_nonneg u.re, sq_nonneg u.imI, sq_nonneg u.imK]),
    bound _ (by nlinarith [sq_nonneg u.re, sq_nonneg u.imI, sq_nonneg u.imJ])⟩

/-- **Reverse port.** Conjugation fixes the positive real part, negates all three even
components and preserves the squared norm. It therefore permutes the normalized labels at $p$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.27, p. 104, specifies integer labels. The conjugation permutation
assigning the reverse label is constructed here. -/
@[expose] public def reverse (p : ℕ) : Equiv.Perm ↥(ports p) :=
  let f (u : ports p) : ports p := ⟨star u.val, by
    have h := (mem_ports_iff p u.val).mp u.property
    rw [mem_ports_iff]; simp only [normSq_star, re_star, imI_star, imJ_star, imK_star]
    exact ⟨h.1, h.2.1, h.2.2.1, by omega, by omega, by omega⟩⟩
  ⟨f, f, fun u ↦ Subtype.ext (star_star u.val), fun u ↦ Subtype.ext (star_star u.val)⟩

variable {F : Type*} [Field F]

/-- **Two-by-two field matrix of an integer quaternion.** For $i∈F$ and
$u=(a,b,c,d)$ use rows $(a+ib,c+id)$ and $(-c+id,a-ib)$ with integer entries cast into $F$.
The square-root condition on $i$ is needed for the norm identity, not for the definition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.27, p. 104, gives the displayed fractional linear coefficients over a
prime field. This matrix packages them over an arbitrary field. -/
@[expose] public def rep (i : F) (u : Quaternion ℤ) : Matrix (Fin 2) (Fin 2) F :=
  !![u.re + i * u.imI, u.imJ + i * u.imK; - (u.imJ : F) + i * u.imK, u.re - i * u.imI]

/-- **Determinant and conjugation identities.** If $i^2=-1$ in a field $F$, the matrix
of $u$ has determinant its integer squared norm cast to $F$. The matrix of the conjugate
is its adjugate, with no division by the norm. For a normalized port the determinant is $p$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.27, p. 104, specifies the coefficients and $i^2=-1$. These matrix
identities justify their projective action here. -/
public theorem matrix_laws (i : F) (hi : i ^ 2 = -1) (u : Quaternion ℤ) :
    (rep i u).det = ((normSq u : ℤ) : F) ∧ rep i (star u) = (rep i u).adjugate := by
  constructor
  · rw [Matrix.det_fin_two, normSq_def']; simp [rep]
    linear_combination -(u.imI : F) ^ 2 * hi - (u.imK : F) ^ 2 * hi
  · rw [Matrix.adjugate_fin_two]; ext a b; fin_cases a <;> fin_cases b <;> simp [rep] <;> ring

variable [DecidableEq F]

private def ratio (x y : F) : Option F := if y = 0 then none else some (x / y)

/-- **Fractional linear map on finite points and infinity.** Use `none` for infinity and
`some z` for $z∈F$. At a finite $z$, divide $Az+B$ by $Cz+D$ unless the denominator is
zero; that pole goes to infinity. At infinity use $A/C$, or infinity if $C=0$. No
nonsingularity is assumed in this raw formula.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.27, p. 104, gives a formula on the projective line. These branches make
its pole and infinity conventions explicit. -/
@[expose] public def mobius (M : Matrix (Fin 2) (Fin 2) F) : Option F → Option F
  | none => if M 1 0 = 0 then none else some (M 0 0 / M 1 0)
  | some z => if M 1 0 * z + M 1 1 = 0 then none
    else some ((M 0 0 * z + M 0 1) / (M 1 0 * z + M 1 1))

private theorem scale {x y k : F} (hk : k ≠ 0) : ratio (x * k) (y * k) = ratio x y := by
  by_cases hy : y = 0 <;> simp [ratio, hy, hk, mul_div_mul_right]

private theorem act_ratio (M : Matrix (Fin 2) (Fin 2) F) (x y : F) (h : x ≠ 0 ∨ y ≠ 0) :
    mobius M (ratio x y) = ratio (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) := by
  by_cases hy : y = 0
  · subst y; have hx := h.resolve_right (not_not.mpr rfl)
    simpa [ratio, mobius] using (scale (x := M 0 0) (y := M 1 0) hx).symm
  · have hn : ratio x y = some (x / y) := by simp [ratio, hy]
    rw [hn]; change ratio _ _ = _
    rw [← scale (x := M 0 0 * (x / y) + M 0 1) (y := M 1 0 * (x / y) + M 1 1) hy]
    congr 1 <;> field_simp

private theorem adj_undo (M : Matrix (Fin 2) (Fin 2) F) (hm : M.det ≠ 0) (z : Option F) :
    mobius M.adjugate (mobius M z) = z := by
  let x := z.getD 1
  let y : F := if z.isSome then 1 else 0
  have hz : ratio x y = z := by cases z <;> simp [x, y, ratio]
  have h : x ≠ 0 ∨ y ≠ 0 := by cases z <;> simp [x, y]
  let a := M 0 0 * x + M 0 1 * y
  let b := M 1 0 * x + M 1 1 * y
  have ha : M.adjugate 0 0 * a + M.adjugate 0 1 * b = x * M.det := by
    simp [a, b, Matrix.adjugate_fin_two, Matrix.det_fin_two]; ring
  have hb : M.adjugate 1 0 * a + M.adjugate 1 1 * b = y * M.det := by
    simp [a, b, Matrix.adjugate_fin_two, Matrix.det_fin_two]; ring
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hh; simp [hh.1, hh.2, hm] at ha hb; tauto
  calc mobius M.adjugate (mobius M z) = mobius M.adjugate (ratio a b) :=
         congrArg _ (hz ▸ act_ratio M x y h)
       _ = _ := (act_ratio M.adjugate a b hab).trans (by rw [ha, hb, scale hm, hz])

/-- **Pole and infinity branches.** For a nonsingular field matrix with entries $A,B,C,D$,
if $C≠0$, infinity maps to $A/C$ and the unique finite pole is $-D/C$. If $C=0$, infinity
is fixed and every finite point maps to $(Az+B)/D$, with $D≠0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.27, p. 104, takes the line plus infinity as vertex set. These branch
identifications are proved here for any nonsingular field matrix. -/
public theorem poles (M : Matrix (Fin 2) (Fin 2) F) (hm : M.det ≠ 0) :
    (M 1 0 ≠ 0 → mobius M none = some (M 0 0 / M 1 0) ∧ ∀ z,
      mobius M (some z) = none ↔ z = -M 1 1 / M 1 0) ∧
    (M 1 0 = 0 → M 1 1 ≠ 0 ∧ mobius M none = none ∧ ∀ z,
      mobius M (some z) = some ((M 0 0 * z + M 0 1) / M 1 1)) := by
  constructor
  · intro hc; refine ⟨by simp [mobius, hc], fun z ↦ ?_⟩
    rw [eq_div_iff_mul_eq hc]; by_cases h : M 1 0 * z + M 1 1 = 0
    · simp [mobius, h]; linear_combination h
    · suffices z * M 1 0 ≠ -M 1 1 by simpa [mobius, h] using this
      exact fun hh ↦ h (by linear_combination hh)
  · intro hc; have hd : M 1 1 ≠ 0 := fun hd ↦ hm (by simp [Matrix.det_fin_two, hc, hd])
    exact ⟨hd, by simp [mobius, hc], fun _ ↦ by simp [mobius, hc, hd]⟩

/-- **The raw formula is Mathlib's projective-line action.** For a field matrix $M$ with
nonzero determinant, `mobius M` sends each point of `Option F` (that is, `OnePoint F`, with
`none` the point at infinity) to its image under $M$, viewed in $GL_2(F)$, for Mathlib's action
of $GL_2(F)$ on `OnePoint F`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.27, p. 104, uses fractional linear maps on the projective line. This
agreement with Mathlib's action is proved here. -/
public theorem mobius_eq_smul (M : Matrix (Fin 2) (Fin 2) F) (hm : M.det ≠ 0) (z : OnePoint F) :
    mobius M z = GeneralLinearGroup.mkOfDetNeZero M hm • z := by
  have hv : (GeneralLinearGroup.mkOfDetNeZero M hm : Matrix (Fin 2) (Fin 2) F) = M := rfl
  induction z using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    simp only [hv, mobius]; split_ifs <;> rfl
  | coe z =>
    rw [OnePoint.smul_some_eq_ite]
    simp only [hv, mobius]; split_ifs <;> rfl

/-- **The conjugate port undoes the projective move.** For $i^2=-1$ in a field $F$ and
nonzero image of the integer norm $p$ in $F$, the conjugate action returns every point,
including infinity, to its original position.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.27, p. 104, specifies projective neighbors. Here the adjugate and the
nonzero norm prove the inverse formula at all points. -/
public theorem undo (p : ℕ) (i : F) (hi : i ^ 2 = -1) (hp : (p : F) ≠ 0) (u : ports p)
    (z : Option F) : mobius (rep i (star u.val)) (mobius (rep i u.val) z) = z := by
  have h := matrix_laws i hi u.val
  rw [h.2]; apply adj_undo; rw [h.1, ((mem_ports_iff p _).mp u.property).1]; exact_mod_cast hp

/-- **Invertible matrix of a normalized port.** For a field $F$ with $i^2=-1$ and $p≠0$ in
$F$, the matrix of a normalized norm-$p$ integer tuple has determinant $p≠0$; this is that
matrix as an element of $GL_2(F)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.27, p. 104, specifies the coefficients over a prime field. Their
invertibility over any such field is checked here. -/
@[expose] public noncomputable def portGL (p : ℕ) (i : F) (hi : i ^ 2 = -1) (hp : (p : F) ≠ 0)
    (u : ports p) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero (rep i u.val) (by
    rw [(matrix_laws i hi u.val).1, ((mem_ports_iff p _).mp u.property).1]; exact_mod_cast hp)

/-- **Permutation attached to a normalized port.** For a field $F$ with $i^2=-1$ and
$p≠0$ in $F$, each normalized norm-$p$ integer tuple gives a permutation of $F∪\{∞\}$
(`Option F`, which is `OnePoint F`): the action of its matrix in $GL_2(F)$ under Mathlib's
action on the projective line. No primality assumption is needed for this definition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.27, p. 104, uses two distinct primes and a square root of minus one. Here
nonsingularity gives the permutation. -/
@[expose] public noncomputable def portPerm (p : ℕ) (i : F) (hi : i ^ 2 = -1)
    (hp : (p : F) ≠ 0) (u : ports p) : Equiv.Perm (Option F) :=
  (MulAction.toPerm (portGL p i hi hp u) : Equiv.Perm (OnePoint F))

/-- **A port moves points by the fractional linear formula.** Under the hypotheses of
`portPerm`, the permutation of a port sends $z$ to `mobius` of its matrix at $z$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.27, p. 104, gives the fractional linear formula. This rewriting is proved
here. -/
public theorem portPerm_apply (p : ℕ) (i : F) (hi : i ^ 2 = -1) (hp : (p : F) ≠ 0)
    (u : ports p) (z : Option F) : portPerm p i hi hp u z = mobius (rep i u.val) z :=
  (mobius_eq_smul _ _ z).symm

/-- **The reverse port gives the inverse permutation.** For a field $F$ with $i^2=-1$ and
$p≠0$ in $F$, the permutation of the conjugate port is the inverse of the permutation of the
port. It uses the conjugate tuple, not division of its integer components by $p$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.27, p. 104, specifies projective neighbors. Here the adjugate identity
gives the inverse. -/
public theorem portPerm_reverse (p : ℕ) (i : F) (hi : i ^ 2 = -1) (hp : (p : F) ≠ 0)
    (u : ports p) : portPerm p i hi hp (reverse p u) = (portPerm p i hi hp u)⁻¹ := by
  refine Equiv.ext fun w ↦ ?_
  rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply, portPerm_apply, portPerm_apply]
  simpa only [show (reverse p u).val = star u.val from rfl, star_star] using
    undo p i hi hp (reverse p u) w

/-- **Undirected labeled rotation.** On the projective line over $F$, rotate the dart
$(z,u)$ to the image of $z$ with reverse label $\bar u$. The assumptions $i^2=-1$ and
$p≠0$ in $F$ ensure this is an involution, including at finite poles and at infinity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.27, p. 104, specifies neighbors from norm representations. Here reverse
labels implement an undirected multigraph without merging ports. -/
@[expose] public noncomputable def graph (p : ℕ) (i : F) (hi : i ^ 2 = -1) (hp : (p : F) ≠ 0) :
    RotationMap (Option F) ↥(ports p) where
  rot t := (portPerm p i hi hp t.2 t.1, reverse p t.2)
  rot_rot := by
    rintro ⟨z, u⟩
    exact Prod.ext (by simp [portPerm_reverse]) (Subtype.ext (star_star u.val))

/-- **Vertex count, symmetry and labeled degree.** Over finite $F$ of size $q$ with
$i^2=-1$ and $p≠0$ in $F$, the graph has $q+1$ vertices. Its real adjacency entries count
individual ports, the matrix is symmetric, and every row sum is the count of normalized
norm-$p$ tuples. A loop contributes once per label, and equal destinations add multiplicity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.27, p. 104, gives the degree in terms of norm representations. Here only
the equality with the enumerated port count is proved. -/
public theorem labeled_degree [Fintype F] (p : ℕ) (i : F) (hi : i ^ 2 = -1) (hp : (p : F) ≠ 0) :
    let G := graph p i hi hp
    Fintype.card (Option F) = Fintype.card F + 1 ∧ G.adjMatrixᵀ = G.adjMatrix ∧
    (∀ z w, G.adjMatrix z w = ((univ.filter fun u ↦ portPerm p i hi hp u z = w).card : ℝ)) ∧
      ∀ z, ∑ w, G.adjMatrix z w = ((ports p).card : ℝ) := by
  intro G; refine ⟨Fintype.card_option, G.adjMatrix_transpose, fun _ _ ↦ rfl, fun z ↦ ?_⟩
  simpa [Matrix.mulVec, dotProduct, Fintype.card_coe] using congrFun G.adjMatrix_mulVec_one z

private theorem cross {a b c d : F} (h : ratio a b = ratio c d) : a * d = c * b := by
  by_cases hb : b = 0 <;> by_cases hd : d = 0
  · simp [hb, hd]
  · simp [ratio, hb, hd] at h
  · simp [ratio, hb, hd] at h
  · apply (div_eq_div_iff hb hd).mp; simpa [ratio, hb, hd] using h

/-- **Equal nonsingular actions have proportional matrices.** Over any field, suppose two
nonsingular two-by-two matrices induce the same function on the projective line. The second
matrix is then a nonzero scalar multiple of the first. Thus nonproportional port matrices
define distinct permutations, although their values at an individual vertex may coincide.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.1, Construction 4.27, p. 104, assigns a fractional linear map to each port. This separation
criterion follows here by comparing infinity, zero and one. -/
public theorem proportional {M N : Matrix (Fin 2) (Fin 2) F} (hm : M.det ≠ 0) (hn : N.det ≠ 0)
    (h : mobius M = mobius N) : ∃ k : F, k ≠ 0 ∧ N = k • M := by
  have inf := cross (show ratio (M 0 0) (M 1 0) = ratio (N 0 0) (N 1 0) from congrFun h none)
  have atz (z : F) := cross (show ratio (M 0 0 * z + M 0 1) (M 1 0 * z + M 1 1) =
    ratio (N 0 0 * z + N 0 1) (N 1 0 * z + N 1 1) from congrFun h (some z))
  have h0 := atz 0; have h1 := atz 1; simp only [mul_zero, zero_add, mul_one] at h0 h1
  let t := M 1 1 * N 0 0 - M 0 1 * N 1 0
  have prod : M.adjugate * N = t • (1 : Matrix (Fin 2) (Fin 2) F) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [adjugate_fin_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply,
        of_apply, cons_val', cons_val_fin_one, cons_val_zero, Fin.sum_univ_two, cons_val_one,
        neg_mul, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, t, Nat.reduceAdd, ne_eq,
        zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_ne, mul_zero]
    all_goals first | linear_combination -h0 | linear_combination inf |
      linear_combination h1 - inf - h0 | ring
  have eqn := congrArg (M * ·) prod
  simp only [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one] at eqn
  have he : N = (M.det⁻¹ * t) • M := by
    rw [mul_smul, ← eqn, ← mul_smul, inv_mul_cancel₀ hm, one_smul]
  exact ⟨_, fun hz ↦ hn (by rw [he, hz, zero_smul]; simp), he⟩

end MathlibExt.Combinatorics.QuaternionPortAction
