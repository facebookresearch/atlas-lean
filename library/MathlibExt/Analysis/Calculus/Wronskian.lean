/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Wronskians of families of functions of one variable

Let `𝕜` be a nontrivially normed field. The *Wronskian* of a family `f : Fin n → 𝕜 → 𝕜` at `z` is
`MetaMathlibExt.wronskian f z = det (f i ^(j) (z))_{i, j < n}`, the determinant of the matrix whose
rows are the successive derivatives `f i, f i', …, f i ^(n - 1)` at `z` (`iteratedDeriv`). It sits
in the namespace `MetaMathlibExt`, next to ATLAS's `MetaMathlibExt.polynomialWronskian`, so that it
does not clash with `Polynomial.wronskian` or `GreenKernel.wronskian`. We prove, for functions
that are `C^{n - 1}` at the points involved (for instance holomorphic functions):

* **linear combinations**: replacing `f` by the family `fun j y => ∑ i, P i j * f i y` multiplies
  the Wronskian by `det P` (`MetaMathlibExt.wronskian_sum_mul`);
* **linear dependence**: if a nontrivial linear combination of the `f i` vanishes on a
  neighbourhood of `z`, then the Wronskian vanishes at `z`
  (`MetaMathlibExt.wronskian_eq_zero_of_sum_mul_eventuallyEq_zero`); in particular a linearly
  dependent family has vanishing Wronskian
  (`MetaMathlibExt.wronskian_eq_zero_of_not_linearIndependent`);
* **a common factor**: the Wronskian of `fun j y => u y * f j y` at `z` is `u z ^ n` times that of
  `f` (`MetaMathlibExt.wronskian_mul_left`);
* **change of variable**: the Wronskian of `fun j => c j ∘ T` at `w` is
  `deriv T w ^ (n * (n - 1) / 2)` times that of `c` at `T w` (`MetaMathlibExt.wronskian_comp`),
  and, when `T` is moreover `C^n` at `w`, the Wronskian of `fun j y => deriv T y * c j (T y)`
  (the coefficients of the pulled-back differentials `c j (z) dz`) at `w` is
  `deriv T w ^ (n * (n + 1) / 2)` times that of `c` at `T w`
  (`MetaMathlibExt.wronskian_deriv_mul_comp`).

The common-factor and change-of-variable formulas write the `k`-th derivative of each new function
as a combination `∑ i ≤ k, L k i * (i-th derivative of the old one)`, using Leibniz's rule and
Faà di Bruno's formula (`iteratedDeriv_comp_eq_sum_orderedFinpartition`). Since the functions
index the rows and the derivative orders the columns, the derivative matrix of the new family is
the old one multiplied on the right by the transpose of the lower-triangular matrix `L`, so its
determinant gains the factor `∏ k, L k k`; only the ordered partition of `k` into `k` singletons
contributes to the diagonal.

Mathlib has the Wronskian of two polynomials (`Polynomial.wronskian`) and ATLAS the Wronskian of
a finite family of polynomials (`MetaMathlibExt.polynomialWronskian`) and of two real functions
(`GreenKernel.wronskian`); this file treats finite families of differentiable functions.

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5, AMS
  (1995), Chapter VII, §4 (Wronskians and their change under a change of coordinates,
  Lemma 4.9).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Filter Finset Topology

namespace MetaMathlibExt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}

/-- The *Wronskian* of a family `f : Fin n → 𝕜 → 𝕜` at `z`: the determinant of the `n × n`
matrix whose `(i, j)` entry is the `j`-th derivative `iteratedDeriv j (f i) z`. -/
noncomputable def wronskian (f : Fin n → 𝕜 → 𝕜) (z : 𝕜) : 𝕜 :=
  (Matrix.of fun i j : Fin n => iteratedDeriv j (f i) z).det

/-- The Wronskian of the empty family is `1`. -/
@[simp]
theorem wronskian_fin_zero (f : Fin 0 → 𝕜 → 𝕜) (z : 𝕜) : wronskian f z = 1 :=
  Matrix.det_isEmpty

/-- The Wronskian of a single function is its value. -/
@[simp]
theorem wronskian_fin_one (f : Fin 1 → 𝕜 → 𝕜) (z : 𝕜) : wronskian f z = f 0 z := by
  simp [wronskian, Matrix.det_unique]

/-- The Wronskian at `z` depends only on the germs of the functions at `z`: if `f i = g i` on a
neighbourhood of `z` for every `i`, then `wronskian f z = wronskian g z`. -/
theorem wronskian_congr_of_eventuallyEq {f g : Fin n → 𝕜 → 𝕜} {z : 𝕜}
    (h : ∀ i, f i =ᶠ[𝓝 z] g i) : wronskian f z = wronskian g z := by
  simp only [wronskian, (h _).iteratedDeriv_eq]

/-! ### A triangular change of the derivative matrix -/

namespace Wronskian

/-- If `A r k = ∑_{i < n} L k i * B r i` with `L k i = 0` for `k < i`, then
`det A = (∏ k, L k k) * det B`. -/
private theorem det_eq_prod_mul_det {A B : Matrix (Fin n) (Fin n) 𝕜} (L : ℕ → ℕ → 𝕜)
    (hL : ∀ k i : ℕ, k < i → L k i = 0)
    (hA : ∀ r k : Fin n, A r k = ∑ i ∈ range n, L k i * B r ⟨i % n, Nat.mod_lt _ k.pos⟩) :
    A.det = (∏ k : Fin n, L k k) * B.det := by
  set M : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i k => L k i
  have hAM : A = B * M := by
    ext r k
    rw [hA, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range (fun i => L k i * B r
      ⟨i % n, Nat.mod_lt _ k.pos⟩)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [M, Matrix.of_apply, Nat.mod_eq_of_lt i.isLt]
    exact mul_comm _ _
  have hM : M.IsUpperTriangular := fun i k (hki : k < i) => hL k i hki
  rw [hAM, Matrix.det_mul, Matrix.det_of_isUpperTriangular hM, mul_comm]
  rfl

private theorem contDiffAt_of_lt {f : 𝕜 → 𝕜} {z : 𝕜} (hf : ContDiffAt 𝕜 (n - 1 : ℕ) f z)
    {k : ℕ} (hk : k < n) : ContDiffAt 𝕜 k f z :=
  hf.of_le (by exact_mod_cast Nat.le_sub_one_of_lt hk)

end Wronskian

open Wronskian

/-! ### Linear combinations and linear dependence -/

/-- **The Wronskian of linear combinations.** Let `f : Fin n → 𝕜 → 𝕜` be `C^{n - 1}` at `z` and
let `P` be an `n × n` matrix. Then the Wronskian of the family `fun j y => ∑ i, P i j * f i y` at
`z` is `det P * wronskian f z`. -/
theorem wronskian_sum_mul (f : Fin n → 𝕜 → 𝕜) (P : Matrix (Fin n) (Fin n) 𝕜) {z : 𝕜}
    (hf : ∀ i, ContDiffAt 𝕜 (n - 1 : ℕ) (f i) z) :
    wronskian (fun j y => ∑ i, P i j * f i y) z = P.det * wronskian f z := by
  have hentry : ∀ j k : Fin n,
      iteratedDeriv k (fun y => ∑ i, P i j * f i y) z = ∑ i, P i j * iteratedDeriv k (f i) z := by
    intro j k
    rw [iteratedDeriv_fun_sum fun i _ => contDiffAt_const.mul (contDiffAt_of_lt (hf i) k.isLt)]
    exact Finset.sum_congr rfl fun i _ => iteratedDeriv_const_mul_field (P i j) (f i)
  have hmat : (Matrix.of fun j k : Fin n => iteratedDeriv k (fun y => ∑ i, P i j * f i y) z) =
      P.transpose * Matrix.of fun i k : Fin n => iteratedDeriv k (f i) z := by
    ext j k
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hentry]
  rw [wronskian, hmat, Matrix.det_mul, Matrix.det_transpose, wronskian]

/-- **Linearly dependent functions have vanishing Wronskian.** Let `f : Fin n → 𝕜 → 𝕜` be
`C^{n - 1}` at `z`. If some nonzero `c : Fin n → 𝕜` has `∑ i, c i * f i y = 0` for all `y` in a
neighbourhood of `z`, then `wronskian f z = 0`. -/
theorem wronskian_eq_zero_of_sum_mul_eventuallyEq_zero {f : Fin n → 𝕜 → 𝕜} {z : 𝕜}
    (hf : ∀ i, ContDiffAt 𝕜 (n - 1 : ℕ) (f i) z) {c : Fin n → 𝕜} (hc : c ≠ 0)
    (h : (fun y => ∑ i, c i * f i y) =ᶠ[𝓝 z] 0) : wronskian f z = 0 := by
  classical
  rw [wronskian, ← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨c, hc, funext fun k => ?_⟩
  have h0 := h.iteratedDeriv_eq k
  rw [iteratedDeriv_fun_sum fun i _ => contDiffAt_const.mul (contDiffAt_of_lt (hf i) k.isLt)]
    at h0
  simp only [iteratedDeriv_const_mul_field, Pi.zero_def, iteratedDeriv_const, ite_self] at h0
  simpa [Matrix.vecMul, dotProduct] using h0

/-- **A linearly dependent family has vanishing Wronskian.** If the functions `f i : 𝕜 → 𝕜` are
linearly dependent over `𝕜` and `C^{n - 1}` at `z`, then `wronskian f z = 0`. -/
theorem wronskian_eq_zero_of_not_linearIndependent {f : Fin n → 𝕜 → 𝕜} {z : 𝕜}
    (hf : ∀ i, ContDiffAt 𝕜 (n - 1 : ℕ) (f i) z) (h : ¬ LinearIndependent 𝕜 f) :
    wronskian f z = 0 := by
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  refine wronskian_eq_zero_of_sum_mul_eventuallyEq_zero hf (c := c) (fun h0 => hi (by simp [h0]))
    (Eventually.of_forall fun y => ?_)
  simpa using congrFun hc y

/-! ### A common factor -/

/-- **The Wronskian of a common factor.** Let `u` and `f : Fin n → 𝕜 → 𝕜` be `C^{n - 1}` at `z`.
Then the Wronskian of the family `fun j y => u y * f j y` at `z` is `u z ^ n * wronskian f z`. -/
theorem wronskian_mul_left (u : 𝕜 → 𝕜) (f : Fin n → 𝕜 → 𝕜) {z : 𝕜}
    (hu : ContDiffAt 𝕜 (n - 1 : ℕ) u z) (hf : ∀ i, ContDiffAt 𝕜 (n - 1 : ℕ) (f i) z) :
    wronskian (fun j y => u y * f j y) z = u z ^ n * wronskian f z := by
  -- The `k`-th derivative of `u * f r` is `∑_i L k i * f r ^(i)` with `L` lower triangular.
  set L : ℕ → ℕ → 𝕜 := fun k i => ∑ m ∈ range (k + 1),
    if k - m = i then (k.choose m : 𝕜) * iteratedDeriv m u z else 0
  have hL : ∀ k i : ℕ, k < i → L k i = 0 := fun k i hki =>
    Finset.sum_eq_zero fun m _ => ite_eq_right (by omega)
  have hdiag : ∀ k : ℕ, L k k = u z := by
    intro k
    simp only [L]
    rw [Finset.sum_eq_single 0 (fun m hm hm0 => ite_eq_right (by simp at hm; omega))
      (fun h => absurd (Finset.mem_range.mpr k.succ_pos) h)]
    simp
  have hA : ∀ r k : Fin n, iteratedDeriv k (fun y => u y * f r y) z =
      ∑ i ∈ range n, L k i * iteratedDeriv (i % n) (f r) z := by
    intro r k
    have hl := iteratedDeriv_mul (n := k) (contDiffAt_of_lt hu k.isLt)
      (contDiffAt_of_lt (hf r) k.isLt)
    rw [show (fun y => u y * f r y) = u * f r from rfl, hl]
    simp only [L, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by simp at hm; omega)),
      Nat.mod_eq_of_lt (by simp at hm; omega)]
  have := det_eq_prod_mul_det (A := Matrix.of fun r k : Fin n =>
      iteratedDeriv k (fun y => u y * f r y) z)
    (B := Matrix.of fun i j : Fin n => iteratedDeriv j (f i) z) L hL (fun r k => by
      simp only [Matrix.of_apply, hA])
  rw [wronskian, this, wronskian]
  simp [hdiag]

/-! ### Change of variable -/

namespace Wronskian

/-- An ordered partition of `k` into `k` parts is the partition into singletons. -/
private theorem eq_atomic_of_length_eq {k : ℕ} (c : OrderedFinpartition k) (h : c.length = k) :
    c = OrderedFinpartition.atomic k := by
  have hsum : ∑ j, c.partSize j = k := by
    have hcard := Fintype.card_congr c.equivSigma
    rw [Fintype.card_sigma, Fintype.card_fin] at hcard
    simpa [Fintype.card_fin] using hcard
  obtain ⟨length, partSize, hpos, emb, _, hparts, _, _⟩ := c
  change length = k at h
  subst h
  have hps : ∀ j, partSize j = 1 := by
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin length)), (1 : ℕ) ≤ partSize j :=
      fun j _ => hpos j
    have hsum1 : ∑ _j : Fin length, (1 : ℕ) = ∑ j, partSize j := by simpa using hsum.symm
    exact fun j => ((Finset.sum_eq_sum_iff_of_le hle).mp hsum1 j (Finset.mem_univ j)).symm
  obtain rfl : partSize = fun _ => 1 := funext hps
  -- `m ↦ emb m 0` is a strictly increasing map `Fin length → Fin length`, hence the identity.
  have hmono : StrictMono fun m : Fin length => emb m 0 := by
    intro a b hab
    simpa using hparts hab
  have hid : ∀ m, emb m 0 = m := by
    have hbij : Function.Bijective fun m : Fin length => emb m 0 :=
      Finite.injective_iff_bijective.mp hmono.injective
    have hsumEq : ∑ m : Fin length, (emb m 0).val = ∑ m : Fin length, m.val :=
      Fintype.sum_bijective _ hbij _ _ fun _ => rfl
    have hall := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun m : Fin length => m.val) (g := fun m => (emb m 0).val)
      (fun m _ => hmono.id_le m)).mp hsumEq.symm
    exact fun m => Fin.ext (hall m (Finset.mem_univ m)).symm
  have hemb : emb = fun m _ => m := by
    funext m x
    rw [Subsingleton.elim x 0, hid]
  subst hemb
  rfl

/-- The coefficient of `g ^(i) (T w)` in Faà di Bruno's formula for `(g ∘ T) ^(k) (w)`. -/
private noncomputable def faaCoeff (T : 𝕜 → 𝕜) (w : 𝕜) (k i : ℕ) : 𝕜 :=
  ∑ p : OrderedFinpartition k, if p.length = i then ∏ j, iteratedDeriv (p.partSize j) T w else 0

private theorem faaCoeff_of_lt (T : 𝕜 → 𝕜) (w : 𝕜) {k i : ℕ} (h : k < i) :
    faaCoeff T w k i = 0 :=
  Finset.sum_eq_zero fun p _ => ite_eq_right (by have := p.length_le; omega)

private theorem faaCoeff_self (T : 𝕜 → 𝕜) (w : 𝕜) (k : ℕ) :
    faaCoeff T w k k = deriv T w ^ k := by
  rw [faaCoeff, Finset.sum_eq_single (OrderedFinpartition.atomic k)
    (fun p _ hp => ite_eq_right fun h => hp (eq_atomic_of_length_eq p h)) (by simp)]
  rw [ite_eq_left (show (OrderedFinpartition.atomic k).length = k from rfl)]
  change ∏ _j : Fin k, iteratedDeriv 1 T w = _
  simp

private theorem iteratedDeriv_comp_eq_sum_faaCoeff {g T : 𝕜 → 𝕜} {w : 𝕜} {k m : ℕ}
    (hg : ContDiffAt 𝕜 m g (T w)) (hT : ContDiffAt 𝕜 m T w) (hk : k ≤ m) (hkn : k < n) :
    iteratedDeriv k (g ∘ T) w =
      ∑ i ∈ range n, faaCoeff T w k i * iteratedDeriv (i % n) g (T w) := by
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hg hT (by exact_mod_cast hk)]
  simp only [faaCoeff, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp : p.length < n := lt_of_le_of_lt p.length_le hkn
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hp), Nat.mod_eq_of_lt hp, mul_comm]

end Wronskian

/-- **The Wronskian under a change of variable.** Let `T : 𝕜 → 𝕜` be `C^{n - 1}` at `w` and let
`c : Fin n → 𝕜 → 𝕜` be `C^{n - 1}` at `T w`. Then the Wronskian of the family `fun j => c j ∘ T`
at `w` is `deriv T w ^ (n * (n - 1) / 2) * wronskian c (T w)`. -/
theorem wronskian_comp (c : Fin n → 𝕜 → 𝕜) (T : 𝕜 → 𝕜) {w : 𝕜}
    (hT : ContDiffAt 𝕜 (n - 1 : ℕ) T w) (hc : ∀ j, ContDiffAt 𝕜 (n - 1 : ℕ) (c j) (T w)) :
    wronskian (fun j => c j ∘ T) w = deriv T w ^ (n * (n - 1) / 2) * wronskian c (T w) := by
  have := det_eq_prod_mul_det (A := Matrix.of fun r k : Fin n => iteratedDeriv k (c r ∘ T) w)
    (B := Matrix.of fun i j : Fin n => iteratedDeriv j (c i) (T w)) (faaCoeff T w)
    (fun k i h => faaCoeff_of_lt T w h) (fun r k => by
      simp only [Matrix.of_apply]
      exact iteratedDeriv_comp_eq_sum_faaCoeff (hc r) hT (Nat.le_sub_one_of_lt k.isLt) k.isLt)
  rw [wronskian, this, wronskian]
  congr 1
  simp only [faaCoeff_self, Finset.prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => k) n, Finset.sum_range_id]

/-- **The Wronskian of the coefficients of pulled-back differentials.** Let `T : 𝕜 → 𝕜` be `C^n`
at `w` and let `c : Fin n → 𝕜 → 𝕜` be `C^{n - 1}` at `T w`. Then the Wronskian of the family
`j ↦ (y ↦ deriv T y * c j (T y))` at `w` is `deriv T w ^ (n * (n + 1) / 2) * wronskian c (T w)`.
-/
theorem wronskian_deriv_mul_comp (c : Fin n → 𝕜 → 𝕜) (T : 𝕜 → 𝕜) {w : 𝕜}
    (hT : ContDiffAt 𝕜 n T w) (hc : ∀ j, ContDiffAt 𝕜 (n - 1 : ℕ) (c j) (T w)) :
    wronskian (fun j y => deriv T y * c j (T y)) w =
      deriv T w ^ (n * (n + 1) / 2) * wronskian c (T w) := by
  rcases n with _ | n
  · simp
  have hT' : ContDiffAt 𝕜 (n + 1 - 1 : ℕ) T w := hT.of_le (by exact_mod_cast Nat.sub_le _ 1)
  have hdT : ContDiffAt 𝕜 (n + 1 - 1 : ℕ) (deriv T) w :=
    hT.derivWithin (by simp)
  have hexp : (n + 1) + (n + 1) * (n + 1 - 1) / 2 = (n + 1) * (n + 1 + 1) / 2 := by
    rw [Nat.add_sub_cancel, show (n + 1) * (n + 1 + 1) = (n + 1) * n + 2 * (n + 1) by ring,
      Nat.add_mul_div_left _ _ two_pos]
    ring
  rw [show (fun j y => deriv T y * c j (T y)) = fun j y => deriv T y * (c j ∘ T) y from rfl,
    wronskian_mul_left _ _ hdT fun j => (hc j).comp w hT', wronskian_comp c T hT' hc, ← mul_assoc,
    ← pow_add, hexp]

end MetaMathlibExt
