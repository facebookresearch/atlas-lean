/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.MState
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Meyer–Wallach global entanglement of a pure qubit register

## i. Overview

Deleting the $k$th bit of a pure-state amplitude array leaves two rows, one for each possible
value of that bit. Meyer and Wallach sum the squared absolute values of all two-by-two minors
of these rows. Their invariant $Q$ is four times the average of these sums over the sites.
The same minor sum is the determinant of the one-site reduced density matrix, so
$Q$ is also the average of $2(1-\operatorname{tr}(\rho_k^2))$.

Vanishing of the minors gives exactly the exchange relations for a fully product ket. We use
PhysLib's `Ket.isPiProd_iff_mul_update` for the factorization step; neither deletion row needs
to be nonzero. Factoring a tensor product of local unitaries on the two sides of a deletion
preserves the Gram determinant. The invariant detects failure of full product structure, not
necessarily genuine multipartite entanglement.

## ii. Key results

* `MeyerWallach.purity_formula` relates each wedge mass to the reduced state and gives the mean.
* `MeyerWallach.bounds_and_zeros` gives the unit interval bound and characterizes zero both by
  purity of all one-site reductions and by full tensor product structure.
* `MeyerWallach.local_unitaries` proves invariance under arbitrary independent qubit unitaries.
* `MeyerWallach.ghz_and_w` computes the invariant for the GHZ and single-excitation families.

## iii. Table of contents

* A. Slices, minors and reduced states
* B. Local unitary transformations
* C. The GHZ and single-excitation states

## iv. References

D. A. Meyer and N. R. Wallach, *Global entanglement in multiparticle systems*,
[arXiv:quant-ph/0108104v1](https://arxiv.org/pdf/quant-ph/0108104v1) (2001): deletion maps, p. 2;
wedge sum, definition of $Q$ and Propositions 1–2, p. 3; Proposition 3 and GHZ values, p. 4;
one-excitation plane waves, p. 5. Published in J. Math. Phys. 43 (2002), no. 9, 4273–4278,
[DOI](https://doi.org/10.1063/1.1497700). The one-site purity identity is proved here.
-/

@[expose] public section

noncomputable section

open Finset Matrix Complex
open scoped Matrix ComplexOrder

namespace MeyerWallach

/-! ## A. Slices, minors and reduced states -/

/-- A single computational bit. -/
private abbrev Q :=
  Fin 2

/-- Computational basis of a qubit register. -/
private abbrev Word (n : ℕ) :=
  Fin n → Q

/-- The rows obtained by inserting the selected bit in all shorter words. -/
private def slice {n : ℕ} (ψ : Ket (Word (n + 1))) (k : Fin (n + 1)) :
    Matrix Q (Word n) ℂ :=
  .of fun a x ↦ ψ (k.insertNth a x)

/-- Retain a single qubit using an equivalence that puts it first and groups the
remaining coordinates into the second factor. -/
def oneSiteStateOfSplit {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (ψ : Ket (ι → Fin 2)) (split : (Fin 2 × β) ≃ (ι → Fin 2)) : MState (Fin 2) :=
  ((MState.pure ψ).relabel split).traceRight

/-- **One-site density state.** For a normalized ket on $N$ qubits, move site $k$ to the
first position and trace out the other $N-1$ sites. The two-by-two Gram matrix of its deletion
rows is the density matrix of the remaining qubit.

Source: D. A. Meyer and N. R. Wallach, *Global entanglement in multiparticle systems*,
[arXiv:quant-ph/0108104v1 (2001), deletion map,
p. 2](https://arxiv.org/pdf/quant-ph/0108104v1#page=2); published in J. Math. Phys. 43 (2002),
no. 9, 4273–4278, [DOI](https://doi.org/10.1063/1.1497700). This computational-basis reduction is
defined here. -/
def oneSiteState {n : ℕ} (ψ : Ket (Fin (n + 1) → Fin 2)) (k : Fin (n + 1)) : MState (Fin 2) :=
  oneSiteStateOfSplit ψ (k.insertNthEquiv (fun _ ↦ Fin 2))

private lemma gram {n : ℕ} (ψ : Ket (Word (n + 1))) (k : Fin (n + 1)) :
    (oneSiteState ψ k).m = slice ψ k * (slice ψ k)ᴴ := by ext a b; rfl

/-- Alternating product associated to a pair of columns. -/
private def minor {J : Type*} (A : Matrix Q J ℂ) (x y : J) :=
  A 0 x * A 1 y - A 0 y * A 1 x

/-- Half the sum over ordered column pairs of the squared minors. -/
private def D {J : Type*} [Fintype J] (A : Matrix Q J ℂ) : ℝ :=
  (∑ x, ∑ y, Complex.normSq (minor A x y)) / 2

/-- **Squared wedge mass of two complex rows.** For a matrix $A$ with rows $u,v$, sum
$|u_x v_y-u_y v_x|^2$ over distinct column pairs. The ordered double sum is divided by two:
each unordered pair contributes twice and equal columns give zero.

Source: D. A. Meyer and N. R. Wallach, *Global entanglement in multiparticle systems*,
[arXiv:quant-ph/0108104v1 (2001), definitions and Propositions 1–2,
p. 3](https://arxiv.org/pdf/quant-ph/0108104v1#page=3); published in J. Math. Phys. 43 (2002),
no. 9, 4273–4278, [DOI](https://doi.org/10.1063/1.1497700). This order-independent form of $D$ is
defined here. -/
def wedgeMass {J : Type*} [Fintype J] (A : Matrix (Fin 2) J ℂ) : ℝ :=
  (∑ x, ∑ y, Complex.normSq (A 0 x * A 1 y - A 0 y * A 1 x)) / 2

private lemma Dnn {J : Type*} [Fintype J] (A : Matrix Q J ℂ) : 0 ≤ D A := by
  exact
    div_nonneg (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ Complex.normSq_nonneg _)
      (by norm_num)

private lemma d0 {J : Type*} [Fintype J] (A : Matrix Q J ℂ) :
    D A = 0 ↔ ∀ x y, minor A x y = 0 := by
  simp only [D, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]
  constructor
  · intro h x y
    have hx :=
      congrFun
        ((Fintype.sum_eq_zero_iff_of_nonneg
              (fun i ↦ sum_nonneg (fun j _ ↦ Complex.normSq_nonneg (minor A i j)))).mp
          h)
        x
    exact
      Complex.normSq_eq_zero.mp
        (congrFun
          ((Fintype.sum_eq_zero_iff_of_nonneg
                (fun j ↦ Complex.normSq_nonneg (minor A x j))).mp
            hx)
          y)
  · intro h; simp [h]

/-- One term in the expanded two-row Gram determinant. -/
private def quad {J : Type*} (A : Matrix Q J ℂ) (x y : J) :=
  A 0 x * star (A 0 x) * (A 1 y * star (A 1 y)) -
    A 0 x * star (A 1 x) * (A 1 y * star (A 0 y))

private lemma expand {J : Type*} (A : Matrix Q J ℂ) (x y : J) :
    (Complex.normSq (minor A x y) : ℂ) = quad A x y + quad A y x := by
  rw [Complex.normSq_eq_conj_mul_self]; simp [minor, quad, map_sub, map_mul]; ring

private lemma detD {J : Type*} [Fintype J] (A : Matrix Q J ℂ) : (D A : ℂ) = (A * Aᴴ).det := by
  unfold D; push_cast; rw [div_eq_iff (by norm_num : (2 : ℂ) ≠ 0), Matrix.det_fin_two]
  simp_rw [expand]; simp only [sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y ↦ quad A y x)]
  simp only [quad, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private lemma red_purity (A : MState Q) : (A.purity : ℝ) = (A.m * A.m).trace.re := by rfl

private lemma det_trace (A : Matrix Q Q ℂ) : 2 * A.det = A.trace ^ 2 - (A * A).trace := by
  simp [Matrix.det_fin_two, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma local_id {n : ℕ} (ψ : Ket (Word (n + 1))) (k : Fin (n + 1)) :
    4 * D (slice ψ k) = 2 * (1 - ((oneSiteState ψ k).purity : ℝ)) := by
  have hh := det_trace (oneSiteState ψ k).m; rw [MState.tr', one_pow, gram, ← detD] at hh
  have hh' := congrArg Complex.re hh
  norm_num [Complex.sub_re, Complex.mul_re] at hh'
  rw [red_purity, gram]; linarith

private lemma det_le (A : MState Q) : A.m.det.re ≤ 1 / 4 := by
  have ha := (Complex.nonneg_iff.mp (A.psd.diag_nonneg (i := 0))).2
  have hb := (Complex.nonneg_iff.mp (A.psd.diag_nonneg (i := 1))).2
  have hc : A.m 1 0 = (starRingEnd ℂ) (A.m 0 1) := (congrFun₂ A.Hermitian.eq 1 0).symm
  have ht := congrArg Complex.re A.tr'; simp [Matrix.trace, Fin.sum_univ_two] at ht
  rw [Matrix.det_fin_two, hc]; simp [Complex.mul_re, ← ha, ← hb]
  nlinarith [sq_nonneg ((A.m 0 0).re - (A.m 1 1).re), sq_nonneg (A.m 0 1).re,
    sq_nonneg (A.m 0 1).im]

/-- Four times the mean of the one-site wedge masses. -/
private def score {n : ℕ} (ψ : Ket (Word (n + 1))) :=
  (4 / (n + 1 : ℝ)) * ∑ k, D (slice ψ k)

/-- **Meyer–Wallach global entanglement.** For a normalized pure state on $N$ qubits,
form the two deletion rows at each site by holding that bit at $0$ or $1$. The invariant $Q$
is $4/N$ times the sum of their squared wedge masses. The definition also covers one qubit,
for which each deletion matrix has only one column.

Source: D. A. Meyer and N. R. Wallach, *Global entanglement in multiparticle systems*,
[arXiv:quant-ph/0108104v1 (2001), definitions and Propositions 1–2,
p. 3](https://arxiv.org/pdf/quant-ph/0108104v1#page=3); published in J. Math. Phys. 43 (2002),
no. 9, 4273–4278, [DOI](https://doi.org/10.1063/1.1497700). -/
def globalQ {n : ℕ} (ψ : Ket (Fin (n + 1) → Fin 2)) : ℝ :=
  (4 / (n + 1 : ℝ)) * ∑ k : Fin (n + 1), wedgeMass
    (Matrix.of fun (a : Fin 2) (x : Fin n → Fin 2) ↦ ψ (k.insertNth a x))

private lemma bounds {n : ℕ} (ψ : Ket (Word (n + 1))) : 0 ≤ score ψ ∧ score ψ ≤ 1 := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hb (k : Fin (n + 1)) : D (slice ψ k) ≤ 1 / 4 := by
    have h := det_le (oneSiteState ψ k)
    rw [gram, ← detD] at h; exact h
  have hs := Finset.sum_le_sum (s := univ) (fun k _ ↦ hb k)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hs
  refine ⟨mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ Dnn _), ?_⟩
  unfold score; rw [div_mul_eq_mul_div, div_le_iff₀ hp]; linarith

private lemma zeros {n : ℕ} (ψ : Ket (Word (n + 1))) :
    score ψ = 0 ↔ ∀ k, D (slice ψ k) = 0 := by
  have hp : 4 / (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [score, mul_eq_zero, hp, false_or]
  rw [Fintype.sum_eq_zero_iff_of_nonneg (fun k ↦ Dnn (slice ψ k))]; exact funext_iff

-- Vanishing of both-row minors gives every one-site exchange identity. PhysLib's factorization
-- theorem turns all of them together into one product of normalized kets.
private lemma product {n : ℕ} (ψ : Ket (Word (n + 1))) : score ψ = 0 ↔ ψ.IsPiProd := by
  rw [zeros, Ket.isPiProd_iff_mul_update]; constructor
  · intro h k a b x y; have hm := (d0 _).mp (h k) (k.removeNth x) (k.removeNth y)
    simp only [minor, slice, Matrix.of_apply, Fin.insertNth_removeNth, sub_eq_zero] at hm
    rw [mul_comm (ψ (Function.update y k 0))] at hm; fin_cases a <;> fin_cases b
    · rfl
    · exact hm
    · exact hm.symm
    · rfl
  · intro h k; apply (d0 _).mpr; intro x y
    have hh := h k 0 1 (k.insertNth (0 : Q) x) (k.insertNth (0 : Q) y)
    simpa [minor, slice, sub_eq_zero, mul_comm] using hh

private lemma purecuts {n : ℕ} (ψ : Ket (Word (n + 1))) :
    score ψ = 0 ↔ ∀ k, ∃ v, oneSiteState ψ k = MState.pure v := by
  rw [zeros]; apply forall_congr'; intro k; rw [MState.pure_iff_purity_one]
  have h := local_id ψ k; constructor
  · intro z; apply Subtype.ext; change ((oneSiteState ψ k).purity : ℝ) = 1; linarith
  · intro eq; rw [eq] at h; change 4 * D _ = 2 * (1 - 1) at h; linarith

private lemma orderedD {J : Type*} [Fintype J] [LinearOrder J] (A : Matrix Q J ℂ) :
    D A = ∑ x, ∑ y with x < y, Complex.normSq (minor A x y) := by
  let t (x y : J) := if x < y then Complex.normSq (minor A x y) else 0
  have h (x y : J) : Complex.normSq (minor A x y) = t x y + t y x := by
    rcases lt_trichotomy x y with h | rfl | h
    · simp [t, h, not_lt.mpr h.le]
    · simp [t, minor]
    · have e : minor A x y = -minor A y x := by unfold minor; ring
      simp only [t, ite_eq_right (not_lt.mpr h.le), ite_eq_left h, zero_add]; rw [e]; simp
  unfold D; rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
  have hs : (∑ x, ∑ y, Complex.normSq (minor A x y)) = ∑ x, ∑ y, (t x y + t y x) := by
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; exact h x y
  rw [hs]; simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y ↦ t y x)]; simp only [t, Finset.sum_filter]; ring

/-- **Squared minors and the Gram determinant.** For a two-row complex matrix $A$, the wedge
mass $D$ equals $\det(AA^*)$. In any linear order on the column labels, it is precisely the
sum of the squared absolute minors over $x<y$, counting each pair once.

Source: D. A. Meyer and N. R. Wallach, *Global entanglement in multiparticle systems*,
[arXiv:quant-ph/0108104v1 (2001), definitions and Propositions 1–2,
p. 3](https://arxiv.org/pdf/quant-ph/0108104v1#page=3); published in J. Math. Phys. 43 (2002),
no. 9, 4273–4278, [DOI](https://doi.org/10.1063/1.1497700). The order-free form and the Gram
determinant identity are proved here. -/
lemma minors_and_gram {J : Type*} [Fintype J] [LinearOrder J] (A : Matrix (Fin 2) J ℂ) :
    (wedgeMass A : ℂ) = (A * Aᴴ).det ∧
    wedgeMass A = ∑ x, ∑ y with x < y, Complex.normSq (A 0 x * A 1 y - A 0 y * A 1 x) :=
  ⟨detD A, orderedD A⟩

/-- **One-qubit purity formula.** For a normalized pure state on $N\ge1$ qubits, $D_k$ is
both the wedge mass of the two rows obtained by deleting site $k$ and the determinant of
its one-qubit reduced state $\rho_k$. Thus $4D_k=2(1-\operatorname{tr}(\rho_k^2))$ and
$Q$ is twice the mean of $1-\operatorname{tr}(\rho_k^2)$ over the qubits.

Source: D. A. Meyer and N. R. Wallach, *Global entanglement in multiparticle systems*,
[arXiv:quant-ph/0108104v1 (2001), definitions and Propositions 1–2,
p. 3](https://arxiv.org/pdf/quant-ph/0108104v1#page=3); published in J. Math. Phys. 43 (2002),
no. 9, 4273–4278, [DOI](https://doi.org/10.1063/1.1497700). The reduced-density formula is proved
here.
-/
lemma purity_formula {n : ℕ} (ψ : Ket (Fin (n + 1) → Fin 2)) :
    (∀ k, let A := Matrix.of fun (a : Fin 2) (x : Fin n → Fin 2) ↦ ψ (k.insertNth a x)
      (wedgeMass A : ℂ) = (oneSiteState ψ k).m.det ∧
      4 * wedgeMass A = 2 * (1 - ((oneSiteState ψ k).purity : ℝ))) ∧
    globalQ ψ = (2 / (n + 1 : ℝ)) * ∑ k, (1 - ((oneSiteState ψ k).purity : ℝ)) := by
  constructor
  · intro k; dsimp only; refine ⟨?_, local_id ψ k⟩; rw [gram]; exact detD _
  · have eq (k : Fin (n + 1)) : 4 * D (slice ψ k) =
        2 * (1 - ((oneSiteState ψ k).purity : ℝ)) := local_id ψ k
    have h := Finset.sum_congr (s₁ := univ) rfl (fun k _ ↦ eq k)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h
    change (4 / (n + 1 : ℝ)) * (∑ k, D (slice ψ k)) = _
    linear_combination (norm := ring) ((n : ℝ) + 1)⁻¹ * h

/-- **Range and vanishing of global entanglement.** On normalized pure $N$-qubit states,
$0\le Q\le1$. The value is zero exactly when the ket factors as a tensor product of $N$
normalized one-qubit kets, or equivalently when each one-site reduced density state is pure.
This criterion concerns full product structure; it does not test only a specified bipartition.

Source: D. A. Meyer and N. R. Wallach, *Global entanglement in multiparticle systems*,
[arXiv:quant-ph/0108104v1 (2001), Propositions 2–3 and GHZ examples,
pp. 3–4](https://arxiv.org/pdf/quant-ph/0108104v1#page=4); published in J. Math. Phys. 43 (2002),
no. 9, 4273–4278, [DOI](https://doi.org/10.1063/1.1497700). Proposition 2 gives the full-product
criterion. The one-site purity formulation and one-qubit boundary case are proved here. -/
theorem bounds_and_zeros {n : ℕ} (ψ : Ket (Fin (n + 1) → Fin 2)) :
    0 ≤ globalQ ψ ∧ globalQ ψ ≤ 1 ∧ (globalQ ψ = 0 ↔ ψ.IsPiProd) ∧
      (globalQ ψ = 0 ↔ ∀ k, ∃ v, oneSiteState ψ k = MState.pure v) :=
  ⟨(bounds ψ).1, (bounds ψ).2, product ψ, purecuts ψ⟩

/-! ## B. Local unitary transformations -/

/-- Tensor product of all local unitary matrices. -/
private def big {n : ℕ} (U : Fin n → Matrix.unitaryGroup Q ℂ) :
    Matrix (Word n) (Word n) ℂ :=
  Matrix.piProd (fun i ↦ (U i).val)

private lemma bigU {n : ℕ} (U : Fin n → Matrix.unitaryGroup Q ℂ) : (big U)ᴴ * big U = 1 := by
  ext x y
  change
    (∑ z : Word n, star (∏ i, (U i).val (z i) (x i)) * (∏ i, (U i).val (z i) (y i))) = _
  simp_rw [star_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a ↦ star ((U i).val a (x i)) * (U i).val a (y i))]
  have e (i : Fin n) :
    (∑ a : Q, star ((U i).val a (x i)) * (U i).val a (y i)) =
      (1 : Matrix Q Q ℂ) (x i) (y i) :=
    congrFun₂ (U i).property.1 _ _
  simp_rw [e, Matrix.one_apply]; by_cases h : x = y
  · subst y; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h; rw [ite_eq_right h]
    apply Finset.prod_eq_zero (mem_univ i); simp [hi]

/-- Normalized ket after applying a tensor product of unitaries. -/
private def act {n : ℕ} (U : Fin n → Matrix.unitaryGroup Q ℂ) (ψ : Ket (Word n)) :
    Ket (Word n) where
  vec := big U *ᵥ ψ.vec
  normalized' := by
    have eq : star (big U *ᵥ ψ.vec) ⬝ᵥ (big U *ᵥ ψ.vec) = star ψ.vec ⬝ᵥ ψ.vec := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, bigU,
        Matrix.one_mulVec]
    have mass (w : Word n → ℂ) : (star w ⬝ᵥ w) = (∑ i, ‖w i‖ ^ 2 : ℝ) := by
      push_cast
      simp only [dotProduct, Pi.star_apply]; apply sum_congr rfl; intro i _
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_conj_mul_self]
      rfl
    rw [mass, mass] at eq; exact (Complex.ofReal_injective eq).trans ψ.normalized'

-- On a single-site flattening the tensor unitary acts on the left and on the right.
private lemma transformed {n : ℕ} (U : Fin (n + 1) → Matrix.unitaryGroup Q ℂ)
    (ψ : Ket (Word (n + 1))) (k : Fin (n + 1)) :
    slice (act U ψ) k = (U k).val * slice ψ k * (big (U ∘ k.succAbove))ᵀ := by
  ext a x
  let e := Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ Q) k
  change (∑ z : Word (n + 1), big U (k.insertNth a x) z * ψ z) = _
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j b ↦ _ * _ * (big (U ∘ k.succAbove)) x j)]
  apply sum_congr rfl; intro b _; apply sum_congr rfl; intro y _
  change
    (∏ i,
          (U i).val (k.insertNth (α := fun _ ↦ Q) a x i)
            (k.insertNth (α := fun _ ↦ Q) b y i)) *
        ψ (k.insertNth b y) =
      _
  rw [Fin.prod_univ_succAbove _ k]
  simp [slice, big, Matrix.piProd, mul_comm, mul_left_comm, mul_assoc]

private lemma inv {n : ℕ} (U : Fin (n + 1) → Matrix.unitaryGroup Q ℂ)
    (ψ : Ket (Word (n + 1))) : score (act U ψ) = score ψ := by
  unfold score; apply congrArg (fun z : ℝ ↦ 4 / ((n : ℝ) + 1) * z); apply sum_congr rfl
  intro k _; apply Complex.ofReal_injective; rw [detD, detD, transformed]
  let V := big (U ∘ k.succAbove); let B := (U k).val; let A := slice ψ k
  change (B * A * Vᵀ * (B * A * Vᵀ)ᴴ).det = (A * Aᴴ).det
  have hv : Vᵀ * (Vᵀ)ᴴ = 1 := by
    rw [show (Vᵀ)ᴴ = Vᴴᵀ from rfl]
    have he := congrArg Matrix.transpose (bigU (U ∘ k.succAbove))
    simpa [Matrix.transpose_mul, V] using he
  have he : B * A * Vᵀ * (B * A * Vᵀ)ᴴ = B * (A * Aᴴ) * Bᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ, hv, Matrix.one_mul]
  rw [he, Matrix.det_mul, Matrix.det_mul]; have hd := congrArg Matrix.det (U k).property.1
  change (Bᴴ * B).det = (1 : Matrix Q Q ℂ).det at hd
  rw [Matrix.det_mul, Matrix.det_one] at hd
  linear_combination (norm := ring) (A * Aᴴ).det * hd

/-- **Local-unitary invariance.** Choose a two-by-two unitary $U_k$ independently at every
site of a normalized pure qubit state $\psi$. Acting on the register by their tensor product
gives a normalized ket, and its Meyer–Wallach global entanglement equals $Q(\psi)$.
No determinant-one restriction is imposed on the local transformations.

Source: D. A. Meyer and N. R. Wallach, *Global entanglement in multiparticle systems*,
[arXiv:quant-ph/0108104v1 (2001), definitions and Propositions 1–2,
p. 3](https://arxiv.org/pdf/quant-ph/0108104v1#page=3); published in J. Math. Phys. 43 (2002),
no. 9, 4273–4278, [DOI](https://doi.org/10.1063/1.1497700). -/
theorem local_unitaries {n : ℕ} (U : Fin (n + 1) → Matrix.unitaryGroup (Fin 2) ℂ)
    (ψ : Ket (Fin (n + 1) → Fin 2)) :
    let w := Matrix.piProd (fun i ↦ (U i).val) *ᵥ ψ.vec
    (∃ φ : Ket (Fin (n + 1) → Fin 2), φ.vec = w) ∧
      ∀ φ : Ket (Fin (n + 1) → Fin 2), φ.vec = w → globalQ φ = globalQ ψ := by
  refine ⟨⟨act U ψ, rfl⟩, ?_⟩; intro φ h
  have e : φ = act U ψ := Ket.ext (congrFun h)
  rw [e]; exact inv U ψ

/-! ## C. The GHZ and single-excitation states -/

/-- Amplitude supported on the image of a family of words. -/
private def amp {I K : Type*} [Fintype I] [DecidableEq K] (f : I → K) (c : ℝ) (w : K) :
    ℂ :=
  if w ∈ univ.image f then c else 0

/-- Common normalization factor for a uniform superposition. -/
private def normc (I : Type*) [Fintype I] :=
  (Real.sqrt (Fintype.card I))⁻¹

private lemma csq (I : Type*) [Fintype I] :
    normc I ^ 2 = (Fintype.card I : ℝ)⁻¹ := by simp [normc, inv_pow, Real.sq_sqrt]

/-- Uniform superposition on an injectively labelled set of basis words. -/
private def uniformKet {I K : Type*} [Fintype I] [Nonempty I] [Fintype K] [DecidableEq K]
    (f : I → K) (hf : Function.Injective f) : Ket K
    where
  vec := amp f (normc I)
  normalized' := by
    classical
    simp only [amp, apply_ite (fun z : ℂ ↦ ‖z‖), norm_zero, ite_pow,
      zero_pow (by decide : 2 ≠ 0), Complex.norm_real, Real.norm_eq_abs, sq_abs, csq]
    rw [← sum_filter]; simp [Finset.card_image_of_injective _ hf, Fintype.card_ne_zero]

private lemma ampSum {I K : Type*} [Fintype I] [DecidableEq K] (f : I → K)
    (hf : Function.Injective f) (c : ℝ) (w : K) :
    amp f c w = ∑ i : I, if f i = w then (c : ℂ) else 0 := by
  classical
  by_cases h : w ∈ univ.image f
  · obtain ⟨j, _, rfl⟩ := mem_image.mp h; simp [amp, hf.eq_iff]
  · have ne (i : I) : f i ≠ w := fun hi ↦ h (mem_image.mpr ⟨i, mem_univ _, hi⟩)
    simp [amp, h, ne]

/-- Bit-incidence matrix of a family of words, weighted by a real amplitude. -/
private def F {I : Type*} {n : ℕ} (f : I → Word (n + 1)) (k : Fin (n + 1)) (c : ℝ) :
    Matrix Q I ℂ :=
  .of fun a i ↦ if f i k = a then c else 0

/-- Incidence matrix of their remaining words after deleting the chosen site. -/
private def R {I : Type*} {n : ℕ} (f : I → Word (n + 1)) (k : Fin (n + 1)) :
    Matrix I (Word n) ℂ :=
  .of fun i w ↦ if k.removeNth (f i) = w then 1 else 0

private lemma rows {I : Type*} [Fintype I] [Nonempty I] {n : ℕ} (f : I → Word (n + 1))
    (hf : Function.Injective f) (k : Fin (n + 1)) :
    slice (uniformKet f hf) k = F f k (normc I) * R f k := by
  ext a x
  change amp f _ (k.insertNth a x) = _; rw [ampSum f hf, Matrix.mul_apply]
  apply sum_congr rfl; intro i _; simp only [F, R, Matrix.of_apply]
  by_cases h : f i k = a <;> by_cases h' : k.removeNth (f i) = x <;>
    simp [Fin.eq_insertNth_iff, h, h']

-- Distinct remaining words make the rows of the incidence matrix orthonormal.
private lemma rr {I : Type*} [DecidableEq I] {n : ℕ} (f : I → Word (n + 1))
    (k : Fin (n + 1)) (hi : Function.Injective (fun i ↦ k.removeNth (f i))) :
    R f k * (R f k)ᴴ = 1 := by
  ext i j
  simp [Matrix.mul_apply, R, Matrix.conjTranspose_apply, Matrix.one_apply, hi.eq_iff,
    eq_comm]

private lemma diagF {I : Type*} [Fintype I] [Nonempty I] {n : ℕ}
    (f : I → Word (n + 1)) (hf : Function.Injective f) (k : Fin (n + 1))
    (hi : Function.Injective (fun i ↦ k.removeNth (f i))) :
    (oneSiteState (uniformKet f hf) k).m = (F f k (normc I)) * (F f k (normc I))ᴴ := by
  classical
  rw [gram, rows, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R f k),
    rr f k hi, Matrix.one_mul]

/-- A word all of whose qubits have the same computational value. -/
private def constants {n : ℕ} (a : Q) : Word n := fun _ ↦ a

private lemma cinj {n : ℕ} [Nonempty (Fin n)] : Function.Injective (@constants n) :=
  fun _ _ h ↦ congrFun h (Classical.arbitrary (Fin n))

/-- Uniform superposition of the two constant words. -/
private def ghz (n : ℕ) :=
  uniformKet (@constants (n + 1)) cinj

/-- Word excited only at the selected site. -/
private def exc {n : ℕ} (i : Fin n) : Word n := fun j ↦ if i = j then 1 else 0

private lemma einj {n : ℕ} : Function.Injective (@exc n) := by
  intro i j h; by_contra ne
  have eq := congrFun h i; simp [exc, Ne.symm ne] at eq

/-- Uniform superposition of all single-excitation words. -/
private def wket (n : ℕ) :=
  uniformKet (@exc (n + 1)) einj

/-- **Balanced GHZ ket.** On $N\ge1$ qubits put equal positive amplitudes $1/\sqrt2$ on
the all-zero and all-one words and zero on every other word.

Source: D. A. Meyer and N. R. Wallach, *Global entanglement in multiparticle systems*,
[arXiv:quant-ph/0108104v1 (2001), Propositions 2–3 and GHZ examples,
pp. 3–4](https://arxiv.org/pdf/quant-ph/0108104v1#page=4); published in J. Math. Phys. 43 (2002),
no. 9, 4273–4278, [DOI](https://doi.org/10.1063/1.1497700). -/
def ghzKet (n : ℕ) : Ket (Fin (n + 1) → Fin 2) where
  vec w := if w ∈ univ.image (fun a : Fin 2 ↦ fun _ : Fin (n + 1) ↦ a) then
    (((Real.sqrt (Fintype.card (Fin 2)))⁻¹ : ℝ) : ℂ) else 0
  normalized' := by exact (ghz n).normalized'

/-- **Uniform single-excitation ket.** On $N\ge1$ qubits put amplitude $1/\sqrt N$ on each
word with exactly one bit equal to $1$, and zero elsewhere. This is the W state, with all
phases zero.

Source: D. A. Meyer and N. R. Wallach, *Global entanglement in multiparticle systems*,
[arXiv:quant-ph/0108104v1 (2001), GHZ examples and one-excitation plane waves,
pp. 4–5](https://arxiv.org/pdf/quant-ph/0108104v1#page=5); published in J. Math. Phys. 43 (2002),
no. 9, 4273–4278, [DOI](https://doi.org/10.1063/1.1497700). -/
def wKet (n : ℕ) : Ket (Fin (n + 1) → Fin 2) where
  vec w := if w ∈ univ.image (fun i : Fin (n + 1) ↦ fun j ↦ if i = j then (1 : Fin 2) else 0)
    then (((Real.sqrt (Fintype.card (Fin (n + 1))))⁻¹ : ℝ) : ℂ) else 0
  normalized' := by exact (wket n).normalized'

private lemma exc_rest {n : ℕ} (k : Fin (n + 1)) :
    Function.Injective (fun i ↦ k.removeNth (exc i)) := by
  intro i j e; by_contra h
  have same (a : Fin (n + 1)) (ha : a ≠ k) : exc i a = exc j a := by
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha; exact congrFun e b
  by_cases hik : i = k
  · have h' : j ≠ k := by simpa [hik] using Ne.symm h
    have eq := same j h'; simp [exc, h] at eq
  · have eq := same i hik; simp [exc, Ne.symm h] at eq

private lemma gred {n : ℕ} [Nonempty (Fin n)] (k : Fin (n + 1)) :
    (oneSiteState (ghz n) k).m = (1 / 2 : ℂ) • 1 := by
  rw [ghz, diagF _ _ _ (show Function.Injective (@constants n) from cinj)]; ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [F, constants, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, normc, Q, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]

private lemma wred {n : ℕ} (k : Fin (n + 1)) :
    (oneSiteState (wket n) k).m = Matrix.diagonal ![((n : ℂ) / (n + 1)), 1 / (n + 1)] := by
  rw [wket, diagF _ _ _ (exc_rest k)]; have hcard : (univ.erase k).card = n := by simp
  have sqc : (normc (Fin (n + 1)) : ℂ) * (normc (Fin (n + 1)) : ℂ) = 1 / (n + 1) := by
    rw [← Complex.ofReal_mul, ← sq, csq]; push_cast; norm_num [one_div]
  let c : ℂ := 1 / (n + 1)
  ext a b; rw [Matrix.mul_apply]
  have h (i : Fin (n + 1)) :
    F exc k (normc (Fin (n + 1))) a i * (F exc k (normc (Fin (n + 1))))ᴴ i b =
      if i = k then (if a = 1 ∧ b = 1 then c else 0)
      else (if a = 0 ∧ b = 0 then c else 0) := by
    by_cases h : i = k <;> fin_cases a <;> fin_cases b <;>
      simp [F, exc, h, Matrix.conjTranspose_apply, sqc, c]
  have hf : univ.filter (fun x : Fin (n + 1) ↦ x = k) = { k } := by ext x; simp
  simp_rw [h]; rw [Finset.sum_ite, hf]
  fin_cases a <;> fin_cases b <;> simp [c, Finset.filter_ne', hcard, div_eq_mul_inv]

private lemma fromDiag {n : ℕ} (ψ : Ket (Word (n + 1))) (d : ℝ)
    (h : ∀ k, ((oneSiteState ψ k).m.det) = (d : ℂ)) : score ψ = 4 * d := by
  have eq k : D (slice ψ k) = d := by apply Complex.ofReal_injective; rw [detD, ← gram, h]
  simp [score, eq]; field_simp

private lemma ghzVal (n : ℕ) : score (ghz (n + 1)) = 1 := by
  have h :=
    fromDiag (ghz (n + 1)) (1 / 4)
      (by intro k; rw [gred k]; norm_num [Matrix.det_fin_two, Matrix.one_apply])
  linarith

private lemma wVal (n : ℕ) : score (wket n) = 4 * n / (n + 1) ^ 2 := by
  have h :=
    fromDiag (wket n) ((n : ℝ) / (n + 1) ^ 2)
      (by
        intro k; rw [wred k, Matrix.det_fin_two]
        simp only [Matrix.diagonal_apply, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.zero_ne_one, ite_false, zero_mul, sub_zero]
        push_cast; ring_nf; field_simp; ring)
  rw [h]; ring

/-- **Global entanglement of GHZ and W states.** For $N\ge2$ the balanced superposition of
the all-zero and all-one words has $Q=1$. The uniform superposition of the $N$ one-excitation
words has $Q=4(N-1)/N^2$, including $8/9$ on three qubits. Its one-qubit density is diagonal
with probabilities $(N-1)/N$ and $1/N$; the GHZ reductions are maximally mixed.

Source: D. A. Meyer and N. R. Wallach, *Global entanglement in multiparticle systems*,
[arXiv:quant-ph/0108104v1 (2001), GHZ examples and one-excitation plane waves,
pp. 4–5](https://arxiv.org/pdf/quant-ph/0108104v1#page=5); published in J. Math. Phys. 43 (2002),
no. 9, 4273–4278, [DOI](https://doi.org/10.1063/1.1497700). The W state is the zero-momentum member
of the one-excitation plane-wave family. The reduced density matrices in this form are derived here.
-/
theorem ghz_and_w (n : ℕ) :
    (∀ k, (oneSiteState (ghzKet (n + 1)) k).m = (1 / 2 : ℂ) • 1) ∧
    globalQ (ghzKet (n + 1)) = 1 ∧
    (∀ k, (oneSiteState (wKet (n + 1)) k).m =
      Matrix.diagonal ![((n : ℂ) + 1) / (n + 2), 1 / (n + 2)]) ∧
    globalQ (wKet (n + 1)) = 4 * ((n : ℝ) + 1) / (n + 2)^2 := by
  refine ⟨fun k ↦ gred k, ghzVal n, ?_, ?_⟩
  · intro k; change (oneSiteState (wket (n + 1)) k).m = _; rw [wred]; push_cast; ring_nf
  · change score (wket (n + 1)) = _; rw [wVal]; push_cast; ring_nf

end MeyerWallach
