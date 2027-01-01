/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalityReduction.Emission
public import CSLibExt.Computability.Complexity.QMA.Gadgets.ThreeBody

/-!
# Three-body reduction of a 3-local Pauli Hamiltonian

A valid Pauli Hamiltonian $H$ on $N$ qubits with strings of weight at most $3$ becomes a Pauli
Hamiltonian with strings of weight at most $2$ on $N + 3M$ qubits, where $M$ is the number of
strings of weight exactly $3$ (cubic strings).

For a cubic term $c P_0 P_1 P_2$ let $s = \pm 1$ be the sign of $c$ and
$\Pi_0 = (1 + P_0)/2$, $\Pi_1 = (1 + P_1)/2$, $\Pi_2 = (1 - s P_2)/2$, commuting projectors. Then
$$c P_0 P_1 P_2 = Y_c - 8 |c|\, \Pi_0 \Pi_1 \Pi_2, \qquad
  Y_c = |c| (1 + P_0 + P_1 + P_0 P_1) - c (P_2 + P_0 P_2 + P_1 P_2),$$
so $H = Y - \sum_j C_j$ with $Y$ 2-local and every $C_j = 8 |c_j| \Pi_0 \Pi_1 \Pi_2$ the
symmetrized product of $B_{j,0} = \frac{4 |c_j|}{3} \Pi_0$, $B_{j,1} = \Pi_1$, $B_{j,2} = \Pi_2$,
which is positive semidefinite. The parallel three-body gadget of Kempe, Kitaev and Regev at a
rational coupling $t$ then gives a 2-local Hamiltonian whose ground energy is within
$\varepsilon$ of $\lambda(H)$, with no shift. Its terms are again Pauli strings: tensor products of
the 2-local work terms and the mediator operators $1 - Z Z$ and $X$.

The main results are the operator identity between the emitted Pauli Hamiltonian and the gadget
Hamiltonian, the energy estimate, validity and the weight bound $2$.

## References

* J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*,
  SIAM J. Comput. 35 (2006), 1070-1097, arXiv:quant-ph/0406180, Sections 6.2 and 6.3.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalityReduction

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder
open Matrix MathlibExt.Quantum.PauliExpansion MathlibExt.Quantum.PauliXZ
open ThreeBodyGadget SubdivisionGadget

/-! ## Scaling and tensor products of Pauli Hamiltonians -/

/-- **Scaled Hamiltonian.** $a H$. -/
def scaleHam (a : ℚ) (H : PauliHam) : PauliHam := H.map fun t => (a * t.1, t.2)

/-- **Tensor product of Pauli Hamiltonians.** For $H_1$ on the first $n$ qubits and $H_2$ on the
following ones, $H_1 \otimes H_2$: every product of a term of $H_1$ and a term of $H_2$ shifted by
$n$. -/
def tensorHam (n : ℕ) (H₁ H₂ : PauliHam) : PauliHam :=
  H₁.flatMap fun t₁ => H₂.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ++ shiftString n t₂.2)

theorem toOp_scaleHam (n : ℕ) (a : ℚ) (H : PauliHam) :
    toOp n (scaleHam a H) = (((a : ℝ)) : ℂ) • toOp n H := by
  induction H with
  | nil => simp [scaleHam, toOp_nil]
  | cons t H ih =>
    rw [scaleHam, List.map_cons, toOp_cons, ← scaleHam, ih, toOp_cons, smul_add, smul_smul]
    push_cast
    rfl

theorem normBound_scaleHam (a : ℚ) (H : PauliHam) :
    normBound (scaleHam a H) = |a| * normBound H := by
  induction H with
  | nil => simp [scaleHam, normBound]
  | cons t H ih =>
    rw [scaleHam, List.map_cons, normBound_cons, ← scaleHam, ih, normBound_cons, abs_mul]
    ring

private theorem toOp_map_tensor {n : ℕ} (m : ℕ) (c₁ : ℚ) {s₁ : PauliString}
    (hs : ∀ e ∈ s₁, e.1 < n) (H₂ : PauliHam) :
    toOp (n + m) (H₂.map fun t₂ => (c₁ * t₂.1, s₁ ++ shiftString n t₂.2)) =
      (((((c₁ : ℝ)) : ℂ) • stringOp n s₁) ⊗ₖ toOp m H₂).submatrix
        (splitEquiv n m) (splitEquiv n m) := by
  induction H₂ with
  | nil =>
    ext x y
    simp [toOp_nil]
  | cons t₂ H₂ ih =>
    rw [List.map_cons, toOp_cons, ih, toOp_cons, kronecker_add, submatrix_add',
      stringOp_append_shift m _ hs]
    congr 1
    rw [smul_kronecker, kronecker_smul, submatrix_smul', submatrix_smul', smul_smul]
    push_cast
    ring_nf

/-- **Operator of a tensor product.** If every qubit of $H_1$ is below $n$, the operator of
$H_1 \otimes H_2$ on $n + m$ qubits is the tensor product of the operators. -/
theorem toOp_tensorHam {n : ℕ} (m : ℕ) {H₁ : PauliHam} (hH : ∀ t ∈ H₁, ∀ e ∈ t.2, e.1 < n)
    (H₂ : PauliHam) :
    toOp (n + m) (tensorHam n H₁ H₂) =
      (toOp n H₁ ⊗ₖ toOp m H₂).submatrix (splitEquiv n m) (splitEquiv n m) := by
  induction H₁ with
  | nil =>
    ext x y
    simp [tensorHam, toOp_nil]
  | cons t₁ H₁ ih =>
    rw [tensorHam, List.flatMap_cons, toOp_append, ← tensorHam,
      ih fun t ht => hH t (List.mem_cons_of_mem _ ht),
      toOp_map_tensor m t₁.1 (hH t₁ List.mem_cons_self), toOp_cons, add_kronecker,
      submatrix_add']

theorem stringValid_append_shift {n m : ℕ} {s₁ s₂ : PauliString} (h₁ : StringValid n s₁)
    (h₂ : StringValid m s₂) : StringValid (n + m) (s₁ ++ shiftString n s₂) := by
  refine ⟨?_, ?_⟩
  · rw [List.map_append, List.nodup_append, shiftString, List.map_map]
    refine ⟨h₁.1, ?_, ?_⟩
    · have : (s₂.map (Prod.fst ∘ fun e : ℕ × PauliLetter => (n + e.1, e.2))) =
          (s₂.map Prod.fst).map (n + ·) := by
        rw [List.map_map]
        rfl
      rw [this]
      exact h₂.1.map (fun a b h => by simpa using h)
    · intro a ha b hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      obtain ⟨e', -, rfl⟩ := List.mem_map.mp hb
      have := h₁.2 e he
      simp only [Function.comp_apply]
      omega
  · intro e he
    rcases List.mem_append.mp he with he | he
    · have := h₁.2 e he
      omega
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      have := h₂.2 e' he'
      simp only
      omega

theorem valid_tensorHam {n m : ℕ} {H₁ H₂ : PauliHam} (h₁ : Valid n H₁) (h₂ : Valid m H₂) :
    Valid (n + m) (tensorHam n H₁ H₂) := by
  intro t ht
  obtain ⟨t₁, ht₁, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp ht
  exact stringValid_append_shift (h₁ t₁ ht₁) (h₂ t₂ ht₂)

theorem weightLE_tensorHam {n a b : ℕ} {H₁ H₂ : PauliHam} (h₁ : WeightLE a H₁)
    (h₂ : WeightLE b H₂) : WeightLE (a + b) (tensorHam n H₁ H₂) := by
  intro t ht
  obtain ⟨t₁, ht₁, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp ht
  have := h₁ t₁ ht₁
  have := h₂ t₂ ht₂
  simp only [List.length_append, shiftString, List.length_map]
  omega

theorem valid_scaleHam {n : ℕ} (a : ℚ) {H : PauliHam} (h : Valid n H) : Valid n (scaleHam a H) := by
  intro t ht
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
  exact h t' ht'

theorem weightLE_scaleHam {k : ℕ} (a : ℚ) {H : PauliHam} (h : WeightLE k H) :
    WeightLE k (scaleHam a H) := by
  intro t ht
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
  exact h t' ht'

/-! ## Mediator register of the three-body gadget -/

/-- **Index of a mediator qubit.** Mediator qubit $i$ of gadget $j$ is qubit $i + 3 j$. -/
def cfgIdx {M : ℕ} (q : Fin M × Fin 3) : Fin (M * 3) := finProdFinEquiv q

private theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

/-- **Mediator configurations as bit strings.** The bijection between bit strings on $3M$ qubits
and the configurations of the gadget register. -/
def cfgEquiv (M : ℕ) : (Fin (M * 3) → ZMod 2) ≃ Cfg M where
  toFun x q := decide (x (cfgIdx q) = 1)
  invFun c k := if c (finProdFinEquiv.symm k) then 1 else 0
  left_inv x := by
    funext k
    simp only [cfgIdx, Equiv.apply_symm_apply]
    rcases zmod2_cases (x k) with h | h <;> simp [h]
  right_inv c := by
    funext q
    simp only [cfgIdx, Equiv.symm_apply_apply]
    cases c q <;> simp

theorem cfgEquiv_apply {M : ℕ} (x : Fin (M * 3) → ZMod 2) (q : Fin M × Fin 3) :
    cfgEquiv M x q = decide (x (cfgIdx q) = 1) := rfl

private theorem bool_xor_iff (a b : ZMod 2) (f : Bool) :
    (decide (b = 1) = xor (decide (a = 1)) f) ↔ a = b + (if f then 1 else 0) := by
  revert a b f; decide

/-- **The mediator flip as a Pauli string.** -/
theorem pauliX_submatrix_cfgEquiv {M : ℕ} (q : Fin M × Fin 3) :
    (pauliX q).submatrix (cfgEquiv M) (cfgEquiv M) =
      stringOp (M * 3) [((cfgIdx q).val, PauliLetter.X)] := by
  have hx : xVec (M * 3) [((cfgIdx q).val, PauliLetter.X)] = Pi.single (cfgIdx q) 1 :=
    letterVec_single _ _ (cfgIdx q) _
  have hz : zVec (M * 3) [((cfgIdx q).val, PauliLetter.X)] = 0 := by
    rw [zVec, letterVec_single]
    exact Pi.single_zero _
  rw [stringOp, hx, hz]
  ext x y
  unfold hermPauli
  simp only [submatrix_apply, pauliX, permMat, of_apply, Pi.zero_apply, ZMod.val_zero, mul_zero,
    Finset.sum_const_zero, pow_zero, one_smul, pauliXZ_apply, zero_dotProduct]
  congr 1
  apply propext
  rw [funext_iff, funext_iff]
  constructor
  · intro h k
    obtain ⟨r, rfl⟩ : ∃ r, k = cfgIdx r :=
      ⟨finProdFinEquiv.symm k, (Equiv.apply_symm_apply _ _).symm⟩
    have := h r
    simp only [cfgEquiv_apply, flipBit] at this
    rw [bool_xor_iff] at this
    rw [Pi.add_apply, this]
    by_cases hr : r = q
    · subst hr
      simp
    · have hr' : cfgIdx r ≠ cfgIdx q := fun h => hr (finProdFinEquiv.injective h)
      simp [hr, hr']
  · intro h r
    simp only [cfgEquiv_apply, flipBit]
    rw [bool_xor_iff, h (cfgIdx r), Pi.add_apply]
    by_cases hr : r = q
    · subst hr
      simp
    · have hr' : cfgIdx r ≠ cfgIdx q := fun h => hr (finProdFinEquiv.injective h)
      simp [hr, hr']

/-- **The mediator $Z$ as a Pauli string.** -/
theorem pauliZ_submatrix_cfgEquiv {M : ℕ} (q : Fin M × Fin 3) :
    (pauliZ q).submatrix (cfgEquiv M) (cfgEquiv M) =
      stringOp (M * 3) [((cfgIdx q).val, PauliLetter.Z)] := by
  have hx : xVec (M * 3) [((cfgIdx q).val, PauliLetter.Z)] = 0 := by
    rw [xVec, letterVec_single]
    exact Pi.single_zero _
  have hz : zVec (M * 3) [((cfgIdx q).val, PauliLetter.Z)] = Pi.single (cfgIdx q) 1 :=
    letterVec_single _ _ (cfgIdx q) _
  rw [stringOp, hx, hz]
  ext x y
  unfold hermPauli
  simp only [submatrix_apply, pauliZ, diagonal_apply, Pi.zero_apply, ZMod.val_zero, zero_mul,
    Finset.sum_const_zero, pow_zero, one_smul, pauliXZ_apply, add_zero, single_dotProduct,
    one_mul, (cfgEquiv M).injective.eq_iff]
  by_cases h : x = y
  · subst h
    have v1 : (1 : ZMod 2).val = 1 := rfl
    rcases zmod2_cases (x (cfgIdx q)) with h0 | h0 <;> simp [cfgEquiv_apply, h0, v1]
  · simp [h]

/-- **Splitting the register of the three-body gadget.** -/
def tbEquiv (N M : ℕ) : (Fin (N + M * 3) → ZMod 2) ≃ (Fin N → ZMod 2) × Cfg M :=
  (splitEquiv N (M * 3)).trans (Equiv.prodCongr (Equiv.refl _) (cfgEquiv M))

theorem kronecker_submatrix_tbEquiv {N M : ℕ} (A : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ)
    (m : Matrix (Cfg M) (Cfg M) ℂ) :
    (A ⊗ₖ m).submatrix (tbEquiv N M) (tbEquiv N M) =
      (A ⊗ₖ m.submatrix (cfgEquiv M) (cfgEquiv M)).submatrix (splitEquiv N (M * 3))
        (splitEquiv N (M * 3)) := by
  ext x y
  rfl

theorem fin3_forall {Q : Fin 3 → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) : ∀ i, Q i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ## The decomposition of a cubic term -/

/-- **Entry of a cubic string.** -/
def cubicEntry (s : PauliString) (i : ℕ) : ℕ × PauliLetter := s.getD i (0, PauliLetter.X)

/-- **Cubic term.** A term whose string lists exactly three qubits. -/
def IsCubic (t : ℚ × PauliString) : Bool := decide (t.2.length = 3)

/-- **Cubic part.** The terms of weight $3$. -/
def cubicPart (H : PauliHam) : PauliHam := H.filter IsCubic

/-- **Quadratic part.** The terms of weight other than $3$. -/
def quadPart (H : PauliHam) : PauliHam := H.filter fun t => !IsCubic t

/-- **Two-local remainder of a cubic term.** For $c P_0 P_1 P_2$:
$|c| (1 + P_0 + P_1 + P_0 P_1) - c (P_2 + P_0 P_2 + P_1 P_2)$. -/
def yTerms (t : ℚ × PauliString) : PauliHam :=
  [(|t.1|, []), (|t.1|, [cubicEntry t.2 0]), (|t.1|, [cubicEntry t.2 1]),
    (|t.1|, [cubicEntry t.2 0, cubicEntry t.2 1]), (-t.1, [cubicEntry t.2 2]),
    (-t.1, [cubicEntry t.2 0, cubicEntry t.2 2]), (-t.1, [cubicEntry t.2 1, cubicEntry t.2 2])]

/-- **Projector of a letter.** $(1 + \sigma P)/2$ for the one-qubit string $P$. -/
def projList (e : ℕ × PauliLetter) (σ : ℚ) : PauliHam := [(1 / 2, []), (σ / 2, [e])]

/-- **Gadget factors of a cubic term.** $B_0 = \frac{4|c|}{3} \Pi_0$, $B_1 = \Pi_1$,
$B_2 = \Pi_2$. -/
def bList (t : ℚ × PauliString) : Fin 3 → PauliHam :=
  ![scaleHam (4 * |t.1| / 3) (projList (cubicEntry t.2 0) 1), projList (cubicEntry t.2 1) 1,
    projList (cubicEntry t.2 2) (-ratSign t.1)]

/-- **Squares of the gadget factors.** $B_0^2 = \frac{16 c^2}{9} \Pi_0$, $B_1^2 = \Pi_1$,
$B_2^2 = \Pi_2$. -/
def bsqList (t : ℚ × PauliString) : Fin 3 → PauliHam :=
  ![scaleHam ((4 * |t.1| / 3) ^ 2) (projList (cubicEntry t.2 0) 1),
    projList (cubicEntry t.2 1) 1, projList (cubicEntry t.2 2) (-ratSign t.1)]

/-- **Two-local remainder.** The quadratic part followed by the remainders of the cubic terms. -/
def yList (H : PauliHam) : PauliHam := quadPart H ++ (cubicPart H).flatMap yTerms

/-- **Constant one.** -/
def oneList : PauliHam := [(1, [])]

/-- **Pair terms of one gadget.** $(1 - Z_0 Z_1) + (1 - Z_0 Z_2) + (1 - Z_1 Z_2)$ on the
mediators of gadget $j$. -/
def pairsList {M : ℕ} (j : Fin M) : PauliHam :=
  [(1, []), (-1, [((cfgIdx (j, 0)).val, PauliLetter.Z), ((cfgIdx (j, 1)).val, PauliLetter.Z)]),
    (1, []), (-1, [((cfgIdx (j, 0)).val, PauliLetter.Z), ((cfgIdx (j, 2)).val, PauliLetter.Z)]),
    (1, []), (-1, [((cfgIdx (j, 1)).val, PauliLetter.Z), ((cfgIdx (j, 2)).val, PauliLetter.Z)])]

/-- **Flip of one mediator.** -/
def xList {M : ℕ} (q : Fin M × Fin 3) : PauliHam := [(1, [((cfgIdx q).val, PauliLetter.X)])]

/-- **Output of the three-body reduction.** The 2-local Pauli Hamiltonian of the parallel
three-body gadget at coupling $t$, on $N + 3M$ qubits:
$\frac{t^3}{4} \sum_j (\text{pair terms}) + Y + t \sum_{j,i} B_{j,i}^2
- t^2 \sum_{j,i} B_{j,i} X_{j,i}$. -/
def threeBodyOut (N : ℕ) (t : ℚ) (H : PauliHam) : PauliHam :=
  ((List.finRange (cubicPart H).length).flatMap fun j =>
      scaleHam (t ^ 3 / 4) (tensorHam N oneList (pairsList j))) ++
    tensorHam N (yList H) oneList ++
    ((List.finRange (cubicPart H).length).flatMap fun j => (List.finRange 3).flatMap fun i =>
      scaleHam t (tensorHam N (bsqList (cubicPart H)[j.1] i) oneList)) ++
    ((List.finRange (cubicPart H).length).flatMap fun j => (List.finRange 3).flatMap fun i =>
      scaleHam (-(t ^ 2)) (tensorHam N (bList (cubicPart H)[j.1] i) (xList (j, i))))

/-- **Factor bound of the three-body reduction.** $\beta = 2 \sum_j |c_j| + 1$ over the cubic
terms. -/
def tbBeta (H : PauliHam) : ℚ := 2 * normBound (cubicPart H) + 1

/-- **Norm constant of the three-body gadget, rational form.** -/
def tbConst (M : ℕ) (γ β : ℚ) : ℚ := 1 + γ + 3 * M * β + 3 * M * β ^ 2 + 6 * M * β ^ 3

/-- **Coupling of the three-body reduction.** $t = 2000 K^4 / \min(\varepsilon, 1)$ for the norm
constant $K$ of the gadget. -/
def threeBodyParam (H : PauliHam) (ε : ℚ) : ℚ :=
  2000 * tbConst (cubicPart H).length (normBound (yList H)) (tbBeta H) ^ 4 / min ε 1

/-- **The three-body reduction as a map on instances.** -/
def threeBodyStep (N : ℕ) (ε : ℚ) (H : PauliHam) : ℕ × PauliHam :=
  (N + (cubicPart H).length * 3, threeBodyOut N (threeBodyParam H ε) H)

theorem threeBodyParam_cast (H : PauliHam) (ε : ℚ) :
    (threeBodyParam H ε : ℝ) = gadgetThreshold (cubicPart H).length (normBound (yList H) : ℝ)
      (tbBeta H : ℝ) (ε : ℝ) := by
  unfold threeBodyParam gadgetThreshold tbConst gadgetConst
  push_cast [Rat.cast_min]
  rfl

/-! ## Operator facts -/

section Ops

variable {N : ℕ}

theorem toOp_projList (e : ℕ × PauliLetter) (σ : ℚ) :
    toOp N (projList e σ) = (((1 / 2 : ℚ) : ℝ) : ℂ) • 1 + (((σ / 2 : ℚ) : ℝ) : ℂ) •
      stringOp N [e] := by
  simp [projList, toOp_cons, toOp_nil, stringOp_nil]

theorem toOp_oneList : toOp N oneList = 1 := by
  simp [oneList, toOp_cons, toOp_nil, stringOp_nil]

-- A projector built from a Pauli string.
theorem proj_mul_self {P : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ} (hPP : P * P = 1)
    {σ : ℚ} (hσ : σ ^ 2 = 1) :
    ((((1 / 2 : ℚ) : ℝ) : ℂ) • 1 + (((σ / 2 : ℚ) : ℝ) : ℂ) • P) *
        ((((1 / 2 : ℚ) : ℝ) : ℂ) • 1 + (((σ / 2 : ℚ) : ℝ) : ℂ) • P) =
      (((1 / 2 : ℚ) : ℝ) : ℂ) • 1 + (((σ / 2 : ℚ) : ℝ) : ℂ) • P := by
  have hσ' : ((σ : ℝ) : ℂ) * ((σ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Rat.cast_mul, ← sq, hσ]
    simp
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hPP, smul_smul]
  push_cast
  have e : ((σ : ℂ) / 2) * ((σ : ℂ) / 2) = 1 / 4 := by
    have h2 : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ'
    linear_combination h2 / 4
  rw [e]
  module

theorem commute_proj {P Q : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ} (hPQ : P * Q = Q * P)
    (a b a' b' : ℂ) : Commute (a • 1 + b • P) (a' • 1 + b' • Q) := by
  change (a • 1 + b • P) * (a' • 1 + b' • Q) = (a' • 1 + b' • Q) * (a • 1 + b • P)
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, hPQ]
  module

end Ops

/-! ## The cubic identity -/

private theorem disjoint_singletons {e e' : ℕ × PauliLetter} (h : e.1 ≠ e'.1) :
    ∀ x ∈ [e], ∀ y ∈ [e'], x.1 ≠ y.1 := by
  simp only [List.mem_singleton]
  rintro x rfl y rfl
  exact h

theorem cubic_shape {N : ℕ} {s : PauliString} (hs : StringValid N s) (hlen : s.length = 3) :
    s = [cubicEntry s 0, cubicEntry s 1, cubicEntry s 2] ∧
      (cubicEntry s 0).1 ≠ (cubicEntry s 1).1 ∧ (cubicEntry s 0).1 ≠ (cubicEntry s 2).1 ∧
      (cubicEntry s 1).1 ≠ (cubicEntry s 2).1 ∧ (cubicEntry s 0).1 < N ∧
      (cubicEntry s 1).1 < N ∧ (cubicEntry s 2).1 < N := by
  match s, hs, hlen with
  | [e0, e1, e2], hs, _ =>
    have hnd := hs.1
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      or_false, not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hnd
    have h0 := hs.2 e0 (by simp)
    have h1 := hs.2 e1 (by simp)
    have h2 := hs.2 e2 (by simp)
    change [e0, e1, e2] = [e0, e1, e2] ∧ e0.1 ≠ e1.1 ∧ e0.1 ≠ e2.1 ∧ e1.1 ≠ e2.1 ∧ e0.1 < N ∧
      e1.1 < N ∧ e2.1 < N
    refine ⟨rfl, ?_, ?_, ?_, h0, h1, h2⟩ <;> tauto

/-- **Decomposition of a cubic term.** For a valid string $P_0 P_1 P_2$ of weight $3$,
$c P_0 P_1 P_2 = Y_c - C$ with $C$ the symmetrized product of the gadget factors. -/
theorem cubic_identity {N : ℕ} {t : ℚ × PauliString} (hs : StringValid N t.2)
    (hlen : t.2.length = 3) :
    (((t.1 : ℝ)) : ℂ) • stringOp N t.2 =
      toOp N (yTerms t) - symProd fun i => toOp N (bList t i) := by
  obtain ⟨hshape, d01, d02, d12, -, -, -⟩ := cubic_shape hs hlen
  obtain ⟨c, s⟩ := t
  simp only at hshape d01 d02 d12 ⊢
  set e0 := cubicEntry s 0
  set e1 := cubicEntry s 1
  set e2 := cubicEntry s 2
  set P0 := stringOp N [e0] with hP0
  set P1 := stringOp N [e1] with hP1
  set P2 := stringOp N [e2] with hP2
  have h012 : stringOp N s = P0 * (P1 * P2) := by
    rw [hshape, show [e0, e1, e2] = [e0] ++ ([e1] ++ [e2]) from rfl,
      stringOp_append_of_disjoint, stringOp_append_of_disjoint (disjoint_singletons d12)]
    simp only [List.mem_singleton, List.mem_append]
    rintro x rfl y (rfl | rfl)
    · exact d01
    · exact d02
  have h01 : stringOp N [e0, e1] = P0 * P1 :=
    stringOp_append_of_disjoint (s := [e0]) (s' := [e1]) (disjoint_singletons d01)
  have h02 : stringOp N [e0, e2] = P0 * P2 :=
    stringOp_append_of_disjoint (s := [e0]) (s' := [e2]) (disjoint_singletons d02)
  have h12 : stringOp N [e1, e2] = P1 * P2 :=
    stringOp_append_of_disjoint (s := [e1]) (s' := [e2]) (disjoint_singletons d12)
  have c01 : P0 * P1 = P1 * P0 := stringOp_commute_of_disjoint (disjoint_singletons d01)
  have c02 : P0 * P2 = P2 * P0 := stringOp_commute_of_disjoint (disjoint_singletons d02)
  have c12 : P1 * P2 = P2 * P1 := stringOp_commute_of_disjoint (disjoint_singletons d12)
  have hB0 : toOp N (bList (c, s) 0) = ((((4 * |c| / 3 : ℚ)) : ℝ) : ℂ) •
      ((((1 / 2 : ℚ) : ℝ) : ℂ) • 1 + (((1 / 2 : ℚ) : ℝ) : ℂ) • P0) := by
    change toOp N (scaleHam (4 * |c| / 3) (projList e0 1)) = _
    rw [toOp_scaleHam, toOp_projList]
  have hB1 : toOp N (bList (c, s) 1) =
      (((1 / 2 : ℚ) : ℝ) : ℂ) • 1 + (((1 / 2 : ℚ) : ℝ) : ℂ) • P1 := by
    change toOp N (projList e1 1) = _
    rw [toOp_projList]
  have hB2 : toOp N (bList (c, s) 2) =
      (((1 / 2 : ℚ) : ℝ) : ℂ) • 1 + (((-ratSign c / 2 : ℚ) : ℝ) : ℂ) • P2 := by
    change toOp N (projList e2 (-ratSign c)) = _
    rw [toOp_projList]
  have hsym : (symProd fun i => toOp N (bList (c, s) i)) =
      (6 : ℂ) • (toOp N (bList (c, s) 0) * toOp N (bList (c, s) 1) * toOp N (bList (c, s) 2)) := by
    refine symProd_eq_of_commute _ ?_ ?_ ?_
    · rw [hB0, hB1]
      rw [smul_add, smul_smul, smul_smul]
      exact commute_proj c01 _ _ _ _
    · rw [hB0, hB2]
      rw [smul_add, smul_smul, smul_smul]
      exact commute_proj c02 _ _ _ _
    · rw [hB1, hB2]
      exact commute_proj c12 _ _ _ _
  rw [hsym, hB0, hB1, hB2, h012]
  simp only [yTerms, toOp_cons, toOp_nil, add_zero, stringOp_nil]
  rw [h01, h02, h12]
  obtain ⟨a, sg, ha, hsg, hca⟩ : ∃ a sg : ℚ, |c| = a ∧ ratSign c = sg ∧ c = sg * a :=
    ⟨_, _, rfl, rfl, (ratSign_mul_abs c).symm⟩
  rw [ha, hsg]
  subst hca
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul,
    smul_add, mul_assoc]
  push_cast
  module

/-! ## The target identity -/

theorem toOp_yList {N : ℕ} (H : PauliHam) :
    toOp N (yList H) = toOp N (quadPart H) +
      ∑ j : Fin (cubicPart H).length, toOp N (yTerms (cubicPart H)[j.1]) := by
  rw [yList, toOp_append, toOp_flatMap,
    Fin.sum_univ_fun_getElem (cubicPart H) (fun t => toOp N (yTerms t))]

/-- **The Hamiltonian is the target of the gadget.** -/
theorem targetHam_eq_toOp {N : ℕ} {H : PauliHam} (hV : Valid N H) :
    targetHam (toOp N (yList H)) (fun j : Fin (cubicPart H).length => fun i =>
      toOp N (bList (cubicPart H)[j.1] i)) = toOp N H := by
  rw [targetHam, toOp_yList, ← toOp_filter_add N IsCubic H, ← cubicPart, ← quadPart,
    add_comm (toOp N (cubicPart H)) _, toOp_eq_sum_getElem N (cubicPart H)]
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmem := List.mem_of_mem_filter (List.getElem_mem (l := cubicPart H) j.2)
  have hlen : ((cubicPart H)[j.1]).2.length = 3 := by
    have := (List.mem_filter.mp (List.getElem_mem (l := cubicPart H) j.2)).2
    simpa [IsCubic] using this
  exact (cubic_identity (hV _ hmem) hlen).symm

/-! ## The gadget identity -/

theorem pairs_submatrix {M : ℕ} (j : Fin M) :
    ((1 - pauliZ (j, 0) * pauliZ (j, 1)) + (1 - pauliZ (j, 0) * pauliZ (j, 2)) +
        (1 - pauliZ (j, 1) * pauliZ (j, 2))).submatrix (cfgEquiv M) (cfgEquiv M) =
      toOp (M * 3) (pairsList j) := by
  have hZZ : ∀ k l : Fin 3, k ≠ l →
      (pauliZ (j, k) * pauliZ (j, l)).submatrix (cfgEquiv M) (cfgEquiv M) =
        stringOp (M * 3) [((cfgIdx (j, k)).val, PauliLetter.Z),
          ((cfgIdx (j, l)).val, PauliLetter.Z)] := by
    intro k l hkl
    rw [← submatrix_mul_equiv _ _ _ (cfgEquiv M), pauliZ_submatrix_cfgEquiv,
      pauliZ_submatrix_cfgEquiv,
      ← stringOp_append_of_disjoint (s := [((cfgIdx (j, k)).val, PauliLetter.Z)])]
    · rfl
    · simp only [List.mem_singleton]
      rintro x rfl y rfl h
      have := finProdFinEquiv.injective (Fin.ext h)
      simp only [Prod.mk.injEq, true_and] at this
      exact hkl this
  simp only [submatrix_add', submatrix_sub', submatrix_one_equiv]
  rw [hZZ 0 1 (by decide), hZZ 0 2 (by decide), hZZ 1 2 (by decide)]
  simp only [pairsList, toOp_cons, toOp_nil, stringOp_nil, add_zero]
  push_cast
  module

/-- **The output is the gadget Hamiltonian.** For a valid Hamiltonian of weight at most $3$, the
operator of the output of the three-body reduction at coupling $t$ is the three-body gadget
Hamiltonian with remainder $Y$ and factors $B_{j,i}$, after splitting the register into the work
qubits and the mediators. -/
theorem toOp_threeBodyOut {N : ℕ} (t : ℚ) {H : PauliHam} (hV : Valid N H) :
    toOp (N + (cubicPart H).length * 3) (threeBodyOut N t H) =
      (gadgetHam (t : ℝ) (toOp N (yList H)) (fun j : Fin (cubicPart H).length => fun i =>
        toOp N (bList (cubicPart H)[j.1] i))).submatrix (tbEquiv N _) (tbEquiv N _) := by
  set cu := cubicPart H with hcu
  set M := cu.length with hM
  have hcuV : ∀ j : Fin M, StringValid N (cu[j.1]).2 := fun j =>
    hV _ (List.mem_of_mem_filter (List.getElem_mem (l := cubicPart H) j.2))
  have hent : ∀ j : Fin M, ∀ i : ℕ, i < 3 → (cubicEntry (cu[j.1]).2 i).1 < N := by
    intro j i hi
    have hlen : ((cubicPart H)[j.1]).2.length = 3 := by
      have := (List.mem_filter.mp (List.getElem_mem (l := cubicPart H) j.2)).2
      simpa [IsCubic] using this
    obtain ⟨-, -, -, -, h0, h1, h2⟩ := cubic_shape (hcuV j) hlen
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
  have hproj : ∀ (e : ℕ × PauliLetter) (σ : ℚ), e.1 < N → ∀ t ∈ projList e σ, ∀ e' ∈ t.2,
      e'.1 < N := by
    intro e σ he t ht e' he'
    simp only [projList, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · simp at he'
    · simp only [List.mem_singleton] at he'
      subst he'
      exact he
  have hscale : ∀ (a : ℚ) (L : PauliHam), (∀ t ∈ L, ∀ e ∈ t.2, e.1 < N) →
      ∀ t ∈ scaleHam a L, ∀ e ∈ t.2, e.1 < N := by
    intro a L hL t ht e he
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact hL t' ht' e he
  have hbq : ∀ (j : Fin M) (i : Fin 3), ∀ t ∈ bList cu[j.1] i, ∀ e ∈ t.2, e.1 < N := by
    intro j
    refine fin3_forall ?_ ?_ ?_
    · exact hscale _ _ (hproj _ _ (hent j 0 (by norm_num)))
    · exact hproj _ _ (hent j 1 (by norm_num))
    · exact hproj _ _ (hent j 2 (by norm_num))
  have hbsq : ∀ (j : Fin M) (i : Fin 3), ∀ t ∈ bsqList cu[j.1] i, ∀ e ∈ t.2, e.1 < N := by
    intro j
    refine fin3_forall ?_ ?_ ?_
    · exact hscale _ _ (hproj _ _ (hent j 0 (by norm_num)))
    · exact hproj _ _ (hent j 1 (by norm_num))
    · exact hproj _ _ (hent j 2 (by norm_num))
  have hone : ∀ t ∈ oneList, ∀ e ∈ t.2, e.1 < N := by simp [oneList]
  have hy : ∀ t ∈ yList H, ∀ e ∈ t.2, e.1 < N := by
    intro t ht e he
    rcases List.mem_append.mp ht with h | h
    · exact (hV t (List.mem_of_mem_filter h)).2 e he
    · obtain ⟨t', ht', hmem⟩ := List.mem_flatMap.mp h
      have hlen : t'.2.length = 3 := by
        have := (List.mem_filter.mp ht').2
        simpa [IsCubic] using this
      obtain ⟨-, -, -, -, h0, h1, h2⟩ := cubic_shape (hV t' (List.mem_of_mem_filter ht')) hlen
      simp only [yTerms, List.mem_cons, List.mem_nil_iff, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he <;>
        rcases he with rfl | rfl <;> assumption
  -- the squares of the factors
  have hsq : ∀ (j : Fin M) (i : Fin 3),
      toOp N (bList cu[j.1] i) * toOp N (bList cu[j.1] i) = toOp N (bsqList cu[j.1] i) := by
    intro j
    have hsg : (-ratSign (cu[j.1]).1) ^ 2 = 1 := by rw [neg_sq]; exact ratSign_sq _
    refine fin3_forall ?_ ?_ ?_
    · change toOp N (scaleHam (4 * |cu[j.1].1| / 3) (projList (cubicEntry cu[j.1].2 0) 1)) *
          toOp N (scaleHam (4 * |cu[j.1].1| / 3) (projList (cubicEntry cu[j.1].2 0) 1)) =
        toOp N (scaleHam ((4 * |cu[j.1].1| / 3) ^ 2) (projList (cubicEntry cu[j.1].2 0) 1))
      rw [toOp_scaleHam, toOp_scaleHam, toOp_projList, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        proj_mul_self (stringOp_mul_self _ _) (by norm_num : (1 : ℚ) ^ 2 = 1)]
      push_cast
      ring_nf
    · change toOp N (projList (cubicEntry cu[j.1].2 1) 1) *
          toOp N (projList (cubicEntry cu[j.1].2 1) 1) =
        toOp N (projList (cubicEntry cu[j.1].2 1) 1)
      rw [toOp_projList]
      exact proj_mul_self (stringOp_mul_self _ _) (by norm_num)
    · change toOp N (projList (cubicEntry cu[j.1].2 2) (-ratSign cu[j.1].1)) *
          toOp N (projList (cubicEntry cu[j.1].2 2) (-ratSign cu[j.1].1)) =
        toOp N (projList (cubicEntry cu[j.1].2 2) (-ratSign cu[j.1].1))
      rw [toOp_projList]
      exact proj_mul_self (stringOp_mul_self _ _) hsg
  have hP : toOp (N + M * 3) ((List.finRange M).flatMap fun j =>
      scaleHam (t ^ 3 / 4) (tensorHam N oneList (pairsList j))) =
      ∑ j : Fin M, (((((t : ℝ) ^ 3 / 4 : ℝ)) : ℂ) •
        ((1 : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ) ⊗ₖ (1 - pauliZ (j, 0) * pauliZ (j, 1)) +
          (1 : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ) ⊗ₖ (1 - pauliZ (j, 0) * pauliZ (j, 2)) +
          (1 : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ) ⊗ₖ
            (1 - pauliZ (j, 1) * pauliZ (j, 2)))).submatrix (tbEquiv N M) (tbEquiv N M) := by
    rw [toOp_flatMap, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toOp_scaleHam, toOp_tensorHam _ hone, toOp_oneList, submatrix_smul', ← kronecker_add,
      ← kronecker_add, kronecker_submatrix_tbEquiv, pairs_submatrix]
    push_cast
    rfl
  have hY : toOp (N + M * 3) (tensorHam N (yList H) oneList) =
      (toOp N (yList H) ⊗ₖ (1 : Matrix (Cfg M) (Cfg M) ℂ)).submatrix (tbEquiv N M)
        (tbEquiv N M) := by
    rw [toOp_tensorHam _ hy, toOp_oneList, kronecker_submatrix_tbEquiv, submatrix_one_equiv]
  have hS : toOp (N + M * 3) ((List.finRange M).flatMap fun j => (List.finRange 3).flatMap
      fun i => scaleHam t (tensorHam N (bsqList cu[j.1] i) oneList)) =
      ∑ q : Fin M × Fin 3, ((((t : ℝ)) : ℂ) • ((toOp N (bList cu[q.1.1] q.2) *
        toOp N (bList cu[q.1.1] q.2)) ⊗ₖ (1 : Matrix (Cfg M) (Cfg M) ℂ))).submatrix
          (tbEquiv N M) (tbEquiv N M) := by
    rw [toOp_flatMap, ← Fin.sum_univ_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toOp_flatMap, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toOp_scaleHam, toOp_tensorHam _ (hbsq j i), toOp_oneList, hsq j i, submatrix_smul',
      kronecker_submatrix_tbEquiv, submatrix_one_equiv]
  have hC : toOp (N + M * 3) ((List.finRange M).flatMap fun j => (List.finRange 3).flatMap
      fun i => scaleHam (-(t ^ 2)) (tensorHam N (bList cu[j.1] i) (xList (j, i)))) =
      -∑ q : Fin M × Fin 3, (((((t : ℝ) ^ 2 : ℝ)) : ℂ) • (toOp N (bList cu[q.1.1] q.2) ⊗ₖ
        pauliX q)).submatrix (tbEquiv N M) (tbEquiv N M) := by
    rw [toOp_flatMap, ← Fin.sum_univ_def, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toOp_flatMap, ← Fin.sum_univ_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hx : toOp (M * 3) (xList (j, i)) =
        stringOp (M * 3) [((cfgIdx (j, i)).val, PauliLetter.X)] := by
      simp [xList, toOp_cons, toOp_nil]
    rw [toOp_scaleHam, toOp_tensorHam _ (hbq j i), hx, submatrix_smul',
      kronecker_submatrix_tbEquiv, pauliX_submatrix_cfgEquiv, ← neg_smul]
    push_cast
    rfl
  rw [gadgetHam_eq_terms, submatrix_sub', submatrix_add', submatrix_add', submatrix_finset_sum,
    submatrix_finset_sum, submatrix_finset_sum, threeBodyOut, toOp_append, toOp_append,
    toOp_append, hP, hY, hS, hC]
  abel

/-! ## The energy estimate -/

private theorem idem_mul {α : Type*} [Monoid α] {a b : α} (ha : a * a = a) (hb : b * b = b)
    (hab : a * b = b * a) : (a * b) * (a * b) = a * b := by
  calc a * b * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
    _ = a * (a * b) * b := by rw [hab]
    _ = (a * a) * (b * b) := by simp only [mul_assoc]
    _ = a * b := by rw [ha, hb]

theorem ratSign_neg_abs (c : ℚ) : |-ratSign c| = 1 := by
  unfold ratSign
  split_ifs <;> norm_num

/-- **The symmetrized products are positive semidefinite.** For a valid cubic string, the
symmetrized product of the gadget factors is $8 |c| \Pi_0 \Pi_1 \Pi_2$, a nonnegative multiple of
a product of commuting projectors. -/
theorem posSemidef_symProd {N : ℕ} {t : ℚ × PauliString} (hs : StringValid N t.2)
    (hlen : t.2.length = 3) : (symProd fun i => toOp N (bList t i)).PosSemidef := by
  obtain ⟨-, d01, d02, d12, -, -, -⟩ := cubic_shape hs hlen
  obtain ⟨c, s⟩ := t
  simp only at d01 d02 d12 ⊢
  set e0 := cubicEntry s 0
  set e1 := cubicEntry s 1
  set e2 := cubicEntry s 2
  set Q0 := toOp N (projList e0 1) with hQ0
  set Q1 := toOp N (projList e1 1) with hQ1
  set Q2 := toOp N (projList e2 (-ratSign c)) with hQ2
  have hsg : (-ratSign c) ^ 2 = 1 := by rw [neg_sq]; exact ratSign_sq _
  have i0 : Q0 * Q0 = Q0 := by
    rw [hQ0, toOp_projList]; exact proj_mul_self (stringOp_mul_self _ _) (by norm_num)
  have i1 : Q1 * Q1 = Q1 := by
    rw [hQ1, toOp_projList]; exact proj_mul_self (stringOp_mul_self _ _) (by norm_num)
  have i2 : Q2 * Q2 = Q2 := by
    rw [hQ2, toOp_projList]; exact proj_mul_self (stringOp_mul_self _ _) hsg
  have c01 : Commute Q0 Q1 := by
    rw [hQ0, hQ1, toOp_projList, toOp_projList]
    exact commute_proj (stringOp_commute_of_disjoint (disjoint_singletons d01)) _ _ _ _
  have c02 : Commute Q0 Q2 := by
    rw [hQ0, hQ2, toOp_projList, toOp_projList]
    exact commute_proj (stringOp_commute_of_disjoint (disjoint_singletons d02)) _ _ _ _
  have c12 : Commute Q1 Q2 := by
    rw [hQ1, hQ2, toOp_projList, toOp_projList]
    exact commute_proj (stringOp_commute_of_disjoint (disjoint_singletons d12)) _ _ _ _
  have hB0 : toOp N (bList (c, s) 0) = ((((4 * |c| / 3 : ℚ)) : ℝ) : ℂ) • Q0 := by
    change toOp N (scaleHam (4 * |c| / 3) (projList e0 1)) = _
    rw [toOp_scaleHam]
  have hB1 : toOp N (bList (c, s) 1) = Q1 := rfl
  have hB2 : toOp N (bList (c, s) 2) = Q2 := rfl
  have hsym : (symProd fun i => toOp N (bList (c, s) i)) =
      (6 : ℂ) • (toOp N (bList (c, s) 0) * toOp N (bList (c, s) 1) * toOp N (bList (c, s) 2)) := by
    refine symProd_eq_of_commute _ ?_ ?_ ?_
    · rw [hB0, hB1]; exact c01.smul_left _
    · rw [hB0, hB2]; exact c02.smul_left _
    · rw [hB1, hB2]; exact c12
  rw [hsym, hB0, hB1, hB2, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
  have hH0 : Q0ᴴ = Q0 := (toOp_isHermitian N _).eq
  have hH1 : Q1ᴴ = Q1 := (toOp_isHermitian N _).eq
  have hH2 : Q2ᴴ = Q2 := (toOp_isHermitian N _).eq
  have hRh : (Q0 * Q1 * Q2)ᴴ = Q0 * Q1 * Q2 := by
    rw [conjTranspose_mul, conjTranspose_mul, hH0, hH1, hH2, ← c01.eq, ← mul_assoc, ← c02.eq,
      mul_assoc, ← c12.eq, ← mul_assoc]
  have hRR : (Q0 * Q1 * Q2) * (Q0 * Q1 * Q2) = Q0 * Q1 * Q2 := by
    rw [mul_assoc Q0 Q1 Q2]
    exact idem_mul i0 (idem_mul i1 i2 c12.eq) (c01.mul_right c02).eq
  have hR : (Q0 * Q1 * Q2).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self (Q0 * Q1 * Q2)
    rwa [hRh, hRR] at this
  have hpos : (0 : ℂ) ≤ (6 : ℂ) * ((((4 * |c| / 3 : ℚ)) : ℝ) : ℂ) := by
    rw [show (6 : ℂ) * ((((4 * |c| / 3 : ℚ)) : ℝ) : ℂ) = (((6 * (4 * |c| / 3) : ℚ) : ℝ) : ℂ) by
      push_cast; ring]
    exact Complex.zero_le_real.mpr (by have := abs_nonneg c; positivity)
  exact hR.smul hpos

theorem normBound_projList (e : ℕ × PauliLetter) {σ : ℚ} (hσ : |σ| = 1) :
    normBound (projList e σ) = 1 := by
  simp only [projList, normBound, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, abs_div, hσ]
  norm_num

theorem norm_bList_le {N : ℕ} {H : PauliHam} (j : Fin (cubicPart H).length) (i : Fin 3) :
    ‖toOp N (bList (cubicPart H)[j.1] i)‖ ≤ (tbBeta H : ℝ) := by
  refine (norm_toOp_le N _).trans ?_
  have hc : |(cubicPart H)[j.1].1| ≤ normBound (cubicPart H) :=
    abs_le_normBound (List.getElem_mem j.2)
  have hn := normBound_nonneg (cubicPart H)
  have key : normBound (bList (cubicPart H)[j.1] i) ≤ tbBeta H := by
    revert i
    refine fin3_forall ?_ ?_ ?_
    · change normBound (scaleHam _ (projList _ 1)) ≤ _
      rw [normBound_scaleHam, normBound_projList _ (by norm_num), tbBeta,
        abs_of_nonneg (by have := abs_nonneg (cubicPart H)[j.1].1; positivity)]
      linarith
    · change normBound (projList _ 1) ≤ _
      rw [normBound_projList _ (by norm_num), tbBeta]
      linarith
    · change normBound (projList _ (-ratSign _)) ≤ _
      rw [normBound_projList _ (ratSign_neg_abs _), tbBeta]
      linarith
  exact_mod_cast key

theorem length_cubic {H : PauliHam} (j : Fin (cubicPart H).length) :
    ((cubicPart H)[j.1]).2.length = 3 := by
  have := (List.mem_filter.mp (List.getElem_mem (l := cubicPart H) j.2)).2
  simpa [IsCubic] using this

/-- **Energy estimate of the three-body reduction.** For a valid Pauli Hamiltonian $H$ of weight
at most $3$ on $N$ qubits with $M$ cubic terms and a rational $\varepsilon > 0$, the output of the
three-body reduction on $N + 3M$ qubits has minimum energy within $\varepsilon$ of $\lambda(H)$.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*
(arXiv:quant-ph/0406180, Sections 6.2 and 6.3), SIAM J. Comput. 35 (2006). -/
theorem abs_lamMin_threeBody_sub_le {N : ℕ} {H : PauliHam} (hV : Valid N H) {ε : ℚ}
    (hε : 0 < ε) :
    |lamMin (toOp (N + (cubicPart H).length * 3) (threeBodyOut N (threeBodyParam H ε) H)) -
      lamMin (toOp N H)| ≤ ε := by
  have hT : IsLeast (energySet (targetHam (toOp N (yList H))
      (fun j : Fin (cubicPart H).length => fun i => toOp N (bList (cubicPart H)[j.1] i))))
      (lamMin (toOp N H)) := by
    rw [targetHam_eq_toOp hV]
    exact isLeast_lamMin _
  have hG : IsLeast (energySet (gadgetHam ((threeBodyParam H ε : ℚ) : ℝ) (toOp N (yList H))
      (fun j : Fin (cubicPart H).length => fun i => toOp N (bList (cubicPart H)[j.1] i))))
      (lamMin (toOp (N + (cubicPart H).length * 3) (threeBodyOut N (threeBodyParam H ε) H))) := by
    have h := isLeast_lamMin
      (toOp (N + (cubicPart H).length * 3) (threeBodyOut N (threeBodyParam H ε) H))
    have e : energySet (toOp (N + (cubicPart H).length * 3)
        (threeBodyOut N (threeBodyParam H ε) H)) =
        energySet (gadgetHam ((threeBodyParam H ε : ℚ) : ℝ) (toOp N (yList H))
          (fun j : Fin (cubicPart H).length => fun i => toOp N (bList (cubicPart H)[j.1] i))) := by
      rw [toOp_threeBodyOut _ hV, energySet_submatrix]
    rw [e] at h
    exact h
  have hC : ∀ j : Fin (cubicPart H).length,
      (symProd fun i => toOp N (bList (cubicPart H)[j.1] i)).PosSemidef := fun j =>
    posSemidef_symProd (hV _ (List.mem_of_mem_filter (List.getElem_mem (l := cubicPart H) j.2)))
      (length_cubic j)
  have hβ : (0 : ℝ) ≤ (tbBeta H : ℝ) := by
    have := normBound_nonneg (cubicPart H)
    have h : (0 : ℚ) ≤ tbBeta H := by unfold tbBeta; linarith
    exact_mod_cast h
  exact threeBody_gadget (toOp_isHermitian N _) (fun j i => toOp_isHermitian N _) hC
    (norm_toOp_le N (yList H)) hβ (fun j i => norm_bList_le j i) (by exact_mod_cast hε)
    (le_of_eq (threeBodyParam_cast H ε).symm) hT hG

/-! ## Validity, weights and size -/

theorem valid_append {n : ℕ} {H H' : PauliHam} (h : Valid n H) (h' : Valid n H') :
    Valid n (H ++ H') := fun t ht => (List.mem_append.mp ht).elim (h t) (h' t)

theorem weightLE_append {k : ℕ} {H H' : PauliHam} (h : WeightLE k H) (h' : WeightLE k H') :
    WeightLE k (H ++ H') := fun t ht => (List.mem_append.mp ht).elim (h t) (h' t)

theorem valid_flatMap {α : Type*} {n : ℕ} {L : List α} {f : α → PauliHam}
    (h : ∀ a ∈ L, Valid n (f a)) : Valid n (L.flatMap f) := by
  intro t ht
  obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
  exact h a ha t ht

theorem weightLE_flatMap {α : Type*} {k : ℕ} {L : List α} {f : α → PauliHam}
    (h : ∀ a ∈ L, WeightLE k (f a)) : WeightLE k (L.flatMap f) := by
  intro t ht
  obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
  exact h a ha t ht

theorem weightLE_mono {k k' : ℕ} {H : PauliHam} (h : WeightLE k H) (hk : k ≤ k') :
    WeightLE k' H := fun t ht => (h t ht).trans hk

theorem valid_oneList (n : ℕ) : Valid n oneList := by
  intro t ht
  simp only [oneList, List.mem_singleton] at ht
  subst ht
  exact ⟨List.nodup_nil, by simp⟩

theorem weightLE_oneList : WeightLE 0 oneList := by
  intro t ht
  simp only [oneList, List.mem_singleton] at ht
  subst ht
  simp

theorem stringValid_singleton {n : ℕ} {e : ℕ × PauliLetter} (he : e.1 < n) :
    StringValid n [e] :=
  ⟨List.nodup_singleton _, by simpa using he⟩

theorem stringValid_pair {n : ℕ} {e e' : ℕ × PauliLetter} (he : e.1 < n) (he' : e'.1 < n)
    (hne : e.1 ≠ e'.1) : StringValid n [e, e'] := by
  refine ⟨?_, ?_⟩
  · simp [hne]
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> assumption

theorem valid_projList {n : ℕ} {e : ℕ × PauliLetter} (σ : ℚ) (he : e.1 < n) :
    Valid n (projList e σ) := by
  intro t ht
  simp only [projList, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨List.nodup_nil, by simp⟩
  · exact stringValid_singleton he

theorem weightLE_projList (e : ℕ × PauliLetter) (σ : ℚ) : WeightLE 1 (projList e σ) := by
  intro t ht
  simp only [projList, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl <;> simp

theorem cfgIdx_val_ne {M : ℕ} {q q' : Fin M × Fin 3} (h : q ≠ q') :
    (cfgIdx q).val ≠ (cfgIdx q').val :=
  fun hh => h (finProdFinEquiv.injective (Fin.ext hh))

theorem valid_pairsList {M : ℕ} (j : Fin M) : Valid (M * 3) (pairsList j) := by
  have hp : ∀ k l : Fin 3, k ≠ l → StringValid (M * 3) [((cfgIdx (j, k)).val, PauliLetter.Z),
      ((cfgIdx (j, l)).val, PauliLetter.Z)] := fun k l hkl =>
    stringValid_pair (cfgIdx _).2 (cfgIdx _).2
      (cfgIdx_val_ne (by simp only [ne_eq, Prod.mk.injEq, true_and]; exact hkl))
  intro t ht
  simp only [pairsList, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨List.nodup_nil, by simp⟩
  · exact hp 0 1 (by decide)
  · exact ⟨List.nodup_nil, by simp⟩
  · exact hp 0 2 (by decide)
  · exact ⟨List.nodup_nil, by simp⟩
  · exact hp 1 2 (by decide)

theorem weightLE_pairsList {M : ℕ} (j : Fin M) : WeightLE 2 (pairsList j) := by
  intro t ht
  simp only [pairsList, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem valid_xList {M : ℕ} (q : Fin M × Fin 3) : Valid (M * 3) (xList q) := by
  intro t ht
  simp only [xList, List.mem_singleton] at ht
  subst ht
  exact stringValid_singleton (cfgIdx q).2

theorem weightLE_xList {M : ℕ} (q : Fin M × Fin 3) : WeightLE 1 (xList q) := by
  intro t ht
  simp only [xList, List.mem_singleton] at ht
  subst ht
  simp

theorem valid_bList {N : ℕ} {t : ℚ × PauliString} (hs : StringValid N t.2) (hlen : t.2.length = 3)
    (i : Fin 3) : Valid N (bList t i) := by
  obtain ⟨-, -, -, -, h0, h1, h2⟩ := cubic_shape hs hlen
  revert i
  refine fin3_forall ?_ ?_ ?_
  · exact valid_scaleHam _ (valid_projList _ h0)
  · exact valid_projList _ h1
  · exact valid_projList _ h2

theorem valid_bsqList {N : ℕ} {t : ℚ × PauliString} (hs : StringValid N t.2)
    (hlen : t.2.length = 3) (i : Fin 3) : Valid N (bsqList t i) := by
  obtain ⟨-, -, -, -, h0, h1, h2⟩ := cubic_shape hs hlen
  revert i
  refine fin3_forall ?_ ?_ ?_
  · exact valid_scaleHam _ (valid_projList _ h0)
  · exact valid_projList _ h1
  · exact valid_projList _ h2

theorem weightLE_bList (t : ℚ × PauliString) (i : Fin 3) : WeightLE 1 (bList t i) := by
  revert i
  refine fin3_forall ?_ ?_ ?_
  · exact weightLE_scaleHam _ (weightLE_projList _ _)
  · exact weightLE_projList _ _
  · exact weightLE_projList _ _

theorem weightLE_bsqList (t : ℚ × PauliString) (i : Fin 3) : WeightLE 1 (bsqList t i) := by
  revert i
  refine fin3_forall ?_ ?_ ?_
  · exact weightLE_scaleHam _ (weightLE_projList _ _)
  · exact weightLE_projList _ _
  · exact weightLE_projList _ _

theorem valid_yList {N : ℕ} {H : PauliHam} (hV : Valid N H) : Valid N (yList H) := by
  refine valid_append (fun t ht => hV t (List.mem_of_mem_filter ht)) (valid_flatMap ?_)
  intro t ht
  have hlen : t.2.length = 3 := by simpa [IsCubic] using (List.mem_filter.mp ht).2
  obtain ⟨-, d01, d02, d12, h0, h1, h2⟩ := cubic_shape (hV t (List.mem_of_mem_filter ht)) hlen
  intro u hu
  simp only [yTerms, List.mem_cons, List.mem_nil_iff, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨List.nodup_nil, by simp⟩
  · exact stringValid_singleton h0
  · exact stringValid_singleton h1
  · exact stringValid_pair h0 h1 d01
  · exact stringValid_singleton h2
  · exact stringValid_pair h0 h2 d02
  · exact stringValid_pair h1 h2 d12

theorem weightLE_yList {H : PauliHam} (hw : WeightLE 3 H) : WeightLE 2 (yList H) := by
  refine weightLE_append ?_ (weightLE_flatMap ?_)
  · intro t ht
    have h1 := hw t (List.mem_of_mem_filter ht)
    have h2 := (List.mem_filter.mp ht).2
    simp only [IsCubic, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    omega
  · intro t _ u hu
    simp only [yTerms, List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Validity of the three-body reduction.** -/
theorem valid_threeBodyOut {N : ℕ} (t : ℚ) {H : PauliHam} (hV : Valid N H) :
    Valid (N + (cubicPart H).length * 3) (threeBodyOut N t H) := by
  have hcu : ∀ j : Fin (cubicPart H).length, StringValid N ((cubicPart H)[j.1]).2 := fun j =>
    hV _ (List.mem_of_mem_filter (List.getElem_mem (l := cubicPart H) j.2))
  refine valid_append (valid_append (valid_append ?_ ?_) ?_) ?_
  · exact valid_flatMap fun j _ => valid_scaleHam _ (valid_tensorHam (valid_oneList N)
      (valid_pairsList j))
  · exact valid_tensorHam (valid_yList hV) (valid_oneList _)
  · exact valid_flatMap fun j _ => valid_flatMap fun i _ => valid_scaleHam _
      (valid_tensorHam (valid_bsqList (hcu j) (length_cubic j) i) (valid_oneList _))
  · exact valid_flatMap fun j _ => valid_flatMap fun i _ => valid_scaleHam _
      (valid_tensorHam (valid_bList (hcu j) (length_cubic j) i) (valid_xList (j, i)))

/-- **The three-body reduction is 2-local.** -/
theorem weightLE_threeBodyOut (N : ℕ) (t : ℚ) {H : PauliHam} (hw : WeightLE 3 H) :
    WeightLE 2 (threeBodyOut N t H) := by
  refine weightLE_append (weightLE_append (weightLE_append ?_ ?_) ?_) ?_
  · exact weightLE_flatMap fun j _ => weightLE_scaleHam _
      (weightLE_mono (weightLE_tensorHam weightLE_oneList (weightLE_pairsList j)) (by norm_num))
  · exact weightLE_mono (weightLE_tensorHam (weightLE_yList hw) weightLE_oneList) (by norm_num)
  · exact weightLE_flatMap fun j _ => weightLE_flatMap fun i _ => weightLE_scaleHam _
      (weightLE_mono (weightLE_tensorHam (weightLE_bsqList _ i) weightLE_oneList) (by norm_num))
  · exact weightLE_flatMap fun j _ => weightLE_flatMap fun i _ => weightLE_scaleHam _
      (weightLE_mono (weightLE_tensorHam (weightLE_bList _ i) (weightLE_xList (j, i)))
        (by norm_num))

theorem length_flatMap_le {α : Type*} {L : List α} {f : α → PauliHam} {k : ℕ}
    (h : ∀ a ∈ L, (f a).length ≤ k) : (L.flatMap f).length ≤ L.length * k := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    nlinarith

theorem length_tensorHam (n : ℕ) (H₁ H₂ : PauliHam) :
    (tensorHam n H₁ H₂).length = H₁.length * H₂.length := by
  induction H₁ with
  | nil => simp [tensorHam]
  | cons t H₁ ih =>
    rw [tensorHam, List.flatMap_cons, List.length_append, ← tensorHam, ih, List.length_map,
      List.length_cons]
    ring

/-- **Size of the three-body reduction.** At most $25$ terms per input term. -/
theorem length_threeBodyOut_le (N : ℕ) (t : ℚ) (H : PauliHam) :
    (threeBodyOut N t H).length ≤ 25 * H.length := by
  have hsplit := length_filter_add IsCubic H
  rw [← cubicPart, ← quadPart] at hsplit
  have hP : ((List.finRange (cubicPart H).length).flatMap fun j =>
      scaleHam (t ^ 3 / 4) (tensorHam N oneList (pairsList j))).length ≤
        (cubicPart H).length * 6 := by
    refine (length_flatMap_le (k := 6) fun j _ => ?_).trans (by simp)
    simp [scaleHam, length_tensorHam, oneList, pairsList]
  have hY : (tensorHam N (yList H) oneList).length ≤
      (quadPart H).length + (cubicPart H).length * 7 := by
    rw [length_tensorHam, yList, List.length_append]
    have := length_flatMap_le (L := cubicPart H) (f := yTerms) (k := 7)
      (fun a _ => by simp [yTerms])
    simp only [oneList, List.length_singleton, mul_one]
    omega
  have hS : ((List.finRange (cubicPart H).length).flatMap fun j => (List.finRange 3).flatMap
      fun i => scaleHam t (tensorHam N (bsqList (cubicPart H)[j.1] i) oneList)).length ≤
        (cubicPart H).length * (3 * 2) := by
    refine (length_flatMap_le (k := 3 * 2) fun j _ => ?_).trans (by simp)
    refine (length_flatMap_le (k := 2) fun i _ => ?_).trans (by simp)
    rw [scaleHam, List.length_map, length_tensorHam]
    have : (bsqList (cubicPart H)[j.1] i).length ≤ 2 := by
      revert i
      refine fin3_forall ?_ ?_ ?_ <;> simp [bsqList, scaleHam, projList]
    simp only [oneList, List.length_singleton, mul_one]
    exact this
  have hC : ((List.finRange (cubicPart H).length).flatMap fun j => (List.finRange 3).flatMap
      fun i => scaleHam (-(t ^ 2))
        (tensorHam N (bList (cubicPart H)[j.1] i) (xList (j, i)))).length ≤
        (cubicPart H).length * (3 * 2) := by
    refine (length_flatMap_le (k := 3 * 2) fun j _ => ?_).trans (by simp)
    refine (length_flatMap_le (k := 2) fun i _ => ?_).trans (by simp)
    rw [scaleHam, List.length_map, length_tensorHam]
    have : (bList (cubicPart H)[j.1] i).length ≤ 2 := by
      revert i
      refine fin3_forall ?_ ?_ ?_ <;> simp [bList, scaleHam, projList]
    simp only [xList, List.length_singleton, mul_one]
    exact this
  rw [threeBodyOut, List.length_append, List.length_append, List.length_append]
  omega

end Cslib.Complexity.Classes.QMA.LocalityReduction
