/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.PerturbationLemma
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.Module

/-!
# The parallel three-body perturbation gadget

Kempe, Kitaev and Regev replace each three-body term $-6 B_1 B_2 B_3$ of a Hamiltonian by two-body
terms on three new mediator qubits. For terms $j < M$ with factors $B_{j,0}, B_{j,1}, B_{j,2}$ on a
work space $W$, a two-body remainder $Y$ and a parameter $t = \delta^{-1}$, the gadget Hamiltonian
on $W \otimes (\mathbb{C}^2)^{\otimes 3M}$ is $\tilde H = H + V$ with
$$H = \frac{t^3}{4} \sum_j \sum_{i < k} (1 - Z_{j,i} Z_{j,k}), \qquad
  V = \Big(Y + t \sum_{j,i} B_{j,i}^2\Big) \otimes I - t^2 \sum_{j,i} B_{j,i} \otimes X_{j,i}.$$
The ground space of $H$ is $W$ tensored with the span of the configurations in which every gadget
is in $|000\rangle$ or $|111\rangle$, and the gap is $t^3$.

The main results are:

* the exact third-order self-energy: up to third order, processes that touch two gadgets
  contribute nothing, the second-order term cancels the $t \sum B^2$ shift, and the third-order
  term gives $-\sum_j C_j \otimes X^{\mathrm{eff}}_j$, where $C_j$ is the symmetrized product
  of the three factors of term $j$ and $X^{\mathrm{eff}}_j$ the logical $X$ of gadget $j$;
* the ground energy of the effective Hamiltonian equals that of $Y - \sum_j C_j$ when every $C_j$ is
  positive semidefinite (the minimum sits in the logical $|+\rangle$ state of every gadget);
* the parallel gadget theorem: for $\varepsilon > 0$ and
  $t \ge 2000 K^4 / \min(\varepsilon, 1)$, with $K$ polynomial in $M$ and the norm bounds, the
  ground energy of $\tilde H$ is within $\varepsilon$ of the ground energy of $Y - \sum_j C_j$;
  for commuting factors the target is $Y - 6 \sum_j B_{j,0} B_{j,1} B_{j,2}$;
* the rational parametrization $\delta = q^{-3}$, and the list of two-body terms of $\tilde H$.

Ground energies are minima of $\operatorname{Re}\langle x, M x\rangle$ over unit vectors, as in the
perturbation lemma for the ground energy this file applies.

## References

* J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*,
  SIAM J. Comput. 35 (2006), 1070-1097, arXiv:quant-ph/0406180, Sections 6.2 and 6.3.
* R. Oliveira and B. M. Terhal, *The complexity of quantum spin systems on a two-dimensional
  square lattice*, arXiv:quant-ph/0504050.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.ThreeBodyGadget

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder
open Matrix

section Configurations

/-- **Constant triple.** A bit string $u \in \{0, 1\}^3$ is constant when $u_0 = u_1 = u_2$. -/
def Const3 (u : Fin 3 → Bool) : Prop := u 0 = u 1 ∧ u 1 = u 2

instance (u : Fin 3 → Bool) : Decidable (Const3 u) := by unfold Const3; infer_instance

private lemma const3_one (u : Fin 3 → Bool) (i : Fin 3) (hu : Const3 u) :
    ¬ Const3 (fun k => xor (u k) (decide (k = i))) := by
  revert u i; decide

private lemma const3_two (u : Fin 3 → Bool) (i i' : Fin 3) (hu : Const3 u) (h : i ≠ i') :
    ¬ Const3 (fun k => xor (xor (u k) (decide (k = i))) (decide (k = i'))) := by
  revert u i i'; decide

private lemma const3_three (u : Fin 3 → Bool) (i i' i'' : Fin 3) (hu : Const3 u)
    (h : Const3 (fun k =>
      xor (xor (xor (u k) (decide (k = i))) (decide (k = i'))) (decide (k = i'')))) :
    i ≠ i' ∧ i ≠ i'' ∧ i' ≠ i'' := by
  revert u i i' i''; decide

private lemma three_eq_not (i i' i'' : Fin 3) (h : i ≠ i' ∧ i ≠ i'' ∧ i' ≠ i'') (k : Fin 3) :
    xor (xor (decide (k = i)) (decide (k = i'))) (decide (k = i'')) = true := by
  revert i i' i'' k; decide

/-- **Mediator configurations.** Basis states of the $3M$ mediator qubits, three for each of the $M$
gadgets: one bit for every pair $(j, i)$ with $j < M$ and $i < 3$. -/
abbrev Cfg (M : ℕ) := Fin M × Fin 3 → Bool

variable {M : ℕ}

/-- **Bit flip.** The configuration $c$ with the bit of mediator qubit $q$ flipped. -/
def flipBit (q : Fin M × Fin 3) (c : Cfg M) : Cfg M := fun r => xor (c r) (decide (r = q))
/-- **Gadget flip.** The configuration $c$ with all three bits of gadget $j$ flipped. -/
def flipGadget (j : Fin M) (c : Cfg M) : Cfg M := fun r => xor (c r) (decide (r.1 = j))
/-- **Code configurations.** A configuration in which every gadget is in $|000\rangle$ or
$|111\rangle$. -/
def IsCode (c : Cfg M) : Prop := ∀ j, Const3 (fun k => c (j, k))

instance : DecidablePred (@IsCode M) := fun c => by unfold IsCode; infer_instance

private lemma flipBit_apply_same (j : Fin M) (i k : Fin 3) (c : Cfg M) :
    flipBit (j, i) c (j, k) = xor (c (j, k)) (decide (k = i)) := by
  simp [flipBit]

private lemma flipBit_apply_ne {j j' : Fin M} (h : j ≠ j') (i k : Fin 3) (c : Cfg M) :
    flipBit (j', i) c (j, k) = c (j, k) := by
  simp [flipBit, h]

private lemma not_isCode_flipBit {c : Cfg M} (hc : IsCode c) (q : Fin M × Fin 3) :
    ¬ IsCode (flipBit q c) := by
  obtain ⟨j, i⟩ := q
  intro hd
  apply const3_one _ i (hc j)
  simpa only [flipBit_apply_same] using hd j

private lemma not_isCode_flipBit_flipBit {c : Cfg M} (hc : IsCode c) {a b : Fin M × Fin 3}
    (hab : a ≠ b) :
    ¬ IsCode (flipBit b (flipBit a c)) := by
  obtain ⟨j, i⟩ := a
  obtain ⟨j', i'⟩ := b
  intro hd
  by_cases hj : j' = j
  · subst hj
    have hi : i ≠ i' := fun h => hab (by rw [h])
    apply const3_two _ i i' (hc j') hi
    simpa only [flipBit_apply_same] using hd j'
  · apply const3_one _ i (hc j)
    simpa only [flipBit_apply_same, flipBit_apply_ne (Ne.symm hj)] using hd j

private lemma isCode_three {c : Cfg M} (hc : IsCode c) {a b e : Fin M × Fin 3}
    (hd : IsCode (flipBit e (flipBit b (flipBit a c)))) :
    b.1 = a.1 ∧ e.1 = a.1 ∧ a.2 ≠ b.2 ∧ a.2 ≠ e.2 ∧ b.2 ≠ e.2 := by
  obtain ⟨j, i⟩ := a
  obtain ⟨j', i'⟩ := b
  obtain ⟨j'', i''⟩ := e
  by_cases h1 : j' = j <;> by_cases h2 : j'' = j
  · subst h1 h2
    have := const3_three _ i i' i'' (hc j'') (by simpa only [flipBit_apply_same] using hd j'')
    exact ⟨rfl, rfl, this⟩
  · exfalso
    apply const3_one _ i'' (hc j'')
    subst h1
    simpa only [flipBit_apply_same, flipBit_apply_ne h2] using hd j''
  · exfalso
    apply const3_one _ i' (hc j')
    subst h2
    simpa only [flipBit_apply_same, flipBit_apply_ne h1, flipBit_apply_ne (Ne.symm h1)] using hd j'
  · exfalso
    apply const3_one _ i (hc j)
    simpa only [flipBit_apply_same, flipBit_apply_ne (Ne.symm h1), flipBit_apply_ne (Ne.symm h2)]
      using hd j

private lemma flip_three_eq {a b e : Fin M × Fin 3}
    (h : b.1 = a.1 ∧ e.1 = a.1 ∧ a.2 ≠ b.2 ∧ a.2 ≠ e.2 ∧ b.2 ≠ e.2) (c : Cfg M) :
    flipBit e (flipBit b (flipBit a c)) = flipGadget a.1 c := by
  obtain ⟨j, i⟩ := a
  obtain ⟨j', i'⟩ := b
  obtain ⟨j'', i''⟩ := e
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  subst h1 h2
  funext ⟨l, k⟩
  by_cases hl : l = j''
  · subst hl
    have := three_eq_not i i' i'' h3 k
    simp only [flipBit_apply_same, flipGadget]
    rw [Bool.xor_assoc, Bool.xor_assoc, ← Bool.xor_assoc (decide (k = i)), this]
    simp
  · simp [flipBit, flipGadget, hl]

private lemma isCode_flipGadget {c : Cfg M} (hc : IsCode c) (j : Fin M) :
    IsCode (flipGadget j c) := by
  intro l
  by_cases hl : l = j
  · subst hl
    have := hc l
    simp only [Const3, flipGadget] at this ⊢
    simp [this.1, this.2]
  · simpa [flipGadget, hl] using hc l

private lemma flipBit_flipBit (q : Fin M × Fin 3) (c : Cfg M) : flipBit q (flipBit q c) = c := by
  funext r; simp [flipBit]

private lemma flipGadget_flipGadget (j : Fin M) (c : Cfg M) :
    flipGadget j (flipGadget j c) = c := by
  funext r; simp [flipGadget]

/-- **Number of excited gadgets.** The number of gadgets whose three bits are not all equal. -/
def excitation (c : Cfg M) : ℕ := (Finset.univ.filter fun j => ¬ Const3 (fun k => c (j, k))).card

private lemma excitation_eq_zero_iff (c : Cfg M) : excitation c = 0 ↔ IsCode c := by
  simp [excitation, Finset.filter_eq_empty_iff, IsCode]

private lemma excitation_flipBit {c : Cfg M} (hc : IsCode c) (q : Fin M × Fin 3) :
    excitation (flipBit q c) = 1 := by
  rw [excitation, Finset.card_eq_one]
  refine ⟨q.1, ?_⟩
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  obtain ⟨j, i⟩ := q
  constructor
  · intro h
    by_contra hl
    exact h (by simpa only [flipBit_apply_ne hl] using hc l)
  · rintro rfl
    simpa only [flipBit_apply_same] using const3_one _ i (hc l)

end Configurations

section MediatorOperators

variable {M : ℕ}

/-- **Matrix of a configuration map.** For $f$ on configurations, the matrix with entry $1$ at
$(c, d)$ when $d = f(c)$ and $0$ otherwise; for an involution $f$ it sends $|c\rangle$ to
$|f(c)\rangle$. -/
def permMat (f : Cfg M → Cfg M) : Matrix (Cfg M) (Cfg M) ℂ :=
  Matrix.of fun c d => if d = f c then 1 else 0

private lemma permMat_apply (f : Cfg M → Cfg M) (c d : Cfg M) :
    permMat f c d = if d = f c then 1 else 0 := rfl

private lemma permMat_mul (f g : Cfg M → Cfg M) : permMat f * permMat g = permMat (g ∘ f) := by
  ext c d
  rw [Matrix.mul_apply, Finset.sum_eq_single (f c)]
  · simp [permMat_apply]
  · intro b _ hb
    simp [permMat_apply, hb]
  · simp

private lemma permMat_id : permMat (M := M) id = 1 := by
  ext c d
  simp [permMat_apply, Matrix.one_apply, eq_comm]

private lemma permMat_conjTranspose {f : Cfg M → Cfg M} (hf : Function.Involutive f) :
    (permMat f)ᴴ = permMat f := by
  ext c d
  simp only [conjTranspose_apply, permMat_apply]
  have : (c = f d) ↔ (d = f c) := ⟨fun h => by rw [h, hf], fun h => by rw [h, hf]⟩
  simp only [this]
  split_ifs <;> simp

private lemma permMat_mul_self {f : Cfg M → Cfg M} (hf : Function.Involutive f) :
    permMat f * permMat f = 1 := by
  rw [permMat_mul, hf.comp_self, permMat_id]

private lemma diagonal_mul_permMat_mul_diagonal (u w : Cfg M → ℂ) (f : Cfg M → Cfg M) :
    diagonal u * permMat f * diagonal w =
      Matrix.of fun c d => if d = f c then u c * w d else 0 := by
  ext c d
  rw [mul_diagonal, diagonal_mul, permMat_apply]
  simp only [of_apply]
  split_ifs <;> simp

private lemma permMat_mul_diagonal (w : Cfg M → ℂ) (f : Cfg M → Cfg M) :
    permMat f * diagonal w = Matrix.of fun c d => if d = f c then w d else 0 := by
  ext c d
  rw [mul_diagonal, permMat_apply]
  simp only [of_apply]
  split_ifs <;> simp

private lemma diagonal_mul_permMat (u : Cfg M → ℂ) (f : Cfg M → Cfg M) :
    diagonal u * permMat f = Matrix.of fun c d => if d = f c then u c else 0 := by
  ext c d
  rw [diagonal_mul, permMat_apply]
  simp only [of_apply]
  split_ifs <;> simp

/-- **Code projector.** The diagonal projector onto the span of the code configurations, the ground
space $L_-$ of the unperturbed gadget Hamiltonian on the mediators. -/
def codeProj : Matrix (Cfg M) (Cfg M) ℂ := diagonal fun c => if IsCode c then 1 else 0

/-- **Pauli $X$ on a mediator qubit.** The operator $X_q$ flipping mediator qubit $q$. -/
def pauliX (q : Fin M × Fin 3) : Matrix (Cfg M) (Cfg M) ℂ := permMat (flipBit q)

/-- **Logical $X$ of a gadget.** The operator $X_{j,0} X_{j,1} X_{j,2}$, which exchanges
$|000\rangle$ and $|111\rangle$ on gadget $j$. -/
def logicalX (j : Fin M) : Matrix (Cfg M) (Cfg M) ℂ := permMat (flipGadget j)

/-- **Unperturbed resolvent on the mediators.** The diagonal matrix with entry
$(z - \Delta N(c))^{-1}$ at a non-code configuration $c$ with $N(c)$ excited gadgets, and $0$ at
code configurations. -/
noncomputable def medRes (Δ z : ℝ) : Matrix (Cfg M) (Cfg M) ℂ :=
  diagonal fun c => if IsCode c then 0 else ((z : ℂ) - Δ * excitation c)⁻¹

private lemma flipBit_involutive (q : Fin M × Fin 3) : Function.Involutive (flipBit q) :=
  flipBit_flipBit q

private lemma flipGadget_involutive (j : Fin M) : Function.Involutive (flipGadget (M := M) j) :=
  flipGadget_flipGadget j

private lemma codeProj_isHermitian : (codeProj (M := M)).IsHermitian := by
  rw [codeProj]
  refine isHermitian_diagonal_of_self_adjoint _ ?_
  ext c; simp only [Pi.star_apply]; split_ifs <;> simp

private lemma codeProj_mul_self : codeProj (M := M) * codeProj = codeProj := by
  rw [codeProj, diagonal_mul_diagonal]
  congr 1; funext c; split_ifs <;> simp

private lemma pauliX_isHermitian (q : Fin M × Fin 3) : (pauliX q).IsHermitian :=
  permMat_conjTranspose (flipBit_involutive q)

private lemma logicalX_isHermitian (j : Fin M) : (logicalX (M := M) j).IsHermitian :=
  permMat_conjTranspose (flipGadget_involutive j)

private lemma logicalX_mul_self (j : Fin M) : logicalX (M := M) j * logicalX j = 1 :=
  permMat_mul_self (flipGadget_involutive j)

private lemma codeProj_mul_permMat_mul_codeProj (f : Cfg M → Cfg M) :
    codeProj * permMat f * codeProj =
      Matrix.of fun c d => if d = f c ∧ IsCode c ∧ IsCode d then 1 else 0 := by
  rw [codeProj, diagonal_mul_permMat_mul_diagonal]
  ext c d
  simp only [of_apply]
  by_cases h1 : d = f c <;> by_cases h2 : IsCode c <;> by_cases h3 : IsCode d <;> simp [h1, h2, h3]

private lemma codeProj_pauliX_codeProj (q : Fin M × Fin 3) :
    codeProj * pauliX q * codeProj = 0 := by
  rw [pauliX, codeProj_mul_permMat_mul_codeProj]
  ext c d
  simp only [of_apply, Matrix.zero_apply]
  simp only [ite_eq_right_iff, one_ne_zero, imp_false]
  rintro ⟨rfl, hc, hd⟩
  exact not_isCode_flipBit hc q hd

private lemma codeProj_pauliX_pauliX_codeProj (a b : Fin M × Fin 3) :
    codeProj * (pauliX a * pauliX b) * codeProj = if a = b then codeProj else 0 := by
  split_ifs with hab
  · subst hab
    rw [pauliX, permMat_mul_self (flipBit_involutive a), mul_one, codeProj_mul_self]
  · rw [pauliX, pauliX, permMat_mul, codeProj_mul_permMat_mul_codeProj]
    ext c d
    simp only [of_apply, Matrix.zero_apply]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    rintro ⟨rfl, hc, hd⟩
    exact not_isCode_flipBit_flipBit hc hab hd

/-- **Three flips filling one gadget.** The mediator qubits $a, b, e$ lie in one gadget and are
pairwise distinct. -/
def Tri (a b e : Fin M × Fin 3) : Prop :=
  b.1 = a.1 ∧ e.1 = a.1 ∧ a.2 ≠ b.2 ∧ a.2 ≠ e.2 ∧ b.2 ≠ e.2

instance (a b e : Fin M × Fin 3) : Decidable (Tri a b e) := by unfold Tri; infer_instance

private lemma codeProj_pauliX3_codeProj (a b e : Fin M × Fin 3) :
    codeProj * (pauliX a * pauliX b * pauliX e) * codeProj =
      if Tri a b e then codeProj * logicalX a.1 * codeProj else 0 := by
  rw [pauliX, pauliX, pauliX, permMat_mul, permMat_mul]
  split_ifs with h
  · rw [logicalX, show flipBit e ∘ flipBit b ∘ flipBit a = flipGadget a.1 from
      funext (flip_three_eq h)]
  · rw [codeProj_mul_permMat_mul_codeProj]
    ext c d
    simp only [of_apply, Matrix.zero_apply]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    rintro ⟨rfl, hc, hd⟩
    exact h (isCode_three hc hd)

private lemma codeProj_mul_medRes (Δ z : ℝ) : codeProj (M := M) * medRes Δ z = 0 := by
  rw [codeProj, medRes, diagonal_mul_diagonal, ← diagonal_zero]
  congr 1; funext c; split_ifs <;> simp

private lemma medRes_mul_codeProj (Δ z : ℝ) : medRes (M := M) Δ z * codeProj = 0 := by
  rw [codeProj, medRes, diagonal_mul_diagonal, ← diagonal_zero]
  congr 1; funext c; split_ifs <;> simp

private lemma medRes_pauliX_codeProj (Δ z : ℝ) (q : Fin M × Fin 3) :
    medRes Δ z * pauliX q * codeProj = (((z - Δ : ℝ) : ℂ))⁻¹ • (pauliX q * codeProj) := by
  rw [medRes, codeProj, pauliX, diagonal_mul_permMat_mul_diagonal, permMat_mul_diagonal]
  ext c d
  simp only [of_apply]
  by_cases h : d = flipBit q c
  · subst h
    by_cases hd : IsCode (flipBit q c)
    · have hc : c = flipBit q (flipBit q c) := by rw [flipBit_flipBit]
      have hnc : ¬ IsCode c := hc ▸ not_isCode_flipBit hd q
      have he : excitation c = 1 := hc ▸ excitation_flipBit hd q
      simp [hd, hnc, he]
    · simp [hd]
  · simp [h]

private lemma codeProj_pauliX_medRes (Δ z : ℝ) (q : Fin M × Fin 3) :
    codeProj * pauliX q * medRes Δ z = (((z - Δ : ℝ) : ℂ))⁻¹ • (codeProj * pauliX q) := by
  rw [medRes, codeProj, pauliX, diagonal_mul_permMat_mul_diagonal, diagonal_mul_permMat]
  ext c d
  simp only [of_apply]
  by_cases h : d = flipBit q c
  · subst h
    by_cases hc : IsCode c
    · have hnd := not_isCode_flipBit hc q
      have he := excitation_flipBit hc q
      simp [hc, hnd, he]
    · simp [hc]
  · simp [h]

end MediatorOperators

section KroneckerHelpers

section Kron

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private lemma sub_kron (A A' : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B := by
  ext ⟨a, c⟩ ⟨b, d⟩; simp [sub_mul]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private lemma kron_sub (A : Matrix m m ℂ) (B B' : Matrix n n ℂ) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' := by
  ext ⟨a, c⟩ ⟨b, d⟩; simp [mul_sub]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private lemma sum_kron {κ : Type*} (s : Finset κ) (A : κ → Matrix m m ℂ) (B : Matrix n n ℂ) :
    (∑ k ∈ s, A k) ⊗ₖ B = ∑ k ∈ s, A k ⊗ₖ B := by
  ext ⟨a, c⟩ ⟨b, d⟩; simp [Matrix.sum_apply, Finset.sum_mul]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private lemma kron_sum {κ : Type*} (s : Finset κ) (A : Matrix m m ℂ) (B : κ → Matrix n n ℂ) :
    A ⊗ₖ (∑ k ∈ s, B k) = ∑ k ∈ s, A ⊗ₖ B k := by
  ext ⟨a, c⟩ ⟨b, d⟩; simp [Matrix.sum_apply, Finset.mul_sum]

omit [DecidableEq m] in
private lemma kron_one_mulVec (A : Matrix m m ℂ) (y : m × n → ℂ) (a : m) (c : n) :
    ((A ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ y) (a, c) = (A *ᵥ fun b => y (b, c)) a := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

omit [DecidableEq n] in
private lemma one_kron_mulVec (B : Matrix n n ℂ) (y : m × n → ℂ) (a : m) (c : n) :
    (((1 : Matrix m m ℂ) ⊗ₖ B) *ᵥ y) (a, c) = (B *ᵥ fun d => y (a, d)) c := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

omit [DecidableEq m] [DecidableEq n] in
private lemma star_dotProduct_prod_snd (x y : m × n → ℂ) :
    star x ⬝ᵥ y = ∑ c, star (fun a => x (a, c)) ⬝ᵥ (fun a => y (a, c)) := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  exact Finset.sum_comm

omit [DecidableEq m] [DecidableEq n] in
private lemma star_dotProduct_prod_fst (x y : m × n → ℂ) :
    star x ⬝ᵥ y = ∑ a, star (fun c => x (a, c)) ⬝ᵥ (fun c => y (a, c)) := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]

omit [DecidableEq m] [DecidableEq n] in
private lemma kron_mulVec_prod (A : Matrix m m ℂ) (B : Matrix n n ℂ) (x : m → ℂ) (u : n → ℂ) :
    (A ⊗ₖ B) *ᵥ (fun i => x i.1 * u i.2) = fun i => (A *ᵥ x) i.1 * (B *ᵥ u) i.2 := by
  funext ⟨a, c⟩
  simp only [mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  ring

omit [DecidableEq m] [DecidableEq n] in
private lemma star_dotProduct_prod_prod (x x' : m → ℂ) (u u' : n → ℂ) :
    star (fun i : m × n => x i.1 * u i.2) ⬝ᵥ (fun i => x' i.1 * u' i.2) =
      (star x ⬝ᵥ x') * (star u ⬝ᵥ u') := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, Finset.sum_mul_sum, star_mul']
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  ring

end Kron

section Norms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sq_mulVec_le (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    (star (A *ᵥ x) ⬝ᵥ (A *ᵥ x)).re ≤ ‖A‖ ^ 2 * (star x ⬝ᵥ x).re := by
  rw [sqn_eq, sqn_eq, ← mul_pow]
  have h : ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ ι)‖ ≤
      ‖A‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ := by
    simpa using Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)
  gcongr

private lemma norm_le_of_sq_mulVec_le (A : Matrix ι ι ℂ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x : ι → ℂ, (star (A *ᵥ x) ⬝ᵥ (A *ᵥ x)).re ≤ b ^ 2 * (star x ⬝ᵥ x).re) : ‖A‖ ≤ b := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun x => ?_
  have hx := h x.ofLp
  rw [sqn_eq, sqn_eq] at hx
  have h2 : ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℂ ι)‖ ≤
      b * ‖(WithLp.toLp 2 x.ofLp : EuclideanSpace ℂ ι)‖ := by
    rw [← mul_pow] at hx
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hx
  simpa [Matrix.toLpLin_apply] using h2

end Norms

section KronNorm

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private lemma norm_kron_one_le (A : Matrix m m ℂ) : ‖A ⊗ₖ (1 : Matrix n n ℂ)‖ ≤ ‖A‖ := by
  refine norm_le_of_sq_mulVec_le _ (norm_nonneg _) fun y => ?_
  rw [star_dotProduct_prod_snd, star_dotProduct_prod_snd y, Complex.re_sum, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have hs : (fun a => ((A ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ y) (a, c)) = A *ᵥ fun b => y (b, c) :=
    funext fun a => kron_one_mulVec A y a c
  rw [hs]
  exact sq_mulVec_le A _

private lemma norm_one_kron_le (B : Matrix n n ℂ) : ‖(1 : Matrix m m ℂ) ⊗ₖ B‖ ≤ ‖B‖ := by
  refine norm_le_of_sq_mulVec_le _ (norm_nonneg _) fun y => ?_
  rw [star_dotProduct_prod_fst, star_dotProduct_prod_fst y, Complex.re_sum, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hs : (fun c => (((1 : Matrix m m ℂ) ⊗ₖ B) *ᵥ y) (a, c)) = B *ᵥ fun d => y (a, d) :=
    funext fun c => one_kron_mulVec B y a c
  rw [hs]
  exact sq_mulVec_le B _

private lemma norm_kron_le (A : Matrix m m ℂ) (B : Matrix n n ℂ) : ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have h : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ B) := by
    rw [← mul_kronecker_mul, mul_one, one_mul]
  rw [h]
  exact (norm_mul_le _ _).trans (mul_le_mul (norm_kron_one_le A) (norm_one_kron_le B)
    (norm_nonneg _) (norm_nonneg _))

end KronNorm

end KroneckerHelpers

section LiftedOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

/-- **Work operator.** The operator $A \otimes I$ on the work space tensored with the mediators. -/
abbrev liftW (M : ℕ) (A : Matrix ι ι ℂ) : Matrix (ι × Cfg M) (ι × Cfg M) ℂ :=
  A ⊗ₖ (1 : Matrix (Cfg M) (Cfg M) ℂ)

/-- **Mediator operator.** The operator $I \otimes m$ on the work space tensored with the mediators.
-/
abbrev liftM (ι : Type*) [DecidableEq ι] (m : Matrix (Cfg M) (Cfg M) ℂ) :
    Matrix (ι × Cfg M) (ι × Cfg M) ℂ :=
  (1 : Matrix ι ι ℂ) ⊗ₖ m

/-- **Coupling operator.** $T = \sum_{j, i} B_{j,i} \otimes X_{j,i}$, coupling each factor $B_{j,i}$
of term $j$ to mediator qubit $(j, i)$. -/
def couplingT (B : Fin M → Fin 3 → Matrix ι ι ℂ) : Matrix (ι × Cfg M) (ι × Cfg M) ℂ :=
  ∑ q : Fin M × Fin 3, B q.1 q.2 ⊗ₖ pauliX q

/-- **Sum of squares.** $\sum_{j, i} B_{j,i}^2$. -/
def sqSum (B : Fin M → Fin 3 → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ q : Fin M × Fin 3, B q.1 q.2 * B q.1 q.2

/-- **Symmetrized triple product.**
$\sum_{\sigma \in S_3} D_{\sigma(0)} D_{\sigma(1)} D_{\sigma(2)}$; it equals $6 D_0 D_1 D_2$ when
the three factors commute. -/
def symProd (D : Fin 3 → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  D 0 * D 1 * D 2 + D 0 * D 2 * D 1 + D 1 * D 0 * D 2 + D 1 * D 2 * D 0 +
    D 2 * D 0 * D 1 + D 2 * D 1 * D 0

private lemma liftM_mul_kron_mul_liftM (m₁ m₂ m : Matrix (Cfg M) (Cfg M) ℂ) (A : Matrix ι ι ℂ) :
    liftM ι m₁ * (A ⊗ₖ m) * liftM ι m₂ = A ⊗ₖ (m₁ * m * m₂) := by
  simp only [liftM, ← mul_kronecker_mul, one_mul, mul_one]

private lemma liftM_mul_couplingT_mul_liftM (m₁ m₂ : Matrix (Cfg M) (Cfg M) ℂ)
    (B : Fin M → Fin 3 → Matrix ι ι ℂ) :
    liftM ι m₁ * couplingT B * liftM ι m₂ = ∑ q, B q.1 q.2 ⊗ₖ (m₁ * pauliX q * m₂) := by
  simp only [couplingT, Finset.mul_sum, Finset.sum_mul, liftM_mul_kron_mul_liftM]

omit [DecidableEq ι] in
private lemma sum_tri (B : Fin M → Fin 3 → Matrix ι ι ℂ) (X : Fin M → Matrix (Cfg M) (Cfg M) ℂ) :
    (∑ a : Fin M × Fin 3, ∑ b : Fin M × Fin 3, ∑ e : Fin M × Fin 3,
      if Tri a b e then (B a.1 a.2 * B b.1 b.2 * B e.1 e.2) ⊗ₖ X a.1 else 0) =
      ∑ j, symProd (B j) ⊗ₖ X j := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_prod_type, Tri, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [Fin.sum_univ_three, symProd, add_kronecker]
  abel

/-- **Unperturbed gadget Hamiltonian, diagonal form.** The diagonal matrix $t^3 N(c)$ on the
mediators, $N(c)$ the number of excited gadgets; it is the sum of the pair terms
$\frac{t^3}{4}(1 - Z Z)$ of every gadget. -/
noncomputable def medH0 (t : ℝ) : Matrix (Cfg M) (Cfg M) ℂ :=
  diagonal fun c => ((t ^ 3 * excitation c : ℝ) : ℂ)

omit [Fintype ι] in
private lemma one_kron_diagonal (d : Cfg M → ℂ) :
    (1 : Matrix ι ι ℂ) ⊗ₖ diagonal d = diagonal fun x => d x.2 := by
  rw [← diagonal_one, diagonal_kronecker_diagonal]; simp

private lemma re_star_mul_self (a : ℂ) : (star a * a).re = ‖a‖ ^ 2 := by
  rw [RCLike.star_def, Complex.conj_mul']; norm_cast

private lemma liftM_codeProj_mulVec_eq_zero {w : ι × Cfg M → ℂ} (hw : liftM ι codeProj *ᵥ w = 0)
    (x : ι × Cfg M) (hx : IsCode x.2) : w x = 0 := by
  have := congrFun hw x
  rw [codeProj, liftM, one_kron_diagonal, mulVec_diagonal] at this
  simpa [hx] using this

private lemma medH0_gap {t : ℝ} (ht : 0 ≤ t) (w : ι × Cfg M → ℂ) (hw : liftM ι codeProj *ᵥ w = 0) :
    t ^ 3 * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (liftM ι (medH0 t) *ᵥ w)).re := by
  rw [medH0, liftM, one_kron_diagonal]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : IsCode x.2
  · simp [liftM_codeProj_mulVec_eq_zero hw x hx]
  · have he : (1 : ℝ) ≤ excitation x.2 := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => hx ((excitation_eq_zero_iff _).1 h)
    rw [mul_left_comm, Complex.re_ofReal_mul, re_star_mul_self]
    have h3 : 0 ≤ t ^ 3 := by positivity
    have h4 : 0 ≤ ‖w x‖ ^ 2 := by positivity
    nlinarith [mul_nonneg h3 h4]

private lemma liftM_mul_liftM (m₁ m₂ : Matrix (Cfg M) (Cfg M) ℂ) :
    liftM ι m₁ * liftM ι m₂ = liftM ι (m₁ * m₂) := by
  simp only [liftM, ← mul_kronecker_mul, one_mul]

omit [Fintype ι] in
private lemma liftM_isHermitian {m : Matrix (Cfg M) (Cfg M) ℂ} (hm : m.IsHermitian) :
    (liftM ι m).IsHermitian := by
  simp only [IsHermitian, liftM, conjTranspose_kronecker, conjTranspose_one, hm.eq]

omit [Fintype ι] in
private lemma codeProj_isHermitian' : (liftM ι (codeProj (M := M))).IsHermitian :=
  liftM_isHermitian codeProj_isHermitian

private lemma codeProj_idem' :
    liftM ι (codeProj (M := M)) * liftM ι codeProj = liftM ι codeProj := by
  rw [liftM_mul_liftM, codeProj_mul_self]

omit [Fintype ι] in
private lemma medH0_isHermitian (t : ℝ) : (liftM ι (medH0 (M := M) t)).IsHermitian := by
  refine liftM_isHermitian (isHermitian_diagonal_of_self_adjoint _ ?_)
  ext c; simp

private lemma medH0_mul_codeProj (t : ℝ) : liftM ι (medH0 (M := M) t) * liftM ι codeProj = 0 := by
  have h : medH0 t * codeProj = (0 : Matrix (Cfg M) (Cfg M) ℂ) := by
    rw [medH0, codeProj, diagonal_mul_diagonal]
    ext c d
    simp only [diagonal_apply, Matrix.zero_apply]
    by_cases hcd : c = d
    · subst hcd
      by_cases hc : IsCode c
      · simp [(excitation_eq_zero_iff c).2 hc]
      · simp [hc]
    · simp [hcd]
  rw [liftM_mul_liftM, h]
  simp [liftM]

/-- **Resolvent of the unperturbed gadget Hamiltonian.** For $0 \le t$ and $z < t^3$, the resolvent
$(z - H_{++})^{-1}$ of $H = I \otimes t^3 N$ on the complement of the code space is
$I \otimes (z - t^3 N)^{-1}$, extended by zero on the code space. -/
lemma plusResolvent_gadget {t z : ℝ} (ht : 0 ≤ t) (hz : z < t ^ 3) :
    plusResolvent (liftM ι (medH0 (M := M) t)) (liftM ι codeProj) z =
      liftM ι (medRes (t ^ 3) z) := by
  refine plusResolvent_eq_of codeProj_isHermitian' codeProj_idem' (medH0_gap ht) hz _ ?_ ?_
  · rw [liftM_mul_liftM, codeProj_mul_medRes]; simp [liftM]
  · have h1 : (1 : Matrix (ι × Cfg M) (ι × Cfg M) ℂ) = liftM ι 1 := by simp [liftM]
    have hz1 : (z : ℂ) • (1 : Matrix (ι × Cfg M) (ι × Cfg M) ℂ) = liftM ι ((z : ℂ) • 1) := by
      simp [liftM, kronecker_smul]
    rw [hz1, h1, liftM, liftM, liftM, ← kron_sub, ← kron_sub, ← kron_sub, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [mul_one]
    congr 1
    have e1 : (1 - codeProj : Matrix (Cfg M) (Cfg M) ℂ) =
        diagonal fun c => if IsCode c then 0 else 1 := by
      ext c d
      by_cases hcd : c = d
      · subst hcd; by_cases hc : IsCode c <;> simp [codeProj, hc]
      · simp [codeProj, hcd]
    have e2 : (medH0 t - (z : ℂ) • 1 : Matrix (Cfg M) (Cfg M) ℂ) =
        diagonal fun c => ((t ^ 3 * excitation c : ℝ) : ℂ) - z := by
      ext c d
      by_cases hcd : c = d
      · subst hcd; simp [medH0]
      · simp [medH0, hcd]
    have e3 : (codeProj - 1 : Matrix (Cfg M) (Cfg M) ℂ) =
        diagonal fun c => if IsCode c then 0 else -1 := by
      ext c d
      by_cases hcd : c = d
      · subst hcd; by_cases hc : IsCode c <;> simp [codeProj, hc]
      · simp [codeProj, hcd]
    rw [e1, e2, e3, medRes, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext c
    split_ifs with h
    · simp
    · have he : (1 : ℝ) ≤ excitation c := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h' => h ((excitation_eq_zero_iff _).1 h')
      have hne : ((t ^ 3 * excitation c : ℝ) : ℂ) - z ≠ 0 := by
        rw [← Complex.ofReal_sub]
        refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
        have h3 : 0 ≤ t ^ 3 := by positivity
        nlinarith
      push_cast at hne ⊢
      have : ((z : ℂ) - t ^ 3 * excitation c) = -((t : ℂ) ^ 3 * excitation c - z) := by ring
      rw [this, inv_neg]
      field_simp

end LiftedOperators

section SelfEnergyTerms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

private def coup (F : Fin M × Fin 3 → Matrix ι ι ℂ) : Matrix (ι × Cfg M) (ι × Cfg M) ℂ :=
  ∑ q : Fin M × Fin 3, F q ⊗ₖ pauliX q

omit [Fintype ι] [DecidableEq ι] in
private lemma couplingT_eq (B : Fin M → Fin 3 → Matrix ι ι ℂ) :
    couplingT B = coup fun q => B q.1 q.2 := rfl

omit [DecidableEq ι] in
private lemma liftW_mul_coup (W : Matrix ι ι ℂ) (F : Fin M × Fin 3 → Matrix ι ι ℂ) :
    liftW M W * coup F = coup fun q => W * F q := by
  simp only [coup, Finset.mul_sum, liftW, ← mul_kronecker_mul, one_mul]

private lemma liftM_mul_coup_mul_liftM (m₁ m₂ : Matrix (Cfg M) (Cfg M) ℂ)
    (F : Fin M × Fin 3 → Matrix ι ι ℂ) :
    liftM ι m₁ * coup F * liftM ι m₂ = ∑ q, F q ⊗ₖ (m₁ * pauliX q * m₂) := by
  simp only [coup, Finset.mul_sum, Finset.sum_mul, liftM_mul_kron_mul_liftM]

private lemma coup_mul_liftM (m : Matrix (Cfg M) (Cfg M) ℂ) (F : Fin M × Fin 3 → Matrix ι ι ℂ) :
    coup F * liftM ι m = ∑ q, F q ⊗ₖ (pauliX q * m) := by
  simp only [coup, Finset.sum_mul, liftM, ← mul_kronecker_mul, mul_one]

private lemma liftM_mul_coup (m : Matrix (Cfg M) (Cfg M) ℂ) (F : Fin M × Fin 3 → Matrix ι ι ℂ) :
    liftM ι m * coup F = ∑ q, F q ⊗ₖ (m * pauliX q) := by
  simp only [coup, Finset.mul_sum, liftM, ← mul_kronecker_mul, one_mul]

private lemma P_coup_P (F : Fin M × Fin 3 → Matrix ι ι ℂ) :
    liftM ι codeProj * coup F * liftM ι codeProj = 0 := by
  rw [liftM_mul_coup_mul_liftM]
  simp [codeProj_pauliX_codeProj]

private lemma P_liftW_P (W : Matrix ι ι ℂ) :
    liftM ι codeProj * liftW M W * liftM ι codeProj = W ⊗ₖ codeProj := by
  rw [liftW, liftM_mul_kron_mul_liftM, mul_one, codeProj_mul_self]

omit [DecidableEq ι] in
private lemma coup_mul_coup (F F' : Fin M × Fin 3 → Matrix ι ι ℂ) :
    coup F * coup F' = ∑ a, ∑ b, (F a * F' b) ⊗ₖ (pauliX a * pauliX b) := by
  simp only [coup, Finset.sum_mul_sum, ← mul_kronecker_mul]

private lemma P_coup_coup_P (F F' : Fin M × Fin 3 → Matrix ι ι ℂ) :
    liftM ι codeProj * coup F * coup F' * liftM ι codeProj =
      (∑ q, F q * F' q) ⊗ₖ codeProj := by
  rw [mul_assoc (liftM ι codeProj), coup_mul_coup]
  simp only [Finset.mul_sum, Finset.sum_mul, liftM_mul_kron_mul_liftM,
    codeProj_pauliX_pauliX_codeProj, sum_kron]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

omit [DecidableEq ι] in
private lemma coup_mul_coup_mul_coup (F₁ F₂ F₃ : Fin M × Fin 3 → Matrix ι ι ℂ) :
    coup F₁ * coup F₂ * coup F₃ =
      ∑ a, ∑ b, ∑ e, (F₁ a * F₂ b * F₃ e) ⊗ₖ (pauliX a * pauliX b * pauliX e) := by
  rw [coup_mul_coup, coup, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  simp only [← mul_kronecker_mul]

private lemma P_coup3_P (F₁ F₂ F₃ : Fin M × Fin 3 → Matrix ι ι ℂ) :
    liftM ι codeProj * coup F₁ * coup F₂ * coup F₃ * liftM ι codeProj =
      ∑ a, ∑ b, ∑ e, if Tri a b e then
        (F₁ a * F₂ b * F₃ e) ⊗ₖ (codeProj * logicalX a.1 * codeProj) else 0 := by
  have h : liftM ι codeProj * coup F₁ * coup F₂ * coup F₃ * liftM ι codeProj =
      liftM ι codeProj * (coup F₁ * coup F₂ * coup F₃) * liftM ι codeProj := by
    simp only [mul_assoc]
  rw [h, coup_mul_coup_mul_coup]
  simp only [Finset.sum_mul, Finset.mul_sum, liftM_mul_kron_mul_liftM, codeProj_pauliX3_codeProj]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

private lemma P_T3_P (B : Fin M → Fin 3 → Matrix ι ι ℂ) :
    liftM ι codeProj * couplingT B * couplingT B * couplingT B * liftM ι codeProj =
      ∑ j, symProd (B j) ⊗ₖ (codeProj * logicalX j * codeProj) := by
  rw [couplingT_eq, P_coup3_P, sum_tri B fun j => codeProj * logicalX j * codeProj]

/-- **Gadget perturbation.**
$V = (Y + t \sum_{j,i} B_{j,i}^2) \otimes I - t^2 \sum_{j,i} B_{j,i} \otimes X_{j,i}$, where
$t = \delta^{-1}$.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*
(arXiv:quant-ph/0406180, Section 6.3, Eq. (15)), SIAM J. Comput. 35 (2006). -/
noncomputable def gadgetV (t : ℝ) (Y : Matrix ι ι ℂ) (B : Fin M → Fin 3 → Matrix ι ι ℂ) :
    Matrix (ι × Cfg M) (ι × Cfg M) ℂ :=
  liftW M (Y + (t : ℂ) • sqSum B) - ((t ^ 2 : ℝ) : ℂ) • couplingT B

variable (t z : ℝ) (Y : Matrix ι ι ℂ) (B : Fin M → Fin 3 → Matrix ι ι ℂ)

private lemma G_V_P :
    liftM ι (medRes (t ^ 3) z) * gadgetV t Y B * liftM ι codeProj =
      -((t ^ 2 * (z - t ^ 3)⁻¹ : ℝ) : ℂ) • (couplingT B * liftM ι codeProj) := by
  rw [gadgetV, mul_sub, sub_mul, liftW, liftM_mul_kron_mul_liftM, mul_one, medRes_mul_codeProj,
    kronecker_zero, zero_sub, mul_smul_comm, smul_mul_assoc, couplingT_eq,
    liftM_mul_coup_mul_liftM, coup_mul_liftM]
  simp only [medRes_pauliX_codeProj, kronecker_smul, ← Finset.smul_sum, smul_smul, neg_smul]
  congr 2
  push_cast
  ring

private lemma P_V_G :
    liftM ι codeProj * gadgetV t Y B * liftM ι (medRes (t ^ 3) z) =
      -((t ^ 2 * (z - t ^ 3)⁻¹ : ℝ) : ℂ) • (liftM ι codeProj * couplingT B) := by
  rw [gadgetV, mul_sub, sub_mul, liftW, liftM_mul_kron_mul_liftM, mul_one, codeProj_mul_medRes,
    kronecker_zero, zero_sub, mul_smul_comm, smul_mul_assoc, couplingT_eq,
    liftM_mul_coup_mul_liftM, liftM_mul_coup]
  simp only [codeProj_pauliX_medRes, kronecker_smul, ← Finset.smul_sum, smul_smul, neg_smul]
  congr 2
  push_cast
  ring

private lemma P_V_P :
    liftM ι codeProj * gadgetV t Y B * liftM ι codeProj = (Y + (t : ℂ) • sqSum B) ⊗ₖ codeProj := by
  rw [gadgetV, mul_sub, sub_mul, P_liftW_P, mul_smul_comm, smul_mul_assoc, couplingT_eq, P_coup_P,
    smul_zero, sub_zero]

private lemma P_V_TP :
    liftM ι codeProj * gadgetV t Y B * (couplingT B * liftM ι codeProj) =
      -((t ^ 2 : ℝ) : ℂ) • (sqSum B ⊗ₖ codeProj) := by
  rw [gadgetV, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  have h1 : liftM ι codeProj * liftW M (Y + (t : ℂ) • sqSum B) *
      (couplingT B * liftM ι codeProj) = 0 := by
    rw [← mul_assoc, mul_assoc _ (liftW M _), couplingT_eq, liftW_mul_coup, P_coup_P]
  have h2 : liftM ι codeProj * couplingT B * (couplingT B * liftM ι codeProj) =
      sqSum B ⊗ₖ codeProj := by
    rw [← mul_assoc, couplingT_eq, P_coup_coup_P]; rfl
  rw [h1, h2, zero_sub, neg_smul]

private lemma PT_V_TP :
    liftM ι codeProj * couplingT B * gadgetV t Y B * (couplingT B * liftM ι codeProj) =
      liftM ι codeProj * couplingT B * liftW M (Y + (t : ℂ) • sqSum B) * couplingT B *
          liftM ι codeProj -
        ((t ^ 2 : ℝ) : ℂ) • ∑ j, symProd (B j) ⊗ₖ (codeProj * logicalX j * codeProj) := by
  rw [← P_T3_P, gadgetV, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  simp only [mul_assoc]

end SelfEnergyTerms

section ThirdOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

/-- **Effective Hamiltonian on the code space.**
$Y \otimes P - \sum_j C_j \otimes P X^{\mathrm{eff}}_j P$, where $P$ is the code projector, $C_j$
the symmetrized product of the factors of term $j$ and $X^{\mathrm{eff}}_j$ the logical $X$ of
gadget $j$. -/
def effHam (Y : Matrix ι ι ℂ) (B : Fin M → Fin 3 → Matrix ι ι ℂ) :
    Matrix (ι × Cfg M) (ι × Cfg M) ℂ :=
  Y ⊗ₖ codeProj - ∑ j, symProd (B j) ⊗ₖ (codeProj * logicalX j * codeProj)

variable (t z : ℝ) (Y : Matrix ι ι ℂ) (B : Fin M → Fin 3 → Matrix ι ι ℂ)

/-- **Third-order self-energy of the gadget.** For $0 \le t$ and $z < t^3$, with
$G = (z - H_{++})^{-1}$ and $g = (z - t^3)^{-1}$,

$$V_{--} + V_{-+} G V_{+-} + V_{-+} G V_{++} G V_{+-} - H_{\mathrm{eff}}
= (t + t^4 g) \Big(\sum B^2\Big) \otimes P + t^4 g^2 \, P T W T P
+ (1 - t^6 g^2) \sum_j C_j \otimes P X^{\mathrm{eff}}_j P,$$

where $W = (Y + t \sum B^2) \otimes I$. Cross-gadget processes contribute nothing up to third
order.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*
(arXiv:quant-ph/0406180, Sections 6.2 and 6.3, Eqs. (14) and (16)), SIAM J. Comput. 35 (2006). -/
lemma thirdOrder_sub_effHam (ht : 0 ≤ t) (hz : z < t ^ 3) :
    liftM ι codeProj * gadgetV t Y B * liftM ι codeProj +
        liftM ι codeProj * gadgetV t Y B *
          plusResolvent (liftM ι (medH0 t)) (liftM ι codeProj) z * gadgetV t Y B *
            liftM ι codeProj +
        liftM ι codeProj * gadgetV t Y B *
          plusResolvent (liftM ι (medH0 t)) (liftM ι codeProj) z * gadgetV t Y B *
            plusResolvent (liftM ι (medH0 t)) (liftM ι codeProj) z * gadgetV t Y B *
              liftM ι codeProj - effHam Y B =
      ((t + t ^ 4 * (z - t ^ 3)⁻¹ : ℝ) : ℂ) • (sqSum B ⊗ₖ codeProj) +
        ((t ^ 4 * ((z - t ^ 3)⁻¹) ^ 2 : ℝ) : ℂ) •
          (liftM ι codeProj * couplingT B * liftW M (Y + (t : ℂ) • sqSum B) * couplingT B *
            liftM ι codeProj) +
        ((1 - t ^ 6 * ((z - t ^ 3)⁻¹) ^ 2 : ℝ) : ℂ) •
          ∑ j, symProd (B j) ⊗ₖ (codeProj * logicalX j * codeProj) := by
  rw [plusResolvent_gadget ht hz]
  have h2 : liftM ι codeProj * gadgetV t Y B * liftM ι (medRes (t ^ 3) z) * gadgetV t Y B *
      liftM ι codeProj = liftM ι codeProj * gadgetV t Y B *
        (liftM ι (medRes (t ^ 3) z) * gadgetV t Y B * liftM ι codeProj) := by
    simp only [mul_assoc]
  have h3 : liftM ι codeProj * gadgetV t Y B * liftM ι (medRes (t ^ 3) z) * gadgetV t Y B *
      liftM ι (medRes (t ^ 3) z) * gadgetV t Y B * liftM ι codeProj =
      (liftM ι codeProj * gadgetV t Y B * liftM ι (medRes (t ^ 3) z)) * gadgetV t Y B *
        (liftM ι (medRes (t ^ 3) z) * gadgetV t Y B * liftM ι codeProj) := by
    simp only [mul_assoc]
  rw [h2, h3, G_V_P, P_V_G, mul_smul_comm, P_V_TP, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, PT_V_TP, P_V_P, effHam, add_kronecker, smul_kronecker]
  generalize (z - t ^ 3)⁻¹ = g
  push_cast
  module

end ThirdOrder

section NormBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

private lemma norm_one_le' {κ : Type*} [Fintype κ] [DecidableEq κ] : ‖(1 : Matrix κ κ ℂ)‖ ≤ 1 :=
  norm_le_of_sq_mulVec_le _ zero_le_one fun x => by simp

private lemma norm_le_one_of_involution {κ : Type*} [Fintype κ] [DecidableEq κ] {X : Matrix κ κ ℂ}
    (hX : X.IsHermitian) (hXX : X * X = 1) : ‖X‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := X)
  rw [Matrix.star_eq_conjTranspose, hX.eq, hXX] at h
  have h1 := norm_one_le' (κ := κ)
  nlinarith [norm_nonneg X]

private lemma norm_codeProj_le : ‖(codeProj (M := M))‖ ≤ 1 :=
  norm_proj_le _ codeProj_isHermitian codeProj_mul_self

private lemma norm_pauliX_le (q : Fin M × Fin 3) : ‖pauliX q‖ ≤ 1 :=
  norm_le_one_of_involution (pauliX_isHermitian q) (permMat_mul_self (flipBit_involutive q))

private lemma norm_logicalX_le (j : Fin M) : ‖logicalX (M := M) j‖ ≤ 1 :=
  norm_le_one_of_involution (logicalX_isHermitian j) (logicalX_mul_self j)

private lemma norm_liftM_le (m : Matrix (Cfg M) (Cfg M) ℂ) : ‖liftM ι m‖ ≤ ‖m‖ := norm_one_kron_le m

private lemma norm_liftW_le (A : Matrix ι ι ℂ) : ‖liftW M A‖ ≤ ‖A‖ := norm_kron_one_le A

private lemma norm_couplingT_le (B : Fin M → Fin 3 → Matrix ι ι ℂ) :
    ‖couplingT B‖ ≤ ∑ q : Fin M × Fin 3, ‖B q.1 q.2‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  calc ‖B q.1 q.2 ⊗ₖ pauliX q‖ ≤ ‖B q.1 q.2‖ * ‖pauliX q‖ := norm_kron_le _ _
    _ ≤ ‖B q.1 q.2‖ * 1 := by gcongr; exact norm_pauliX_le q
    _ = _ := mul_one _

private lemma norm_sqSum_le (B : Fin M → Fin 3 → Matrix ι ι ℂ) :
    ‖sqSum B‖ ≤ ∑ q : Fin M × Fin 3, ‖B q.1 q.2‖ ^ 2 := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [sq]; exact norm_mul_le _ _

private lemma norm_symProd_le (D : Fin 3 → Matrix ι ι ℂ) {β : ℝ} (hD : ∀ i, ‖D i‖ ≤ β) :
    ‖symProd D‖ ≤ 6 * β ^ 3 := by
  have hβ : 0 ≤ β := (norm_nonneg _).trans (hD 0)
  have h3 : ∀ a b c : Fin 3, ‖D a * D b * D c‖ ≤ β ^ 3 := fun a b c => by
    calc ‖D a * D b * D c‖ ≤ ‖D a‖ * ‖D b‖ * ‖D c‖ :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ β * β * β := by gcongr <;> exact hD _
      _ = β ^ 3 := by ring
  unfold symProd
  calc _ ≤ ‖D 0 * D 1 * D 2‖ + ‖D 0 * D 2 * D 1‖ + ‖D 1 * D 0 * D 2‖ + ‖D 1 * D 2 * D 0‖ +
        ‖D 2 * D 0 * D 1‖ + ‖D 2 * D 1 * D 0‖ := by
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        exact norm_add_le _ _
    _ ≤ 6 * β ^ 3 := by linarith [h3 0 1 2, h3 0 2 1, h3 1 0 2, h3 1 2 0, h3 2 0 1, h3 2 1 0]

private lemma norm_gadgetV_le {t : ℝ} (ht : 0 ≤ t) (Y : Matrix ι ι ℂ)
    (B : Fin M → Fin 3 → Matrix ι ι ℂ) :
    ‖gadgetV t Y B‖ ≤ ‖Y‖ + t * ‖sqSum B‖ + t ^ 2 * ‖couplingT B‖ := by
  unfold gadgetV
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖liftW M (Y + (t : ℂ) • sqSum B)‖ ≤ ‖Y‖ + t * ‖sqSum B‖ := by
    refine (norm_liftW_le _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
  have h2 : ‖((t ^ 2 : ℝ) : ℂ) • couplingT B‖ = t ^ 2 * ‖couplingT B‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith

omit [DecidableEq ι] in
private lemma gadgetV_isHermitian (t : ℝ) {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian)
    {B : Fin M → Fin 3 → Matrix ι ι ℂ} (hB : ∀ j i, (B j i).IsHermitian) :
    (gadgetV t Y B).IsHermitian := by
  have hS : (sqSum B).IsHermitian := by
    unfold sqSum IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [conjTranspose_mul, (hB _ _).eq]
  have hT : (couplingT B).IsHermitian := by
    unfold couplingT IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [conjTranspose_kronecker, (hB _ _).eq, (pauliX_isHermitian q).eq]
  unfold gadgetV IsHermitian
  rw [conjTranspose_sub, conjTranspose_smul, liftW, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_add, conjTranspose_smul, hY.eq, hS.eq, hT.eq]
  simp

end NormBounds

section EffectiveGroundEnergy

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

private lemma le_quadForm_of_isLeast {κ : Type*} [Fintype κ] {A : Matrix κ κ ℂ}
    {lam : ℝ}
    (h : IsLeast {r | ∃ x : κ → ℂ, (star x ⬝ᵥ x).re = 1 ∧ (star x ⬝ᵥ (A *ᵥ x)).re = r} lam)
    (u : κ → ℂ) : lam * (star u ⬝ᵥ u).re ≤ (star u ⬝ᵥ (A *ᵥ u)).re := by
  set n := (star u ⬝ᵥ u).re with hn
  have hn0 : 0 ≤ n := sqn_nonneg u
  rcases hn0.eq_or_lt with h0 | hpos
  · have hu : u = 0 := by
      have : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ κ)‖ ^ 2 = 0 := by
        rw [← sqn_eq, ← hn, ← h0]
      have h2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      rw [norm_eq_zero] at h2
      simpa using congrArg WithLp.ofLp h2
    simp [hu, ← h0]
  · set s : ℝ := (Real.sqrt n)⁻¹
    have hs : s ^ 2 * n = 1 := by
      rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hmem := h.2 ⟨(s : ℂ) • u, by
      rw [star_smul, smul_dotProduct, dotProduct_smul]
      simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul, ← mul_assoc]
      rw [← Complex.ofReal_mul, Complex.re_ofReal_mul, ← sq, hs], rfl⟩
    have hq : (star ((s : ℂ) • u) ⬝ᵥ (A *ᵥ ((s : ℂ) • u))).re =
        s ^ 2 * (star u ⬝ᵥ (A *ᵥ u)).re := by
      rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
      simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul, ← mul_assoc]
      rw [← Complex.ofReal_mul, Complex.re_ofReal_mul, ← sq]
    rw [hq] at hmem
    calc lam * n ≤ s ^ 2 * (star u ⬝ᵥ (A *ᵥ u)).re * n := mul_le_mul_of_nonneg_right hmem hpos.le
      _ = (star u ⬝ᵥ (A *ᵥ u)).re * (s ^ 2 * n) := by ring
      _ = _ := by rw [hs, mul_one]

/-- **Target Hamiltonian.** $Y - \sum_j C_j$ with $C_j$ the symmetrized product of the three factors
of term $j$; for commuting factors $C_j = 6 B_{j,0} B_{j,1} B_{j,2}$. -/
def targetHam (Y : Matrix ι ι ℂ) (B : Fin M → Fin 3 → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Y - ∑ j, symProd (B j)

omit [DecidableEq ι] in
private lemma liftW_quadForm_ge {A : Matrix ι ι ℂ} {lam : ℝ}
    (h : IsLeast {r | ∃ x : ι → ℂ, (star x ⬝ᵥ x).re = 1 ∧ (star x ⬝ᵥ (A *ᵥ x)).re = r} lam)
    (y : ι × Cfg M → ℂ) : lam * (star y ⬝ᵥ y).re ≤ (star y ⬝ᵥ (liftW M A *ᵥ y)).re := by
  rw [star_dotProduct_prod_snd, star_dotProduct_prod_snd y, Complex.re_sum, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have hs : (fun a => (liftW M A *ᵥ y) (a, c)) = A *ᵥ fun b => y (b, c) :=
    funext fun a => kron_one_mulVec A y a c
  rw [hs]
  exact le_quadForm_of_isLeast h _

private lemma codeProj_sub_eq (j : Fin M) :
    ((1 - logicalX j) * codeProj)ᴴ * ((1 - logicalX j) * codeProj) =
      (2 : ℂ) • (codeProj - codeProj * logicalX j * codeProj) := by
  have hX := logicalX_isHermitian (M := M) j
  have hXX := logicalX_mul_self (M := M) j
  have hp := codeProj_isHermitian (M := M)
  have hpp := codeProj_mul_self (M := M)
  rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hX.eq, hp.eq]
  calc codeProj * (1 - logicalX j) * ((1 - logicalX j) * codeProj) =
      codeProj * codeProj - codeProj * logicalX j * codeProj - codeProj * logicalX j * codeProj +
        codeProj * (logicalX j * logicalX j) * codeProj := by noncomm_ring
    _ = _ := by rw [hXX, hpp, mul_one, hpp, two_smul]; abel

omit [DecidableEq ι] in
private lemma effHam_eq (Y : Matrix ι ι ℂ) (B : Fin M → Fin 3 → Matrix ι ι ℂ) :
    effHam Y B = targetHam Y B ⊗ₖ codeProj +
      ∑ j, symProd (B j) ⊗ₖ (codeProj - codeProj * logicalX j * codeProj) := by
  rw [effHam, targetHam, sub_kron, sum_kron]
  simp only [kron_sub, Finset.sum_sub_distrib]
  abel

private lemma effHam_quadForm_ge {Y : Matrix ι ι ℂ} {B : Fin M → Fin 3 → Matrix ι ι ℂ}
    (hC : ∀ j, (symProd (B j)).PosSemidef) {lam : ℝ}
    (h : IsLeast {r | ∃ x : ι → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (targetHam Y B *ᵥ x)).re = r} lam)
    (y : ι × Cfg M → ℂ) (hy : liftM ι codeProj *ᵥ y = y) :
    lam * (star y ⬝ᵥ y).re ≤ (star y ⬝ᵥ (effHam Y B *ᵥ y)).re := by
  rw [effHam_eq, add_mulVec, dotProduct_add, Complex.add_re]
  have h1 : (targetHam Y B ⊗ₖ codeProj) *ᵥ y = liftW M (targetHam Y B) *ᵥ y := by
    have : targetHam Y B ⊗ₖ codeProj = liftW M (targetHam Y B) * liftM ι codeProj := by
      rw [liftW, liftM, ← mul_kronecker_mul, mul_one, one_mul]
    rw [this, ← mulVec_mulVec, hy]
  rw [h1]
  have h2 : 0 ≤ (star y ⬝ᵥ ((∑ j, symProd (B j) ⊗ₖ
      (codeProj - codeProj * logicalX j * codeProj)) *ᵥ y)).re := by
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    have hpsd := (hC j).kronecker (posSemidef_conjTranspose_mul_self ((1 - logicalX j) * codeProj))
    have hr := hpsd.re_dotProduct_nonneg y
    rw [codeProj_sub_eq, kronecker_smul, smul_mulVec, dotProduct_smul] at hr
    simp only [smul_eq_mul, RCLike.re_to_complex] at hr
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul] at hr
    linarith
  have h3 := liftW_quadForm_ge (M := M) h y
  linarith

private noncomputable def codeVec (M : ℕ) : Cfg M → ℂ :=
  fun c => if IsCode c then (((Real.sqrt ((Finset.univ.filter fun c : Cfg M => IsCode c).card))⁻¹ :
    ℝ) : ℂ) else 0

private lemma isCode_flipGadget_iff (j : Fin M) (c : Cfg M) : IsCode (flipGadget j c) ↔ IsCode c :=
  ⟨fun h => by simpa [flipGadget_flipGadget] using isCode_flipGadget h j,
    fun h => isCode_flipGadget h j⟩

private lemma permMat_mulVec (f : Cfg M → Cfg M) (v : Cfg M → ℂ) : permMat f *ᵥ v = v ∘ f := by
  funext c
  simp [mulVec, dotProduct, permMat_apply]

private lemma codeProj_mulVec_codeVec : codeProj *ᵥ codeVec M = codeVec M := by
  funext c
  rw [codeProj, mulVec_diagonal, codeVec]
  split_ifs <;> simp

private lemma logicalX_mulVec_codeVec (j : Fin M) : logicalX j *ᵥ codeVec M = codeVec M := by
  rw [logicalX, permMat_mulVec]
  funext c
  simp [codeVec, isCode_flipGadget_iff]

private lemma codeVec_dot : star (codeVec M) ⬝ᵥ codeVec M = 1 := by
  have hmem : (fun _ => false : Cfg M) ∈ Finset.univ.filter fun c : Cfg M => IsCode c :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => ⟨rfl, rfl⟩⟩
  have hpos : (0 : ℝ) < ((Finset.univ.filter fun c : Cfg M => IsCode c).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
  have key : ∀ c : Cfg M, star (codeVec M c) * codeVec M c = if IsCode c then
      ((((Finset.univ.filter fun c : Cfg M => IsCode c).card : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
    intro c
    simp only [codeVec]
    split_ifs
    · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt hpos.le]
    · simp
  simp only [dotProduct, Pi.star_apply, key]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]

omit [DecidableEq ι] in
private lemma effHam_mulVec_prod (Y : Matrix ι ι ℂ) (B : Fin M → Fin 3 → Matrix ι ι ℂ) (x : ι → ℂ) :
    effHam Y B *ᵥ (fun i => x i.1 * codeVec M i.2) =
      fun i => (targetHam Y B *ᵥ x) i.1 * codeVec M i.2 := by
  rw [effHam, sub_mulVec, Matrix.sum_mulVec, kron_mulVec_prod, codeProj_mulVec_codeVec]
  simp only [kron_mulVec_prod, ← mulVec_mulVec, codeProj_mulVec_codeVec, logicalX_mulVec_codeVec]
  funext i
  simp [targetHam, sub_mulVec, Matrix.sum_mulVec, Finset.sum_mul, sub_mul]

/-- **Ground energy of the effective Hamiltonian.** If every symmetrized product $C_j$ is positive
semidefinite and $\lambda$ is the ground energy of $Y - \sum_j C_j$, then $\lambda$ is the ground
energy of the effective Hamiltonian on the code space: the minimum is attained with every gadget in
the logical state $|+\rangle$.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*
(arXiv:quant-ph/0406180, Section 6.3), SIAM J. Comput. 35 (2006). -/
lemma isLeast_effHam {Y : Matrix ι ι ℂ} {B : Fin M → Fin 3 → Matrix ι ι ℂ}
    (hC : ∀ j, (symProd (B j)).PosSemidef) {lam : ℝ}
    (h : IsLeast {r | ∃ x : ι → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (targetHam Y B *ᵥ x)).re = r} lam) :
    IsLeast {r | ∃ y : ι × Cfg M → ℂ, liftM ι codeProj *ᵥ y = y ∧ (star y ⬝ᵥ y).re = 1 ∧
      (star y ⬝ᵥ (effHam Y B *ᵥ y)).re = r} lam := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx1, hxr⟩ := h.1
    refine ⟨fun i => x i.1 * codeVec M i.2, ?_, ?_, ?_⟩
    · rw [liftM, kron_mulVec_prod, one_mulVec, codeProj_mulVec_codeVec]
    · rw [star_dotProduct_prod_prod, codeVec_dot, mul_one, hx1]
    · rw [effHam_mulVec_prod, star_dotProduct_prod_prod, codeVec_dot, mul_one, hxr]
  · rintro r ⟨y, hy, hy1, rfl⟩
    have := effHam_quadForm_ge hC h y hy
    rw [hy1, mul_one] at this
    exact this

end EffectiveGroundEnergy

section ErrorBudget

section Budget

variable {K t z : ℝ}

private lemma budget_D (hK : 1 ≤ K) (ht : 12 * K ≤ t) (hz : |z| ≤ 2 * K) :
    t ^ 3 / 2 ≤ t ^ 3 - z ∧ t ^ 3 / 4 ≤ t ^ 3 - 3 * K * t ^ 2 - z := by
  have ht1 : 1 ≤ t := by linarith
  have hz' := (abs_le.1 hz).2
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have ht3 : t ^ 2 ≤ t ^ 3 := by nlinarith
  constructor
  · nlinarith
  · have : 3 * K * t ^ 2 ≤ t ^ 3 / 4 := by nlinarith
    nlinarith

private lemma budget_R (hK : 1 ≤ K) (ht : 12 * K ≤ t) (hz : |z| ≤ 2 * K) :
    (3 * K * t ^ 2) ^ 4 / ((t ^ 3 - z) ^ 2 * (t ^ 3 - 3 * K * t ^ 2 - z)) ≤ 1296 * K ^ 4 / t := by
  obtain ⟨h1, h2⟩ := budget_D hK ht hz
  have ht0 : 0 < t := by linarith
  have hpos : 0 < (t ^ 3 / 2) ^ 2 * (t ^ 3 / 4) := by positivity
  calc (3 * K * t ^ 2) ^ 4 / ((t ^ 3 - z) ^ 2 * (t ^ 3 - 3 * K * t ^ 2 - z))
      ≤ (3 * K * t ^ 2) ^ 4 / ((t ^ 3 / 2) ^ 2 * (t ^ 3 / 4)) := by
        apply div_le_div_of_nonneg_left (by positivity) hpos
        have : (t ^ 3 / 2) ^ 2 ≤ (t ^ 3 - z) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity) h1
        exact mul_le_mul this h2 (by positivity) (by nlinarith)
    _ = 1296 * K ^ 4 / t := by field_simp; ring

private lemma budget_A (hK : 1 ≤ K) (ht : 12 * K ≤ t) (hz : |z| ≤ 2 * K) :
    |t + t ^ 4 * (z - t ^ 3)⁻¹| * K ≤ 4 * K ^ 4 / t := by
  obtain ⟨h1, -⟩ := budget_D hK ht hz
  have ht0 : 0 < t := by linarith
  have hD : 0 < t ^ 3 - z := lt_of_lt_of_le (by positivity) h1
  have he : t + t ^ 4 * (z - t ^ 3)⁻¹ = -(t * z) / (t ^ 3 - z) := by
    have : z - t ^ 3 = -(t ^ 3 - z) := by ring
    rw [this, inv_neg]; field_simp; ring
  rw [he, abs_div, abs_neg, abs_mul, abs_of_pos ht0, abs_of_pos hD]
  have hK2 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have ht1 : 1 ≤ t := by linarith
  calc t * |z| / (t ^ 3 - z) * K ≤ t * (2 * K) / (t ^ 3 / 2) * K := by
        gcongr
    _ = 4 * K ^ 2 / t ^ 2 := by field_simp; ring
    _ ≤ 4 * K ^ 4 / t := by
        rw [div_le_div_iff₀ (by positivity) ht0]
        have : t ≤ t ^ 2 := by nlinarith
        have h4 : 0 ≤ K ^ 2 := by positivity
        nlinarith [mul_le_mul hK2 this (by positivity) (by positivity)]

private lemma budget_B (hK : 1 ≤ K) (ht : 12 * K ≤ t) (hz : |z| ≤ 2 * K) :
    t ^ 4 * ((z - t ^ 3)⁻¹) ^ 2 * (K * (K + t * K) * K) ≤ 8 * K ^ 4 / t := by
  obtain ⟨h1, -⟩ := budget_D hK ht hz
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hsq : ((z - t ^ 3)⁻¹) ^ 2 ≤ ((t ^ 3 / 2)⁻¹) ^ 2 := by
    rw [inv_pow, inv_pow, show (z - t ^ 3) ^ 2 = (t ^ 3 - z) ^ 2 by ring]
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hK3 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  calc t ^ 4 * ((z - t ^ 3)⁻¹) ^ 2 * (K * (K + t * K) * K)
      ≤ t ^ 4 * ((t ^ 3 / 2)⁻¹) ^ 2 * (K * (t * K + t * K) * K) := by
        have hK0 : 0 ≤ K := by linarith
        have hKt : K ≤ t * K := by nlinarith
        gcongr
    _ = 8 * K ^ 3 / t := by field_simp; ring
    _ ≤ 8 * K ^ 4 / t := by gcongr

private lemma budget_C (hK : 1 ≤ K) (ht : 12 * K ≤ t) (hz : |z| ≤ 2 * K) :
    |1 - t ^ 6 * ((z - t ^ 3)⁻¹) ^ 2| * K ≤ 24 * K ^ 4 / t := by
  obtain ⟨h1, -⟩ := budget_D hK ht hz
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hD : 0 < t ^ 3 - z := lt_of_lt_of_le (by positivity) h1
  have he : 1 - t ^ 6 * ((z - t ^ 3)⁻¹) ^ 2 = -(z * (2 * t ^ 3 - z)) / (t ^ 3 - z) ^ 2 := by
    have : z - t ^ 3 = -(t ^ 3 - z) := by ring
    rw [this, inv_neg, neg_sq]; field_simp; ring
  have hz' := abs_le.1 hz
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have ht3 : t ^ 2 ≤ t ^ 3 := by nlinarith
  have hw : |2 * t ^ 3 - z| ≤ 3 * t ^ 3 := by
    have : 2 * K ≤ t ^ 3 := by linarith
    rw [abs_le]; constructor <;> nlinarith
  rw [he, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < (t ^ 3 - z) ^ 2)]
  have hK2 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  calc |z| * |2 * t ^ 3 - z| / (t ^ 3 - z) ^ 2 * K
      ≤ (2 * K) * (3 * t ^ 3) / (t ^ 3 / 2) ^ 2 * K := by
        gcongr
    _ = 24 * K ^ 2 / t ^ 3 := by field_simp; ring
    _ ≤ 24 * K ^ 4 / t := by
        rw [div_le_div_iff₀ (by positivity) ht0]
        have : t ≤ t ^ 3 := by linarith
        nlinarith [mul_le_mul hK2 this (by positivity) (by positivity)]

private lemma error_budget {ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ht : 2000 * K ^ 4 / ε ≤ t) (hz : |z| ≤ 2 * K) :
    (3 * K * t ^ 2) ^ 4 / ((t ^ 3 - z) ^ 2 * (t ^ 3 - 3 * K * t ^ 2 - z)) +
        |t + t ^ 4 * (z - t ^ 3)⁻¹| * K + t ^ 4 * ((z - t ^ 3)⁻¹) ^ 2 * (K * (K + t * K) * K) +
        |1 - t ^ 6 * ((z - t ^ 3)⁻¹) ^ 2| * K ≤ ε := by
  have hK4 : K ≤ K ^ 4 := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have hK4' : 0 < K ^ 4 := by positivity
  have h2000 : 2000 * K ^ 4 ≤ t := (le_div_self (by positivity) hε hε1).trans ht
  have ht12 : 12 * K ≤ t := by nlinarith
  have ht0 : 0 < t := by linarith
  have h := add_le_add (add_le_add (add_le_add (budget_R hK ht12 hz) (budget_A hK ht12 hz))
    (budget_B hK ht12 hz)) (budget_C hK ht12 hz)
  refine h.trans ?_
  have : K ^ 4 / t ≤ ε / 2000 := by
    rw [div_le_iff₀ ht0]
    rw [div_le_iff₀ hε] at ht
    nlinarith
  have e : 1296 * K ^ 4 / t + 4 * K ^ 4 / t + 8 * K ^ 4 / t + 24 * K ^ 4 / t =
      1332 * (K ^ 4 / t) := by ring
  rw [e]
  nlinarith

end Budget

end ErrorBudget

section CoreTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

/-- **Parallel three-body gadget Hamiltonian.** $\tilde H = H + V$ with
$H = \frac{t^3}{4} \sum_j \sum_{i < k} (1 - Z_{j,i} Z_{j,k})$ on the mediators and $V$ the gadget
perturbation, $t = \delta^{-1}$.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*
(arXiv:quant-ph/0406180, Section 6.3, Eq. (15)), SIAM J. Comput. 35 (2006). -/
noncomputable def gadgetHam (t : ℝ) (Y : Matrix ι ι ℂ) (B : Fin M → Fin 3 → Matrix ι ι ℂ) :
    Matrix (ι × Cfg M) (ι × Cfg M) ℂ :=
  liftM ι (medH0 t) + gadgetV t Y B

private lemma norm_sandwich_le {κ : Type*} [Fintype κ] [DecidableEq κ] {P X : Matrix κ κ ℂ}
    (hP : ‖P‖ ≤ 1) : ‖P * X * P‖ ≤ ‖X‖ := by
  calc ‖P * X * P‖ ≤ ‖P‖ * ‖X‖ * ‖P‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ 1 * ‖X‖ * 1 := by gcongr
    _ = ‖X‖ := by ring

private lemma norm_sigma_le (B : Fin M → Fin 3 → Matrix ι ι ℂ) :
    ‖∑ j, symProd (B j) ⊗ₖ (codeProj * logicalX j * codeProj)‖ ≤ ∑ j, ‖symProd (B j)‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_kron_le _ _).trans ?_
  have : ‖codeProj * logicalX (M := M) j * codeProj‖ ≤ 1 :=
    (norm_sandwich_le norm_codeProj_le).trans (norm_logicalX_le j)
  calc ‖symProd (B j)‖ * ‖codeProj * logicalX j * codeProj‖ ≤ ‖symProd (B j)‖ * 1 := by gcongr
    _ = _ := mul_one _

/-- **Three-body gadget with an abstract norm constant.** Let $Y$ and the $B_{j,i}$ be Hermitian,
every symmetrized product $C_j$ positive semidefinite, and $K \ge 1$ with
$\|Y\| + \sum_j \|C_j\| \le K$, $\|\sum B^2\| \le K$ and $\|\sum B \otimes X\| \le K$. If
$0 < \varepsilon \le 1$ and $t \ge 2000 K^4 / \varepsilon$, the ground energy of the gadget
Hamiltonian is within $\varepsilon$ of the ground energy of $Y - \sum_j C_j$. -/
theorem gadget_core {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) {B : Fin M → Fin 3 → Matrix ι ι ℂ}
    (hB : ∀ j i, (B j i).IsHermitian) (hC : ∀ j, (symProd (B j)).PosSemidef) {K : ℝ}
    (hK1 : 1 ≤ K) (hKY : ‖Y‖ + ∑ j, ‖symProd (B j)‖ ≤ K) (hKS : ‖sqSum B‖ ≤ K)
    (hKT : ‖couplingT B‖ ≤ K) {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ht : 2000 * K ^ 4 / ε ≤ t) {lamT lamG : ℝ}
    (hT : IsLeast {r | ∃ x : ι → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (targetHam Y B *ᵥ x)).re = r} lamT)
    (hG : IsLeast {r | ∃ x : ι × Cfg M → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (gadgetHam t Y B *ᵥ x)).re = r} lamG) :
    |lamG - lamT| ≤ ε := by
  have hK4 : K ≤ K ^ 4 := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
  have h2000 : 2000 * K ^ 4 ≤ t := (le_div_self (by positivity) hε hε1).trans ht
  have ht1 : 1 ≤ t := by nlinarith
  have ht0 : 0 ≤ t := by linarith
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have ht3 : t ^ 2 ≤ t ^ 3 := by nlinarith
  have hK0 : 0 ≤ K := by linarith
  -- norms
  have hSum0 : 0 ≤ ∑ j, ‖symProd (B j)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hYK : ‖Y‖ ≤ K := by linarith
  have hVn : ‖gadgetV t Y B‖ ≤ 3 * K * t ^ 2 := by
    refine (norm_gadgetV_le ht0 Y B).trans ?_
    have h1 : t * ‖sqSum B‖ ≤ t * K := by gcongr
    have h2 : t ^ 2 * ‖couplingT B‖ ≤ t ^ 2 * K := by gcongr
    nlinarith
  have hTn : ‖targetHam Y B‖ ≤ K := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_sum_le (Finset.univ : Finset (Fin M)) fun j => symProd (B j)
    linarith
  have hlamT : |lamT| ≤ K := by
    obtain ⟨x, hx1, hxr⟩ := hT.1
    have := abs_quadForm_le_of_norm_le _ hTn x
    rwa [hx1, hxr, mul_one] at this
  have hlt : lamT + ε < t ^ 3 - 3 * K * t ^ 2 := by
    have : 3 * K * t ^ 2 ≤ t ^ 3 / 4 := by nlinarith
    have : 2 * K ≤ t := by nlinarith
    have := (abs_le.1 hlamT).2
    nlinarith
  refine perturbation_abs_groundEnergy_sub_le (medH0_isHermitian t) (gadgetV_isHermitian t hY hB)
    codeProj_isHermitian' codeProj_idem' (medH0_gap ht0) hVn hε.le hlt hG (isLeast_effHam hC hT) ?_
  intro z hz
  have hzK : |z| ≤ 2 * K := by
    have := abs_le.1 hlamT
    rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
  have hzlt : z < t ^ 3 - 3 * K * t ^ 2 := by linarith [hz.2]
  have hz3 : z < t ^ 3 := by nlinarith
  have hP : ‖liftM ι (codeProj (M := M))‖ ≤ 1 := (norm_liftM_le _).trans norm_codeProj_le
  refine (norm_sandwich_le hP).trans ?_
  have hR := selfEnergy_third_order (medH0_isHermitian (ι := ι) (M := M) t)
    (medH0_mul_codeProj t) codeProj_isHermitian' codeProj_idem' (medH0_gap ht0) hVn hzlt
  have hE := thirdOrder_sub_effHam t z Y B ht0 hz3
  set Θ := liftM ι codeProj * gadgetV t Y B * liftM ι codeProj +
        liftM ι codeProj * gadgetV t Y B *
          plusResolvent (liftM ι (medH0 t)) (liftM ι codeProj) z * gadgetV t Y B *
            liftM ι codeProj +
        liftM ι codeProj * gadgetV t Y B *
          plusResolvent (liftM ι (medH0 t)) (liftM ι codeProj) z * gadgetV t Y B *
            plusResolvent (liftM ι (medH0 t)) (liftM ι codeProj) z * gadgetV t Y B *
              liftM ι codeProj with hΘ
  have hsplit : selfEnergy (liftM ι (medH0 t) + gadgetV t Y B) (liftM ι codeProj) z - effHam Y B =
      (selfEnergy (liftM ι (medH0 t) + gadgetV t Y B) (liftM ι codeProj) z - Θ) +
        (Θ - effHam Y B) := by abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [hE]
  -- bounds on the three explicit terms
  have hA : ‖((t + t ^ 4 * (z - t ^ 3)⁻¹ : ℝ) : ℂ) • (sqSum B ⊗ₖ (codeProj (M := M)))‖ ≤
      |t + t ^ 4 * (z - t ^ 3)⁻¹| * K := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    refine (norm_kron_le _ _).trans ?_
    calc ‖sqSum B‖ * ‖codeProj (M := M)‖ ≤ K * 1 := by
          gcongr; exact norm_codeProj_le
      _ = K := mul_one K
  have hB2 : ‖((t ^ 4 * ((z - t ^ 3)⁻¹) ^ 2 : ℝ) : ℂ) •
      (liftM ι codeProj * couplingT B * liftW M (Y + (t : ℂ) • sqSum B) * couplingT B *
        liftM ι codeProj)‖ ≤ t ^ 4 * ((z - t ^ 3)⁻¹) ^ 2 * (K * (K + t * K) * K) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    have hW : ‖liftW M (Y + (t : ℂ) • sqSum B)‖ ≤ K + t * K := by
      refine (norm_liftW_le _).trans ((norm_add_le _ _).trans ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
      have : t * ‖sqSum B‖ ≤ t * K := by gcongr
      linarith
    have : liftM ι codeProj * couplingT B * liftW M (Y + (t : ℂ) • sqSum B) * couplingT B *
        liftM ι codeProj = liftM ι codeProj *
          (couplingT B * liftW M (Y + (t : ℂ) • sqSum B) * couplingT B) * liftM ι codeProj := by
      simp only [mul_assoc]
    rw [this]
    refine (norm_sandwich_le hP).trans ?_
    calc ‖couplingT B * liftW M (Y + (t : ℂ) • sqSum B) * couplingT B‖
        ≤ ‖couplingT B‖ * ‖liftW M (Y + (t : ℂ) • sqSum B)‖ * ‖couplingT B‖ :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ K * (K + t * K) * K := by gcongr
  have hC3 : ‖((1 - t ^ 6 * ((z - t ^ 3)⁻¹) ^ 2 : ℝ) : ℂ) •
      ∑ j, symProd (B j) ⊗ₖ (codeProj * logicalX j * codeProj)‖ ≤
        |1 - t ^ 6 * ((z - t ^ 3)⁻¹) ^ 2| * K := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact (norm_sigma_le B).trans (by linarith [norm_nonneg Y])
  have hbud := error_budget hK1 hε hε1 ht hzK
  have h3 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB2)) hC3)
  linarith

end CoreTheorem

section MainTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

/-- **Norm constant of the gadget.** $K = 1 + \gamma + 3 M \beta + 3 M \beta^2 + 6 M \beta^3$ for
$\|Y\| \le \gamma$ and $\|B_{j,i}\| \le \beta$. -/
def gadgetConst (M : ℕ) (γ β : ℝ) : ℝ := 1 + γ + 3 * M * β + 3 * M * β ^ 2 + 6 * M * β ^ 3

/-- **Coupling threshold.** $t_0 = 2000 K^4 / \min(\varepsilon, 1)$; every $t = \delta^{-1} \ge t_0$
makes the gadget $\varepsilon$-accurate. -/
noncomputable def gadgetThreshold (M : ℕ) (γ β ε : ℝ) : ℝ :=
  2000 * gadgetConst M γ β ^ 4 / min ε 1

/-- **Parallel three-body perturbation gadget.** Let $Y$ and the $B_{j,i}$ ($j < M$, $i < 3$) be
Hermitian on a finite-dimensional work space with $\|Y\| \le \gamma$, $\|B_{j,i}\| \le \beta$, and
every symmetrized product
$C_j = \sum_{\sigma \in S_3} B_{j,\sigma(0)} B_{j,\sigma(1)} B_{j,\sigma(2)}$ positive semidefinite.
For $\varepsilon > 0$ and $t = \delta^{-1} \ge 2000 K^4 / \min(\varepsilon, 1)$ with
$K = 1 + \gamma + 3M\beta + 3M\beta^2 + 6M\beta^3$, the ground energy of the gadget Hamiltonian on
the work space and $3M$ mediator qubits is within $\varepsilon$ of the ground energy of
$Y - \sum_j C_j$, with no constant shift.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*
(arXiv:quant-ph/0406180, Section 6.3, proof of Theorem 4), SIAM J. Comput. 35 (2006). -/
theorem threeBody_gadget {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian)
    {B : Fin M → Fin 3 → Matrix ι ι ℂ} (hB : ∀ j i, (B j i).IsHermitian)
    (hC : ∀ j, (symProd (B j)).PosSemidef) {γ β : ℝ} (hYγ : ‖Y‖ ≤ γ) (hβ : 0 ≤ β)
    (hBβ : ∀ j i, ‖B j i‖ ≤ β) {ε t : ℝ} (hε : 0 < ε) (ht : gadgetThreshold M γ β ε ≤ t)
    {lamT lamG : ℝ}
    (hT : IsLeast {r | ∃ x : ι → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (targetHam Y B *ᵥ x)).re = r} lamT)
    (hG : IsLeast {r | ∃ x : ι × Cfg M → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (gadgetHam t Y B *ᵥ x)).re = r} lamG) :
    |lamG - lamT| ≤ ε := by
  have hγ : 0 ≤ γ := (norm_nonneg _).trans hYγ
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hcard : ((Finset.univ : Finset (Fin M × Fin 3)).card : ℝ) = 3 * M := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  have hS : ‖sqSum B‖ ≤ 3 * M * β ^ 2 := by
    refine (norm_sqSum_le B).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (β ^ 2) fun q _ => ?_).trans ?_
    · exact pow_le_pow_left₀ (norm_nonneg _) (hBβ _ _) 2
    · rw [nsmul_eq_mul, hcard]
  have hT' : ‖couplingT B‖ ≤ 3 * M * β := by
    refine (norm_couplingT_le B).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ β fun q _ => hBβ _ _).trans ?_
    rw [nsmul_eq_mul, hcard]
  have hCs : ∑ j, ‖symProd (B j)‖ ≤ 6 * M * β ^ 3 := by
    refine (Finset.sum_le_card_nsmul _ _ (6 * β ^ 3) fun j _ =>
      norm_symProd_le (B j) (hBβ j)).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring_nf; rfl
  have hβ2 : 0 ≤ β ^ 2 := by positivity
  have hβ3 : 0 ≤ β ^ 3 := by positivity
  have e1 : 0 ≤ 3 * (M : ℝ) * β := by positivity
  have e2 : 0 ≤ 3 * (M : ℝ) * β ^ 2 := by positivity
  have e3 : 0 ≤ 6 * (M : ℝ) * β ^ 3 := by positivity
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  have h := gadget_core hY hB hC (K := gadgetConst M γ β) (by unfold gadgetConst; linarith)
    (by unfold gadgetConst; linarith) (by unfold gadgetConst; linarith)
    (by unfold gadgetConst; linarith) hε' (min_le_right _ _) ht hT hG
  exact h.trans (min_le_left _ _)

end MainTheorem

section PairTerms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- **Symmetrized product of commuting factors.** If $D_0, D_1, D_2$ commute pairwise, their
symmetrized product is $6 D_0 D_1 D_2$. -/
lemma symProd_eq_of_commute [Fintype ι] (D : Fin 3 → Matrix ι ι ℂ) (h01 : Commute (D 0) (D 1))
    (h02 : Commute (D 0) (D 2)) (h12 : Commute (D 1) (D 2)) :
    symProd D = (6 : ℂ) • (D 0 * D 1 * D 2) := by
  have e1 : D 0 * D 2 * D 1 = D 0 * D 1 * D 2 := by rw [mul_assoc, ← h12.eq, ← mul_assoc]
  have e2 : D 1 * D 0 * D 2 = D 0 * D 1 * D 2 := by rw [← h01.eq]
  have e3 : D 1 * D 2 * D 0 = D 0 * D 1 * D 2 := by
    rw [mul_assoc, ← h02.eq, ← mul_assoc, e2]
  have e4 : D 2 * D 0 * D 1 = D 0 * D 1 * D 2 := by rw [← h02.eq, e1]
  have e5 : D 2 * D 1 * D 0 = D 0 * D 1 * D 2 := by rw [← h12.eq, e3]
  rw [symProd, e1, e2, e3, e4, e5]
  module

/-- **Pauli $Z$ on a mediator qubit.** The diagonal operator with entry $-1$ when the bit of qubit
$q$ is set and $1$ otherwise. -/
def pauliZ (q : Fin M × Fin 3) : Matrix (Cfg M) (Cfg M) ℂ :=
  diagonal fun c => if c q then -1 else 1

/-- **Pair terms of one gadget.**
$(1 - Z_{j,0} Z_{j,1}) + (1 - Z_{j,0} Z_{j,2}) + (1 - Z_{j,1} Z_{j,2})$. -/
def gadgetPairs (j : Fin M) : Matrix (Cfg M) (Cfg M) ℂ :=
  (1 - pauliZ (j, 0) * pauliZ (j, 1)) + (1 - pauliZ (j, 0) * pauliZ (j, 2)) +
    (1 - pauliZ (j, 1) * pauliZ (j, 2))

private lemma bool_pairs (a b c : Bool) :
    ((3 : ℂ) - (if a then -1 else 1) * (if b then -1 else 1) -
        (if a then -1 else 1) * (if c then -1 else 1) -
        (if b then -1 else 1) * (if c then -1 else 1)) =
      if a = b ∧ b = c then 0 else 4 := by
  cases a <;> cases b <;> cases c <;> norm_num

/-- **The unperturbed gadget Hamiltonian is a sum of pair terms.**
$t^3 N = \sum_j \frac{t^3}{4} \big((1 - Z_{j,0} Z_{j,1}) + (1 - Z_{j,0} Z_{j,2}) + (1 - Z_{j,1}
Z_{j,2})\big)$, that is $-\frac{t^3}{4} \sum_j (Z_{j,0} Z_{j,1} + Z_{j,0} Z_{j,2} + Z_{j,1} Z_{j,2}
- 3)$. -/
lemma medH0_eq_pairs (t : ℝ) :
    medH0 (M := M) t = ∑ j, ((t ^ 3 / 4 : ℝ) : ℂ) • gadgetPairs j := by
  ext c d
  rw [Matrix.sum_apply]
  by_cases hcd : c = d
  · subst hcd
    simp only [medH0, gadgetPairs, pauliZ, diagonal_mul_diagonal, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq, diagonal_apply_eq, smul_eq_mul]
    have : ∀ j : Fin M, (3 : ℂ) - (if c (j, 0) then -1 else 1) * (if c (j, 1) then -1 else 1) -
        (if c (j, 0) then -1 else 1) * (if c (j, 2) then -1 else 1) -
        (if c (j, 1) then -1 else 1) * (if c (j, 2) then -1 else 1) =
          if Const3 (fun k => c (j, k)) then 0 else 4 := fun j => bool_pairs _ _ _
    have hsum : ∀ j : Fin M, ((t ^ 3 / 4 : ℝ) : ℂ) *
        (1 - (if c (j, 0) then -1 else 1) * (if c (j, 1) then -1 else 1) +
          (1 - (if c (j, 0) then -1 else 1) * (if c (j, 2) then -1 else 1)) +
          (1 - (if c (j, 1) then -1 else 1) * (if c (j, 2) then -1 else 1))) =
        if Const3 (fun k => c (j, k)) then 0 else ((t ^ 3 : ℝ) : ℂ) := by
      intro j
      have h := this j
      have e : (1 - (if c (j, 0) then (-1 : ℂ) else 1) * (if c (j, 1) then -1 else 1) +
          (1 - (if c (j, 0) then -1 else 1) * (if c (j, 2) then -1 else 1)) +
          (1 - (if c (j, 1) then -1 else 1) * (if c (j, 2) then -1 else 1))) =
          (3 : ℂ) - (if c (j, 0) then -1 else 1) * (if c (j, 1) then -1 else 1) -
          (if c (j, 0) then -1 else 1) * (if c (j, 2) then -1 else 1) -
          (if c (j, 1) then -1 else 1) * (if c (j, 2) then -1 else 1) := by ring
      rw [e, h]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl fun j _ => hsum j, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_const, nsmul_eq_mul, excitation]
    push_cast
    ring
  · simp [medH0, gadgetPairs, pauliZ, hcd, Matrix.one_apply_ne hcd]

end PairTerms

section Locality

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

/-- **Mediator operator supported on a set of qubits.** The operator $m$ acts as an operator on the
qubits of $s$ tensored with the identity on the others: its entries vanish unless the two
configurations agree off $s$, and then depend only on their bits in $s$. -/
def ActsOn (s : Finset (Fin M × Fin 3)) (m : Matrix (Cfg M) (Cfg M) ℂ) : Prop :=
  (∀ c d : Cfg M, (∃ r ∉ s, c r ≠ d r) → m c d = 0) ∧
  ∀ c d c' d' : Cfg M, (∀ r ∈ s, c r = c' r ∧ d r = d' r) → (∀ r ∉ s, c r = d r) →
    (∀ r ∉ s, c' r = d' r) → m c d = m c' d'

private lemma eq_flipBit_iff {q : Fin M × Fin 3} {c d : Cfg M}
    (h : ∀ r ∉ ({q} : Finset _), c r = d r) :
    d = flipBit q c ↔ d q = !c q := by
  constructor
  · rintro rfl; simp [flipBit]
  · intro hq
    funext r
    by_cases hr : r = q
    · subst hr; simp [flipBit, hq]
    · simp [flipBit, hr, (h r (by simpa using hr)).symm]

/-- **Locality of $X_q$.** The Pauli $X$ on mediator qubit $q$ acts only on $q$. -/
lemma actsOn_pauliX (q : Fin M × Fin 3) : ActsOn {q} (pauliX q) := by
  refine ⟨fun c d ⟨r, hr, hcd⟩ => ?_, fun c d c' d' hs h h' => ?_⟩
  · rw [pauliX, permMat_apply, ite_eq_right]
    rintro rfl
    exact hcd (by simp [flipBit, show r ≠ q by simpa using hr])
  · have hq := hs q (Finset.mem_singleton_self q)
    simp only [pauliX, permMat_apply, eq_flipBit_iff h, eq_flipBit_iff h', hq.1, hq.2]

private lemma actsOn_one (s : Finset (Fin M × Fin 3)) :
    ActsOn s (1 : Matrix (Cfg M) (Cfg M) ℂ) := by
  refine ⟨fun c d ⟨r, _, hcd⟩ => Matrix.one_apply_ne fun h => hcd (h ▸ rfl),
    fun c d c' d' hs h h' => ?_⟩
  have e : ∀ x y : Cfg M, (∀ r ∉ s, x r = y r) → (x = y ↔ ∀ r ∈ s, x r = y r) := by
    intro x y hxy
    exact ⟨fun h r _ => h ▸ rfl, fun hin => funext fun r => by
      by_cases hr : r ∈ s
      · exact hin r hr
      · exact hxy r hr⟩
  rw [Matrix.one_apply, Matrix.one_apply]
  congr 1
  rw [eq_iff_iff, e c d h, e c' d' h']
  exact forall₂_congr fun r hr => by rw [(hs r hr).1, (hs r hr).2]

private lemma actsOn_sub {s : Finset (Fin M × Fin 3)} {m m' : Matrix (Cfg M) (Cfg M) ℂ}
    (hm : ActsOn s m) (hm' : ActsOn s m') : ActsOn s (m - m') := by
  refine ⟨fun c d h => ?_, fun c d c' d' hs h h' => ?_⟩
  · rw [Matrix.sub_apply, hm.1 c d h, hm'.1 c d h, sub_zero]
  · rw [Matrix.sub_apply, Matrix.sub_apply, hm.2 c d c' d' hs h h', hm'.2 c d c' d' hs h h']

private lemma actsOn_pauliZ_mul_pauliZ (a b : Fin M × Fin 3) :
    ActsOn {a, b} (pauliZ a * pauliZ b) := by
  rw [pauliZ, pauliZ, diagonal_mul_diagonal]
  have h1 := actsOn_one (M := M) {a, b}
  refine ⟨fun c d h => ?_, fun c d c' d' hs h h' => ?_⟩
  · have := h1.1 c d h
    rw [Matrix.one_apply] at this
    have hcd : c ≠ d := fun hcd => by simp [hcd] at this
    rw [diagonal_apply, ite_eq_right hcd]
  · have := h1.2 c d c' d' hs h h'
    rw [Matrix.one_apply, Matrix.one_apply] at this
    rw [diagonal_apply, diagonal_apply]
    have ha := hs a (by simp)
    have hb := hs b (by simp)
    by_cases hcd : c = d
    · have hcd' : c' = d' := by
        by_contra hne; rw [ite_eq_left hcd, ite_eq_right hne] at this; exact one_ne_zero this
      rw [ite_eq_left hcd, ite_eq_left hcd', ha.1, hb.1]
    · have hcd' : c' ≠ d' := by
        intro he; rw [ite_eq_right hcd, ite_eq_left he] at this; exact zero_ne_one this
      rw [ite_eq_right hcd, ite_eq_right hcd']

/-- **Locality of a pair term.** The pair term $1 - Z_{j,k} Z_{j,l}$ acts only on the mediator
qubits $(j, k)$ and $(j, l)$. -/
lemma actsOn_gadgetPair (j : Fin M) (k l : Fin 3) :
    ActsOn {(j, k), (j, l)} (1 - pauliZ (j, k) * pauliZ (j, l)) :=
  actsOn_sub (actsOn_one _) (actsOn_pauliZ_mul_pauliZ _ _)

/-- **Term list of the gadget Hamiltonian.** The gadget Hamiltonian is the sum of the mediator pair
terms $\frac{t^3}{4} I \otimes (1 - Z_{j,k} Z_{j,l})$, the work terms $Y \otimes I$ and
$t B_{j,i}^2 \otimes I$, and the couplings $-t^2 B_{j,i} \otimes X_{j,i}$; there is no constant
term. Each mediator factor acts on at most two mediator qubits. -/
theorem gadgetHam_eq_terms (t : ℝ) (Y : Matrix ι ι ℂ) (B : Fin M → Fin 3 → Matrix ι ι ℂ) :
    gadgetHam t Y B =
      ∑ j : Fin M, ((t ^ 3 / 4 : ℝ) : ℂ) •
          ((1 : Matrix ι ι ℂ) ⊗ₖ (1 - pauliZ (j, 0) * pauliZ (j, 1)) +
            (1 : Matrix ι ι ℂ) ⊗ₖ (1 - pauliZ (j, 0) * pauliZ (j, 2)) +
            (1 : Matrix ι ι ℂ) ⊗ₖ (1 - pauliZ (j, 1) * pauliZ (j, 2))) +
        Y ⊗ₖ (1 : Matrix (Cfg M) (Cfg M) ℂ) +
        ∑ q : Fin M × Fin 3, (t : ℂ) • ((B q.1 q.2 * B q.1 q.2) ⊗ₖ (1 : Matrix (Cfg M) (Cfg M) ℂ)) -
        ∑ q : Fin M × Fin 3, ((t ^ 2 : ℝ) : ℂ) • (B q.1 q.2 ⊗ₖ pauliX q) := by
  rw [gadgetHam, gadgetV, medH0_eq_pairs, liftM, kron_sum, liftW, add_kronecker, smul_kronecker,
    sqSum, sum_kron, couplingT, Finset.smul_sum, Finset.smul_sum]
  simp only [kronecker_smul, gadgetPairs, kronecker_add]
  rw [← add_sub_assoc, ← add_assoc]

end Locality

section Corollaries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

/-- **Three-body gadget in terms of $\delta$.** The parallel three-body gadget with
$t = \delta^{-1}$ for every $0 < \delta \le \delta_0 = \min(\varepsilon, 1) / (2000 K^4)$. -/
theorem threeBody_gadget_delta {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian)
    {B : Fin M → Fin 3 → Matrix ι ι ℂ} (hB : ∀ j i, (B j i).IsHermitian)
    (hC : ∀ j, (symProd (B j)).PosSemidef) {γ β : ℝ} (hYγ : ‖Y‖ ≤ γ) (hβ : 0 ≤ β)
    (hBβ : ∀ j i, ‖B j i‖ ≤ β) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδε : δ ≤ min ε 1 / (2000 * gadgetConst M γ β ^ 4))
    {lamT lamG : ℝ}
    (hT : IsLeast {r | ∃ x : ι → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (targetHam Y B *ᵥ x)).re = r} lamT)
    (hG : IsLeast {r | ∃ x : ι × Cfg M → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (gadgetHam δ⁻¹ Y B *ᵥ x)).re = r} lamG) :
    |lamG - lamT| ≤ ε := by
  refine threeBody_gadget hY hB hC hYγ hβ hBβ hε ?_ hT hG
  rw [gadgetThreshold, ← inv_div]
  exact inv_anti₀ hδ hδε

/-- **Three-body gadget with rational couplings.** The parallel three-body gadget with
$\delta = q^{-3}$ for a natural number $q$ with $q^3 \ge 2000 K^4 / \min(\varepsilon, 1)$: then
$\delta^{-1/3} = q$ and the couplings $\delta^{-1} = q^3$, $\delta^{-2} = q^6$ and
$\delta^{-3}/4 = q^9/4$ are rational. -/
theorem threeBody_gadget_nat {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian)
    {B : Fin M → Fin 3 → Matrix ι ι ℂ} (hB : ∀ j i, (B j i).IsHermitian)
    (hC : ∀ j, (symProd (B j)).PosSemidef) {γ β : ℝ} (hYγ : ‖Y‖ ≤ γ) (hβ : 0 ≤ β)
    (hBβ : ∀ j i, ‖B j i‖ ≤ β) {ε : ℝ} (hε : 0 < ε) {q : ℕ}
    (hq : gadgetThreshold M γ β ε ≤ ((q ^ 3 : ℕ) : ℝ)) {lamT lamG : ℝ}
    (hT : IsLeast {r | ∃ x : ι → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (targetHam Y B *ᵥ x)).re = r} lamT)
    (hG : IsLeast {r | ∃ x : ι × Cfg M → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (gadgetHam ((q ^ 3 : ℕ) : ℝ) Y B *ᵥ x)).re = r} lamG) :
    |lamG - lamT| ≤ ε :=
  threeBody_gadget hY hB hC hYγ hβ hBβ hε hq hT hG

/-- **Three-body gadget for commuting factors.** If the three factors of each term commute pairwise
and each product $B_{j,0} B_{j,1} B_{j,2}$ is positive semidefinite (for instance positive
semidefinite operators on distinct qubits), the ground energy of the gadget Hamiltonian is within
$\varepsilon$ of the ground energy of $Y - 6 \sum_j B_{j,0} B_{j,1} B_{j,2}$.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*
(arXiv:quant-ph/0406180, Sections 6.2 and 6.3), SIAM J. Comput. 35 (2006). -/
theorem threeBody_gadget_commute {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian)
    {B : Fin M → Fin 3 → Matrix ι ι ℂ} (hB : ∀ j i, (B j i).IsHermitian)
    (hcomm : ∀ j, Commute (B j 0) (B j 1) ∧ Commute (B j 0) (B j 2) ∧ Commute (B j 1) (B j 2))
    (hP : ∀ j, (B j 0 * B j 1 * B j 2).PosSemidef) {γ β : ℝ} (hYγ : ‖Y‖ ≤ γ) (hβ : 0 ≤ β)
    (hBβ : ∀ j i, ‖B j i‖ ≤ β) {ε t : ℝ} (hε : 0 < ε) (ht : gadgetThreshold M γ β ε ≤ t)
    {lamT lamG : ℝ}
    (hT : IsLeast {r | ∃ x : ι → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ ((Y - (6 : ℂ) • ∑ j, B j 0 * B j 1 * B j 2) *ᵥ x)).re = r} lamT)
    (hG : IsLeast {r | ∃ x : ι × Cfg M → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (gadgetHam t Y B *ᵥ x)).re = r} lamG) :
    |lamG - lamT| ≤ ε := by
  have hs : ∀ j, symProd (B j) = (6 : ℂ) • (B j 0 * B j 1 * B j 2) := fun j =>
    symProd_eq_of_commute _ (hcomm j).1 (hcomm j).2.1 (hcomm j).2.2
  have hC : ∀ j, (symProd (B j)).PosSemidef := fun j => by
    rw [hs j]; exact (hP j).smul (by norm_num)
  have htarget : targetHam Y B = Y - (6 : ℂ) • ∑ j, B j 0 * B j 1 * B j 2 := by
    rw [targetHam, Finset.smul_sum]
    simp only [hs]
  rw [← htarget] at hT
  exact threeBody_gadget hY hB hC hYγ hβ hBβ hε ht hT hG

end Corollaries

end Cslib.Complexity.Classes.QMA.ThreeBodyGadget
