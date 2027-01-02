/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.PerturbationLemma
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# The subdivision perturbation gadget

Let $W$ be a finite-dimensional work space, $H_{\mathrm{else}}$ a Hermitian operator on it, and for
$j < M$ let $A_j$, $B_j$ be commuting Hermitian operators on $W$ with $A_j^2 = B_j^2 = 1$ and
$c_j$ real coefficients. The subdivision gadget of Oliveira and Terhal simulates
$$H_{\mathrm{target}} = H_{\mathrm{else}} + \sum_j c_j A_j B_j$$
on $W \otimes (\mathbb{C}^2)^{\otimes M}$, with one mediator qubit $w_j$ per term, by
$$H_{\mathrm{gad}} = H_{\mathrm{else}} \otimes 1 + \sum_j \Bigl(\Delta_j\, |1\rangle\langle 1|_{w_j}
  + \kappa_j (A_j - s_j B_j) \otimes X_{w_j}\Bigr),
  \qquad 2 \kappa_j^2 = |c_j| \Delta_j, \quad s_j |c_j| = c_j, \quad s_j^2 = 1.$$
If $A_j$ acts on $k_A$ qubits and $B_j$ on $k_B$ qubits, the new terms act on $k_A + 1$ and
$k_B + 1$ qubits; splitting a $k$-local product into halves turns locality $k$ into
$\lceil k/2 \rceil + 1$.

The main results are:

* the quantitative statement: With
  $\Delta_0 \le \Delta_j$, $C = \sum_j |c_j|$, $\|H_{\mathrm{else}}\| \le h$,
  $v = h + 2 \sum_j |\kappa_j|$ and $r = h + 2C + \varepsilon$, if $4r \le \Delta_0$,
  $4v \le \Delta_0$ and $3Cr/\Delta_0 + 4Ch/\Delta_0 + 4v^4/\Delta_0^3 \le \varepsilon$, then
  $|\lambda(H_{\mathrm{gad}}) - (\lambda(H_{\mathrm{target}}) - C)| \le \varepsilon$.
* the same conclusion as soon as $\Delta_0$
  exceeds an explicit polynomial threshold in $M$, $\rho$, $C$, $h$ and $1/\varepsilon$, where
  $\Delta_j \le \rho \Delta_0$.
* a parametrization in which every coefficient is rational
  when the $c_j$ and the parameter $t$ are: $s_j = \pm 1$, $\kappa_j$ is $t$ times a rational
  lower square root of $|c_j|$, and $\Delta_j = 2 \kappa_j^2 / |c_j| \in [t^2/2, 2 t^2]$, so
  $\rho = 4$. A single penalty $\Delta$ for all terms would need $\sqrt{|c_j| \Delta / 2}$
  rational; letting the penalties differ by a bounded factor avoids square roots without
  approximating the coefficients and keeps the threshold polynomial.
* locality bookkeeping: In the combined
  register on the qubits $Q \sqcup \{0, \dots, M - 1\}$ the gadget is
  $H_{\mathrm{else}} \otimes 1$ plus terms acting on $\{w_j\}$, $S_A \cup \{w_j\}$ and
  $S_B \cup \{w_j\}$; the energy shift is the constant $-C$.

The mediator register is indexed by maps $\{0, \dots, M - 1\} \to \mathbb{Z}/2$, as in the
Pauli expansions of the repository, and the total space is the product of the work space and
the mediator register. A work space of qubits indexed by $Q$ then gives the qubit register
indexed by $Q \sqcup \{0, \dots, M - 1\}$ through a fixed equivalence, which is the form the
locality statements use.

The proof applies the self-energy perturbation theorem with $L_-$ the states with every mediator
in $|0\rangle$. Second-order terms through two different mediators vanish because a flipped
mediator cannot return to $|0\rangle$ by flipping another one, and the mediator-flip part of the
third-order term vanishes for the same reason; what remains of the third order is the
$O(1/\Delta)$ term
$\kappa_j^2 (A_j - s_j B_j) H_{\mathrm{else}} (A_j - s_j B_j) / (z - \Delta_j)^2$.
Ground energies are minima of $\operatorname{Re}\langle x, H x\rangle$ over unit vectors, and
matrix norms are $\ell^2$ operator norms.

## References

* R. Oliveira and B. M. Terhal, *The complexity of quantum spin systems on a two-dimensional
  square lattice*, Quantum Inf. Comput. 8 (2008), arXiv:quant-ph/0504050, Section 3.
* J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*,
  SIAM J. Comput. 35 (2006), 1070-1097, Section 4.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator Kronecker
open Matrix

namespace SubdivisionGadget

variable {M : ℕ}

/-! ## Mediator register -/

/-- **Pauli $X$ on a mediator qubit.** On the register of $M$ mediator qubits, with basis
$|m\rangle$ for $m : \{0, \dots, M - 1\} \to \mathbb{Z}/2$, the operator $X_j$ flipping qubit
$j$: $X_j |m\rangle = |m + e_j\rangle$. -/
def mediatorX (j : Fin M) : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ :=
  fun m m' => if m' = m + Pi.single j 1 then 1 else 0

/-- **Occupation of a mediator qubit.** The projector $|1\rangle\langle 1|_j$ onto the basis
states with mediator qubit $j$ equal to $1$. -/
def mediatorNumber (j : Fin M) : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ :=
  diagonal fun m => if m j = 1 then 1 else 0

-- `|u⟩⟨0|` on the mediator register.
private def med (u : Fin M → ZMod 2) : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ :=
  fun m m' => if m = u ∧ m' = 0 then 1 else 0

private lemma add_add_cancel (m u : Fin M → ZMod 2) : m + u + u = m := by
  funext i; simp [add_assoc, CharTwo.add_self_eq_zero]

private lemma add_eq_iff (m u v : Fin M → ZMod 2) : m + u = v ↔ m = v + u := by
  constructor
  · rintro rfl; rw [add_add_cancel]
  · rintro rfl; rw [add_add_cancel]

private lemma single_ne_zero (j : Fin M) : (Pi.single j (1 : ZMod 2) : Fin M → ZMod 2) ≠ 0 := by
  intro h; have := congrFun h j; simp at this

private lemma single_add_single_eq_zero_iff (j k : Fin M) :
    (Pi.single j (1 : ZMod 2) + Pi.single k 1 : Fin M → ZMod 2) = 0 ↔ j = k := by
  constructor
  · intro h
    by_contra hjk
    have := congrFun h j
    simp [Ne.symm hjk] at this
  · rintro rfl; funext i; simp [CharTwo.add_self_eq_zero]

private lemma single_add_pair_ne_zero {j k : Fin M} (hjk : j ≠ k) (l : Fin M) :
    (Pi.single l (1 : ZMod 2) + (Pi.single j 1 + Pi.single k 1) : Fin M → ZMod 2) ≠ 0 := by
  intro h
  by_cases hl : l = j
  · subst hl
    have := congrFun h k
    simp [Ne.symm hjk] at this
  · have := congrFun h j
    simp [hjk, Ne.symm hl] at this

private lemma mediatorX_mul_med (j : Fin M) (u : Fin M → ZMod 2) :
    mediatorX j * med u = med (Pi.single j 1 + u) := by
  ext m m'
  rw [Matrix.mul_apply]
  simp only [mediatorX, boole_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [med, add_eq_iff, add_comm]

private lemma med_zero_mul_med (u : Fin M → ZMod 2) :
    med 0 * med u = if u = 0 then med 0 else 0 := by
  ext m m'
  rw [Matrix.mul_apply]
  by_cases hu : u = 0
  · subst hu
    by_cases hm : m = 0 <;> by_cases hm' : m' = 0 <;> simp [med, hm, hm']
  · simp only [med, hu, ite_false, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = u
    · subst hk; simp [hu]
    · simp [hk]

private lemma diagonal_mul_med (d : (Fin M → ZMod 2) → ℂ) (u : Fin M → ZMod 2) :
    diagonal d * med u = d u • med u := by
  ext m m'
  rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases h : m = u ∧ m' = 0
  · simp [med, h]
  · simp only [med, h, ite_false, mul_zero]

private lemma med_zero_eq : (med 0 : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ) =
    diagonal fun m => if m = 0 then 1 else 0 := by
  ext m m'
  by_cases h : m = m'
  · subst h; by_cases h0 : m = 0 <;> simp [med, h0]
  · rw [diagonal_apply_ne _ h]
    by_cases h0 : m = 0
    · subst h0; simp [med, Ne.symm h]
    · simp [med, h0]

/-- **The mediator flip is Hermitian.** -/
theorem mediatorX_isHermitian (j : Fin M) : (mediatorX j).IsHermitian := by
  ext m m'
  simp only [conjTranspose_apply, mediatorX]
  have e : m = m' + Pi.single j 1 ↔ m' = m + Pi.single j 1 := by
    rw [eq_comm, add_eq_iff, eq_comm]
  simp only [e]
  split_ifs <;> simp

/-- **The mediator flip squares to the identity.** -/
theorem mediatorX_mul_self (j : Fin M) : mediatorX j * mediatorX j = 1 := by
  ext m m'
  rw [Matrix.mul_apply]
  simp only [mediatorX, boole_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    add_add_cancel, Matrix.one_apply, eq_comm]

/-! ## Norms of Kronecker products -/

section KroneckerNorm

variable {W K : Type*} [Fintype W] [DecidableEq W] [Fintype K] [DecidableEq K]

-- `Z ↦ Z ⊗ 1` as a non-unital star algebra homomorphism.
private noncomputable def kronOneHom : Matrix W W ℂ →⋆ₙₐ[ℂ] Matrix (W × K) (W × K) ℂ where
  toFun Z := Z ⊗ₖ (1 : Matrix K K ℂ)
  map_smul' c Z := smul_kronecker c Z 1
  map_zero' := zero_kronecker _
  map_add' A B := add_kronecker A B 1
  map_mul' A B := by
    change (A * B) ⊗ₖ (1 : Matrix K K ℂ) = A ⊗ₖ 1 * B ⊗ₖ 1
    rw [← mul_kronecker_mul, one_mul]
  map_star' A := by
    change (star A) ⊗ₖ (1 : Matrix K K ℂ) = star (A ⊗ₖ 1)
    simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

-- `Z ↦ 1 ⊗ Z` as a non-unital star algebra homomorphism.
private noncomputable def oneKronHom : Matrix K K ℂ →⋆ₙₐ[ℂ] Matrix (W × K) (W × K) ℂ where
  toFun Z := (1 : Matrix W W ℂ) ⊗ₖ Z
  map_smul' c Z := kronecker_smul c 1 Z
  map_zero' := kronecker_zero _
  map_add' A B := kronecker_add 1 A B
  map_mul' A B := by
    change (1 : Matrix W W ℂ) ⊗ₖ (A * B) = 1 ⊗ₖ A * 1 ⊗ₖ B
    rw [← mul_kronecker_mul, one_mul]
  map_star' A := by
    change (1 : Matrix W W ℂ) ⊗ₖ (star A) = star (1 ⊗ₖ A)
    simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

/-- **Norm of a Kronecker product.** For complex square matrices $Z$ and $B$, the $\ell^2$
operator norm satisfies $\|Z \otimes B\| \le \|Z\| \, \|B\|$. -/
theorem norm_kronecker_le (Z : Matrix W W ℂ) (B : Matrix K K ℂ) : ‖Z ⊗ₖ B‖ ≤ ‖Z‖ * ‖B‖ := by
  have h : Z ⊗ₖ B = (Z ⊗ₖ (1 : Matrix K K ℂ)) * ((1 : Matrix W W ℂ) ⊗ₖ B) := by
    rw [← mul_kronecker_mul, mul_one, one_mul]
  rw [h]
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
  · exact NonUnitalStarAlgHom.norm_apply_le (kronOneHom (W := W) (K := K)) Z
  · exact NonUnitalStarAlgHom.norm_apply_le (oneKronHom (W := W) (K := K)) B

/-- **Norm of a Hermitian involution.** A Hermitian complex matrix $A$ with $A^2 = 1$ has
$\ell^2$ operator norm at most $1$. -/
theorem norm_le_one_of_isHermitian_of_mul_self_eq_one {A : Matrix W W ℂ} (hA : A.IsHermitian)
    (hAA : A * A = 1) : ‖A‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := A)
  rw [star_eq_conjTranspose, hA.eq, hAA] at h
  have h1 : ‖(1 : Matrix W W ℂ)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty W with hW | hW
    · rw [Subsingleton.elim (1 : Matrix W W ℂ) 0, norm_zero]; norm_num
    · rw [CStarRing.norm_one]
  nlinarith [norm_nonneg A]

end KroneckerNorm

/-! ## The gadget -/

section Gadget

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Subdivision gadget Hamiltonian.** Let $W$ be the work space, $H_{\mathrm{else}}$ an
operator on it, and for $j < M$ let $A_j$, $B_j$ be operators on $W$, $s_j$, $\kappa_j$,
$\Delta_j$ reals. On $W \otimes (\mathbb{C}^2)^{\otimes M}$, one mediator qubit $w_j$ per term,
the gadget Hamiltonian is
$$H_{\mathrm{else}} \otimes 1 + \sum_j \Bigl(\Delta_j\, |1\rangle\langle 1|_{w_j}
  + \kappa_j (A_j - s_j B_j) \otimes X_{w_j}\Bigr).$$ -/
noncomputable def gadgetHamiltonian (Helse : Matrix W W ℂ) (A B : Fin M → Matrix W W ℂ)
    (s κ Δ : Fin M → ℝ) : Matrix (W × (Fin M → ZMod 2)) (W × (Fin M → ZMod 2)) ℂ :=
  Helse ⊗ₖ (1 : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ) +
    ∑ j, ((Δ j : ℂ) • ((1 : Matrix W W ℂ) ⊗ₖ mediatorNumber j) +
      (κ j : ℂ) • ((A j - (s j : ℂ) • B j) ⊗ₖ mediatorX j))

/-- **Target Hamiltonian of the subdivision gadget.** The operator
$H_{\mathrm{else}} + \sum_j c_j A_j B_j$ on the work space. -/
noncomputable def targetHamiltonian (Helse : Matrix W W ℂ) (A B : Fin M → Matrix W W ℂ)
    (c : Fin M → ℝ) : Matrix W W ℂ :=
  Helse + ∑ j, (c j : ℂ) • (A j * B j)

-- Energy of a mediator basis state.
private def en (Δ : Fin M → ℝ) (m : Fin M → ZMod 2) : ℝ := ∑ j, if m j = 1 then Δ j else 0

private lemma en_zero (Δ : Fin M → ℝ) : en Δ 0 = 0 := by simp [en]

private lemma en_single (Δ : Fin M → ℝ) (k : Fin M) : en Δ (Pi.single k 1) = Δ k := by
  simp [en, Pi.single_apply]

private lemma le_en {Δ : Fin M → ℝ} {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) (hΔ : ∀ j, Δ₀ ≤ Δ j)
    {u : Fin M → ZMod 2} (hu : u ≠ 0) : Δ₀ ≤ en Δ u := by
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  have hj1 : u j = 1 := by revert hj; generalize u j = x; revert x; decide
  calc Δ₀ ≤ Δ j := hΔ j
    _ = if u j = 1 then Δ j else 0 := by simp [hj1]
    _ ≤ en Δ u := by
        refine Finset.single_le_sum (f := fun i => if u i = 1 then Δ i else 0) (fun i _ => ?_)
          (Finset.mem_univ j)
        split_ifs
        · exact hΔ₀.le.trans (hΔ i)
        · exact le_rfl

-- Kronecker products distribute over finite sums in the second factor.
omit [Fintype W] [DecidableEq W] in
private lemma kronecker_sum {ι K L : Type*} (A : Matrix W W ℂ) (s : Finset ι)
    (f : ι → Matrix K L ℂ) : A ⊗ₖ (∑ j ∈ s, f j) = ∑ j ∈ s, A ⊗ₖ f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, kronecker_add, ih]

-- The pieces of the gadget.
private noncomputable def H0 (W : Type*) [Fintype W] [DecidableEq W] (Δ : Fin M → ℝ) :
    Matrix (W × (Fin M → ZMod 2)) (W × (Fin M → ZMod 2)) ℂ :=
  (1 : Matrix W W ℂ) ⊗ₖ diagonal fun m => (en Δ m : ℂ)

private noncomputable def Pm (W : Type*) [Fintype W] [DecidableEq W] (M : ℕ) :
    Matrix (W × (Fin M → ZMod 2)) (W × (Fin M → ZMod 2)) ℂ :=
  (1 : Matrix W W ℂ) ⊗ₖ med 0

private noncomputable def Yop (A B : Fin M → Matrix W W ℂ) (s : Fin M → ℝ) (j : Fin M) :
    Matrix W W ℂ :=
  A j - (s j : ℂ) • B j

private noncomputable def Vp (Helse : Matrix W W ℂ) (A B : Fin M → Matrix W W ℂ)
    (s κ : Fin M → ℝ) : Matrix (W × (Fin M → ZMod 2)) (W × (Fin M → ZMod 2)) ℂ :=
  Helse ⊗ₖ (1 : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ) +
    ∑ j, (κ j : ℂ) • (Yop A B s j ⊗ₖ mediatorX j)

private noncomputable def liftMed (Z : Matrix W W ℂ) (u : Fin M → ZMod 2) :
    Matrix (W × (Fin M → ZMod 2)) (W × (Fin M → ZMod 2)) ℂ :=
  Z ⊗ₖ med u

private lemma sum_smul_mediatorNumber (Δ : Fin M → ℝ) :
    ∑ j, (Δ j : ℂ) • mediatorNumber j = diagonal fun m => (en Δ m : ℂ) := by
  ext m m'
  rw [Matrix.sum_apply]
  by_cases h : m = m'
  · subst h
    simp only [Matrix.smul_apply, mediatorNumber, diagonal_apply_eq, en, smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · simp [Matrix.smul_apply, mediatorNumber, diagonal_apply_ne _ h]

private lemma gadgetHamiltonian_eq (Helse : Matrix W W ℂ) (A B : Fin M → Matrix W W ℂ)
    (s κ Δ : Fin M → ℝ) :
    gadgetHamiltonian Helse A B s κ Δ = H0 W Δ + Vp Helse A B s κ := by
  rw [gadgetHamiltonian, Finset.sum_add_distrib, H0, Vp, ← sum_smul_mediatorNumber,
    kronecker_sum]
  simp only [kronecker_smul, Yop]
  abel

private lemma Pm_eq : Pm W M = liftMed 1 0 := rfl

private lemma Pm_mul_liftMed (Z : Matrix W W ℂ) (u : Fin M → ZMod 2) :
    Pm W M * liftMed Z u = if u = 0 then liftMed Z 0 else 0 := by
  rw [Pm, liftMed, ← mul_kronecker_mul, one_mul, med_zero_mul_med]
  split_ifs
  · rfl
  · exact kronecker_zero _

private lemma H0_mul_liftMed (Δ : Fin M → ℝ) (Z : Matrix W W ℂ) (u : Fin M → ZMod 2) :
    H0 W Δ * liftMed Z u = (en Δ u : ℂ) • liftMed Z u := by
  rw [H0, liftMed, ← mul_kronecker_mul, one_mul, diagonal_mul_med, kronecker_smul]

omit [DecidableEq W] in
private lemma Vp_mul_liftMed (Helse : Matrix W W ℂ) (A B : Fin M → Matrix W W ℂ)
    (s κ : Fin M → ℝ) (Z : Matrix W W ℂ) (u : Fin M → ZMod 2) :
    Vp Helse A B s κ * liftMed Z u = liftMed (Helse * Z) u +
      ∑ j, (κ j : ℂ) • liftMed (Yop A B s j * Z) (Pi.single j 1 + u) := by
  rw [Vp, add_mul, Finset.sum_mul]
  congr 1
  · rw [liftMed, liftMed, ← mul_kronecker_mul, one_mul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, liftMed, liftMed, ← mul_kronecker_mul, mediatorX_mul_med]

private lemma Pm_isHermitian : (Pm W M).IsHermitian := by
  rw [IsHermitian, Pm, conjTranspose_kronecker, conjTranspose_one, med_zero_eq,
    diagonal_conjTranspose]
  refine congrArg _ (congrArg _ (funext fun m => ?_))
  by_cases h : m = 0 <;> simp [h]

private lemma Pm_mul_self : Pm W M * Pm W M = Pm W M := by
  have h := Pm_mul_liftMed (W := W) (M := M) 1 0
  simp only [↓reduceIte] at h
  rwa [← Pm_eq] at h

private lemma H0_isHermitian (Δ : Fin M → ℝ) : (H0 W Δ).IsHermitian := by
  rw [IsHermitian, H0, conjTranspose_kronecker, conjTranspose_one, diagonal_conjTranspose]
  congr 2
  funext m
  simp

private lemma H0_mul_Pm (Δ : Fin M → ℝ) : H0 W Δ * Pm W M = 0 := by
  rw [Pm_eq, H0_mul_liftMed, en_zero]; simp

private lemma one_sub_Pm_mul_liftMed (Z : Matrix W W ℂ) {u : Fin M → ZMod 2} (hu : u ≠ 0) :
    (1 - Pm W M) * liftMed Z u = liftMed Z u := by
  rw [sub_mul, one_mul, Pm_mul_liftMed]; simp [hu]

private lemma Pm_eq_diagonal :
    Pm W M = diagonal fun p => if p.2 = 0 then 1 else 0 := by
  rw [Pm, med_zero_eq, ← diagonal_one, diagonal_kronecker_diagonal]; simp

private lemma H0_gap {Δ : Fin M → ℝ} {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) (hΔ : ∀ j, Δ₀ ≤ Δ j)
    (w : W × (Fin M → ZMod 2) → ℂ) (hw : Pm W M *ᵥ w = 0) :
    Δ₀ * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H0 W Δ *ᵥ w)).re := by
  have hH : H0 W Δ = diagonal fun p => (en Δ p.2 : ℂ) := by
    rw [H0, ← diagonal_one, diagonal_kronecker_diagonal]; simp
  have hP := Pm_eq_diagonal (W := W) (M := M)
  have hw0 : ∀ p : W × (Fin M → ZMod 2), p.2 = 0 → w p = 0 := fun p hp => by
    have := congrFun hw p
    rw [hP, mulVec_diagonal] at this
    simpa [hp] using this
  rw [hH]
  simp only [dotProduct, mulVec_diagonal, Complex.re_sum, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_le_sum fun p _ => ?_
  have hn : (star (w p) * w p).re = Complex.normSq (w p) := by
    simp [Complex.normSq_apply, Complex.mul_re]
  have e : star (w p) * ((en Δ p.2 : ℂ) * w p) = (en Δ p.2 : ℂ) * (star (w p) * w p) := by ring
  rw [e, Complex.re_ofReal_mul, hn]
  by_cases hp : p.2 = 0
  · simp [hw0 p hp]
  · exact mul_le_mul_of_nonneg_right (le_en hΔ₀ hΔ hp) (Complex.normSq_nonneg _)

private lemma norm_med_zero_le : ‖(med 0 : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ)‖ ≤ 1 := by
  have hh : (med 0 : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ)ᴴ = med 0 := by
    rw [med_zero_eq, diagonal_conjTranspose]
    refine congrArg _ (funext fun m => ?_)
    by_cases h : m = 0 <;> simp [h]
  have hpp : (med 0 : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ) * med 0 = med 0 := by
    rw [med_zero_mul_med]; simp
  have h := CStarRing.norm_star_mul_self (x := (med 0 : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ))
  rw [star_eq_conjTranspose, hh, hpp] at h
  nlinarith [norm_nonneg (med 0 : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ)]

private lemma norm_liftMed_zero_le (Z : Matrix W W ℂ) : ‖(liftMed Z 0 :
    Matrix (W × (Fin M → ZMod 2)) (W × (Fin M → ZMod 2)) ℂ)‖ ≤ ‖Z‖ :=
  (norm_kronecker_le _ _).trans (by nlinarith [norm_nonneg Z, norm_med_zero_le (M := M)])

section Resolvent

variable {Δ : Fin M → ℝ} {Δ₀ z : ℝ} (hΔ₀ : 0 < Δ₀) (hΔ : ∀ j, Δ₀ ≤ Δ j) (hz : z < Δ₀)
include hΔ₀ hΔ hz

private lemma G_mul_liftMed (Z : Matrix W W ℂ) {u : Fin M → ZMod 2} (hu : u ≠ 0) :
    plusResolvent (H0 W Δ) (Pm W M) z * liftMed Z u = ((z : ℂ) - en Δ u)⁻¹ • liftMed Z u := by
  obtain ⟨-, -, -, hGK⟩ := plusResolvent_spec (Pm_isHermitian (W := W) (M := M)) Pm_mul_self
    (H0_gap hΔ₀ hΔ) hz
  have hQL := one_sub_Pm_mul_liftMed (M := M) Z hu
  have key : (1 - Pm W M) * ((z : ℂ) • 1 - H0 W Δ) * (1 - Pm W M) * liftMed Z u =
      ((z : ℂ) - en Δ u) • liftMed Z u := by
    calc (1 - Pm W M) * ((z : ℂ) • 1 - H0 W Δ) * (1 - Pm W M) * liftMed Z u
        = (1 - Pm W M) * (((z : ℂ) • 1 - H0 W Δ) * ((1 - Pm W M) * liftMed Z u)) := by
          simp only [mul_assoc]
      _ = _ := by
          rw [hQL, sub_mul ((z : ℂ) • (1 : Matrix (W × (Fin M → ZMod 2))
            (W × (Fin M → ZMod 2)) ℂ)), smul_mul_assoc, one_mul, H0_mul_liftMed, ← sub_smul,
            mul_smul_comm, hQL]
  have h1 : plusResolvent (H0 W Δ) (Pm W M) z * (((z : ℂ) - en Δ u) • liftMed Z u) =
      liftMed Z u := by
    rw [← key, ← mul_assoc, hGK, hQL]
  have hne : (z : ℂ) - en Δ u ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have := le_en hΔ₀ hΔ hu
    have h' : z = en Δ u := by exact_mod_cast h
    linarith
  rw [mul_smul_comm] at h1
  calc plusResolvent (H0 W Δ) (Pm W M) z * liftMed Z u
      = ((z : ℂ) - en Δ u)⁻¹ • (((z : ℂ) - en Δ u) •
          (plusResolvent (H0 W Δ) (Pm W M) z * liftMed Z u)) := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = _ := by rw [h1]

end Resolvent

private lemma G_mul_liftMed_zero {Δ : Fin M → ℝ} {Δ₀ z : ℝ} (hΔ₀ : 0 < Δ₀)
    (hΔ : ∀ j, Δ₀ ≤ Δ j) (hz : z < Δ₀) (Z : Matrix W W ℂ) :
    plusResolvent (H0 W Δ) (Pm W M) z * liftMed Z 0 = 0 := by
  obtain ⟨-, hGP, -, -⟩ := plusResolvent_spec (Pm_isHermitian (W := W) (M := M)) Pm_mul_self
    (H0_gap hΔ₀ hΔ) hz
  have h : liftMed Z 0 = Pm W M * liftMed Z (0 : Fin M → ZMod 2) := by
    rw [Pm_mul_liftMed]; simp
  rw [h, ← mul_assoc, hGP, zero_mul]

section SelfEnergyTerms

variable (Helse : Matrix W W ℂ) (A B : Fin M → Matrix W W ℂ) (s κ : Fin M → ℝ)

private lemma PV_liftMed_single (k : Fin M) (Z : Matrix W W ℂ) :
    Pm W M * (Vp Helse A B s κ * liftMed Z (Pi.single k 1)) =
      (κ k : ℂ) • liftMed (Yop A B s k * Z) 0 := by
  rw [Vp_mul_liftMed, mul_add, Finset.mul_sum, Pm_mul_liftMed]
  simp only [single_ne_zero, ↓reduceIte, zero_add, mul_smul_comm, Pm_mul_liftMed,
    single_add_single_eq_zero_iff, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ]

private lemma PV_liftMed_pair {j k : Fin M} (hjk : j ≠ k) (Z : Matrix W W ℂ) :
    Pm W M * (Vp Helse A B s κ * liftMed Z (Pi.single j 1 + Pi.single k 1)) = 0 := by
  rw [Vp_mul_liftMed, mul_add, Finset.mul_sum, Pm_mul_liftMed]
  have h0 : (Pi.single j (1 : ZMod 2) + Pi.single k 1 : Fin M → ZMod 2) ≠ 0 :=
    fun h => hjk ((single_add_single_eq_zero_iff j k).1 h)
  simp only [h0, ↓reduceIte, zero_add, mul_smul_comm, Pm_mul_liftMed,
    single_add_pair_ne_zero hjk, smul_zero, Finset.sum_const_zero]

private lemma VP_eq : Vp Helse A B s κ * Pm W M =
    liftMed Helse 0 + ∑ j, (κ j : ℂ) • liftMed (Yop A B s j) (Pi.single j 1) := by
  rw [Pm_eq, Vp_mul_liftMed]
  simp only [mul_one, add_zero]

private lemma first_order_eq :
    Pm W M * Vp Helse A B s κ * Pm W M = liftMed Helse 0 := by
  rw [mul_assoc, VP_eq, mul_add, Finset.mul_sum, Pm_mul_liftMed]
  simp only [↓reduceIte, mul_smul_comm, Pm_mul_liftMed, add_zero, single_ne_zero, smul_zero,
    Finset.sum_const_zero]

variable {Δ : Fin M → ℝ} {Δ₀ z : ℝ} (hΔ₀ : 0 < Δ₀) (hΔ : ∀ j, Δ₀ ≤ Δ j) (hz : z < Δ₀)
include hΔ₀ hΔ hz

private lemma PVG_liftMed_pair (j k : Fin M) (Z : Matrix W W ℂ) :
    Pm W M * (Vp Helse A B s κ * (plusResolvent (H0 W Δ) (Pm W M) z *
      liftMed Z (Pi.single j 1 + Pi.single k 1))) = 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [(single_add_single_eq_zero_iff j j).2 rfl, G_mul_liftMed_zero hΔ₀ hΔ hz, mul_zero,
      mul_zero]
  · have h0 : (Pi.single j (1 : ZMod 2) + Pi.single k 1 : Fin M → ZMod 2) ≠ 0 :=
      fun h => hjk ((single_add_single_eq_zero_iff j k).1 h)
    rw [G_mul_liftMed hΔ₀ hΔ hz _ h0, mul_smul_comm, mul_smul_comm, PV_liftMed_pair _ _ _ _ _ hjk,
      smul_zero]

private lemma GVP_eq :
    plusResolvent (H0 W Δ) (Pm W M) z * (Vp Helse A B s κ * Pm W M) =
      ∑ j, ((κ j : ℂ) * ((z : ℂ) - Δ j)⁻¹) • liftMed (Yop A B s j) (Pi.single j 1) := by
  rw [VP_eq, mul_add, G_mul_liftMed_zero hΔ₀ hΔ hz, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, G_mul_liftMed hΔ₀ hΔ hz _ (single_ne_zero j), en_single, smul_smul]

private lemma second_order_eq :
    Pm W M * Vp Helse A B s κ * plusResolvent (H0 W Δ) (Pm W M) z * Vp Helse A B s κ *
        Pm W M =
      ∑ j, ((κ j : ℂ) ^ 2 * ((z : ℂ) - Δ j)⁻¹) • liftMed (Yop A B s j * Yop A B s j) 0 := by
  have e : Pm W M * Vp Helse A B s κ * plusResolvent (H0 W Δ) (Pm W M) z *
      Vp Helse A B s κ * Pm W M = Pm W M * (Vp Helse A B s κ *
        (plusResolvent (H0 W Δ) (Pm W M) z * (Vp Helse A B s κ * Pm W M))) := by
    simp only [mul_assoc]
  rw [e, GVP_eq _ _ _ _ _ hΔ₀ hΔ hz, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, mul_smul_comm, PV_liftMed_single, smul_smul]
  congr 1; ring

private lemma third_order_eq :
    Pm W M * Vp Helse A B s κ * plusResolvent (H0 W Δ) (Pm W M) z * Vp Helse A B s κ *
        plusResolvent (H0 W Δ) (Pm W M) z * Vp Helse A B s κ * Pm W M =
      ∑ j, ((κ j : ℂ) ^ 2 * ((z : ℂ) - Δ j)⁻¹ ^ 2) •
        liftMed (Yop A B s j * Helse * Yop A B s j) 0 := by
  have hk : ∀ k, Pm W M * (Vp Helse A B s κ * (plusResolvent (H0 W Δ) (Pm W M) z *
      (Vp Helse A B s κ * liftMed (Yop A B s k) (Pi.single k 1)))) =
      ((κ k : ℂ) * ((z : ℂ) - Δ k)⁻¹) • liftMed (Yop A B s k * Helse * Yop A B s k) 0 := by
    intro k
    rw [Vp_mul_liftMed, mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    simp only [mul_smul_comm, PVG_liftMed_pair _ _ _ _ _ hΔ₀ hΔ hz, smul_zero,
      Finset.sum_const_zero, add_zero]
    rw [G_mul_liftMed hΔ₀ hΔ hz _ (single_ne_zero k), mul_smul_comm, mul_smul_comm,
      PV_liftMed_single, en_single, smul_smul, mul_assoc]
    congr 1; ring
  have e : Pm W M * Vp Helse A B s κ * plusResolvent (H0 W Δ) (Pm W M) z * Vp Helse A B s κ *
      plusResolvent (H0 W Δ) (Pm W M) z * Vp Helse A B s κ * Pm W M =
      Pm W M * (Vp Helse A B s κ * (plusResolvent (H0 W Δ) (Pm W M) z *
        (Vp Helse A B s κ * (plusResolvent (H0 W Δ) (Pm W M) z *
          (Vp Helse A B s κ * Pm W M))))) := by
    simp only [mul_assoc]
  rw [e, GVP_eq _ _ _ _ _ hΔ₀ hΔ hz, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm, hk, smul_smul]
  congr 1; ring

end SelfEnergyTerms

/-! ### Embedding the work space as the low-energy subspace -/

-- `x ↦ x ⊗ |0…0⟩`.
private def embed (x : W → ℂ) : W × (Fin M → ZMod 2) → ℂ := fun p => if p.2 = 0 then x p.1 else 0

private lemma Pm_mulVec_embed (x : W → ℂ) : Pm W M *ᵥ embed x = embed x := by
  funext p
  rw [Pm_eq_diagonal, mulVec_diagonal]
  by_cases hp : p.2 = 0 <;> simp [embed, hp]

private lemma eq_embed_of_Pm_mulVec {y : W × (Fin M → ZMod 2) → ℂ} (hy : Pm W M *ᵥ y = y) :
    y = embed fun a => y (a, 0) := by
  funext p
  have := congrFun hy p
  rw [Pm_eq_diagonal, mulVec_diagonal] at this
  obtain ⟨a, m⟩ := p
  by_cases hm : m = 0
  · subst hm; simp [embed]
  · simp only [hm, ↓reduceIte, zero_mul] at this
    simp [embed, hm, ← this]

omit [DecidableEq W] in
private lemma embed_dotProduct (x y : W → ℂ) :
    star (embed (M := M) x) ⬝ᵥ embed y = star x ⬝ᵥ y := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, embed]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : ∀ m : Fin M → ZMod 2, star (if m = 0 then x a else 0) * (if m = 0 then y a else 0) =
      if m = 0 then star (x a) * y a else 0 := fun m => by split_ifs <;> simp
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [DecidableEq W] in
private lemma kronecker_one_mulVec_embed (Z : Matrix W W ℂ) (x : W → ℂ) :
    (Z ⊗ₖ (1 : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ)) *ᵥ embed x = embed (Z *ᵥ x) := by
  funext p
  obtain ⟨a, m⟩ := p
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, embed, Matrix.one_apply]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm]

omit [DecidableEq W] in
private lemma quadForm_embed (Z : Matrix W W ℂ) (x : W → ℂ) :
    star (embed (M := M) x) ⬝ᵥ ((Z ⊗ₖ (1 : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ)) *ᵥ
      embed x) = star x ⬝ᵥ (Z *ᵥ x) := by
  rw [kronecker_one_mulVec_embed, embed_dotProduct]

/-- The ground energy of $(Z - C) \otimes 1$ on the low-energy subspace. -/
private lemma isLeast_lowEnergy {Z : Matrix W W ℂ} {C lam : ℝ}
    (hZ : IsLeast {r | ∃ x : W → ℂ, (star x ⬝ᵥ x).re = 1 ∧ (star x ⬝ᵥ (Z *ᵥ x)).re = r} lam) :
    IsLeast {r | ∃ y : W × (Fin M → ZMod 2) → ℂ, Pm W M *ᵥ y = y ∧ (star y ⬝ᵥ y).re = 1 ∧
      (star y ⬝ᵥ (((Z - (C : ℂ) • 1) ⊗ₖ (1 : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ)) *ᵥ
        y)).re = r} (lam - C) := by
  constructor
  · obtain ⟨x, hx1, hxr⟩ := hZ.1
    refine ⟨embed x, Pm_mulVec_embed x, by rw [embed_dotProduct, hx1], ?_⟩
    rw [quadForm_embed, qf_sub_smul, one_mulVec, hx1, hxr, mul_one]
  · rintro r ⟨y, hy, hy1, rfl⟩
    rw [eq_embed_of_Pm_mulVec hy] at hy1 ⊢
    rw [embed_dotProduct] at hy1
    rw [quadForm_embed, qf_sub_smul, one_mulVec, hy1, mul_one]
    have := hZ.2 ⟨_, hy1, rfl⟩
    linarith

/-! ### Norms and Hermiticity of the perturbation -/

section Perturbation

variable {Helse : Matrix W W ℂ} {A B : Fin M → Matrix W W ℂ} {s κ : Fin M → ℝ}

private lemma norm_Yop_le (hA : ∀ j, (A j).IsHermitian) (hB : ∀ j, (B j).IsHermitian)
    (hAA : ∀ j, A j * A j = 1) (hBB : ∀ j, B j * B j = 1) (hs2 : ∀ j, s j ^ 2 = 1) (j : Fin M) :
    ‖Yop A B s j‖ ≤ 2 := by
  have hsj : |s j| = 1 := by
    have h2 : |s j| ^ 2 = 1 := by rw [sq_abs]; exact hs2 j
    have h0 := abs_nonneg (s j)
    nlinarith
  calc ‖Yop A B s j‖ ≤ ‖A j‖ + ‖(s j : ℂ) • B j‖ := norm_sub_le _ _
    _ = ‖A j‖ + |s j| * ‖B j‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 1 + 1 * 1 := by
        rw [hsj]
        gcongr
        · exact norm_le_one_of_isHermitian_of_mul_self_eq_one (hA j) (hAA j)
        · exact norm_le_one_of_isHermitian_of_mul_self_eq_one (hB j) (hBB j)
    _ = 2 := by norm_num

omit [Fintype W] [DecidableEq W] in
private lemma Yop_isHermitian (hA : ∀ j, (A j).IsHermitian) (hB : ∀ j, (B j).IsHermitian)
    (j : Fin M) : (Yop A B s j).IsHermitian := by
  rw [IsHermitian, Yop, conjTranspose_sub, conjTranspose_smul, (hA j).eq, (hB j).eq,
    Complex.star_def, Complex.conj_ofReal]

omit [Fintype W] [DecidableEq W] in
private lemma Vp_isHermitian (hHe : Helse.IsHermitian) (hA : ∀ j, (A j).IsHermitian)
    (hB : ∀ j, (B j).IsHermitian) : (Vp Helse A B s κ).IsHermitian := by
  rw [IsHermitian, Vp, conjTranspose_add, conjTranspose_sum, conjTranspose_kronecker,
    conjTranspose_one, hHe.eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul, conjTranspose_kronecker, (Yop_isHermitian hA hB j).eq,
    (mediatorX_isHermitian j).eq, Complex.star_def, Complex.conj_ofReal]

private lemma norm_Vp_le {h : ℝ} (hh : ‖Helse‖ ≤ h) (hA : ∀ j, (A j).IsHermitian)
    (hB : ∀ j, (B j).IsHermitian) (hAA : ∀ j, A j * A j = 1) (hBB : ∀ j, B j * B j = 1)
    (hs2 : ∀ j, s j ^ 2 = 1) : ‖Vp Helse A B s κ‖ ≤ h + 2 * ∑ j, |κ j| := by
  have hX : ∀ j : Fin M, ‖mediatorX j‖ ≤ 1 := fun j =>
    norm_le_one_of_isHermitian_of_mul_self_eq_one (mediatorX_isHermitian j) (mediatorX_mul_self j)
  have h1 : ‖Helse ⊗ₖ (1 : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ)‖ ≤ h :=
    (NonUnitalStarAlgHom.norm_apply_le (kronOneHom (W := W) (K := Fin M → ZMod 2)) Helse).trans hh
  have h2 : ∀ j, ‖(κ j : ℂ) • (Yop A B s j ⊗ₖ mediatorX j)‖ ≤ |κ j| * 2 := fun j => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_kronecker_le _ _).trans ?_) (abs_nonneg _)
    nlinarith [norm_Yop_le hA hB hAA hBB hs2 j, hX j, norm_nonneg (Yop A B s j),
      norm_nonneg (mediatorX j)]
  calc ‖Vp Helse A B s κ‖ ≤ h + ∑ j, |κ j| * 2 := by
        refine (norm_add_le _ _).trans (add_le_add h1 ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h2 j)
    _ = h + 2 * ∑ j, |κ j| := by rw [Finset.mul_sum]; simp [mul_comm]

private lemma Yop_mul_self (hAA : ∀ j, A j * A j = 1) (hBB : ∀ j, B j * B j = 1)
    (hAB : ∀ j, A j * B j = B j * A j) (hs2 : ∀ j, s j ^ 2 = 1) (j : Fin M) :
    Yop A B s j * Yop A B s j = (2 : ℂ) • 1 - (2 * s j : ℂ) • (A j * B j) := by
  have h : (s j : ℂ) * s j = 1 := by
    have := hs2 j; rw [← Complex.ofReal_mul, ← sq, this, Complex.ofReal_one]
  rw [Yop, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, smul_smul, hAA, hBB, ← hAB, h]
  module

end Perturbation

/-! ### Real estimates -/

private lemma coeff_bound_second {κ c Δ Δ₀ z r : ℝ} (hκ : 2 * κ ^ 2 = |c| * Δ) (hΔ₀ : 0 < Δ₀)
    (hΔ : Δ₀ ≤ Δ) (hz : |z| ≤ r) (hr : 4 * r ≤ Δ₀) :
    |κ ^ 2 / Δ + κ ^ 2 / (z - Δ)| * 4 ≤ |c| * (3 * r / Δ₀) := by
  have hzr := abs_le.1 hz
  have hq : 0 < Δ - z := by linarith
  have hΔpos : 0 < Δ := by linarith
  have e : κ ^ 2 / Δ + κ ^ 2 / (z - Δ) = -(|c| * z / (2 * (Δ - z))) := by
    have hzΔ : z - Δ ≠ 0 := by linarith
    rw [show κ ^ 2 = |c| * Δ / 2 by linarith]
    field_simp
    ring
  rw [e, abs_neg, abs_div, abs_mul, abs_abs, abs_of_pos (by positivity : 0 < 2 * (Δ - z)),
    div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) hΔ₀]
  have hc := abs_nonneg c
  have h1 : |z| * 4 * Δ₀ ≤ 3 * r * (2 * (Δ - z)) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ r - |z|) hΔ₀.le,
      mul_nonneg (by linarith : 0 ≤ r) (by linarith : 0 ≤ Δ - z - 3 * Δ₀ / 4)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hc]

private lemma coeff_bound_third {κ c Δ Δ₀ z h : ℝ} (hκ : 2 * κ ^ 2 = |c| * Δ) (hΔ₀ : 0 < Δ₀)
    (hΔ : Δ₀ ≤ Δ) (hz : z ≤ Δ₀ / 4) (hh : 0 ≤ h) :
    κ ^ 2 / (z - Δ) ^ 2 * (4 * h) ≤ |c| * (4 * h / Δ₀) := by
  have hq : 0 < Δ - z := by linarith
  have hsq : (z - Δ) ^ 2 = (Δ - z) ^ 2 := by ring
  rw [hsq, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) hΔ₀]
  have hc := abs_nonneg c
  have h1 : 0 ≤ 2 * (Δ - z) ^ 2 - Δ * Δ₀ := by nlinarith
  rw [show κ ^ 2 = |c| * Δ / 2 by linarith]
  nlinarith [mul_nonneg (mul_nonneg hc hh) h1]

private lemma remainder_bound {v Δ₀ z : ℝ} (hΔ₀ : 0 < Δ₀) (hv : 4 * v ≤ Δ₀)
    (hz : z ≤ Δ₀ / 4) : v ^ 4 / ((Δ₀ - z) ^ 2 * (Δ₀ - v - z)) ≤ 4 * v ^ 4 / Δ₀ ^ 3 := by
  have h1 : (3 * Δ₀ / 4) ^ 2 ≤ (Δ₀ - z) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : Δ₀ / 2 ≤ Δ₀ - v - z := by linarith
  have h3 : Δ₀ ^ 3 ≤ 4 * ((Δ₀ - z) ^ 2 * (Δ₀ - v - z)) := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith
  have hp : 0 < (Δ₀ - z) ^ 2 * (Δ₀ - v - z) := mul_pos (pow_pos (by linarith) 2) (by linarith)
  rw [div_le_div_iff₀ hp (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ v ^ 4)]

-- `Z ↦ Z ⊗ |0…0⟩⟨0…0|` as a linear map.
private noncomputable def liftLin : Matrix W W ℂ →ₗ[ℂ]
    Matrix (W × (Fin M → ZMod 2)) (W × (Fin M → ZMod 2)) ℂ where
  toFun Z := liftMed Z 0
  map_add' X Y := add_kronecker X Y _
  map_smul' c X := smul_kronecker c X _

omit [Fintype W] [DecidableEq W] in
private lemma liftLin_apply (Z : Matrix W W ℂ) : (liftLin (M := M) Z) = liftMed Z 0 := rfl

/-- **Subdivision gadget, quantitative form.** Let $H_{\mathrm{else}}$, $A_j$, $B_j$ be Hermitian
operators on a finite-dimensional work space with $A_j^2 = B_j^2 = 1$ and $A_j B_j = B_j A_j$,
and let $c_j$, $s_j$, $\kappa_j$, $\Delta_j$ be reals with $s_j^2 = 1$, $s_j |c_j| = c_j$ and
$2 \kappa_j^2 = |c_j| \Delta_j$. Let $\|H_{\mathrm{else}}\| \le h$, $\Delta_j \ge \Delta_0 > 0$,
$C = \sum_j |c_j|$, $v = h + 2 \sum_j |\kappa_j|$, $\varepsilon \ge 0$ and
$r = h + 2C + \varepsilon$. If $4r \le \Delta_0$, $4v \le \Delta_0$ and
$$\frac{3 C r}{\Delta_0} + \frac{4 C h}{\Delta_0} + \frac{4 v^4}{\Delta_0^3} \le \varepsilon,$$
then the ground energy $\lambda_{\mathrm{gad}}$ of the gadget Hamiltonian and the ground energy
$\lambda$ of $H_{\mathrm{else}} + \sum_j c_j A_j B_j$ satisfy
$|\lambda_{\mathrm{gad}} - (\lambda - C)| \le \varepsilon$. Ground energies are minima of
$\operatorname{Re}\langle x, H x\rangle$ over unit vectors.

The proof applies the self-energy perturbation theorem with $L_-$ the span of the states with all
mediators in $|0\rangle$. Second-order terms through two different mediators vanish, because a
mediator flipped by one step of the perturbation cannot return to $|0\rangle$ through a flip of
another mediator; the same parity argument removes the mediator-flip part of the third-order term.

Source: R. Oliveira and B. M. Terhal, *The complexity of quantum spin systems on a two-dimensional
square lattice* (Section 3, subdivision gadget), arXiv:quant-ph/0504050. -/
theorem abs_groundEnergy_gadget_sub_le (Helse : Matrix W W ℂ) (A B : Fin M → Matrix W W ℂ)
    (c s κ Δ : Fin M → ℝ) (hHe : Helse.IsHermitian) (hA : ∀ j, (A j).IsHermitian)
    (hB : ∀ j, (B j).IsHermitian) (hAA : ∀ j, A j * A j = 1) (hBB : ∀ j, B j * B j = 1)
    (hAB : ∀ j, A j * B j = B j * A j) (hs2 : ∀ j, s j ^ 2 = 1) (hs : ∀ j, s j * |c j| = c j)
    (hκ : ∀ j, 2 * κ j ^ 2 = |c j| * Δ j) {Δ₀ h ε : ℝ} (hΔ₀ : 0 < Δ₀) (hΔ : ∀ j, Δ₀ ≤ Δ j)
    (hh : ‖Helse‖ ≤ h) (hε : 0 ≤ ε)
    (hr : 4 * (h + 2 * ∑ j, |c j| + ε) ≤ Δ₀) (hv : 4 * (h + 2 * ∑ j, |κ j|) ≤ Δ₀)
    (herr : 3 * (∑ j, |c j|) * (h + 2 * ∑ j, |c j| + ε) / Δ₀ + 4 * (∑ j, |c j|) * h / Δ₀ +
      4 * (h + 2 * ∑ j, |κ j|) ^ 4 / Δ₀ ^ 3 ≤ ε)
    {lamG lam : ℝ}
    (hG : IsLeast {r | ∃ x, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (gadgetHamiltonian Helse A B s κ Δ *ᵥ x)).re = r} lamG)
    (hT : IsLeast {r | ∃ x : W → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (targetHamiltonian Helse A B c *ᵥ x)).re = r} lam) :
    |lamG - (lam - ∑ j, |c j|)| ≤ ε := by
  set C := ∑ j, |c j| with hCdef
  set v := h + 2 * ∑ j, |κ j| with hvdef
  set r := h + 2 * C + ε with hrdef
  set Htgt := targetHamiltonian Helse A B c
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hh0 : 0 ≤ h := (norm_nonneg _).trans hh
  have hΔpos : ∀ j, 0 < Δ j := fun j => hΔ₀.trans_le (hΔ j)
  -- the target Hamiltonian
  have hTn : ‖Htgt‖ ≤ h + C := by
    refine (norm_add_le _ _).trans (add_le_add hh ((norm_sum_le _ _).trans ?_))
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖A j * B j‖ ≤ 1 := (norm_mul_le _ _).trans (by
      nlinarith [norm_le_one_of_isHermitian_of_mul_self_eq_one (hA j) (hAA j),
        norm_le_one_of_isHermitian_of_mul_self_eq_one (hB j) (hBB j), norm_nonneg (A j),
        norm_nonneg (B j)])
    nlinarith [abs_nonneg (c j)]
  have hlam : |lam| ≤ h + C := by
    obtain ⟨x, hx1, hxr⟩ := hT.1
    have := abs_quadForm_le_of_norm_le Htgt hTn x
    rwa [hx1, hxr, mul_one] at this
  have hlam' := abs_le.1 hlam
  -- the perturbation
  have hVn := norm_Vp_le (κ := κ) hh hA hB hAA hBB hs2
  rw [← hvdef] at hVn
  rw [gadgetHamiltonian_eq] at hG
  have hlt : lam - C + ε < Δ₀ - v := by linarith
  refine perturbation_abs_groundEnergy_sub_le (H0_isHermitian Δ) (Vp_isHermitian hHe hA hB)
    Pm_isHermitian Pm_mul_self (H0_gap hΔ₀ hΔ) hVn hε hlt hG (isLeast_lowEnergy hT)
    fun z hz => ?_
  obtain ⟨hz1, hz2⟩ := hz
  have hzr : |z| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
  have hz4 : z ≤ Δ₀ / 4 := by linarith [le_abs_self z]
  have hzlt : z < Δ₀ - v := by linarith
  have hzΔ : z < Δ₀ := by linarith
  have h3 := selfEnergy_third_order (H0_isHermitian Δ) (H0_mul_Pm Δ) Pm_isHermitian Pm_mul_self
    (H0_gap hΔ₀ hΔ) hVn hzlt
  rw [first_order_eq, second_order_eq _ _ _ _ _ hΔ₀ hΔ hzΔ,
    third_order_eq _ _ _ _ _ hΔ₀ hΔ hzΔ] at h3
  set Sig := selfEnergy (H0 W Δ + Vp Helse A B s κ) (Pm W M) z
  have hPS : Pm W M * Sig * Pm W M = Sig := by
    have hPP := Pm_mul_self (W := W) (M := M)
    have e : ∀ X, Pm W M * (Pm W M * X * Pm W M) * Pm W M = Pm W M * X * Pm W M := fun X => by
      calc Pm W M * (Pm W M * X * Pm W M) * Pm W M
          = (Pm W M * Pm W M) * X * (Pm W M * Pm W M) := by simp only [mul_assoc]
        _ = _ := by rw [hPP]
    have e2 : Sig = Pm W M * (H0 W Δ + Vp Helse A B s κ) * Pm W M +
        Pm W M * ((H0 W Δ + Vp Helse A B s κ) * plusResolvent (H0 W Δ + Vp Helse A B s κ)
          (Pm W M) z * (H0 W Δ + Vp Helse A B s κ)) * Pm W M := by
      simp only [Sig, selfEnergy, mul_assoc]
    rw [e2, mul_add, add_mul, e, e]
  have hPE : Pm W M * ((Htgt - (C : ℂ) • 1) ⊗ₖ (1 : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ))
      * Pm W M = liftLin (Htgt - (C : ℂ) • 1) := by
    rw [Pm, liftLin_apply, liftMed, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one,
      mul_one, med_zero_mul_med]
    simp
  -- the effective-Hamiltonian identity
  have hterm : ∀ j, ((κ j ^ 2 / Δ j : ℝ) : ℂ) • (Yop A B s j * Yop A B s j) =
      ((|c j| : ℝ) : ℂ) • 1 - (c j : ℂ) • (A j * B j) := by
    intro j
    have hΔj := hΔpos j
    have e1 : κ j ^ 2 / Δ j * 2 = |c j| := by
      field_simp; linarith [hκ j]
    have e2 : κ j ^ 2 / Δ j * (2 * s j) = c j := by
      calc κ j ^ 2 / Δ j * (2 * s j) = (κ j ^ 2 / Δ j * 2) * s j := by ring
        _ = c j := by rw [e1, mul_comm]; exact hs j
    rw [Yop_mul_self hAA hBB hAB hs2, smul_sub, smul_smul, smul_smul]
    congr 2
    · exact_mod_cast e1
    · exact_mod_cast e2
  have hid : Helse - (Htgt - (C : ℂ) • 1) =
      ∑ j, ((κ j ^ 2 / Δ j : ℝ) : ℂ) • (Yop A B s j * Yop A B s j) := by
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib, ← Finset.sum_smul,
      hCdef, Complex.ofReal_sum]
    simp only [Htgt, targetHamiltonian]
    abel
  -- the error operator on the work space
  set E : Matrix W W ℂ := ∑ j, (((κ j ^ 2 / Δ j + κ j ^ 2 / (z - Δ j) : ℝ)) : ℂ) •
      (Yop A B s j * Yop A B s j) +
    ∑ j, ((κ j ^ 2 / (z - Δ j) ^ 2 : ℝ) : ℂ) • (Yop A B s j * Helse * Yop A B s j) with hE
  have hsplit : Pm W M * (Sig - (Htgt - (C : ℂ) • 1) ⊗ₖ
      (1 : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ)) * Pm W M =
      (Sig - (liftMed Helse 0 +
        ∑ j, ((κ j : ℂ) ^ 2 * ((z : ℂ) - Δ j)⁻¹) • liftMed (Yop A B s j * Yop A B s j) 0 +
        ∑ j, ((κ j : ℂ) ^ 2 * ((z : ℂ) - Δ j)⁻¹ ^ 2) •
          liftMed (Yop A B s j * Helse * Yop A B s j) 0)) + liftLin E := by
    rw [mul_sub, sub_mul, hPS, hPE]
    have hz' : ∀ j, (z : ℂ) - Δ j ≠ 0 := fun j => by
      rw [sub_ne_zero]; intro h; have : z = Δ j := by exact_mod_cast h
      linarith [hΔ j]
    have hc1 : ∀ j, (((κ j ^ 2 / Δ j + κ j ^ 2 / (z - Δ j) : ℝ)) : ℂ) =
        ((κ j ^ 2 / Δ j : ℝ) : ℂ) + (κ j : ℂ) ^ 2 * ((z : ℂ) - Δ j)⁻¹ := fun j => by
      push_cast; ring
    have hc2 : ∀ j, ((κ j ^ 2 / (z - Δ j) ^ 2 : ℝ) : ℂ) =
        (κ j : ℂ) ^ 2 * ((z : ℂ) - Δ j)⁻¹ ^ 2 := fun j => by
      rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_sub,
        div_eq_mul_inv, inv_pow]
    have hEl : liftLin (M := M) E = liftLin (M := M) (Helse - (Htgt - (C : ℂ) • 1)) +
        ∑ j, ((κ j : ℂ) ^ 2 * ((z : ℂ) - Δ j)⁻¹) • liftMed (Yop A B s j * Yop A B s j) 0 +
        ∑ j, ((κ j : ℂ) ^ 2 * ((z : ℂ) - Δ j)⁻¹ ^ 2) •
          liftMed (Yop A B s j * Helse * Yop A B s j) 0 := by
      rw [hid, hE]
      simp only [hc1, hc2, add_smul, Finset.sum_add_distrib, map_add, map_sum, map_smul,
        liftLin_apply]
    rw [hEl, ← liftLin_apply Helse]
    simp only [map_sub]
    abel
  rw [hsplit]
  -- bounds
  have hYY : ∀ j, ‖Yop A B s j * Yop A B s j‖ ≤ 4 := fun j => by
    have hY := norm_Yop_le hA hB hAA hBB hs2 j
    calc ‖Yop A B s j * Yop A B s j‖ ≤ ‖Yop A B s j‖ * ‖Yop A B s j‖ := norm_mul_le _ _
      _ ≤ 2 * 2 := by gcongr
      _ = 4 := by norm_num
  have hYHY : ∀ j, ‖Yop A B s j * Helse * Yop A B s j‖ ≤ 4 * h := fun j => by
    have hY := norm_Yop_le hA hB hAA hBB hs2 j
    calc ‖Yop A B s j * Helse * Yop A B s j‖ ≤ ‖Yop A B s j‖ * ‖Helse‖ * ‖Yop A B s j‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 2 * h * 2 := by gcongr
      _ = 4 * h := by ring
  have hEn : ‖E‖ ≤ C * (3 * r / Δ₀ + 4 * h / Δ₀) := by
    rw [hE, ← Finset.sum_add_distrib, hCdef, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ κ j ^ 2 / (z - Δ j) ^ 2), mul_add]
    have b1 := coeff_bound_second (hκ j) hΔ₀ (hΔ j) hzr hr
    have b2 := coeff_bound_third (hκ j) hΔ₀ (hΔ j) hz4 hh0
    have := mul_le_mul_of_nonneg_left (hYY j) (abs_nonneg (κ j ^ 2 / Δ j + κ j ^ 2 / (z - Δ j)))
    have := mul_le_mul_of_nonneg_left (hYHY j)
      (by positivity : 0 ≤ κ j ^ 2 / (z - Δ j) ^ 2)
    nlinarith
  have hR := remainder_bound hΔ₀ hv hz4
  calc ‖Sig - _ + liftLin E‖ ≤ ‖Sig - _‖ + ‖liftLin E‖ := norm_add_le _ _
    _ ≤ 4 * v ^ 4 / Δ₀ ^ 3 + C * (3 * r / Δ₀ + 4 * h / Δ₀) :=
        add_le_add (h3.trans hR) ((norm_liftMed_zero_le E).trans hEn)
    _ ≤ ε := by
        have e : C * (3 * r / Δ₀ + 4 * h / Δ₀) = 3 * C * r / Δ₀ + 4 * C * h / Δ₀ := by ring
        linarith

/-- **Threshold of the subdivision gadget.** For $M$ terms, a ratio $\rho$ between the largest
and the smallest mediator penalty, $C = \sum_j |c_j|$, a bound $h$ on
$\|H_{\mathrm{else}}\|$ and a target accuracy $\varepsilon > 0$, the number
$$4 (h + 2C + \varepsilon) + 8 h + 128 M \rho C
  + \frac{9 C (h + 2C + \varepsilon) + 12 C h + 3 h^2 + 768 M^2 \rho^2 C^2}{\varepsilon},$$
a polynomial in $M$, $\rho$, $C$, $h$, $\varepsilon$ and $1/\varepsilon$. -/
noncomputable def threshold (M : ℕ) (ρ C h ε : ℝ) : ℝ :=
  4 * (h + 2 * C + ε) + 8 * h + 128 * M * ρ * C +
    (9 * C * (h + 2 * C + ε) + 12 * C * h + 3 * h ^ 2 + 768 * M ^ 2 * ρ ^ 2 * C ^ 2) / ε

/-- **Subdivision gadget above a polynomial threshold.** Under the hypotheses of the quantitative
subdivision theorem on the operators and coefficients, let $\varepsilon > 0$, $\rho \ge 0$ and
$\Delta_0 \le \Delta_j \le \rho \Delta_0$ for every $j$. If $\Delta_0$ is at least the threshold
for $M$, $\rho$, $C = \sum_j |c_j|$, $h$ and $\varepsilon$, then the ground energies of the
gadget Hamiltonian and of $H_{\mathrm{else}} + \sum_j c_j A_j B_j$ satisfy
$|\lambda_{\mathrm{gad}} - (\lambda - C)| \le \varepsilon$.

Source: R. Oliveira and B. M. Terhal, *The complexity of quantum spin systems on a two-dimensional
square lattice* (Section 3, subdivision gadget), arXiv:quant-ph/0504050. -/
theorem abs_groundEnergy_gadget_sub_le_of_threshold (Helse : Matrix W W ℂ)
    (A B : Fin M → Matrix W W ℂ) (c s κ Δ : Fin M → ℝ) (hHe : Helse.IsHermitian)
    (hA : ∀ j, (A j).IsHermitian) (hB : ∀ j, (B j).IsHermitian) (hAA : ∀ j, A j * A j = 1)
    (hBB : ∀ j, B j * B j = 1) (hAB : ∀ j, A j * B j = B j * A j) (hs2 : ∀ j, s j ^ 2 = 1)
    (hs : ∀ j, s j * |c j| = c j) (hκ : ∀ j, 2 * κ j ^ 2 = |c j| * Δ j) {Δ₀ ρ h ε : ℝ}
    (hε : 0 < ε) (hρ : 0 ≤ ρ) (hΔ : ∀ j, Δ₀ ≤ Δ j) (hΔρ : ∀ j, Δ j ≤ ρ * Δ₀)
    (hh : ‖Helse‖ ≤ h) (hT : threshold M ρ (∑ j, |c j|) h ε ≤ Δ₀) {lamG lam : ℝ}
    (hG : IsLeast {r | ∃ x, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (gadgetHamiltonian Helse A B s κ Δ *ᵥ x)).re = r} lamG)
    (hT' : IsLeast {r | ∃ x : W → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (targetHamiltonian Helse A B c *ᵥ x)).re = r} lam) :
    |lamG - (lam - ∑ j, |c j|)| ≤ ε := by
  set C := ∑ j, |c j| with hCdef
  set K := ∑ j, |κ j| with hKdef
  set r := h + 2 * C + ε with hrdef
  set Q := 9 * C * r + 12 * C * h + 3 * h ^ 2 + 768 * M ^ 2 * ρ ^ 2 * C ^ 2 with hQdef
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hh0 : 0 ≤ h := (norm_nonneg _).trans hh
  have hr0 : 0 < r := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hT1 : 0 ≤ 128 * M * ρ * C := by positivity
  have hT2 : 0 ≤ Q / ε := by positivity
  have hthr : threshold M ρ C h ε = 4 * r + 8 * h + 128 * M * ρ * C + Q / ε := rfl
  rw [hthr] at hT
  have hΔ₀ : 0 < Δ₀ := by linarith
  have hQ : Q ≤ ε * Δ₀ := by
    have : Q / ε ≤ Δ₀ := by linarith
    rwa [div_le_iff₀ hε, mul_comm] at this
  -- the sum of the mediator couplings
  have hK2 : K ^ 2 ≤ M * ρ * Δ₀ * C / 2 := by
    have h1 : K ^ 2 ≤ (M : ℝ) * ∑ j, |κ j| ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin M => |κ j|)
      simpa [hKdef] using this
    have h2 : ∑ j, |κ j| ^ 2 ≤ ρ * Δ₀ * C / 2 := by
      rw [hCdef, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [sq_abs]
      nlinarith [hκ j, hΔρ j, abs_nonneg (c j), mul_le_mul_of_nonneg_left (hΔρ j)
        (abs_nonneg (c j))]
    calc K ^ 2 ≤ (M : ℝ) * ∑ j, |κ j| ^ 2 := h1
      _ ≤ M * (ρ * Δ₀ * C / 2) := mul_le_mul_of_nonneg_left h2 hM0
      _ = M * ρ * Δ₀ * C / 2 := by ring
  have hK16 : 16 * K ≤ Δ₀ := by
    have : (16 * K) ^ 2 ≤ Δ₀ ^ 2 := by nlinarith
    nlinarith
  have hv : 4 * (h + 2 * K) ≤ Δ₀ := by linarith
  -- the fourth-power term
  have hv2 : (h + 2 * K) ^ 2 ≤ 2 * h ^ 2 + 4 * M * ρ * C * Δ₀ := by
    nlinarith [sq_nonneg (h - 2 * K)]
  have hv4 : (h + 2 * K) ^ 4 ≤ 8 * h ^ 4 + 32 * M ^ 2 * ρ ^ 2 * C ^ 2 * Δ₀ ^ 2 := by
    have h1 : (h + 2 * K) ^ 4 ≤ (2 * h ^ 2 + 4 * M * ρ * C * Δ₀) ^ 2 := by
      rw [show (h + 2 * K) ^ 4 = ((h + 2 * K) ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) hv2 2
    nlinarith [sq_nonneg (2 * h ^ 2 - 4 * M * ρ * C * Δ₀)]
  have hh4 : 32 * h ^ 4 ≤ h ^ 2 * Δ₀ ^ 2 / 2 := by
    have : 64 * h ^ 2 ≤ Δ₀ ^ 2 := by nlinarith
    nlinarith [sq_nonneg h]
  have hb : 4 * (h + 2 * K) ^ 4 / Δ₀ ^ 3 ≤ (h ^ 2 / 2 + 128 * M ^ 2 * ρ ^ 2 * C ^ 2) / Δ₀ := by
    rw [div_le_div_iff₀ (by positivity) hΔ₀]
    have : 4 * (h + 2 * K) ^ 4 ≤ (h ^ 2 / 2 + 128 * M ^ 2 * ρ ^ 2 * C ^ 2) * Δ₀ ^ 2 := by
      linarith
    calc 4 * (h + 2 * K) ^ 4 * Δ₀ ≤ (h ^ 2 / 2 + 128 * M ^ 2 * ρ ^ 2 * C ^ 2) * Δ₀ ^ 2 * Δ₀ :=
          mul_le_mul_of_nonneg_right this hΔ₀.le
      _ = _ := by ring
  have herr : 3 * C * r / Δ₀ + 4 * C * h / Δ₀ + 4 * (h + 2 * K) ^ 4 / Δ₀ ^ 3 ≤ ε := by
    have e : 3 * C * r / Δ₀ + 4 * C * h / Δ₀ + (h ^ 2 / 2 + 128 * M ^ 2 * ρ ^ 2 * C ^ 2) / Δ₀ =
        (3 * C * r + 4 * C * h + h ^ 2 / 2 + 128 * M ^ 2 * ρ ^ 2 * C ^ 2) / Δ₀ := by ring
    have h1 : (3 * C * r + 4 * C * h + h ^ 2 / 2 + 128 * M ^ 2 * ρ ^ 2 * C ^ 2) / Δ₀ ≤ ε := by
      rw [div_le_iff₀ hΔ₀]
      have hQ' := hQ
      rw [hQdef] at hQ'
      have := sq_nonneg h
      have := mul_nonneg hC hr0.le
      have := mul_nonneg hC hh0
      have : (0 : ℝ) ≤ M ^ 2 * ρ ^ 2 * C ^ 2 := by positivity
      linarith
    linarith
  exact abs_groundEnergy_gadget_sub_le Helse A B c s κ Δ hHe hA hB hAA hBB hAB hs2 hs hκ hΔ₀
    hΔ hh hε.le (by linarith) hv herr hG hT'

end Gadget

/-! ## Rational parameters -/

section Rational

/-- **Lower rational square root.** For a rational $q = a / b$ in lowest terms, the rational
number $\lfloor \sqrt{|a| b} \rfloor / b$. For $q \ge 0$ its square lies in $[q/4, q]$. -/
def sqrtLowerRat (q : ℚ) : ℚ := (Nat.sqrt (q.num.natAbs * q.den) : ℚ) / q.den

/-- **The lower square root is nonnegative.** -/
theorem sqrtLowerRat_nonneg (q : ℚ) : 0 ≤ sqrtLowerRat q := by
  unfold sqrtLowerRat; positivity

private lemma eq_natAbs_div_den {q : ℚ} (hq : 0 ≤ q) : q = (q.num.natAbs : ℚ) / q.den := by
  have h : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg (Rat.num_nonneg.2 hq))
    simpa using this
  rw [h, Rat.num_div_den]

/-- **The lower square root squares to at most $q$.** -/
theorem sq_sqrtLowerRat_le {q : ℚ} (hq : 0 ≤ q) : sqrtLowerRat q ^ 2 ≤ q := by
  have hb : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hs : ((Nat.sqrt (q.num.natAbs * q.den) : ℕ) : ℚ) ^ 2 ≤ (q.num.natAbs : ℚ) * q.den := by
    exact_mod_cast Nat.sqrt_le' (q.num.natAbs * q.den)
  conv_rhs => rw [eq_natAbs_div_den hq]
  rw [sqrtLowerRat, div_pow, div_le_div_iff₀ (by positivity) hb]
  nlinarith

/-- **The lower square root squares to at least $q/4$.** -/
theorem le_four_mul_sq_sqrtLowerRat {q : ℚ} (hq : 0 ≤ q) : q ≤ 4 * sqrtLowerRat q ^ 2 := by
  have hb : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  set a := q.num.natAbs
  set n := a * q.den
  set k := Nat.sqrt n
  by_cases ha : a = 0
  · have ha' : q.num.natAbs = 0 := ha
    have : q = 0 := by rw [eq_natAbs_div_den hq, ha']; simp
    rw [this]; positivity
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero ha q.den_pos.ne')
  have hlt : n < (k + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hk : 1 ≤ k := by
    by_contra h
    have : k = 0 := by omega
    rw [this] at hlt; omega
  have hnk : n ≤ 4 * k ^ 2 := by nlinarith
  have hnk' : (a : ℚ) * q.den ≤ 4 * (k : ℚ) ^ 2 := by exact_mod_cast hnk
  conv_lhs => rw [eq_natAbs_div_den hq]
  rw [sqrtLowerRat, div_pow, mul_div_assoc', div_le_div_iff₀ hb (by positivity)]
  nlinarith

/-- **Sign of a rational coefficient.** $1$ if $c \ge 0$ and $-1$ otherwise. -/
def ratSign (c : ℚ) : ℚ := if 0 ≤ c then 1 else -1

/-- **Rational mediator coupling.** For a coefficient $c$ and a parameter $t$, the coupling
$\kappa = \lfloor\sqrt{|c|}\rfloor_{\mathbb{Q}}\, t$, with the lower rational square root. -/
def ratCoupling (c t : ℚ) : ℚ := sqrtLowerRat |c| * t

/-- **Rational mediator penalty.** For a coefficient $c$ and a parameter $t$, the penalty
$\Delta = 2 \kappa^2 / |c|$, and $\Delta = t^2$ when $c = 0$. -/
def ratPenalty (c t : ℚ) : ℚ := if c = 0 then t ^ 2 else 2 * ratCoupling c t ^ 2 / |c|

/-- **The sign squares to one.** -/
theorem ratSign_sq (c : ℚ) : ratSign c ^ 2 = 1 := by
  unfold ratSign; split_ifs <;> norm_num

/-- **Sign times absolute value.** $s(c)\, |c| = c$. -/
theorem ratSign_mul_abs (c : ℚ) : ratSign c * |c| = c := by
  unfold ratSign
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]; ring

/-- **Gadget relation for the rational parameters.** $2 \kappa^2 = |c| \Delta$. -/
theorem two_mul_ratCoupling_sq (c t : ℚ) : 2 * ratCoupling c t ^ 2 = |c| * ratPenalty c t := by
  unfold ratPenalty
  split_ifs with h
  · subst h; simp [ratCoupling, sqrtLowerRat]
  · rw [mul_div_cancel₀ _ (abs_ne_zero.2 h)]

/-- **The rational penalty is within a factor four of $t^2/2$.** For $t > 0$,
$t^2/2 \le \Delta \le 2 t^2$. -/
theorem ratPenalty_mem (c : ℚ) {t : ℚ} (ht : 0 < t) :
    t ^ 2 / 2 ≤ ratPenalty c t ∧ ratPenalty c t ≤ 4 * (t ^ 2 / 2) := by
  unfold ratPenalty
  split_ifs with h
  · constructor <;> nlinarith [sq_nonneg t]
  · have hc : 0 < |c| := abs_pos.2 h
    have h1 := sq_sqrtLowerRat_le (abs_nonneg c)
    have h2 := le_four_mul_sq_sqrtLowerRat (abs_nonneg c)
    have ht2 : 0 < t ^ 2 := by positivity
    unfold ratCoupling
    rw [mul_pow]
    constructor
    · rw [le_div_iff₀ hc]; nlinarith
    · rw [div_le_iff₀ hc]; nlinarith

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Subdivision gadget with rational coefficients.** Let $H_{\mathrm{else}}$, $A_j$, $B_j$ be
Hermitian with $A_j^2 = B_j^2 = 1$ and $A_j B_j = B_j A_j$, let $c_j$ be rationals and
$t > 0$ a rational parameter. Take $s_j = \pm 1$ the sign of $c_j$,
$\kappa_j = \lfloor\sqrt{|c_j|}\rfloor_{\mathbb{Q}}\, t$ and $\Delta_j = 2 \kappa_j^2 / |c_j|$
($\Delta_j = t^2$ when $c_j = 0$), all rational. If $\|H_{\mathrm{else}}\| \le h$,
$\varepsilon > 0$ and $t^2 / 2$ is at least the threshold for $M$, $\rho = 4$,
$C = \sum_j |c_j|$, $h$ and $\varepsilon$, then the ground energies of the gadget Hamiltonian and
of $H_{\mathrm{else}} + \sum_j c_j A_j B_j$ satisfy $|\lambda_{\mathrm{gad}} - (\lambda - C)| \le
\varepsilon$.

Source: R. Oliveira and B. M. Terhal, *The complexity of quantum spin systems on a two-dimensional
square lattice* (Section 3, subdivision gadget), arXiv:quant-ph/0504050. -/
theorem abs_groundEnergy_ratGadget_sub_le (Helse : Matrix W W ℂ) (A B : Fin M → Matrix W W ℂ)
    (c : Fin M → ℚ) {t : ℚ} (ht : 0 < t) (hHe : Helse.IsHermitian)
    (hA : ∀ j, (A j).IsHermitian) (hB : ∀ j, (B j).IsHermitian) (hAA : ∀ j, A j * A j = 1)
    (hBB : ∀ j, B j * B j = 1) (hAB : ∀ j, A j * B j = B j * A j) {h ε : ℝ} (hε : 0 < ε)
    (hh : ‖Helse‖ ≤ h) (hT : threshold M 4 (∑ j, |(c j : ℝ)|) h ε ≤ (t : ℝ) ^ 2 / 2)
    {lamG lam : ℝ}
    (hG : IsLeast {r | ∃ x, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (gadgetHamiltonian Helse A B (fun j => (ratSign (c j) : ℝ))
        (fun j => (ratCoupling (c j) t : ℝ)) (fun j => (ratPenalty (c j) t : ℝ)) *ᵥ x)).re = r}
      lamG)
    (hT' : IsLeast {r | ∃ x : W → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (targetHamiltonian Helse A B (fun j => (c j : ℝ)) *ᵥ x)).re = r} lam) :
    |lamG - (lam - ∑ j, |(c j : ℝ)|)| ≤ ε := by
  refine abs_groundEnergy_gadget_sub_le_of_threshold Helse A B (fun j => (c j : ℝ))
    (fun j => (ratSign (c j) : ℝ)) (fun j => (ratCoupling (c j) t : ℝ))
    (fun j => (ratPenalty (c j) t : ℝ)) hHe hA hB hAA hBB hAB (fun j => ?_) (fun j => ?_)
    (fun j => ?_) (Δ₀ := (t : ℝ) ^ 2 / 2) hε (by norm_num) (fun j => ?_) (fun j => ?_) hh hT hG
    hT'
  · exact_mod_cast ratSign_sq (c j)
  · rw [← Rat.cast_abs]; exact_mod_cast ratSign_mul_abs (c j)
  · rw [← Rat.cast_abs]; exact_mod_cast two_mul_ratCoupling_sq (c j) t
  · exact_mod_cast (ratPenalty_mem (c j) ht).1
  · exact_mod_cast (ratPenalty_mem (c j) ht).2

end Rational

/-! ## Locality bookkeeping -/

section Locality

variable {Q : Type*}

/-- **Operator acting on a set of qubits.** An operator $O$ on the qubits indexed by $Q$, with
basis $|x\rangle$ for $x : Q \to \mathbb{Z}/2$, acts on $S \subseteq Q$ when it has the form
$O_S \otimes 1$: its entry $\langle x | O | y\rangle$ vanishes when $x$ and $y$ differ outside
$S$, and is unchanged when the same string supported outside $S$ is added to $x$ and $y$. -/
def ActsOn (S : Set Q) (O : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) : Prop :=
  (∀ x y, (∃ q ∉ S, x q ≠ y q) → O x y = 0) ∧
    ∀ x y d : Q → ZMod 2, (∀ q ∈ S, d q = 0) → O (x + d) (y + d) = O x y

/-- **Enlarging the support.** An operator acting on $S$ acts on every superset of $S$. -/
theorem ActsOn.mono {S S' : Set Q} {O : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ} (h : ActsOn S O)
    (hS : S ⊆ S') : ActsOn S' O :=
  ⟨fun x y ⟨q, hq, hxy⟩ => h.1 x y ⟨q, fun hq' => hq (hS hq'), hxy⟩,
    fun x y d hd => h.2 x y d fun q hq => hd q (hS hq)⟩

/-- **Sums of local operators.** Two operators acting on $S$ have a sum acting on $S$. -/
theorem ActsOn.add {S : Set Q} {O O' : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ} (h : ActsOn S O)
    (h' : ActsOn S O') : ActsOn S (O + O') :=
  ⟨fun x y hxy => by simp [h.1 x y hxy, h'.1 x y hxy],
    fun x y d hd => by simp [h.2 x y d hd, h'.2 x y d hd]⟩

/-- **Scalar multiples of local operators.** -/
theorem ActsOn.smul {S : Set Q} {O : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ} (h : ActsOn S O)
    (a : ℂ) : ActsOn S (a • O) :=
  ⟨fun x y hxy => by simp [h.1 x y hxy], fun x y d hd => by simp [h.2 x y d hd]⟩

/-- **The identity acts on no qubit.** -/
theorem actsOn_one [Fintype Q] :
    ActsOn (∅ : Set Q) (1 : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) := by
  refine ⟨fun x y ⟨q, _, hq⟩ => ?_, fun x y d _ => ?_⟩
  · rw [Matrix.one_apply_ne]; intro h; exact hq (by rw [h])
  · simp only [Matrix.one_apply, add_left_inj]

/-- **The mediator flip acts on its mediator.** -/
theorem actsOn_mediatorX (j : Fin M) : ActsOn {j} (mediatorX j) := by
  refine ⟨fun x y ⟨q, hq, hxy⟩ => ?_, fun x y d _ => ?_⟩
  · simp only [mediatorX]
    rw [ite_eq_right_iff]
    intro h
    exact absurd (by rw [h]; simp [show q ≠ j from hq]) hxy.symm
  · simp only [mediatorX, add_right_comm x d, add_left_inj]

/-- **The mediator occupation acts on its mediator.** -/
theorem actsOn_mediatorNumber (j : Fin M) : ActsOn {j} (mediatorNumber j) := by
  refine ⟨fun x y ⟨q, _, hxy⟩ => ?_, fun x y d hd => ?_⟩
  · rw [mediatorNumber, diagonal_apply_ne]; intro h; exact hxy (by rw [h])
  · have hdj : d j = 0 := hd j rfl
    by_cases hxy : x = y
    · subst hxy; simp [mediatorNumber, hdj]
    · have : x + d ≠ y + d := fun h => hxy (add_right_cancel h)
      rw [mediatorNumber, diagonal_apply_ne _ this, diagonal_apply_ne _ hxy]

/-- **Operator on the combined register.** An operator on
$(\mathbb{C}^2)^{\otimes Q} \otimes (\mathbb{C}^2)^{\otimes M}$, read as an operator on the
qubits indexed by $Q \sqcup \{0, \dots, M - 1\}$. -/
def onRegister
    (O : Matrix ((Q → ZMod 2) × (Fin M → ZMod 2)) ((Q → ZMod 2) × (Fin M → ZMod 2)) ℂ) :
    Matrix (Q ⊕ Fin M → ZMod 2) (Q ⊕ Fin M → ZMod 2) ℂ :=
  O.submatrix (Equiv.sumArrowEquivProdArrow Q (Fin M) (ZMod 2))
    (Equiv.sumArrowEquivProdArrow Q (Fin M) (ZMod 2))

/-- **Locality of a Kronecker product.** If $Y$ acts on $S \subseteq Q$ and $Z$ acts on
$T \subseteq \{0, \dots, M - 1\}$, then $Y \otimes Z$ acts on $S \sqcup T$ in the combined
register. -/
theorem actsOn_onRegister_kronecker {S : Set Q} {T : Set (Fin M)}
    {Y : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ} {Z : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ}
    (hY : ActsOn S Y) (hZ : ActsOn T Z) :
    ActsOn (Sum.inl '' S ∪ Sum.inr '' T) (onRegister (Y ⊗ₖ Z)) := by
  refine ⟨fun x y ⟨q, hq, hxy⟩ => ?_, fun x y d hd => ?_⟩
  · simp only [onRegister, submatrix_apply, kroneckerMap_apply]
    rcases q with a | b
    · have ha : a ∉ S := fun ha => hq (Or.inl ⟨a, ha, rfl⟩)
      rw [hY.1 _ _ ⟨a, ha, hxy⟩, zero_mul]
    · have hb : b ∉ T := fun hb => hq (Or.inr ⟨b, hb, rfl⟩)
      rw [hZ.1 _ _ ⟨b, hb, hxy⟩, mul_zero]
  · simp only [onRegister, submatrix_apply, kroneckerMap_apply]
    have h1 := hY.2 (x ∘ Sum.inl) (y ∘ Sum.inl) (d ∘ Sum.inl)
      fun a ha => hd _ (Or.inl ⟨a, ha, rfl⟩)
    have h2 := hZ.2 (x ∘ Sum.inr) (y ∘ Sum.inr) (d ∘ Sum.inr)
      fun b hb => hd _ (Or.inr ⟨b, hb, rfl⟩)
    exact congrArg₂ (· * ·) h1 h2

variable [Fintype Q]

/-- **The gadget as a sum of local terms.** The subdivision gadget Hamiltonian equals
$$H_{\mathrm{else}} \otimes 1 + \sum_j \Bigl(\Delta_j\, 1 \otimes |1\rangle\langle 1|_{w_j}
  + \kappa_j\, A_j \otimes X_{w_j} - \kappa_j s_j\, B_j \otimes X_{w_j}\Bigr).$$ -/
theorem gadgetHamiltonian_eq_sum (Helse : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ)
    (A B : Fin M → Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) (s κ Δ : Fin M → ℝ) :
    gadgetHamiltonian Helse A B s κ Δ =
      Helse ⊗ₖ (1 : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ) +
        ∑ j, ((Δ j : ℂ) • ((1 : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) ⊗ₖ mediatorNumber j) +
          (κ j : ℂ) • (A j ⊗ₖ mediatorX j) - ((κ j : ℂ) * s j) • (B j ⊗ₖ mediatorX j)) := by
  rw [gadgetHamiltonian]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (A j - (s j : ℂ) • B j) ⊗ₖ mediatorX j =
      A j ⊗ₖ mediatorX j - (s j : ℂ) • (B j ⊗ₖ mediatorX j) := by
    rw [← smul_kronecker]
    ext p q
    simp [kroneckerMap_apply, sub_mul]
  rw [e, smul_sub, smul_smul, add_sub_assoc]

/-- **Locality of the gadget terms.** If $H_{\mathrm{else}}$ acts on $S$, $A_j$ on $S_A$ and
$B_j$ on $S_B$, then in the combined register $H_{\mathrm{else}} \otimes 1$ acts on $S$,
$1 \otimes |1\rangle\langle 1|_{w_j}$ on $\{w_j\}$, $A_j \otimes X_{w_j}$ on
$S_A \cup \{w_j\}$ and $B_j \otimes X_{w_j}$ on $S_B \cup \{w_j\}$. The energy shift of the
gadget is the constant $-\sum_j |c_j|$, acting on no qubit. -/
theorem actsOn_gadget_terms {S SA SB : Set Q} {Helse : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    {A' B' : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ} (hH : ActsOn S Helse) (hA : ActsOn SA A')
    (hB : ActsOn SB B') (j : Fin M) :
    ActsOn (Sum.inl '' S)
        (onRegister (Helse ⊗ₖ (1 : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ))) ∧
      ActsOn {Sum.inr j}
        (onRegister ((1 : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) ⊗ₖ mediatorNumber j)) ∧
      ActsOn (Sum.inl '' SA ∪ {Sum.inr j}) (onRegister (A' ⊗ₖ mediatorX j)) ∧
      ActsOn (Sum.inl '' SB ∪ {Sum.inr j}) (onRegister (B' ⊗ₖ mediatorX j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (actsOn_onRegister_kronecker hH actsOn_one).mono (by simp)
  · exact (actsOn_onRegister_kronecker actsOn_one (actsOn_mediatorNumber j)).mono (by simp)
  · exact (actsOn_onRegister_kronecker hA (actsOn_mediatorX j)).mono (by simp)
  · exact (actsOn_onRegister_kronecker hB (actsOn_mediatorX j)).mono (by simp)

end Locality

end SubdivisionGadget

end Cslib.Complexity.Classes.QMA
