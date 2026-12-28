/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.Completeness
import CSLibExt.Computability.Complexity.QMA.AcceptanceOperator

/-!
# The legal clock subspace of the Feynman–Kitaev Hamiltonian

On $N$ system qubits followed by $T$ clock qubits, a vector $\varphi$ splits into its *legal part*
$\varphi_L = \sum_{t = 0}^{T} \varphi_t \otimes |t\rangle$, where $\varphi_t$ is the slice of
$\varphi$ at the unary clock index of time $t$ (`clockSlice`, `legalVec`), and the *illegal part*
$\varphi - \varphi_L$, supported on the basis indices whose clock is not unary. Each part of the
Feynman–Kitaev Hamiltonian maps legal vectors to legal vectors, so its energy splits as the sum of
the energies of the two parts (`star_dotProduct_mulVec_eq_legal_add_illegal`).

* On the illegal part the clock Hamiltonian alone is at least $1$
  (`clockHamiltonian_energy_ge_of_illegal`).
* On a legal vector written in the history frame,
  $\varphi_L = \sum_t (U_t \cdots U_1 y_t) \otimes |t\rangle$, the propagation energy is
  $\frac12 \sum_{t < T} \|y_{t+1} - y_t\|^2$ (`propHamiltonian_energy_historyVec`), the output
  energy is $\langle U y_T, (I - \Pi) U y_T\rangle$ (`outputHamiltonian_energy_legalVec`), the
  input energy only sees $y_0$ (`inputTerm_energy_legalVec`), and the clock Hamiltonian
  annihilates it (`clockHamiltonian_mulVec_legalVec`).

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4; J. Kempe, A. Y. Kitaev and O. Regev, The complexity of the
local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097 (arXiv:quant-ph/0406180),
Section 2; D. Aharonov and T. Naveh, Quantum NP - a survey, arXiv:quant-ph/0210077, Section 4.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.FeynmanKitaev

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder
open Matrix
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates Cslib.Complexity.Classes.QMA

/-! ## Vector identities -/

-- Two-point sums over the times `0, …, T`.
private theorem lsp_sum_ite_two {T : ℕ} {α : Type*} [AddCommMonoid α] (u v : Fin (T + 1))
    (huv : u ≠ v) (F G : Fin (T + 1) → α) :
    ∑ s : Fin (T + 1), (if (s : ℕ) = u then F s else if (s : ℕ) = v then G s else 0) =
      F u + G v := by
  have h : ∀ s : Fin (T + 1),
      (if (s : ℕ) = u then F s else if (s : ℕ) = v then G s else 0) =
        (if s = u then F s else 0) + (if s = v then G s else 0) := by
    intro s
    by_cases h1 : s = u
    · subst h1
      simp [huv]
    · by_cases h2 : s = v
      · subst h2
        simp [h1, Fin.val_inj]
      · simp [h1, h2, Fin.val_inj]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Unitaries preserve the pairing.** For a unitary $U$, $\langle U u, U v\rangle =
\langle u, v\rangle$. -/
theorem star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (u v : n → ℂ) :
    star (U *ᵥ u) ⬝ᵥ (U *ᵥ v) = star u ⬝ᵥ v := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]

/-! ## Legal vectors -/

section Legal

variable {N T : ℕ}

/-- **Legal vector.** For vectors $f_0, \dots, f_T$ on $N$ system qubits, the vector
$\sum_{t = 0}^{T} f_t \otimes |t\rangle$ on $N$ system qubits followed by $T$ clock qubits, where
$|t\rangle$ is the unary clock state at time $t$. -/
noncomputable def legalVec (f : Fin (T + 1) → Fin (2 ^ N) → ℂ) : Fin (2 ^ (N + T)) → ℂ :=
  ∑ t : Fin (T + 1), tensorProd (f t) (clockState T t)

/-- **Pairing a legal vector with a product state.** $\langle \sum_t f_t \otimes |t\rangle,
v \otimes |s\rangle\rangle = \langle f_s, v\rangle$. -/
theorem star_legalVec_dotProduct_tensorProd (f : Fin (T + 1) → Fin (2 ^ N) → ℂ)
    (v : Fin (2 ^ N) → ℂ) (s : Fin (T + 1)) :
    star (legalVec f) ⬝ᵥ tensorProd v (clockState T s) = star (f s) ⬝ᵥ v := by
  have hs : (s : ℕ) ≤ T := Nat.lt_succ_iff.mp s.isLt
  rw [legalVec, star_sum, sum_dotProduct, Finset.sum_eq_single s]
  · rw [tensorProd_star_dotProduct, clockState_dotProduct hs, ite_eq_left rfl, mul_one]
  · intro t _ hts
    rw [tensorProd_star_dotProduct, clockState_dotProduct hs,
      ite_eq_right (fun h => hts (Fin.ext h)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ s) h

/-- **Pairing of legal vectors.** $\langle \sum_t f_t \otimes |t\rangle,
\sum_t g_t \otimes |t\rangle\rangle = \sum_t \langle f_t, g_t\rangle$. -/
theorem star_legalVec_dotProduct_legalVec (f g : Fin (T + 1) → Fin (2 ^ N) → ℂ) :
    star (legalVec f) ⬝ᵥ legalVec g = ∑ t, star (f t) ⬝ᵥ g t := by
  rw [show legalVec g = ∑ t, tensorProd (g t) (clockState T t) from rfl, dotProduct_sum]
  exact Finset.sum_congr rfl fun t _ => star_legalVec_dotProduct_tensorProd f (g t) t

/-- **Legal vectors are supported on legal indices.** -/
theorem legalVec_apply_eq_zero (f : Fin (T + 1) → Fin (2 ^ N) → ℂ) {s : Fin (2 ^ (N + T))}
    (hs : ¬ IsLegalClock N T s) : legalVec f s = 0 := by
  obtain ⟨⟨p, q⟩, rfl⟩ := (qubitSplit N T).surjective s
  rw [isLegalClock_qubitSplit] at hs
  rw [legalVec, Finset.sum_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [tensorProd_qubitSplit]
  simp only [clockState]
  rw [ite_eq_right fun hq => hs ⟨t, Nat.lt_succ_iff.mp t.isLt, hq⟩, mul_zero]

/-- **Clock slice.** For a vector $\varphi$ on $N$ system qubits followed by $T$ clock qubits and a
time $t \le T$, the vector on the system qubits whose entry at $p$ is the entry of $\varphi$ at the
system index $p$ and the unary clock index $2^t - 1$. -/
def clockSlice (φ : Fin (2 ^ (N + T)) → ℂ) (t : Fin (T + 1)) : Fin (2 ^ N) → ℂ :=
  fun p => φ (qubitSplit N T
    (p, ⟨2 ^ t.val - 1, two_pow_sub_one_lt_two_pow (Nat.lt_succ_iff.mp t.isLt)⟩))

open Classical in
/-- **The legal part.** The legal vector of the clock slices of $\varphi$ agrees with $\varphi$ at
the legal indices and vanishes elsewhere. -/
theorem legalVec_clockSlice_apply (φ : Fin (2 ^ (N + T)) → ℂ) (s : Fin (2 ^ (N + T))) :
    legalVec (clockSlice φ) s = if IsLegalClock N T s then φ s else 0 := by
  split_ifs with hs
  · obtain ⟨⟨p, q⟩, rfl⟩ := (qubitSplit N T).surjective s
    obtain ⟨t0, ht0, hq⟩ := (isLegalClock_qubitSplit p q).mp hs
    rw [legalVec, Finset.sum_apply, Finset.sum_eq_single ⟨t0, Nat.lt_succ_of_le ht0⟩]
    · rw [tensorProd_qubitSplit]
      simp only [clockState, clockSlice]
      rw [ite_eq_left hq, mul_one]
      have hqq : (⟨2 ^ t0 - 1, two_pow_sub_one_lt_two_pow ht0⟩ : Fin (2 ^ T)) = q :=
        Fin.ext hq.symm
      rw [← hqq]
    · intro t _ ht
      rw [tensorProd_qubitSplit]
      simp only [clockState]
      have hne : ¬ q.val = 2 ^ t.val - 1 := by
        intro hq'
        apply ht
        ext
        have h1 := Nat.one_le_two_pow (n := t.val)
        have h2 := Nat.one_le_two_pow (n := t0)
        exact Nat.pow_right_injective le_rfl (show 2 ^ t.val = 2 ^ t0 by omega)
      rw [ite_eq_right hne, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · exact legalVec_apply_eq_zero _ hs

end Legal

/-! ## Splitting the energy into legal and illegal parts -/

section Split

variable {N T : ℕ}

/-- **Preserving the legal subspace.** A matrix on $N$ system qubits followed by $T$ clock qubits
preserves the legal subspace when it maps every vector vanishing at the non-legal indices to a
vector vanishing at the non-legal indices. -/
def PreservesLegal (N T : ℕ) (H : Matrix (Fin (2 ^ (N + T))) (Fin (2 ^ (N + T))) ℂ) : Prop :=
  ∀ v : Fin (2 ^ (N + T)) → ℂ, (∀ s, ¬ IsLegalClock N T s → v s = 0) →
    ∀ s, ¬ IsLegalClock N T s → (H *ᵥ v) s = 0

theorem PreservesLegal.add {H K : Matrix (Fin (2 ^ (N + T))) (Fin (2 ^ (N + T))) ℂ}
    (hH : PreservesLegal N T H) (hK : PreservesLegal N T K) : PreservesLegal N T (H + K) := by
  intro v hv s hs
  rw [add_mulVec, Pi.add_apply, hH v hv s hs, hK v hv s hs, add_zero]

theorem preservesLegal_sum {ι : Type*} (S : Finset ι)
    (H : ι → Matrix (Fin (2 ^ (N + T))) (Fin (2 ^ (N + T))) ℂ)
    (h : ∀ i ∈ S, PreservesLegal N T (H i)) : PreservesLegal N T (∑ i ∈ S, H i) := by
  intro v hv s hs
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi v hv s hs

theorem preservesLegal_diagonal (d : Fin (2 ^ (N + T)) → ℂ) :
    PreservesLegal N T (diagonal d) := by
  intro v hv s hs
  rw [mulVec_diagonal, hv s hs, mul_zero]

private theorem lsp_embedLocal_localKron_diag {k l : ℕ} (addr : Fin (k + l) → ℕ)
    (p : Fin k → ZMod 2) (q : Fin l → ZMod 2) :
    ∃ d, embedLocal (N + T) addr (localKron (localOuter p p) (localOuter q q)) = diagonal d :=
  ⟨_, by rw [localOuter_self_eq_diagonal, localOuter_self_eq_diagonal, localKron,
    Matrix.diagonal_kronecker_diagonal, Matrix.submatrix_diagonal_equiv, embedLocal_diagonal]⟩

theorem inputTerm_preservesLegal (q : ℕ) (b : Bool) : PreservesLegal N T (inputTerm N T q b) := by
  obtain ⟨d, hd⟩ := lsp_embedLocal_localKron_diag (N := N) (T := T) (prodAddr N ![q] ![0])
    ![if b then 0 else 1] ![0]
  unfold inputTerm
  rw [hd]
  exact preservesLegal_diagonal d

theorem outputTerm_preservesLegal : PreservesLegal N T (outputTerm N T) := by
  obtain ⟨d, hd⟩ := lsp_embedLocal_localKron_diag (N := N) (T := T) (prodAddr N ![0] ![T - 1])
    ![0] ![1]
  unfold outputTerm
  rw [hd]
  exact preservesLegal_diagonal d

theorem clockHamiltonian_preservesLegal : PreservesLegal N T (clockHamiltonian N T) := by
  rw [clockHamiltonian_eq_diagonal]
  exact preservesLegal_diagonal _

/-- **The Feynman–Kitaev Hamiltonian preserves the legal subspace** for gates well-formed on the
system qubits. -/
theorem fkHamiltonian_preservesLegal {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) :
    PreservesLegal (x.length + m + a) gs.length (fkHamiltonian x m a gs) := by
  unfold fkHamiltonian inputHamiltonian outputHamiltonian
  refine (((PreservesLegal.add ?_ ?_).add outputTerm_preservesLegal).add
    clockHamiltonian_preservesLegal).add fun v hv => propHamiltonian_mulVec_legal hgs hv
  · exact preservesLegal_sum _ _ fun q _ => inputTerm_preservesLegal _ _
  · exact preservesLegal_sum _ _ fun j _ => inputTerm_preservesLegal _ _

-- Vectors with complementary supports are orthogonal.
private theorem lsp_dotProduct_eq_zero {u w : Fin (2 ^ (N + T)) → ℂ}
    (hu : ∀ s, ¬ IsLegalClock N T s → u s = 0) (hw : ∀ s, IsLegalClock N T s → w s = 0) :
    star u ⬝ᵥ w = 0 ∧ star w ⬝ᵥ u = 0 := by
  constructor
  · simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : IsLegalClock N T s
    · rw [hw s hs, mul_zero]
    · rw [hu s hs, star_zero, zero_mul]
  · simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : IsLegalClock N T s
    · rw [hw s hs, star_zero, zero_mul]
    · rw [hu s hs, mul_zero]

/-- **The illegal part vanishes at the legal indices.** -/
theorem sub_legalVec_clockSlice_apply_eq_zero (φ : Fin (2 ^ (N + T)) → ℂ)
    {s : Fin (2 ^ (N + T))} (hs : IsLegalClock N T s) :
    (φ - legalVec (clockSlice φ)) s = 0 := by
  classical
  rw [Pi.sub_apply, legalVec_clockSlice_apply, ite_eq_left hs, sub_self]

/-- **Squared norm splits into legal and illegal parts.** -/
theorem star_dotProduct_self_eq_legal_add_illegal (φ : Fin (2 ^ (N + T)) → ℂ) :
    star φ ⬝ᵥ φ = star (legalVec (clockSlice φ)) ⬝ᵥ legalVec (clockSlice φ) +
      star (φ - legalVec (clockSlice φ)) ⬝ᵥ (φ - legalVec (clockSlice φ)) := by
  set L := legalVec (clockSlice φ) with hLdef
  have hL : ∀ s, ¬ IsLegalClock N T s → L s = 0 := fun s hs => legalVec_apply_eq_zero _ hs
  have hI : ∀ s, IsLegalClock N T s → (φ - L) s = 0 :=
    fun s hs => sub_legalVec_clockSlice_apply_eq_zero φ hs
  have hφ : φ = L + (φ - L) := by abel
  have h := lsp_dotProduct_eq_zero hL hI
  conv_lhs => rw [hφ]
  rw [star_add, dotProduct_add, add_dotProduct, add_dotProduct, h.1, h.2, add_zero, zero_add]

/-- **Energy splits into legal and illegal parts.** For a Hermitian matrix $H$ preserving the
legal subspace, $\langle \varphi, H \varphi\rangle = \langle \varphi_L, H \varphi_L\rangle +
\langle \varphi_I, H \varphi_I\rangle$, where $\varphi_L$ is the legal part of $\varphi$ and
$\varphi_I = \varphi - \varphi_L$ its illegal part. -/
theorem star_dotProduct_mulVec_eq_legal_add_illegal
    {H : Matrix (Fin (2 ^ (N + T))) (Fin (2 ^ (N + T))) ℂ} (hH : H.IsHermitian)
    (hP : PreservesLegal N T H) (φ : Fin (2 ^ (N + T)) → ℂ) :
    star φ ⬝ᵥ (H *ᵥ φ) =
      star (legalVec (clockSlice φ)) ⬝ᵥ (H *ᵥ legalVec (clockSlice φ)) +
        star (φ - legalVec (clockSlice φ)) ⬝ᵥ (H *ᵥ (φ - legalVec (clockSlice φ))) := by
  set L := legalVec (clockSlice φ) with hLdef
  have hL : ∀ s, ¬ IsLegalClock N T s → L s = 0 := fun s hs => legalVec_apply_eq_zero _ hs
  have hI : ∀ s, IsLegalClock N T s → (φ - L) s = 0 :=
    fun s hs => sub_legalVec_clockSlice_apply_eq_zero φ hs
  have hφ : φ = L + (φ - L) := by abel
  have h1 : star (φ - L) ⬝ᵥ (H *ᵥ L) = 0 := (lsp_dotProduct_eq_zero (hP L hL) hI).2
  have h2 : star L ⬝ᵥ (H *ᵥ (φ - L)) = 0 := by
    rw [dotProduct_mulVec, ← hH.eq, ← star_mulVec]
    exact (lsp_dotProduct_eq_zero (hP L hL) hI).1
  conv_lhs => rw [hφ]
  rw [mulVec_add, star_add, dotProduct_add, add_dotProduct, add_dotProduct, h1, h2, add_zero,
    zero_add]

/-- **The clock Hamiltonian is at least $1$ off the legal subspace.** For a vector $w$ vanishing
at every legal index, $\|w\|^2 \le \langle w, H_{\mathrm{clock}} w\rangle$. -/
theorem clockHamiltonian_energy_ge_of_illegal (w : Fin (2 ^ (N + T)) → ℂ)
    (hw : ∀ s, IsLegalClock N T s → w s = 0) :
    (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (clockHamiltonian N T *ᵥ w)).re := by
  classical
  have hcard : ∀ s : Fin (2 ^ (N + T)), ¬ IsLegalClock N T s →
      1 ≤ ((Finset.range (T - 1)).filter fun r =>
        qBit (N + r) s.val = 0 ∧ qBit (N + r + 1) s.val = 1).card := by
    intro s hs
    refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
    have hz : clockHamiltonian N T *ᵥ Pi.single s 1 = 0 := by
      rw [clockHamiltonian_eq_diagonal]
      funext u
      rw [mulVec_diagonal]
      by_cases hu : u = s
      · subst hu
        simp [h0]
      · simp [hu]
    have := (clockHamiltonian_mulVec_eq_zero_iff N T _).mp hz s hs
    simp at this
  rw [clockHamiltonian_eq_diagonal]
  simp only [dotProduct, Pi.star_apply, mulVec_diagonal, Complex.re_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hs : IsLegalClock N T s
  · simp [hw s hs]
  · have hz : star (w s) * w s = ((Complex.normSq (w s) : ℝ) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]
      rfl
    set c := ((Finset.range (T - 1)).filter fun r =>
        qBit (N + r) s.val = 0 ∧ qBit (N + r + 1) s.val = 1).card with hc
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hcard s hs
    have h2 : star (w s) * ((c : ℂ) * w s) = ((c * Complex.normSq (w s) : ℝ) : ℂ) := by
      rw [mul_left_comm, hz]
      push_cast
      ring
    rw [hz, h2, Complex.ofReal_re, Complex.ofReal_re]
    exact le_mul_of_one_le_left (Complex.normSq_nonneg _) hc1

end Split

/-! ## Action of the parts on legal vectors -/

section Action

variable {N T : ℕ}

private theorem lsp_mulVec_legalVec_single (M : Matrix (Fin (2 ^ (N + T))) (Fin (2 ^ (N + T))) ℂ)
    (S : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) (s0 : Fin (T + 1))
    (hM : ∀ (v : Fin (2 ^ N) → ℂ) (s : ℕ), s ≤ T →
      M *ᵥ tensorProd v (clockState T s) =
        tensorProd (S *ᵥ v) (if s = s0 then clockState T s0 else 0))
    (f : Fin (T + 1) → Fin (2 ^ N) → ℂ) :
    M *ᵥ legalVec f = tensorProd (S *ᵥ f s0) (clockState T s0) := by
  rw [legalVec, mulVec_sum, Finset.sum_eq_single s0]
  · rw [hM _ _ (Nat.lt_succ_iff.mp s0.isLt), ite_eq_left rfl]
  · intro t _ ht
    rw [hM _ _ (Nat.lt_succ_iff.mp t.isLt), ite_eq_right (fun h => ht (Fin.ext h)),
      tensorProd_zero_right]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Input energy of a legal vector.** For $q < N$, an input term pairs a legal vector
$\sum_t f_t \otimes |t\rangle$ only through $f_0$: the energy is $\langle f_0, P f_0\rangle$,
where $P$ is the projector onto the wrong value of qubit $q$. -/
theorem inputTerm_energy_legalVec {q : ℕ} (hq : q < N) (b : Bool)
    (f : Fin (T + 1) → Fin (2 ^ N) → ℂ) :
    star (legalVec f) ⬝ᵥ (inputTerm N T q b *ᵥ legalVec f) =
      star (f 0) ⬝ᵥ (embedLocal N ![q] (localOuter ![if b then 0 else 1] ![if b then 0 else 1]) *ᵥ
        f 0) := by
  rw [lsp_mulVec_legalVec_single _ _ 0 (fun v s hs => by
      rw [inputTerm_mulVec_tensorProd_clockState hq hs, Fin.val_zero]) f,
    star_legalVec_dotProduct_tensorProd]

/-- **Output energy of a legal vector.** For $N, T \ge 1$, the output term pairs a legal vector
$\sum_t f_t \otimes |t\rangle$ only through $f_T$: the energy is
$\langle f_T, (I - \Pi) f_T\rangle$, where $\Pi$ is the accepting projector. -/
theorem outputHamiltonian_energy_legalVec (hN : 1 ≤ N) (hT : 1 ≤ T)
    (f : Fin (T + 1) → Fin (2 ^ N) → ℂ) :
    star (legalVec f) ⬝ᵥ (outputHamiltonian N T *ᵥ legalVec f) =
      star (f (Fin.last T)) ⬝ᵥ ((1 - acceptProjector N) *ᵥ f (Fin.last T)) := by
  rw [outputHamiltonian, lsp_mulVec_legalVec_single _ _ (Fin.last T) (fun v s hs => by
      rw [outputTerm_mulVec_tensorProd_clockState hN hT hs, Fin.val_last]) f,
    star_legalVec_dotProduct_tensorProd]

/-- **The clock Hamiltonian annihilates legal vectors.** -/
theorem clockHamiltonian_mulVec_legalVec (f : Fin (T + 1) → Fin (2 ^ N) → ℂ) :
    clockHamiltonian N T *ᵥ legalVec f = 0 := by
  rw [clockHamiltonian, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [legalVec, mulVec_sum]
  exact Finset.sum_eq_zero fun t _ =>
    clockTerm_mulVec_tensorProd_clockState (Nat.lt_succ_iff.mp t.isLt) _

private theorem lsp_propTerm_mulVec_legalVec {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed N g) (i : Fin gs.length)
    (f : Fin (gs.length + 1) → Fin (2 ^ N) → ℂ) :
    propTerm N gs.length (i.val + 1) gs[i] *ᵥ legalVec f =
      (1 / 2 : ℂ) • (tensorProd (f i.succ) (clockState gs.length (i.succ : ℕ)) -
          tensorProd ((gateMatrix N gs[i])ᴴ *ᵥ f i.succ)
            (clockState gs.length (i.castSucc : ℕ))) +
        (1 / 2 : ℂ) • (tensorProd (f i.castSucc) (clockState gs.length (i.castSucc : ℕ)) -
          tensorProd (gateMatrix N gs[i] *ᵥ f i.castSucc)
            (clockState gs.length (i.succ : ℕ))) := by
  have hg : QGateWellFormed N gs[i] := hgs _ (List.getElem_mem i.isLt)
  rw [legalVec, mulVec_sum]
  rw [Finset.sum_congr rfl fun t _ => propTerm_mulVec_tensorProd_clockState (t := i.val + 1) hg
    (by omega) i.isLt (Nat.lt_succ_iff.mp t.isLt) (f t)]
  simp only [Nat.add_sub_cancel]
  exact lsp_sum_ite_two i.succ i.castSucc (Fin.castSucc_lt_succ (i := i)).ne'
    (fun s => (1 / 2 : ℂ) • (tensorProd (f s) (clockState gs.length (i.succ : ℕ)) -
      tensorProd ((gateMatrix N gs[i])ᴴ *ᵥ f s) (clockState gs.length (i.castSucc : ℕ))))
    (fun s => (1 / 2 : ℂ) • (tensorProd (f s) (clockState gs.length (i.castSucc : ℕ)) -
      tensorProd (gateMatrix N gs[i] *ᵥ f s) (clockState gs.length (i.succ : ℕ))))

/-- **Prefix step.** The circuit matrix of the first $i + 1$ gates is the gate matrix of gate
$i + 1$ times the circuit matrix of the first $i$ gates. -/
theorem circuitMatrix_take_succ (N : ℕ) {gs : List QGate} (i : ℕ) (hi : i < gs.length) :
    circuitMatrix N (gs.take (i + 1)) = gateMatrix N gs[i] * circuitMatrix N (gs.take i) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  simp only [circuitMatrix, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem circuitMatrix_take_mem_unitaryGroup {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed N g) (t : ℕ) :
    circuitMatrix N (gs.take t) ∈ Matrix.unitaryGroup (Fin (2 ^ N)) ℂ :=
  circuitMatrix_mem_unitaryGroup fun g hg => hgs g (List.mem_of_mem_take hg)

/-- **History-frame vector.** For a gate list $g_1, \dots, g_T$ on $N$ qubits and vectors
$y_0, \dots, y_T$ on the system qubits, the legal vector
$\sum_t (U_t \cdots U_1 y_t) \otimes |t\rangle$, where $U_t$ is the gate matrix of $g_t$. -/
noncomputable def historyVec (N : ℕ) (gs : List QGate)
    (y : Fin (gs.length + 1) → Fin (2 ^ N) → ℂ) : Fin (2 ^ (N + gs.length)) → ℂ :=
  legalVec fun t => circuitMatrix N (gs.take t) *ᵥ y t

/-- **Squared norm of a history-frame vector.** For well-formed gates,
$\|\sum_t (U_t \cdots U_1 y_t) \otimes |t\rangle\|^2 = \sum_t \|y_t\|^2$. -/
theorem star_historyVec_dotProduct_self {gs : List QGate} (hgs : ∀ g ∈ gs, QGateWellFormed N g)
    (y : Fin (gs.length + 1) → Fin (2 ^ N) → ℂ) :
    star (historyVec N gs y) ⬝ᵥ historyVec N gs y = ∑ t, star (y t) ⬝ᵥ y t := by
  rw [historyVec, star_legalVec_dotProduct_legalVec]
  exact Finset.sum_congr rfl fun t _ =>
    star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup
      (circuitMatrix_take_mem_unitaryGroup hgs t) _ _

/-- **Every legal part is a history-frame vector.** For well-formed gates, the legal part of
$\varphi$ is the history-frame vector of $y_t = (U_t \cdots U_1)^\dagger \varphi_t$, where
$\varphi_t$ is the clock slice of $\varphi$ at time $t$. -/
theorem legalVec_clockSlice_eq_historyVec {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed N g) (φ : Fin (2 ^ (N + gs.length)) → ℂ) :
    legalVec (clockSlice φ) =
      historyVec N gs fun t => (circuitMatrix N (gs.take t))ᴴ *ᵥ clockSlice φ t := by
  rw [historyVec]
  congr 1
  funext t
  have h := circuitMatrix_take_mem_unitaryGroup hgs (N := N) t
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at h
  rw [mulVec_mulVec, h, one_mulVec]

/-- **Propagation energy in the history frame.** For well-formed gates,
$\langle \eta, H_{\mathrm{prop}} \eta\rangle = \frac12 \sum_{t < T} \|y_{t+1} - y_t\|^2$ for the
history-frame vector $\eta = \sum_t (U_t \cdots U_1 y_t) \otimes |t\rangle$. -/
theorem propHamiltonian_energy_historyVec {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed N g) (y : Fin (gs.length + 1) → Fin (2 ^ N) → ℂ) :
    star (historyVec N gs y) ⬝ᵥ (propHamiltonian N gs *ᵥ historyVec N gs y) =
      ∑ i : Fin gs.length,
        (1 / 2 : ℂ) * (star (y i.succ - y i.castSucc) ⬝ᵥ (y i.succ - y i.castSucc)) := by
  rw [propHamiltonian, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hg : QGateWellFormed N gs[i] := hgs _ (List.getElem_mem i.isLt)
  set G := gateMatrix N gs[i] with hGdef
  set Ui := circuitMatrix N (gs.take i.val) with hUidef
  have hGu : G ∈ Matrix.unitaryGroup (Fin (2 ^ N)) ℂ := gateMatrix_mem_unitaryGroup hg
  have hUu : Ui ∈ Matrix.unitaryGroup (Fin (2 ^ N)) ℂ := circuitMatrix_take_mem_unitaryGroup hgs _
  have hGUu : G * Ui ∈ Matrix.unitaryGroup (Fin (2 ^ N)) ℂ := Submonoid.mul_mem _ hGu hUu
  have hGG : Gᴴ * G = 1 := by
    have := hGu
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at this
    exact this
  have hsucc : circuitMatrix N (gs.take (i.succ : ℕ)) = G * Ui := by
    rw [Fin.val_succ]
    exact circuitMatrix_take_succ N i.val i.isLt
  have hcast : circuitMatrix N (gs.take (i.castSucc : ℕ)) = Ui := by
    rw [Fin.val_castSucc]
  rw [historyVec, lsp_propTerm_mulVec_legalVec hgs i]
  simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, star_legalVec_dotProduct_tensorProd,
    smul_eq_mul]
  rw [hsucc, hcast]
  set b := y i.succ
  set c := y i.castSucc
  have e1 : star ((G * Ui) *ᵥ b) ⬝ᵥ ((G * Ui) *ᵥ b) = star b ⬝ᵥ b :=
    star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup hGUu _ _
  have e2 : star (Ui *ᵥ c) ⬝ᵥ (Gᴴ *ᵥ ((G * Ui) *ᵥ b)) = star c ⬝ᵥ b := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hGG, Matrix.one_mul]
    exact star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup hUu _ _
  have e3 : star (Ui *ᵥ c) ⬝ᵥ (Ui *ᵥ c) = star c ⬝ᵥ c :=
    star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup hUu _ _
  have e4 : star ((G * Ui) *ᵥ b) ⬝ᵥ (G *ᵥ (Ui *ᵥ c)) = star b ⬝ᵥ c := by
    rw [mulVec_mulVec]
    exact star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup hGUu _ _
  rw [e1, e2, e3, e4]
  simp only [star_sub, sub_dotProduct]
  ring

end Action

end Cslib.Complexity.Classes.QMA.FeynmanKitaev
