/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalityReduction.SubdivisionStep
public import CSLibExt.Computability.Complexity.QuantumGates.ExactGates
import CSLibExt.Computability.Complexity.QuantumGates.RelabelAction

/-!
# Emission of 2-local Pauli Hamiltonians as instances of the 2-local Hamiltonian problem

A valid Pauli Hamiltonian $H = \sum_k c_k P_k$ on $N \ge 2$ qubits whose strings have weight at
most $2$ becomes a list of encoded 2-local terms. Every string $P_k$ of weight $1$ or $2$ gives one
term on a pair of qubits $i < j < N$ containing its qubits (a string on one qubit $q$ is paired with
qubit $0$, or with qubit $1$ when $q = 0$), with the $4 \times 4$ matrix
$$\frac{1}{\sigma} \bigl(c_k P_k + |c_k| \, 1\bigr),$$
which is positive semidefinite because $P_k^2 = 1$. Identity strings give no term. With
$\sigma = 8 \sum_k |c_k| + 1$ every entry has modulus at most $2 |c_k| / \sigma$, so the Frobenius
norm is at most $1$ and every term is valid. The Hamiltonian of the emitted terms is
$(H + \tau 1) / \sigma$ for the rational shift
$\tau = \sum_{P_k \ne 1} |c_k| - \sum_{P_k = 1} c_k$, hence its ground energy is
$(\lambda(H) + \tau)/\sigma$ exactly.

The entries are computed by rational arithmetic: the entry of the Pauli string
$i^{a \cdot b} X^a Z^b$ at rows $y$ and columns $x$ is $i^{a \cdot b} (-1)^{b \cdot x}$ if
$y = x + a$ and $0$ otherwise.

## References

* J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*,
  SIAM J. Comput. 35 (2006), 1070-1097, arXiv:quant-ph/0406180, Section 2.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalityReduction

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder
open Matrix MathlibExt.Quantum.PauliExpansion MathlibExt.Quantum.PauliXZ
open Cslib.Complexity.Classes.QuantumGates

/-! ## Rational entries of Pauli strings -/

/-- **Powers of $i$.** The real and imaginary parts of $i^w$. -/
def iPowQ (w : ℕ) : ℚ × ℚ :=
  if w % 4 = 0 then (1, 0) else if w % 4 = 1 then (0, 1) else if w % 4 = 2 then (-1, 0)
  else (0, -1)

theorem I_pow_eq_iPowQ (w : ℕ) :
    Complex.I ^ w = ⟨((iPowQ w).1 : ℝ), ((iPowQ w).2 : ℝ)⟩ := by
  have hw : Complex.I ^ w = Complex.I ^ (w % 4) := by
    conv_lhs => rw [← Nat.mod_add_div w 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
  rw [hw]
  unfold iPowQ
  have hlt : w % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize w % 4 = r at hlt ⊢
  interval_cases r <;> apply Complex.ext <;> simp [pow_succ]

/-- **Entry of a Pauli string.** The real and imaginary parts of the entry of
$i^{a \cdot b} X^a Z^b$ at row $y$ and column $x$. -/
def pauliEntry {k : ℕ} (a b y x : Fin k → ZMod 2) : ℚ × ℚ :=
  if y = x + a then
    ((if b ⬝ᵥ x = 0 then 1 else -1) * (iPowQ (∑ i, (a i).val * (b i).val)).1,
      (if b ⬝ᵥ x = 0 then 1 else -1) * (iPowQ (∑ i, (a i).val * (b i).val)).2)
  else (0, 0)

private theorem neg_one_pow_val (z : ZMod 2) :
    (-1 : ℂ) ^ z.val = if z = 0 then 1 else -1 := by
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) z with rfl | rfl
  · simp
  · have v1 : (1 : ZMod 2).val = 1 := rfl
    simp [v1]

theorem hermPauli_apply_eq_pauliEntry {k : ℕ} (a b y x : Fin k → ZMod 2) :
    hermPauli a b y x = ⟨((pauliEntry a b y x).1 : ℝ), ((pauliEntry a b y x).2 : ℝ)⟩ := by
  unfold hermPauli pauliEntry
  rw [Matrix.smul_apply, pauliXZ_apply, smul_eq_mul, I_pow_eq_iPowQ]
  split_ifs with h1 h2
  · rw [neg_one_pow_val, ite_eq_left h2]
    apply Complex.ext <;> simp
  · rw [neg_one_pow_val, ite_eq_right h2]
    apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

theorem pauliEntry_sq_le {k : ℕ} (a b y x : Fin k → ZMod 2) :
    (pauliEntry a b y x).1 ^ 2 + (pauliEntry a b y x).2 ^ 2 ≤ 1 := by
  unfold pauliEntry iPowQ
  split_ifs <;> norm_num

/-! ## Restricting a Pauli string to two qubits -/

/-- **A Pauli string on two qubits.** If the labels $A$, $B$ of a Pauli string on $N$ qubits
vanish outside the qubits $i \ne j$, its entry at $(x, y)$ is $0$ unless $x$ and $y$ agree outside
$\{i, j\}$, and is then the entry of the two-qubit string with labels $(A_i, A_j)$, $(B_i, B_j)$ at
the bits of $x$ and $y$ at $i$ and $j$. -/
theorem hermPauli_eq_of_support {N : ℕ} {i j : Fin N} (hij : i ≠ j) {A B : Fin N → ZMod 2}
    (hA : ∀ q, q ≠ i → q ≠ j → A q = 0) (hB : ∀ q, q ≠ i → q ≠ j → B q = 0)
    (x y : Fin N → ZMod 2) :
    hermPauli A B x y = if (∀ q, q ≠ i → q ≠ j → x q = y q) then
      hermPauli ![A i, A j] ![B i, B j] ![x i, x j] ![y i, y j] else 0 := by
  have hsum : ∑ q, (A q).val * (B q).val =
      ∑ q : Fin 2, (![A i, A j] q).val * (![B i, B j] q).val := by
    rw [Finset.sum_eq_add i j hij (fun q _ hq => by simp [hA q hq.1 hq.2]) (by simp) (by simp),
      Fin.sum_univ_two]
    rfl
  have hdot : B ⬝ᵥ y = ![B i, B j] ⬝ᵥ ![y i, y j] := by
    simp only [dotProduct]
    rw [Finset.sum_eq_add i j hij (fun q _ hq => by simp [hB q hq.1 hq.2]) (by simp) (by simp),
      Fin.sum_univ_two]
    rfl
  have hcond : x = y + A ↔ (∀ q, q ≠ i → q ≠ j → x q = y q) ∧
      ![x i, x j] = ![y i, y j] + ![A i, A j] := by
    constructor
    · rintro rfl
      refine ⟨fun q hi hj => by simp [hA q hi hj], ?_⟩
      funext k
      fin_cases k <;> simp
    · rintro ⟨h1, h2⟩
      funext q
      by_cases hi : q = i
      · subst hi
        simpa using congrFun h2 0
      · by_cases hj : q = j
        · subst hj
          simpa using congrFun h2 1
        · simp [h1 q hi hj, hA q hi hj]
  unfold hermPauli
  simp only [Matrix.smul_apply, pauliXZ_apply, smul_eq_mul]
  rw [hsum, hdot]
  simp only [hcond]
  by_cases h1 : ∀ q, q ≠ i → q ≠ j → x q = y q
  · rw [ite_eq_left h1]
    congr 1
    by_cases h2 : ![x i, x j] = ![y i, y j] + ![A i, A j]
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2]
    · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1), mul_zero]

theorem regBits_eq_iff {N : ℕ} (u v : Fin (2 ^ N)) (q : Fin N) :
    regBits N u q = regBits N v q ↔ qBit q.val u.val = qBit q.val v.val := by
  simp only [regBits, localBits]
  constructor
  · intro h
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_cast_of_lt (qBit q.val u.val).isLt,
      ZMod.val_cast_of_lt (qBit q.val v.val).isLt] at h1
    exact Fin.ext h1
  · intro h
    rw [h]

-- Agreement of two basis indices outside two qubits, on all bits or on the first `N`.
theorem agree_iff_regBits {N : ℕ} {i j : Fin N} (u v : Fin (2 ^ N)) :
    (∀ k : ℕ, k ≠ i.val → k ≠ j.val → qBit k u.val = qBit k v.val) ↔
      (∀ q : Fin N, q ≠ i → q ≠ j → regBits N u q = regBits N v q) := by
  constructor
  · intro h q hi hj
    rw [regBits_eq_iff]
    exact h q.val (fun hh => hi (Fin.ext hh)) (fun hh => hj (Fin.ext hh))
  · intro h k hi hj
    by_cases hk : k < N
    · have := h ⟨k, hk⟩ (fun hh => hi (by rw [← hh])) (fun hh => hj (by rw [← hh]))
      exact (regBits_eq_iff u v ⟨k, hk⟩).mp this
    · rw [qBit_eq_zero_of_le u (not_lt.mp hk), qBit_eq_zero_of_le v (not_lt.mp hk)]

/-! ## Encoded terms -/

/-- **Bit vector of two qubits of a string.** The sum of $f(\ell)$ over the entries $(q, \ell)$ of
the string. -/
def letterAt (f : PauliLetter → ZMod 2) (s : PauliString) (q : ℕ) : ZMod 2 :=
  (s.map fun e => if e.1 = q then f e.2 else 0).sum

/-- **Qubits of an emitted term.** The pair $i < j$ for a string of weight $1$ or $2$: the two
qubits of a string of weight $2$ in increasing order, and for a string on one qubit $q$ the pair
$(0, q)$, or $(0, 1)$ when $q = 0$. -/
def emitSites (s : PauliString) : ℕ × ℕ :=
  match s with
  | [(q, _)] => if q = 0 then (0, 1) else (0, q)
  | [(q₁, _), (q₂, _)] => (min q₁ q₂, max q₁ q₂)
  | _ => (0, 1)

/-- **Two-qubit labels of a string.** The bit-flip labels at the emitted pair of qubits
$i < j$. -/
def localX (s : PauliString) : Fin 2 → ZMod 2 :=
  ![letterAt PauliLetter.xBit s (emitSites s).1, letterAt PauliLetter.xBit s (emitSites s).2]

/-- **Two-qubit labels of a string.** The phase-flip labels at the emitted pair of qubits
$i < j$. -/
def localZ (s : PauliString) : Fin 2 → ZMod 2 :=
  ![letterAt PauliLetter.zBit s (emitSites s).1, letterAt PauliLetter.zBit s (emitSites s).2]

/-- **Bit pair as a label.** -/
def toZ2 (p : Fin 2 × Fin 2) : Fin 2 → ZMod 2 := ![(p.1.val : ZMod 2), (p.2.val : ZMod 2)]

/-- **Entry of an emitted term.** The encoded entry at rows $p$ and columns $q$ of
$(c P + |c| 1)/\sigma$ for the two-qubit Pauli string $P$ with labels $a$, $b$. -/
def termEntryFn (σ c : ℚ) (a b : Fin 2 → ZMod 2) (p q : Fin 2 × Fin 2) : RatEnc × RatEnc :=
  gaussRatEnc
    ((c * (pauliEntry a b (toZ2 p) (toZ2 q)).1 + (if toZ2 p = toZ2 q then |c| else 0)) / σ)
    (c * (pauliEntry a b (toZ2 p) (toZ2 q)).2 / σ)

/-- **Entry list of a $4 \times 4$ matrix.** The $16$ values of $g$ in row-major order. -/
def entriesOfFn (g : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → RatEnc × RatEnc) :
    List (RatEnc × RatEnc) :=
  [g (0, 0) (0, 0), g (0, 0) (0, 1), g (0, 0) (1, 0), g (0, 0) (1, 1),
    g (0, 1) (0, 0), g (0, 1) (0, 1), g (0, 1) (1, 0), g (0, 1) (1, 1),
    g (1, 0) (0, 0), g (1, 0) (0, 1), g (1, 0) (1, 0), g (1, 0) (1, 1),
    g (1, 1) (0, 0), g (1, 1) (0, 1), g (1, 1) (1, 0), g (1, 1) (1, 1)]

/-- **Emitted terms of one Pauli term.** No term for the identity string, and otherwise the term
$(c P + |c| 1)/\sigma$ on the emitted pair of qubits. -/
def emitTerm (σ : ℚ) (t : ℚ × PauliString) : List LocalTerm :=
  if t.2 = [] then [] else
    [((emitSites t.2).1, (emitSites t.2).2,
      entriesOfFn (termEntryFn σ t.1 (localX t.2) (localZ t.2)))]

/-- **Emitted terms with a given scale.** -/
def emitList (σ : ℚ) (H : PauliHam) : List LocalTerm := H.flatMap (emitTerm σ)

/-- **Scale of the emission.** $\sigma = 8 \sum_k |c_k| + 1$. -/
def emitScale (H : PauliHam) : ℚ := 8 * normBound H + 1

/-- **Shift of the emission.** $\tau = \sum_{P_k \ne 1} |c_k| - \sum_{P_k = 1} c_k$. -/
def emitShift (H : PauliHam) : ℚ := (H.map fun t => if t.2 = [] then -t.1 else |t.1|).sum

/-- **Emitted instance.** The 2-local terms of a 2-local Pauli Hamiltonian at scale
$\sigma = 8 \sum_k |c_k| + 1$. -/
def emit (H : PauliHam) : List LocalTerm := emitList (emitScale H) H

/-! ## Facts about the encoding -/

theorem matrixOfEntries_entriesOfFn (g : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → RatEnc × RatEnc)
    (p q : Fin 2 × Fin 2) : matrixOfEntries (entriesOfFn g) p q = toComplex (g p q) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;> rfl

theorem mem_entriesOfFn {g : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → RatEnc × RatEnc}
    {e : RatEnc × RatEnc} (h : e ∈ entriesOfFn g) : ∃ p q, e = g p q := by
  simp only [entriesOfFn, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact ⟨_, _, h⟩

theorem toComplex_gaussRatEnc (a b : ℚ) : toComplex (gaussRatEnc a b) = ⟨(a : ℝ), (b : ℝ)⟩ := by
  simp [toComplex, gaussRatEnc, toRat_ratEncOfRat]

/-- **Matrix of an emitted term.** The encoded matrix is
$(c P + |c| 1)/\sigma$ for the two-qubit Pauli string $P$. -/
theorem matrixOfEntries_termEntryFn (σ c : ℚ) (a b : Fin 2 → ZMod 2) (p q : Fin 2 × Fin 2) :
    matrixOfEntries (entriesOfFn (termEntryFn σ c a b)) p q =
      ((((σ : ℝ)⁻¹ : ℝ) : ℂ) • ((((c : ℝ)) : ℂ) • hermPauli a b + (((|c| : ℚ) : ℝ) : ℂ) •
        (1 : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ))) (toZ2 p) (toZ2 q) := by
  rw [matrixOfEntries_entriesOfFn, termEntryFn, toComplex_gaussRatEnc]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hermPauli_apply_eq_pauliEntry,
    Matrix.one_apply]
  by_cases h : toZ2 p = toZ2 q
  · simp only [h, ite_true]
    apply Complex.ext <;> simp <;> ring
  · simp only [h, ite_false]
    apply Complex.ext <;> simp <;> ring

/-! ## The emitted term of one string -/

theorem emitSites_spec {N : ℕ} (hN : 2 ≤ N) {s : PauliString} (hs : StringValid N s)
    (hw : s.length ≤ 2) (hne : s ≠ []) :
    (emitSites s).1 < (emitSites s).2 ∧ (emitSites s).2 < N ∧
      ∀ e ∈ s, e.1 = (emitSites s).1 ∨ e.1 = (emitSites s).2 := by
  match s, hs, hw, hne with
  | [(q, ℓ)], hs, _, _ =>
    have hq : q < N := hs.2 (q, ℓ) List.mem_cons_self
    by_cases h0 : q = 0
    · simp [emitSites, h0]
      omega
    · simp [emitSites, h0]
      omega
  | [(q₁, ℓ₁), (q₂, ℓ₂)], hs, _, _ =>
    have h1 : q₁ < N := hs.2 (q₁, ℓ₁) (by simp)
    have h2 : q₂ < N := hs.2 (q₂, ℓ₂) (by simp)
    have hne : q₁ ≠ q₂ := by
      have := hs.1
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        or_false, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at this
      exact this
    simp [emitSites]
    omega
  | [], _, _, hne => exact absurd rfl hne
  | _ :: _ :: _ :: _, _, hw, _ => simp at hw

/-- **A positive semidefinite shifted Pauli operator.** For Hermitian $P$ with $P^2 = 1$ and real
$c$, the operator $c P + |c| 1$ is positive semidefinite. -/
theorem posSemidef_smul_add_abs_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hPP : P * P = 1) (c : ℝ) :
    (((c : ℂ)) • P + ((|c| : ℝ) : ℂ) • 1).PosSemidef := by
  set s : ℝ := if 0 ≤ c then 1 else -1 with hs
  have hs2 : (s : ℂ) * s = 1 := by
    rw [← Complex.ofReal_mul, hs]
    split_ifs <;> norm_num
  have hsc : (c : ℂ) = ((|c| : ℝ) : ℂ) * s := by
    rw [← Complex.ofReal_mul, hs]
    split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (not_le.mp h)]
      push_cast
      ring
  set Q : Matrix ι ι ℂ := 1 + (s : ℂ) • P with hQdef
  have hQh : Qᴴ = Q := (isHermitian_one.add (isHermitian_real_smul hP s)).eq
  have hQ : Qᴴ * Q = (2 : ℂ) • Q := by
    rw [hQh, hQdef]
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hPP, smul_smul,
      hs2, one_smul]
    module
  have hpsd := (posSemidef_conjTranspose_mul_self Q).smul
    (Complex.zero_le_real.mpr (by positivity : (0 : ℝ) ≤ |c| / 2))
  have e : ((c : ℂ)) • P + ((|c| : ℝ) : ℂ) • 1 = (((|c| / 2 : ℝ)) : ℂ) • (Qᴴ * Q) := by
    rw [hQ, hQdef, hsc]
    push_cast
    module
  rw [e]
  exact hpsd

/-- **Embedding of an emitted term.** For a valid string $s$ of weight $1$ or $2$ on $N \ge 2$
qubits, the emitted term embeds into $N$ qubits as $(c P_s + |c| 1)/\sigma$, read on basis
indices. -/
theorem embedTerm_emit {N : ℕ} (hN : 2 ≤ N) (σ c : ℚ) {s : PauliString} (hs : StringValid N s)
    (hw : s.length ≤ 2) (hne : s ≠ []) :
    embedTerm N ((emitSites s).1, (emitSites s).2,
        entriesOfFn (termEntryFn σ c (localX s) (localZ s))) =
      ((((σ : ℝ)⁻¹ : ℝ) : ℂ) •
        ((((c : ℝ)) : ℂ) • stringOp N s + (((|c| : ℚ) : ℝ) : ℂ) • 1)).submatrix
          (regEquiv N) (regEquiv N) := by
  obtain ⟨hij, hjN, hsupp⟩ := emitSites_spec hN hs hw hne
  set i : Fin N := ⟨(emitSites s).1, by omega⟩ with hi
  set j : Fin N := ⟨(emitSites s).2, hjN⟩ with hj
  have hij' : i ≠ j := fun h => by
    have := congrArg Fin.val h
    simp only [hi, hj] at this
    omega
  have hzero : ∀ f : PauliLetter → ZMod 2, ∀ q : Fin N, q ≠ i → q ≠ j → letterVec f N s q = 0 := by
    intro f q hqi hqj
    apply letterVec_eq_zero_of
    intro e he heq
    rcases hsupp e he with h | h
    · exact hqi (Fin.ext (by rw [hi]; simp only; omega))
    · exact hqj (Fin.ext (by rw [hj]; simp only; omega))
  have h00 : ∀ q : Fin N, q ≠ i → q ≠ j → (0 : Fin N → ZMod 2) q = 0 := fun _ _ _ => rfl
  have hloc0 : (![(0 : Fin N → ZMod 2) i, (0 : Fin N → ZMod 2) j] : Fin 2 → ZMod 2) = 0 := by
    funext k
    fin_cases k <;> rfl
  ext u v
  simp only [embedTerm, submatrix_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    stringOp, regEquiv_apply]
  rw [← hermPauli_zero_zero' (k := N), hermPauli_eq_of_support hij' (hzero _) (hzero _),
    hermPauli_eq_of_support hij' h00 h00, hloc0, hermPauli_zero_zero']
  have hagree := agree_iff_regBits (i := i) (j := j) u v
  simp only [hi, hj] at hagree
  by_cases hA : ∀ k : ℕ, k ≠ (emitSites s).1 → k ≠ (emitSites s).2 → qBit k u.val = qBit k v.val
  · have hB := hagree.mp hA
    rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hB, matrixOfEntries_termEntryFn]
    rfl
  · have hB : ¬ ∀ q : Fin N, q ≠ i → q ≠ j → regBits N u q = regBits N v q :=
      fun h => hA (hagree.mpr h)
    rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hB]
    simp

/-! ## The emitted instance -/

theorem hamiltonian_append (N : ℕ) (L L' : List LocalTerm) :
    hamiltonian N (L ++ L') = hamiltonian N L + hamiltonian N L' := by
  induction L with
  | nil => simp [hamiltonian_nil]
  | cons t L ih => rw [List.cons_append, hamiltonian_cons, hamiltonian_cons, ih, add_assoc]

theorem emitShift_cons (t : ℚ × PauliString) (H : PauliHam) :
    emitShift (t :: H) = (if t.2 = [] then -t.1 else |t.1|) + emitShift H := by
  simp [emitShift]

/-- **The emitted Hamiltonian.** For a valid Pauli Hamiltonian of weight at most $2$ on $N \ge 2$
qubits and every rational $\sigma$, the Hamiltonian of the emitted terms is
$(H + \tau 1)/\sigma$ on basis indices. -/
theorem hamiltonian_emitList {N : ℕ} (hN : 2 ≤ N) (σ : ℚ) {H : PauliHam} (hV : Valid N H)
    (hw : WeightLE 2 H) :
    hamiltonian N (emitList σ H) =
      ((((σ : ℝ)⁻¹ : ℝ) : ℂ) • (toOp N H + (((emitShift H : ℚ) : ℝ) : ℂ) • 1)).submatrix
        (regEquiv N) (regEquiv N) := by
  induction H with
  | nil =>
    ext u v
    simp [emitList, hamiltonian_nil, toOp_nil, emitShift]
  | cons t H ih =>
    have hV' : Valid N H := fun t' ht' => hV t' (List.mem_cons_of_mem _ ht')
    have hw' : WeightLE 2 H := fun t' ht' => hw t' (List.mem_cons_of_mem _ ht')
    rw [emitList, List.flatMap_cons, hamiltonian_append, ← emitList, ih hV' hw', toOp_cons,
      emitShift_cons]
    by_cases h0 : t.2 = []
    · rw [emitTerm, ite_eq_left h0, hamiltonian_nil, zero_add, h0, stringOp_nil, ite_eq_left rfl]
      congr 1
      push_cast
      module
    · rw [emitTerm, ite_eq_right h0, ite_eq_right h0, hamiltonian_cons, hamiltonian_nil, add_zero,
        embedTerm_emit hN σ t.1 (hV t List.mem_cons_self) (hw t List.mem_cons_self) h0,
        ← submatrix_add']
      congr 1
      push_cast
      module

theorem emitScale_pos (H : PauliHam) : 0 < emitScale H := by
  have := normBound_nonneg H
  unfold emitScale
  linarith

-- The squared modulus of an entry of an emitted term.
private theorem entry_sq_le {σ c v₁ v₂ δ : ℚ} (hσ : 0 < σ) (hc : 8 * |c| ≤ σ)
    (hv : v₁ ^ 2 + v₂ ^ 2 ≤ 1) (hδ : δ = 0 ∨ δ = |c|) :
    ((c * v₁ + δ) / σ) ^ 2 + (c * v₂ / σ) ^ 2 ≤ 1 / 16 := by
  have hc2 : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
  have hδ2 : δ ^ 2 ≤ c ^ 2 := by rcases hδ with rfl | rfl <;> nlinarith [sq_nonneg c]
  have h1 : (c * v₁ + δ) ^ 2 + (c * v₂) ^ 2 ≤ 4 * c ^ 2 := by
    nlinarith [sq_nonneg (c * v₁ - δ), sq_nonneg c, sq_nonneg (c * v₂), sq_nonneg v₂]
  have h2 : 64 * c ^ 2 ≤ σ ^ 2 := by
    rw [hc2]
    nlinarith [abs_nonneg c]
  rw [div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Every emitted term is valid.** For a valid Pauli Hamiltonian of weight at most $2$ on
$N \ge 2$ qubits, every emitted term acts on qubits $i < j < N$, lists $16$ entries with nonzero
denominators, and encodes a positive semidefinite matrix of Frobenius norm at most $1$. -/
theorem localTermValid_emit {N : ℕ} (hN : 2 ≤ N) {H : PauliHam} (hV : Valid N H)
    (hw : WeightLE 2 H) : ∀ term ∈ emit H, localTermValid N term := by
  intro term hterm
  obtain ⟨t, ht, hterm⟩ := List.mem_flatMap.mp hterm
  have hne : t.2 ≠ [] := by
    intro h
    simp [emitTerm, h] at hterm
  simp only [emitTerm, ite_eq_right hne, List.mem_singleton] at hterm
  subst hterm
  set σ := emitScale H with hσdef
  have hσ : 0 < σ := emitScale_pos H
  have hcσ : 8 * |t.1| ≤ σ := by
    have := abs_le_normBound ht
    rw [hσdef, emitScale]
    linarith
  obtain ⟨hij, hjN, -⟩ := emitSites_spec hN (hV t ht) (hw t ht) hne
  refine ⟨hij, hjN, rfl, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨p, q, rfl⟩ := mem_entriesOfFn he
    exact ⟨Rat.den_nz _, Rat.den_nz _⟩
  · have e : matrixOfEntries (entriesOfFn (termEntryFn σ t.1 (localX t.2) (localZ t.2))) =
        ((((σ : ℝ)⁻¹ : ℝ) : ℂ) • ((((t.1 : ℝ)) : ℂ) • hermPauli (localX t.2) (localZ t.2) +
          (((|t.1| : ℚ) : ℝ) : ℂ) • (1 : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ))).submatrix
            toZ2 toZ2 := by
      ext p q
      rw [matrixOfEntries_termEntryFn]
      rfl
    rw [e]
    refine PosSemidef.submatrix ?_ _
    have h := posSemidef_smul_add_abs_smul_one (hermPauli_isHermitian (localX t.2) (localZ t.2))
      (hermPauli_mul_self _ _) (t.1 : ℝ)
    rw [← Rat.cast_abs] at h
    exact h.smul (Complex.zero_le_real.mpr
      (inv_nonneg.mpr (Rat.cast_nonneg.mpr hσ.le) : (0 : ℝ) ≤ ((σ : ℚ) : ℝ)⁻¹))
  · have hentry : ∀ p q : Fin 2 × Fin 2,
        ((matrixOfEntries (entriesOfFn (termEntryFn σ t.1 (localX t.2) (localZ t.2)))) p q).re ^ 2 +
          ((matrixOfEntries (entriesOfFn (termEntryFn σ t.1 (localX t.2) (localZ t.2)))) p q).im ^ 2
            ≤ 1 / 16 := by
      intro p q
      rw [matrixOfEntries_entriesOfFn, termEntryFn, toComplex_gaussRatEnc]
      have h := entry_sq_le (c := t.1) hσ hcσ (pauliEntry_sq_le (localX t.2) (localZ t.2)
        (toZ2 p) (toZ2 q)) (δ := if toZ2 p = toZ2 q then |t.1| else 0)
        (by split_ifs <;> simp)
      have h' := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at h' ⊢
      linarith
    calc _ ≤ ∑ _p : Fin 2 × Fin 2, ∑ _q : Fin 2 × Fin 2, (1 / 16 : ℝ) :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hentry p q
      _ = 1 := by simp; norm_num

theorem hamiltonian_emit_isHermitian {N : ℕ} (hN : 2 ≤ N) {H : PauliHam} (hV : Valid N H)
    (hw : WeightLE 2 H) : (hamiltonian N (emit H)).IsHermitian :=
  (hamiltonian_posSemidef (localTermValid_emit hN hV hw)).isHermitian

/-- **Ground energy of the emitted instance.** For a valid Pauli Hamiltonian $H$ of weight at most
$2$ on $N \ge 2$ qubits, the Hamiltonian of the emitted terms has ground energy exactly
$(\lambda(H) + \tau)/\sigma$, for the emission shift $\tau$ and scale $\sigma$. -/
theorem groundEnergy_emit {N : ℕ} (hN : 2 ≤ N) {H : PauliHam} (hV : Valid N H)
    (hw : WeightLE 2 H) (h : (hamiltonian N (emit H)).IsHermitian) :
    groundEnergy (hamiltonian N (emit H)) h =
      (lamMin (toOp N H) + (emitShift H : ℝ)) / (emitScale H : ℝ) := by
  have hσ : (0 : ℝ) < (emitScale H : ℝ) := by exact_mod_cast emitScale_pos H
  have hG := isLeast_groundEnergy h
  have e : energySet (hamiltonian N (emit H)) = energySet ((((emitScale H : ℝ)⁻¹ : ℝ) : ℂ) •
      (toOp N H + (((emitShift H : ℚ) : ℝ) : ℂ) • 1)) := by
    rw [emit, hamiltonian_emitList hN _ hV hw, energySet_submatrix]
  rw [e] at hG
  have hL := isLeast_energySet_smul (isLeast_energySet_add_smul_one (isLeast_lamMin (toOp N H))
    ((emitShift H : ℚ) : ℝ)) (inv_pos.mpr hσ)
  rw [hG.unique hL, div_eq_inv_mul]

/-- **Size of the emitted instance.** At most one term per Pauli term. -/
theorem length_emitList_le (σ : ℚ) (H : PauliHam) : (emitList σ H).length ≤ H.length := by
  induction H with
  | nil => simp [emitList]
  | cons t H ih =>
    rw [emitList, List.flatMap_cons, List.length_append, ← emitList, List.length_cons]
    have : (emitTerm σ t).length ≤ 1 := by
      unfold emitTerm
      split_ifs <;> simp
    omega

end Cslib.Complexity.Classes.QMA.LocalityReduction
