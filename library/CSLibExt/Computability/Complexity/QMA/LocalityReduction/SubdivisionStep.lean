/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalityReduction.PauliHam
public import Mathlib.Tactic.Module

/-!
# Subdivision of heavy Pauli strings

One round of the subdivision gadget applied to a Pauli Hamiltonian $H = \sum_k c_k P_k$ on $n$
qubits. Every string $P_j$ of weight at least $4$ (a heavy string) is split into its first half
$A_j$ and its second half $B_j$, so that $P_j = A_j B_j$, and receives a mediator qubit $n + j$.
The new Hamiltonian on $n + M$ qubits, for $M$ heavy strings, is
$$H_{\mathrm{light}} + \sum_j \Bigl(\frac{\Delta_j}{2} (1 - Z_{n+j})
  + \kappa_j A_j X_{n+j} - \kappa_j s_j B_j X_{n+j}\Bigr),$$
with the rational parameters $s_j = \pm 1$, $\kappa_j$ and $\Delta_j$ of the subdivision gadget at
a rational $t$ computed from $H$ and the accuracy $\varepsilon$. It is again a Pauli Hamiltonian,
and a string of weight $k \ge 4$ is replaced by strings of weight at most
$\lceil k/2 \rceil + 1$.

The main results are:

* the operator of the new Hamiltonian is the subdivision gadget Hamiltonian after splitting the
  register of $n + M$ qubits into the work qubits and the mediators;
* the minimum energy of the new Hamiltonian is within $\varepsilon$ of
  $\lambda(H) - \sum_j |c_j|$, the sum over the heavy strings;
* validity, the weight bound $\max(3, \lfloor (w+1)/2 \rfloor + 1)$ for input weight at most $w$,
  and the size of the output.

## References

* R. Oliveira and B. M. Terhal, *The complexity of quantum spin systems on a two-dimensional
  square lattice*, Quantum Inf. Comput. 8 (2008), arXiv:quant-ph/0504050, Section 3.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalityReduction

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator Kronecker
open Matrix MathlibExt.Quantum.PauliExpansion MathlibExt.Quantum.PauliXZ SubdivisionGadget

/-! ## Sums over lists -/

theorem toOp_flatMap {α : Type*} (n : ℕ) (L : List α) (g : α → PauliHam) :
    toOp n (L.flatMap g) = (L.map fun a => toOp n (g a)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, toOp_append, ih, List.map_cons, List.sum_cons]

theorem toOp_eq_sum_getElem (n : ℕ) (H : PauliHam) :
    toOp n H = ∑ j : Fin H.length, ((H[j.1].1 : ℝ) : ℂ) • stringOp n H[j.1].2 := by
  rw [Fin.sum_univ_fun_getElem H (fun t => ((t.1 : ℝ) : ℂ) • stringOp n t.2)]
  rfl

theorem normBound_cast (H : PauliHam) :
    (normBound H : ℝ) = (H.map fun t => |(t.1 : ℝ)|).sum := by
  induction H with
  | nil => simp [normBound]
  | cons t H ih => rw [normBound_cons, Rat.cast_add, Rat.cast_abs, ih, List.map_cons, List.sum_cons]

theorem normBound_eq_sum_getElem (H : PauliHam) :
    (normBound H : ℝ) = ∑ j : Fin H.length, |(H[j.1].1 : ℝ)| := by
  rw [normBound_cast, Fin.sum_univ_fun_getElem H (fun t => |(t.1 : ℝ)|)]

theorem toOp_filter_add (n : ℕ) (p : ℚ × PauliString → Bool) (H : PauliHam) :
    toOp n (H.filter p) + toOp n (H.filter fun t => !p t) = toOp n H := by
  induction H with
  | nil => simp [toOp_nil]
  | cons t H ih =>
    by_cases hp : p t = true
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hp]), toOp_cons,
        toOp_cons, ← ih, add_assoc]
    · rw [List.filter_cons_of_neg hp, List.filter_cons_of_pos (by simpa using hp), toOp_cons,
        toOp_cons, ← ih]
      abel

theorem normBound_filter_add (p : ℚ × PauliString → Bool) (H : PauliHam) :
    normBound (H.filter p) + normBound (H.filter fun t => !p t) = normBound H := by
  induction H with
  | nil => simp [normBound]
  | cons t H ih =>
    by_cases hp : p t = true
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hp]), normBound_cons,
        normBound_cons, ← ih, add_assoc]
    · rw [List.filter_cons_of_neg hp, List.filter_cons_of_pos (by simpa using hp),
        normBound_cons, normBound_cons, ← ih]
      ring

theorem length_filter_add (p : ℚ × PauliString → Bool) (H : PauliHam) :
    (H.filter p).length + (H.filter fun t => !p t).length = H.length := by
  induction H with
  | nil => simp
  | cons t H ih =>
    by_cases hp : p t = true
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hp]), List.length_cons,
        List.length_cons, ← ih]
      omega
    · rw [List.filter_cons_of_neg hp, List.filter_cons_of_pos (by simpa using hp),
        List.length_cons, List.length_cons, ← ih]
      omega

theorem sub_kronecker' {α β : Type*} (A B : Matrix α α ℂ) (C : Matrix β β ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext x y
  simp [kroneckerMap_apply, sub_mul]

theorem kronecker_sub' {α β : Type*} (A : Matrix α α ℂ) (B C : Matrix β β ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext x y
  simp [kroneckerMap_apply, mul_sub]

theorem submatrix_add' {α β : Type*} (A B : Matrix α α ℂ) (e : β → α) :
    (A + B).submatrix e e = A.submatrix e e + B.submatrix e e := rfl

theorem submatrix_sub' {α β : Type*} (A B : Matrix α α ℂ) (e : β → α) :
    (A - B).submatrix e e = A.submatrix e e - B.submatrix e e := rfl

theorem submatrix_smul' {α β : Type*} (c : ℂ) (A : Matrix α α ℂ) (e : β → α) :
    (c • A).submatrix e e = c • A.submatrix e e := rfl

theorem submatrix_finset_sum {ι α β : Type*} [Fintype ι] (f : ι → Matrix α α ℂ) (e : β → α) :
    (∑ j, f j).submatrix e e = ∑ j, (f j).submatrix e e := by
  ext x y
  simp [Matrix.sum_apply]

/-! ## Mediator operators as strings -/

theorem letterVec_single (f : PauliLetter → ZMod 2) (M : ℕ) (j : Fin M) (ℓ : PauliLetter) :
    letterVec f M [(j.val, ℓ)] = Pi.single j (f ℓ) := by
  funext i
  simp only [letterVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, show j.val ≠ i.val from fun hh => h (Fin.ext hh.symm)]

private theorem eq_add_iff_eq_add {M : ℕ} (u v e : Fin M → ZMod 2) : u = v + e ↔ v = u + e := by
  constructor <;> rintro rfl <;> funext i <;> simp [add_assoc, CharTwo.add_self_eq_zero]

/-- **The mediator flip is a Pauli string.** $X_j$ on the mediator register is the string
$X$ at qubit $j$. -/
theorem mediatorX_eq_stringOp {M : ℕ} (j : Fin M) :
    mediatorX j = stringOp M [(j.val, PauliLetter.X)] := by
  have hx : xVec M [(j.val, PauliLetter.X)] = Pi.single j 1 := letterVec_single _ M j _
  have hz : zVec M [(j.val, PauliLetter.X)] = 0 := by
    rw [zVec, letterVec_single]
    exact Pi.single_zero j
  rw [stringOp, hx, hz]
  ext m m'
  unfold hermPauli
  simp only [Pi.zero_apply, ZMod.val_zero, mul_zero, Finset.sum_const_zero, pow_zero, one_smul,
    pauliXZ_apply, zero_dotProduct, mediatorX]
  simp only [eq_add_iff_eq_add m m' (Pi.single j 1)]

/-- **The mediator occupation in Pauli strings.** $|1\rangle\langle 1|_j = (1 - Z_j)/2$. -/
theorem mediatorNumber_eq_stringOp {M : ℕ} (j : Fin M) :
    mediatorNumber j = (1 / 2 : ℂ) • (1 - stringOp M [(j.val, PauliLetter.Z)]) := by
  have hx : xVec M [(j.val, PauliLetter.Z)] = 0 := by
    rw [xVec, letterVec_single]
    exact Pi.single_zero j
  have hz : zVec M [(j.val, PauliLetter.Z)] = Pi.single j 1 := letterVec_single _ M j _
  rw [stringOp, hx, hz]
  ext m m'
  unfold hermPauli
  simp only [mediatorNumber, diagonal_apply, Pi.zero_apply, ZMod.val_zero, zero_mul,
    Finset.sum_const_zero, pow_zero, one_smul]
  by_cases h : m = m'
  · subst h
    have v1 : (1 : ZMod 2).val = 1 := rfl
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (m j) with h0 | h1
    · simp [h0]
    · simp [h1, v1]
      norm_num
  · simp [h]

/-! ## The subdivision round -/

/-- **Heavy term.** A term whose string lists at least $4$ qubits. -/
def IsHeavy (t : ℚ × PauliString) : Bool := decide (4 ≤ t.2.length)

/-- **Heavy part.** The terms of weight at least $4$. -/
def heavyPart (H : PauliHam) : PauliHam := H.filter IsHeavy

/-- **Light part.** The terms of weight at most $3$. -/
def lightPart (H : PauliHam) : PauliHam := H.filter fun t => !IsHeavy t

/-- **First half of a string.** Its first $\lfloor k/2 \rfloor$ entries, for $k$ entries. -/
def firstHalf (s : PauliString) : PauliString := s.take (s.length / 2)

/-- **Second half of a string.** Its last $\lceil k/2 \rceil$ entries, for $k$ entries. -/
def secondHalf (s : PauliString) : PauliString := s.drop (s.length / 2)

/-- **Gadget terms of one heavy string.** For a heavy term $c P$ with halves $A$, $B$ and mediator
qubit $n + j$: $\frac{\Delta}{2} 1 - \frac{\Delta}{2} Z_{n+j} + \kappa A X_{n+j}
- \kappa s B X_{n+j}$ with the rational parameters of the subdivision gadget at $t$. -/
def subdivisionTerms (n : ℕ) (t : ℚ) (j : ℕ) (term : ℚ × PauliString) : PauliHam :=
  [(ratPenalty term.1 t / 2, []), (-(ratPenalty term.1 t / 2), [(n + j, PauliLetter.Z)]),
    (ratCoupling term.1 t, firstHalf term.2 ++ [(n + j, PauliLetter.X)]),
    (-(ratCoupling term.1 t * ratSign term.1), secondHalf term.2 ++ [(n + j, PauliLetter.X)])]

/-- **One subdivision round.** The light terms of $H$ followed by the gadget terms of every
heavy string, the $j$-th heavy string using mediator qubit $n + j$. -/
def subdivide (n : ℕ) (t : ℚ) (H : PauliHam) : PauliHam :=
  lightPart H ++ (List.finRange (heavyPart H).length).flatMap fun j =>
    subdivisionTerms n t j.val (heavyPart H)[j.1]

/-- **Rational threshold of the subdivision gadget.** The threshold of the subdivision gadget for
$M$ terms, penalty ratio $4$, coefficient sum $C$, remainder norm $h$ and accuracy
$\varepsilon$, computed in rational arithmetic. -/
def subdivisionThreshold (M : ℕ) (C h ε : ℚ) : ℚ :=
  4 * (h + 2 * C + ε) + 8 * h + 128 * M * 4 * C +
    (9 * C * (h + 2 * C + ε) + 12 * C * h + 3 * h ^ 2 + 768 * M ^ 2 * 4 ^ 2 * C ^ 2) / ε

/-- **Coupling parameter of a round.** $t = 2 T + 2$ for the rational threshold $T$ of the
heavy part of $H$ with remainder the light part, so that $t^2/2 \ge T$. -/
def subdivisionParam (H : PauliHam) (ε : ℚ) : ℚ :=
  2 * subdivisionThreshold (heavyPart H).length (normBound (heavyPart H))
    (normBound (lightPart H)) ε + 2

/-- **Energy shift of a round.** $-\sum_j |c_j|$ over the heavy terms. -/
def subdivisionShift (H : PauliHam) : ℚ := -normBound (heavyPart H)

/-- **A subdivision round as a map on instances.** The new number of qubits and the new
Hamiltonian for accuracy $\varepsilon$. -/
def subdivisionStep (n : ℕ) (ε : ℚ) (H : PauliHam) : ℕ × PauliHam :=
  (n + (heavyPart H).length, subdivide n (subdivisionParam H ε) H)

theorem subdivisionThreshold_cast (M : ℕ) (C h ε : ℚ) :
    (subdivisionThreshold M C h ε : ℝ) = threshold M 4 (C : ℝ) (h : ℝ) (ε : ℝ) := by
  unfold subdivisionThreshold threshold
  push_cast
  ring

theorem subdivisionThreshold_nonneg (M : ℕ) {C h ε : ℚ} (hC : 0 ≤ C) (hh : 0 ≤ h)
    (hε : 0 < ε) : 0 ≤ subdivisionThreshold M C h ε := by
  unfold subdivisionThreshold
  positivity

theorem subdivisionParam_pos (H : PauliHam) {ε : ℚ} (hε : 0 < ε) : 0 < subdivisionParam H ε := by
  have := subdivisionThreshold_nonneg (heavyPart H).length (normBound_nonneg (heavyPart H))
    (normBound_nonneg (lightPart H)) hε
  unfold subdivisionParam
  linarith

/-! ## The operator identity -/

-- The gadget terms of one heavy string, as the corresponding summand of the gadget Hamiltonian.
theorem toOp_subdivisionTerms {n M : ℕ} (t : ℚ) (j : Fin M) (term : ℚ × PauliString)
    (hs : ∀ e ∈ term.2, e.1 < n) :
    toOp (n + M) (subdivisionTerms n t j.val term) =
      ((((ratPenalty term.1 t : ℝ)) : ℂ) •
          ((1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) ⊗ₖ mediatorNumber j) +
        (((ratCoupling term.1 t : ℝ)) : ℂ) •
          ((stringOp n (firstHalf term.2) -
            (((ratSign term.1 : ℝ)) : ℂ) • stringOp n (secondHalf term.2)) ⊗ₖ
              mediatorX j)).submatrix (splitEquiv n M) (splitEquiv n M) := by
  have h1 : ∀ e ∈ firstHalf term.2, e.1 < n := fun e he => hs e (List.mem_of_mem_take he)
  have h2 : ∀ e ∈ secondHalf term.2, e.1 < n := fun e he => hs e (List.mem_of_mem_drop he)
  have hZ : ([(n + j.val, PauliLetter.Z)] : PauliString) =
      [] ++ shiftString n [(j.val, PauliLetter.Z)] := rfl
  have hA : firstHalf term.2 ++ [(n + j.val, PauliLetter.X)] =
      firstHalf term.2 ++ shiftString n [(j.val, PauliLetter.X)] := rfl
  have hB : secondHalf term.2 ++ [(n + j.val, PauliLetter.X)] =
      secondHalf term.2 ++ shiftString n [(j.val, PauliLetter.X)] := rfl
  have hone : (1 : Matrix (Fin (n + M) → ZMod 2) (Fin (n + M) → ZMod 2) ℂ) =
      ((1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) ⊗ₖ
        (1 : Matrix (Fin M → ZMod 2) (Fin M → ZMod 2) ℂ)).submatrix
          (splitEquiv n M) (splitEquiv n M) := by
    rw [one_kronecker_one, submatrix_one_equiv]
  simp only [subdivisionTerms, toOp_cons, toOp_nil, add_zero]
  rw [hZ, hA, hB, stringOp_append_shift M _ (by simp), stringOp_append_shift M _ h1,
    stringOp_append_shift M _ h2, stringOp_nil, stringOp_nil, hone, mediatorNumber_eq_stringOp,
    mediatorX_eq_stringOp]
  simp only [kronecker_smul, smul_kronecker, kronecker_sub', sub_kronecker', submatrix_add',
    submatrix_sub', submatrix_smul', smul_sub, smul_smul]
  push_cast
  module

/-- **The subdivided Hamiltonian is the gadget Hamiltonian.** For a valid Hamiltonian $H$ on $n$
qubits with $M$ heavy strings, the operator of the subdivided Hamiltonian on $n + M$ qubits is
the subdivision gadget Hamiltonian with remainder the light part, factors the halves of the heavy
strings and the rational parameters at $t$, after splitting the register into the first $n$ and
the last $M$ qubits. -/
theorem toOp_subdivide {n : ℕ} (t : ℚ) {H : PauliHam} (hV : Valid n H) :
    toOp (n + (heavyPart H).length) (subdivide n t H) =
      (gadgetHamiltonian (toOp n (lightPart H))
        (fun j => stringOp n (firstHalf (heavyPart H)[j.1].2))
        (fun j => stringOp n (secondHalf (heavyPart H)[j.1].2))
        (fun j => (ratSign (heavyPart H)[j.1].1 : ℝ))
        (fun j => (ratCoupling (heavyPart H)[j.1].1 t : ℝ))
        (fun j => (ratPenalty (heavyPart H)[j.1].1 t : ℝ))).submatrix
          (splitEquiv n _) (splitEquiv n _) := by
  have hlight : ∀ t' ∈ lightPart H, ∀ e ∈ t'.2, e.1 < n := fun t' ht' =>
    (hV t' (List.mem_of_mem_filter ht')).2
  have hheavy : ∀ j : Fin (heavyPart H).length, ∀ e ∈ ((heavyPart H)[j.1]).2, e.1 < n :=
    fun j => (hV _ (List.mem_of_mem_filter (List.getElem_mem j.2))).2
  rw [subdivide, toOp_append, toOp_add_eq_kronecker_one _ hlight, toOp_flatMap,
    ← Fin.sum_univ_def, gadgetHamiltonian, submatrix_add', submatrix_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact toOp_subdivisionTerms t j _ (hheavy j)

/-! ## The energy estimate -/

theorem firstHalf_append_secondHalf (s : PauliString) : firstHalf s ++ secondHalf s = s :=
  List.take_append_drop _ s

theorem halves_disjoint {s : PauliString} (hs : (s.map Prod.fst).Nodup) :
    ∀ e ∈ firstHalf s, ∀ e' ∈ secondHalf s, e.1 ≠ e'.1 := by
  intro e he e' he'
  have h := hs
  rw [← firstHalf_append_secondHalf s, List.map_append, List.nodup_append] at h
  exact h.2.2 _ (List.mem_map.mpr ⟨e, he, rfl⟩) _ (List.mem_map.mpr ⟨e', he', rfl⟩)

/-- **The original Hamiltonian is the gadget target.** -/
theorem targetHamiltonian_eq_toOp {n : ℕ} {H : PauliHam} (hV : Valid n H) :
    targetHamiltonian (toOp n (lightPart H))
        (fun j : Fin (heavyPart H).length => stringOp n (firstHalf (heavyPart H)[j.1].2))
        (fun j => stringOp n (secondHalf (heavyPart H)[j.1].2))
        (fun j => ((heavyPart H)[j.1].1 : ℝ)) = toOp n H := by
  rw [targetHamiltonian, ← toOp_filter_add n IsHeavy H, add_comm]
  congr 1
  rw [← heavyPart, toOp_eq_sum_getElem]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hnd := (hV (heavyPart H)[j.1] (List.mem_of_mem_filter (List.getElem_mem j.2))).1
  rw [← stringOp_append_of_disjoint (halves_disjoint hnd), firstHalf_append_secondHalf]

/-- **Energy estimate of a subdivision round.** For a valid Pauli Hamiltonian $H$ on $n$ qubits
with $M$ heavy strings and a rational $\varepsilon > 0$, the subdivided Hamiltonian on $n + M$
qubits has minimum energy within $\varepsilon$ of $\lambda(H) - \sum_j |c_j|$, the sum over the
heavy terms $c_j P_j$.

Source: R. Oliveira and B. M. Terhal, *The complexity of quantum spin systems on a two-dimensional
square lattice* (Section 3, subdivision gadget), arXiv:quant-ph/0504050. -/
theorem abs_lamMin_subdivide_sub_le {n : ℕ} {H : PauliHam} (hV : Valid n H) {ε : ℚ}
    (hε : 0 < ε) :
    |lamMin (toOp (n + (heavyPart H).length) (subdivide n (subdivisionParam H ε) H)) -
      (lamMin (toOp n H) + (subdivisionShift H : ℝ))| ≤ ε := by
  set hv := heavyPart H with hhv
  set t := subdivisionParam H ε with ht
  have htpos : 0 < t := subdivisionParam_pos H hε
  have hnd : ∀ j : Fin hv.length, ((hv[j.1]).2.map Prod.fst).Nodup :=
    fun j => (hV _ (List.mem_of_mem_filter (List.getElem_mem j.2))).1
  -- the gadget ground energy
  have hG : IsLeast (energySet (gadgetHamiltonian (toOp n (lightPart H))
      (fun j => stringOp n (firstHalf hv[j.1].2)) (fun j => stringOp n (secondHalf hv[j.1].2))
      (fun j => (ratSign hv[j.1].1 : ℝ)) (fun j => (ratCoupling hv[j.1].1 t : ℝ))
      (fun j => (ratPenalty hv[j.1].1 t : ℝ))))
      (lamMin (toOp (n + hv.length) (subdivide n t H))) := by
    have h := isLeast_lamMin (toOp (n + hv.length) (subdivide n t H))
    have e : energySet (toOp (n + hv.length) (subdivide n t H)) = energySet (gadgetHamiltonian
        (toOp n (lightPart H)) (fun j => stringOp n (firstHalf hv[j.1].2))
        (fun j => stringOp n (secondHalf hv[j.1].2)) (fun j => (ratSign hv[j.1].1 : ℝ))
        (fun j => (ratCoupling hv[j.1].1 t : ℝ)) (fun j => (ratPenalty hv[j.1].1 t : ℝ))) := by
      rw [toOp_subdivide t hV, energySet_submatrix]
    rw [e] at h
    exact h
  have hT : IsLeast (energySet (targetHamiltonian (toOp n (lightPart H))
      (fun j => stringOp n (firstHalf hv[j.1].2)) (fun j => stringOp n (secondHalf hv[j.1].2))
      (fun j => (hv[j.1].1 : ℝ)))) (lamMin (toOp n H)) := by
    rw [targetHamiltonian_eq_toOp hV]
    exact isLeast_lamMin _
  have hsum : ∑ j : Fin hv.length, |((hv[j.1].1 : ℚ) : ℝ)| = (normBound hv : ℝ) :=
    (normBound_eq_sum_getElem hv).symm
  have hthr : threshold hv.length 4 (∑ j : Fin hv.length, |((hv[j.1].1 : ℚ) : ℝ)|)
      (normBound (lightPart H) : ℝ) (ε : ℝ) ≤ (t : ℝ) ^ 2 / 2 := by
    rw [hsum, ← subdivisionThreshold_cast]
    have hT0 := subdivisionThreshold_nonneg hv.length (normBound_nonneg hv)
      (normBound_nonneg (lightPart H)) hε
    have htq : (subdivisionThreshold hv.length (normBound hv) (normBound (lightPart H)) ε : ℝ) ≤
        (t : ℝ) ^ 2 / 2 := by
      have e : t = 2 * subdivisionThreshold hv.length (normBound hv)
          (normBound (lightPart H)) ε + 2 := rfl
      have : (subdivisionThreshold hv.length (normBound hv) (normBound (lightPart H)) ε) ≤
          t ^ 2 / 2 := by
        rw [e]; nlinarith
      exact_mod_cast this
    exact htq
  have key := abs_groundEnergy_ratGadget_sub_le (toOp n (lightPart H))
    (fun j => stringOp n (firstHalf hv[j.1].2)) (fun j => stringOp n (secondHalf hv[j.1].2))
    (fun j => hv[j.1].1) htpos (toOp_isHermitian n _) (fun j => stringOp_isHermitian n _)
    (fun j => stringOp_isHermitian n _) (fun j => stringOp_mul_self n _)
    (fun j => stringOp_mul_self n _)
    (fun j => stringOp_commute_of_disjoint (halves_disjoint (hnd j)))
    (by exact_mod_cast hε) (norm_toOp_le n _) hthr hG hT
  rw [hsum] at key
  have e : (subdivisionShift H : ℝ) = -(normBound hv : ℝ) := by
    simp [subdivisionShift, hhv]
  rw [e, ← sub_eq_add_neg]
  exact key

/-! ## Validity, weights and size -/

theorem stringValid_mono {n n' : ℕ} {s : PauliString} (hs : StringValid n s) (h : n ≤ n') :
    StringValid n' s :=
  ⟨hs.1, fun e he => lt_of_lt_of_le (hs.2 e he) h⟩

-- A sublist of a valid string followed by a mediator qubit is valid.
theorem stringValid_append_mediator {n M : ℕ} {s s' : PauliString} (hs : StringValid n s)
    (hsub : List.Sublist s' s) {j : ℕ} (hj : j < M) (ℓ : PauliLetter) :
    StringValid (n + M) (s' ++ [(n + j, ℓ)]) := by
  refine ⟨?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hs.1.sublist (hsub.map _), List.nodup_singleton _, ?_⟩
    intro a ha b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    have := hs.2 e (hsub.subset he)
    omega
  · intro e he
    rcases List.mem_append.mp he with he | he
    · have := hs.2 e (hsub.subset he)
      omega
    · simp only [List.mem_singleton] at he
      subst he
      simp only
      omega

/-- **Validity of a subdivision round.** -/
theorem valid_subdivide {n : ℕ} (t : ℚ) {H : PauliHam} (hV : Valid n H) :
    Valid (n + (heavyPart H).length) (subdivide n t H) := by
  intro term hterm
  rcases List.mem_append.mp hterm with h | h
  · exact stringValid_mono (hV term (List.mem_of_mem_filter h)) (Nat.le_add_right _ _)
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp h
    have hs := hV (heavyPart H)[j.1] (List.mem_of_mem_filter (List.getElem_mem j.2))
    simp only [subdivisionTerms, List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact ⟨List.nodup_nil, by simp⟩
    · refine ⟨List.nodup_singleton _, ?_⟩
      simp only [List.mem_singleton, forall_eq]
      omega
    · exact stringValid_append_mediator hs (List.take_sublist _ _) j.2 _
    · exact stringValid_append_mediator hs (List.drop_sublist _ _) j.2 _

/-- **Weights after a subdivision round.** If every string has weight at most $w$, every string
of the subdivided Hamiltonian has weight at most $\max(3, \lfloor (w + 1)/2 \rfloor + 1)$; in
particular weight $5$ becomes $4$ and weight $4$ becomes $3$. -/
theorem weightLE_subdivide {w : ℕ} (n : ℕ) (t : ℚ) {H : PauliHam} (hw : WeightLE w H) :
    WeightLE (max 3 ((w + 1) / 2 + 1)) (subdivide n t H) := by
  intro term hterm
  rcases List.mem_append.mp hterm with h | h
  · have h' := (List.mem_filter.mp h).2
    simp only [IsHeavy, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at h'
    omega
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp h
    have hl := hw (heavyPart H)[j.1] (List.mem_of_mem_filter (List.getElem_mem j.2))
    simp only [subdivisionTerms, List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp only [firstHalf, List.length_append, List.length_take, List.length_cons,
        List.length_nil]
      omega
    · simp only [secondHalf, List.length_append, List.length_drop, List.length_cons,
        List.length_nil]
      omega

/-- **Size of a subdivision round.** The subdivided Hamiltonian has the light terms and four
terms per heavy term. -/
theorem length_subdivide (n : ℕ) (t : ℚ) (H : PauliHam) :
    (subdivide n t H).length = (lightPart H).length + 4 * (heavyPart H).length := by
  rw [subdivide, List.length_append, List.length_flatMap]
  congr 1
  simp [subdivisionTerms, List.sum_replicate, mul_comm]

theorem length_subdivide_le (n : ℕ) (t : ℚ) (H : PauliHam) :
    (subdivide n t H).length ≤ 4 * H.length := by
  rw [length_subdivide]
  have := length_filter_add IsHeavy H
  rw [← heavyPart, ← lightPart] at this
  omega

end Cslib.Complexity.Classes.QMA.LocalityReduction
