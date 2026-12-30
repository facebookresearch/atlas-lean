/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.Clock
public import MathlibExt.Quantum.PauliExpansion
public import CSLibExt.Computability.Complexity.QMA.TwoLocalPauli
public import CSLibExt.Computability.Complexity.QMA.LocalityReduction.PauliHam
import CSLibExt.Computability.Complexity.QuantumGates.RelabelAction

/-!
# Computable Pauli expansion of embedded local operators

A Hamiltonian on $n$ qubits is given as finite data by a list of pairs $(c, s)$ of a rational
coefficient $c$ and a Pauli string $s$, a list of pairs $(q, \ell)$ of a qubit $q$ and a letter
$\ell \in \{X, Y, Z\}$; it stands for $\sum c\, s$. This file computes such a list for a
$k$-qubit operator $M$ embedded at $k$ distinct qubits of the register, when the entries of $M$
are Gaussian rationals, and proves that it is exact.

* A $k$-qubit operator with Gaussian-rational entries is a function giving the real and imaginary
  parts of each entry as rational numbers (`GaussLocal`). Its Pauli coefficient of the label
  $(a, b)$ is the rational number
  $$c_{a,b} = 2^{-k} \sum_y (-1)^{b \cdot y}
    \operatorname{Re}\bigl(i^{a \cdot b} M_{y, y + a}\bigr),$$
  computed by rational arithmetic (`localCoeff`). For Hermitian $M$ it is
  $\operatorname{tr}(\sigma_{a,b} M)/2^k$ (`pauliCoeff_gaussMatrix`), so that the embedding of $M$
  is $\sum_{a,b} c_{a,b} P_{a,b}$ (`embedLocal_gaussMatrix`).
* `localPauliHam` lists the pairs $(c_{a,b}, s_{a,b})$ with $c_{a,b} \ne 0$, where $s_{a,b}$
  names the letter of $(a_i, b_i)$ at the qubit addressed by $i$. For distinct addresses below
  $n$ its matrix equals the embedded operator (`toMatrix_localPauliHam`); its strings are valid,
  have weight at most $k$, there are at most $4^k$ of them, and the sum of the absolute values of
  the coefficients is at most the sum of the absolute values of the real and imaginary parts of
  the entries of $M$ (`normBound_localPauliHam_le`). If every entry part becomes an integer when
  multiplied by $D$, every coefficient becomes an integer when multiplied by $2^k D$.
* Operators built from identities, outer products of bit patterns, Kronecker products, sums,
  differences, rational multiples and conjugate transposes are computed entrywise
  (`kronG` and its companions), with their matrices, entry bounds and denominators.

The data types of Pauli strings and Hamiltonians and their matrices (`PauliHam`, `toMatrix`)
are those of `LocalityReduction.PauliHam`, so the locality reduction takes the expansion as it
is.

## References

* A. Yu. Kitaev, A. H. Shen and M. N. Vyalyi, *Classical and Quantum Computation*, American
  Mathematical Society, 2002, Section 14.4.
* J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*,
  SIAM J. Comput. 35 (2006), 1070-1097, arXiv:quant-ph/0406180, Section 2.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.FeynmanKitaev.PauliForm

set_option autoImplicit false

open scoped Matrix BigOperators
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open MathlibExt.Quantum.PauliExpansion MathlibExt.Quantum.PauliXZ
open Cslib.Complexity.Classes.QuantumGates (qBit_eq_zero_of_le)
open Cslib.Complexity.Classes.QMA.LocalityReduction (PauliLetter PauliString PauliHam
  StringValid Valid WeightLE normBound normBound_append normBound_flatMap abs_le_normBound
  letterVec xVec zVec toMatrix toMatrix_append toMatrix_flatMap)

/-! ## List utilities -/

-- Sums over `filterMap`.
theorem sum_map_filterMap {α β M : Type*} [AddCommMonoid M] (l : List α) (h : α → Option β)
    (F : β → M) : ((l.filterMap h).map F).sum = (l.map fun x => ((h x).map F).getD 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases hx : h x <;> simp [hx, ih]

theorem filterMap_sublist_map {α β : Type*} (l : List α) {h : α → Option β} {f : α → β}
    (hf : ∀ x, h x = none ∨ h x = some (f x)) : (l.filterMap h).Sublist (l.map f) := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons x l ih =>
    rcases hf x with hx | hx
    · rw [List.filterMap_cons_none hx, List.map_cons]
      exact ih.cons _
    · rw [List.filterMap_cons_some hx, List.map_cons]
      exact ih.cons_cons _

theorem length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) {c : ℕ}
    (h : ∀ x, (f x).length ≤ c) : (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h x
    omega

theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) {c : ℕ}
    (h : ∀ x, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, h x, ih]
    ring

/-! ## Enumerating labels -/

/-- **All bit vectors of length $k$.** The $2^k$ maps $\{0, \dots, k - 1\} \to \mathbb{Z}/2$ as a
list. -/
def bitVecs : (k : ℕ) → List (Fin k → ZMod 2)
  | 0 => [0]
  | k + 1 => (bitVecs k).flatMap fun v => [Fin.cons 0 v, Fin.cons 1 v]

theorem length_bitVecs (k : ℕ) : (bitVecs k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bitVecs, length_flatMap_const _ _ (c := 2) fun _ => rfl, ih, pow_succ]

/-- **Summing over the list of bit vectors** is summing over all bit vectors. -/
theorem sum_map_bitVecs {M : Type*} [AddCommMonoid M] (k : ℕ)
    (f : (Fin k → ZMod 2) → M) : ((bitVecs k).map f).sum = ∑ v, f v := by
  induction k with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [bitVecs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ => ZMod 2).sum_comp f, Fintype.sum_prod_type, Finset.sum_comm]
    have h01 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    simp only [h01, Finset.sum_pair (show (0 : ZMod 2) ≠ 1 by decide)]
    rw [← ih]
    simp only [bitVecs, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp [Fin.consEquiv]

/-- **All labels on $k$ qubits.** The $4^k$ pairs $(a, b)$ of bit vectors of length $k$. -/
def labelPairs (k : ℕ) : List ((Fin k → ZMod 2) × (Fin k → ZMod 2)) :=
  (bitVecs k).flatMap fun a => (bitVecs k).map fun b => (a, b)

theorem sum_map_labelPairs {M : Type*} [AddCommMonoid M] (k : ℕ)
    (f : (Fin k → ZMod 2) × (Fin k → ZMod 2) → M) :
    ((labelPairs k).map f).sum = ∑ a, ∑ b, f (a, b) := by
  simp only [labelPairs, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
  rw [← sum_map_bitVecs]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, List.map_map]
  exact sum_map_bitVecs k _

theorem length_labelPairs (k : ℕ) : (labelPairs k).length = 4 ^ k := by
  rw [labelPairs, length_flatMap_const _ _ (c := 2 ^ k) fun _ => by
    rw [List.length_map, length_bitVecs], length_bitVecs, ← mul_pow]
  norm_num

/-! ## Pauli strings of labels -/

/-- **Letter of a label coordinate.** The letter $X$, $Y$ or $Z$ of the single-qubit Pauli
$i^{uv} X^u Z^v$ for $(u, v) \ne (0, 0)$, and none for the identity. -/
def letterOf (u v : ZMod 2) : Option PauliLetter :=
  if u = 1 then (if v = 1 then some .Y else some .X) else if v = 1 then some .Z else none

theorem xBit_letterOf : ∀ u v : ZMod 2, ((letterOf u v).map PauliLetter.xBit).getD 0 = u := by
  decide

theorem zBit_letterOf : ∀ u v : ZMod 2, ((letterOf u v).map PauliLetter.zBit).getD 0 = v := by
  decide

/-- **String of a label.** For addresses $\alpha_0, \dots, \alpha_{k-1}$ and a label $(a, b)$,
the string listing, for each $i$ with $(a_i, b_i) \ne (0, 0)$, the qubit $\alpha_i$ with the
letter of $(a_i, b_i)$. -/
def labelString {k : ℕ} (addr : Fin k → ℕ) (a b : Fin k → ZMod 2) : PauliString :=
  (List.finRange k).filterMap fun i => (letterOf (a i) (b i)).map fun l => (addr i, l)

/-- **Spreading a local bit vector.** The bit vector on $n$ qubits whose entry at $q$ is the sum
of $v_i$ over the $i$ with $\alpha_i = q$. -/
def spread {k : ℕ} (addr : Fin k → ℕ) (n : ℕ) (v : Fin k → ZMod 2) : Fin n → ZMod 2 :=
  fun q => ∑ i, if addr i = q.val then v i else 0

theorem letterVec_labelString {k : ℕ} (addr : Fin k → ℕ) (n : ℕ) (a b : Fin k → ZMod 2)
    {f : PauliLetter → ZMod 2} {g : ZMod 2 → ZMod 2 → ZMod 2}
    (hf : ∀ u v, ((letterOf u v).map f).getD 0 = g u v) :
    letterVec f n (labelString addr a b) = spread addr n fun i => g (a i) (b i) := by
  funext q
  simp only [letterVec, labelString, spread]
  rw [sum_map_filterMap, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  have h := hf (a i) (b i)
  by_cases hq : addr i = q.val
  · cases hl : letterOf (a i) (b i) <;> simp_all
  · cases hl : letterOf (a i) (b i) <;> simp_all

theorem xVec_labelString {k : ℕ} (addr : Fin k → ℕ) (n : ℕ) (a b : Fin k → ZMod 2) :
    xVec n (labelString addr a b) = spread addr n a :=
  letterVec_labelString addr n a b (g := fun u _ => u) xBit_letterOf

theorem zVec_labelString {k : ℕ} (addr : Fin k → ℕ) (n : ℕ) (a b : Fin k → ZMod 2) :
    zVec n (labelString addr a b) = spread addr n b :=
  letterVec_labelString addr n a b (g := fun _ v => v) zBit_letterOf

/-- **Strings of labels are valid** for distinct addresses below $n$. -/
theorem stringValid_labelString {n k : ℕ} {addr : Fin k → ℕ} (hinj : Function.Injective addr)
    (hlt : ∀ i, addr i < n) (a b : Fin k → ZMod 2) : StringValid n (labelString addr a b) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [labelString, List.map_filterMap]
    refine List.Sublist.nodup (filterMap_sublist_map _ (f := addr) fun i => ?_)
      ((List.nodup_finRange k).map hinj)
    cases letterOf (a i) (b i) <;> simp
  · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp he
    cases hl : letterOf (a i) (b i) with
    | none => simp [hl] at hi
    | some l =>
      rw [hl, Option.map_some, Option.some.injEq] at hi
      rw [← hi]
      exact hlt i

theorem length_labelString_le {k : ℕ} (addr : Fin k → ℕ) (a b : Fin k → ZMod 2) :
    (labelString addr a b).length ≤ k :=
  (List.length_filterMap_le _ _).trans (List.length_finRange).le

private theorem fin2_eq_of_cast_eq :
    ∀ x y : Fin 2, ((x.val : ZMod 2) = (y.val : ZMod 2)) → x = y := by
  decide

/-- **An embedded Pauli string is a Pauli string of the register.** For distinct addresses
$\alpha_0, \dots, \alpha_{k-1}$ below $n$, the Pauli string of the label $(a, b)$ embedded at
these addresses is the Pauli string on all $n$ qubits of the spread label. -/
theorem pauliEmb_spread {n k : ℕ} {addr : Fin k → ℕ} (hinj : Function.Injective addr)
    (hlt : ∀ i, addr i < n) (a b : Fin k → ZMod 2) :
    pauliEmb n (fun q : Fin n => q.val) (spread addr n a) (spread addr n b) =
      pauliEmb n addr a b := by
  set e : Fin k → Fin n := fun i => ⟨addr i, hlt i⟩ with he_def
  have he : Function.Injective e := fun i j h => hinj (congrArg Fin.val h)
  have hsp_e : ∀ (v : Fin k → ZMod 2) i, spread addr n v (e i) = v i := by
    intro v i
    simp only [spread, he_def]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [ite_eq_right fun h => absurd (hinj h) hj]
    · simp
  have hsp_off : ∀ (v : Fin k → ZMod 2) (q : Fin n), (∀ i, addr i ≠ q.val) →
      spread addr n v q = 0 := by
    intro v q hq
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h => absurd h (hq i)
  have hoff : ∀ q : Fin n, q ∉ Set.range e → ∀ i, addr i ≠ q.val := by
    intro q hq i hi
    exact hq ⟨i, Fin.ext hi⟩
  have hw : ∑ q, (spread addr n a q).val * (spread addr n b q).val =
      ∑ i, (a i).val * (b i).val := by
    refine (Fintype.sum_of_injective e he _ _ (fun q hq => ?_) fun i => ?_).symm
    · rw [hsp_off a q (hoff q hq)]
      simp
    · rw [hsp_e, hsp_e]
  ext s t
  have hdot : spread addr n b ⬝ᵥ localBits (fun q : Fin n => q.val) t.val =
      b ⬝ᵥ localBits addr t.val := by
    refine (Fintype.sum_of_injective e he _ _ (fun q hq => ?_) fun i => ?_).symm
    · rw [hsp_off b q (hoff q hq), zero_mul]
    · rw [hsp_e]
      rfl
  have hfull : ∀ q : ℕ, (∀ i : Fin n, i.val ≠ q) → qBit q s.val = qBit q t.val := by
    intro q hq
    have hqn : n ≤ q := by
      by_contra h
      exact hq ⟨q, by omega⟩ rfl
    rw [qBit_eq_zero_of_le s hqn, qBit_eq_zero_of_le t hqn]
  have hiff : localBits (fun q : Fin n => q.val) s.val =
        localBits (fun q : Fin n => q.val) t.val + spread addr n a ↔
      (∀ q : ℕ, (∀ i, addr i ≠ q) → qBit q s.val = qBit q t.val) ∧
        localBits addr s.val = localBits addr t.val + a := by
    constructor
    · intro h
      refine ⟨fun q hq => ?_, ?_⟩
      · by_cases hqn : q < n
        · have h1 := congrFun h ⟨q, hqn⟩
          rw [Pi.add_apply, hsp_off a ⟨q, hqn⟩ hq, add_zero] at h1
          exact fin2_eq_of_cast_eq _ _ h1
        · rw [qBit_eq_zero_of_le s (not_lt.mp hqn), qBit_eq_zero_of_le t (not_lt.mp hqn)]
      · funext i
        have h1 := congrFun h (e i)
        rw [Pi.add_apply, hsp_e] at h1
        exact h1
    · rintro ⟨hc, hl⟩
      funext q
      rw [Pi.add_apply]
      by_cases hq : ∃ i, addr i = q.val
      · obtain ⟨i, hi⟩ := hq
        have hqe : q = e i := Fin.ext hi.symm
        subst hqe
        rw [hsp_e]
        exact congrFun hl i
      · push Not at hq
        rw [hsp_off a q hq, add_zero]
        simp only [localBits]
        rw [hc q.val hq]
  simp only [pauliEmb, embedLocal, hermPauli, Matrix.smul_apply, pauliXZ_apply, smul_eq_mul]
  rw [ite_eq_left hfull, hw, hdot]
  by_cases h : localBits (fun q : Fin n => q.val) s.val =
      localBits (fun q : Fin n => q.val) t.val + spread addr n a
  · obtain ⟨hc, hl⟩ := hiff.mp h
    rw [ite_eq_left h, ite_eq_left hc, ite_eq_left hl]
  · rw [ite_eq_right h]
    by_cases hc : ∀ q : ℕ, (∀ i, addr i ≠ q) → qBit q s.val = qBit q t.val
    · rw [ite_eq_left hc, ite_eq_right fun hl => h (hiff.mpr ⟨hc, hl⟩), mul_zero]
    · rw [ite_eq_right hc, mul_zero]

/-! ## Operators with Gaussian-rational entries -/

/-- **Local operator with Gaussian-rational entries.** A $k$-qubit operator given by the real and
imaginary parts of its entries, rows and columns indexed by bit vectors of length $k$. -/
abbrev GaussLocal (k : ℕ) := (Fin k → ZMod 2) → (Fin k → ZMod 2) → ℚ × ℚ

/-- **Matrix of a Gaussian-rational operator.** The complex matrix with entry $x + i y$ at
$(u, v)$ when the operator gives the pair $(x, y)$ there. -/
noncomputable def gaussMatrix {k : ℕ} (E : GaussLocal k) :
    Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ :=
  fun y z => ⟨((E y z).1 : ℝ), ((E y z).2 : ℝ)⟩

/-- **Entries given by rational encodings.** An operator whose entries are pairs of encoded
rationals is the Gaussian-rational operator of the decoded pairs. -/
theorem gaussMatrix_toRat {k : ℕ}
    (e : (Fin k → ZMod 2) → (Fin k → ZMod 2) → RatEnc × RatEnc) :
    gaussMatrix (fun y z => (toRat (e y z).1, toRat (e y z).2)) = fun y z => toComplex (e y z) :=
  rfl

/-- **Rational Pauli coefficient.** For a Gaussian-rational $k$-qubit operator $M$ and a label
$(a, b)$, the rational number
$$c_{a,b} = 2^{-k} \sum_y (-1)^{b \cdot y} \operatorname{Re}\bigl(i^{w} M_{y, y + a}\bigr),
\qquad w = \textstyle\sum_i a_i b_i,$$
the real part of $\operatorname{tr}(\sigma_{a,b} M) / 2^k$. -/
def localCoeff {k : ℕ} (E : GaussLocal k) (a b : Fin k → ZMod 2) : ℚ :=
  (∑ y : Fin k → ZMod 2, (-1 : ℚ) ^ (b ⬝ᵥ y).val *
    iPowRe (∑ i, (a i).val * (b i).val) (E y (y + a)).1 (E y (y + a)).2) / 2 ^ k

/-- **The rational coefficient is the real part of the trace coefficient.** -/
theorem re_pauliCoeff_gaussMatrix {k : ℕ} (E : GaussLocal k) (a b : Fin k → ZMod 2) :
    (pauliCoeff (gaussMatrix E) a b).re = (localCoeff E a b : ℝ) := by
  unfold pauliCoeff
  rw [trace_hermPauli_mul]
  have h2 : ((2 : ℂ) ^ k) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by simp
  rw [h2, Complex.div_ofReal_re, Complex.re_sum]
  unfold localCoeff
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [re_I_pow_mul, ratCast_iPowRe]
  have hs : ∀ m : ℕ, ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := fun m => by push_cast; rfl
  rw [hs, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  simp only [gaussMatrix]
  unfold iPowRe
  split_ifs <;> ring

/-- **Pauli coefficients of a Hermitian Gaussian-rational operator are rational.** If the matrix
$M$ of a Gaussian-rational operator is Hermitian, then $\operatorname{tr}(\sigma_{a,b} M)/2^k$ is
the rational coefficient $c_{a,b}$ for every label. -/
theorem pauliCoeff_gaussMatrix {k : ℕ} {E : GaussLocal k} (hH : (gaussMatrix E).IsHermitian)
    (a b : Fin k → ZMod 2) : pauliCoeff (gaussMatrix E) a b = ((localCoeff E a b : ℚ) : ℂ) := by
  apply Complex.ext
  · rw [re_pauliCoeff_gaussMatrix]
    simp
  · rw [im_pauliCoeff_eq_zero hH]
    simp

/-- **Pauli expansion of an embedded Gaussian-rational operator.** Let $M$ be a Hermitian
$k$-qubit operator with Gaussian-rational entries. For every register size $n$ and addresses
$\alpha$, the embedding of $M$ at $\alpha$ is $\sum_{a,b} c_{a,b} P_{a,b}$, where $c_{a,b}$ is
the rational coefficient of the label $(a, b)$ and $P_{a,b}$ the Pauli string $\sigma_{a,b}$
embedded at $\alpha$. -/
theorem embedLocal_gaussMatrix (n : ℕ) {k : ℕ} (addr : Fin k → ℕ) {E : GaussLocal k}
    (hH : (gaussMatrix E).IsHermitian) :
    embedLocal n addr (gaussMatrix E) =
      ∑ a, ∑ b, ((localCoeff E a b : ℚ) : ℂ) • pauliEmb n addr a b := by
  conv_lhs => rw [← sum_pauliCoeff_smul_hermPauli (gaussMatrix E)]
  rw [embedLocal_sum_smul_hermPauli]
  simp only [pauliCoeff_gaussMatrix hH]

/-! ## The Pauli Hamiltonian of an embedded operator -/

/-- **Pauli Hamiltonian of an embedded operator.** For addresses $\alpha$ and a Gaussian-rational
$k$-qubit operator $M$, the list of the pairs $(c_{a,b}, s_{a,b})$ over the labels with
$c_{a,b} \ne 0$, where $s_{a,b}$ is the string of the label at $\alpha$. -/
def localPauliHam {k : ℕ} (addr : Fin k → ℕ) (E : GaussLocal k) : PauliHam :=
  (labelPairs k).filterMap fun p =>
    if localCoeff E p.1 p.2 = 0 then none
    else some (localCoeff E p.1 p.2, labelString addr p.1 p.2)

theorem mem_localPauliHam {k : ℕ} {addr : Fin k → ℕ} {E : GaussLocal k} {t : ℚ × PauliString}
    (ht : t ∈ localPauliHam addr E) :
    ∃ a b, t = (localCoeff E a b, labelString addr a b) := by
  obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp ht
  by_cases hc : localCoeff E p.1 p.2 = 0
  · simp [hc] at hp
  · rw [ite_eq_right hc, Option.some.injEq] at hp
    exact ⟨p.1, p.2, hp.symm⟩

/-- **The Pauli Hamiltonian of an embedded operator is exact.** For distinct addresses below $n$
and a Hermitian Gaussian-rational operator $M$, the matrix of the list equals the embedding of
$M$. -/
theorem toMatrix_localPauliHam {n k : ℕ} {addr : Fin k → ℕ} (hinj : Function.Injective addr)
    (hlt : ∀ i, addr i < n) {E : GaussLocal k} (hH : (gaussMatrix E).IsHermitian) :
    toMatrix n (localPauliHam addr E) = embedLocal n addr (gaussMatrix E) := by
  rw [embedLocal_gaussMatrix n addr hH]
  unfold toMatrix localPauliHam
  rw [sum_map_filterMap, sum_map_labelPairs]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hc : localCoeff E a b = 0
  · simp [hc]
  · rw [ite_eq_right hc, Option.map_some, Option.getD_some]
    dsimp only
    rw [xVec_labelString, zVec_labelString, pauliEmb_spread hinj hlt, Complex.ofReal_ratCast]

theorem valid_localPauliHam {n k : ℕ} {addr : Fin k → ℕ} (hinj : Function.Injective addr)
    (hlt : ∀ i, addr i < n) (E : GaussLocal k) : Valid n (localPauliHam addr E) := by
  intro t ht
  obtain ⟨a, b, rfl⟩ := mem_localPauliHam ht
  exact stringValid_labelString hinj hlt a b

theorem weightLE_localPauliHam {k : ℕ} (addr : Fin k → ℕ) (E : GaussLocal k) :
    WeightLE k (localPauliHam addr E) := by
  intro t ht
  obtain ⟨a, b, rfl⟩ := mem_localPauliHam ht
  exact length_labelString_le addr a b

theorem length_localPauliHam_le {k : ℕ} (addr : Fin k → ℕ) (E : GaussLocal k) :
    (localPauliHam addr E).length ≤ 4 ^ k :=
  (List.length_filterMap_le _ _).trans (length_labelPairs k).le

theorem normBound_localPauliHam {k : ℕ} (addr : Fin k → ℕ) (E : GaussLocal k) :
    normBound (localPauliHam addr E) = ∑ a, ∑ b, |localCoeff E a b| := by
  unfold normBound localPauliHam
  rw [sum_map_filterMap, sum_map_labelPairs]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hc : localCoeff E a b = 0 <;> simp [hc]

/-! ## Entry bounds -/

/-- **Entry norm.** $\sum_{u,v} (|\operatorname{Re} M_{uv}| + |\operatorname{Im} M_{uv}|)$. -/
def entryL1 {k : ℕ} (E : GaussLocal k) : ℚ :=
  ∑ y, ∑ z, (|(E y z).1| + |(E y z).2|)

theorem entryL1_nonneg {k : ℕ} (E : GaussLocal k) : 0 ≤ entryL1 E :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem abs_iPowRe_le (w : ℕ) (x y : ℚ) : |iPowRe w x y| ≤ |x| + |y| := by
  unfold iPowRe
  split_ifs <;> (try simp only [abs_neg]) <;> linarith [abs_nonneg x, abs_nonneg y]

theorem abs_localCoeff_le {k : ℕ} (E : GaussLocal k) (a b : Fin k → ZMod 2) :
    |localCoeff E a b| ≤ (∑ y, (|(E y (y + a)).1| + |(E y (y + a)).2|)) / 2 ^ k := by
  unfold localCoeff
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ k)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_iPowRe_le _ _ _

theorem card_bitVec (k : ℕ) : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
  simp [ZMod.card]

/-- **Coefficient norm of an operator.** $\sum_{a,b} |c_{a,b}|$ is at most the entry norm. -/
theorem sum_abs_localCoeff_le {k : ℕ} (E : GaussLocal k) :
    ∑ a, ∑ b, |localCoeff E a b| ≤ entryL1 E := by
  calc ∑ a, ∑ b, |localCoeff E a b|
      ≤ ∑ a, ∑ _b : Fin k → ZMod 2, (∑ y, (|(E y (y + a)).1| + |(E y (y + a)).2|)) / 2 ^ k :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => abs_localCoeff_le E a b
    _ = ∑ a, ∑ y, (|(E y (y + a)).1| + |(E y (y + a)).2|) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul]
        push_cast
        field_simp
    _ = entryL1 E := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        exact Fintype.sum_equiv (Equiv.addLeft y) _ _ fun a => rfl

/-- **Coefficient norm of the Pauli Hamiltonian of an embedded operator.** -/
theorem normBound_localPauliHam_le {k : ℕ} (addr : Fin k → ℕ) (E : GaussLocal k) :
    normBound (localPauliHam addr E) ≤ entryL1 E := by
  rw [normBound_localPauliHam]
  exact sum_abs_localCoeff_le E

/-! ## Denominators -/

/-- **Rational with a bounded denominator.** $q D$ is an integer. -/
def ScaledInt (D : ℕ) (q : ℚ) : Prop := ∃ z : ℤ, q * D = z

theorem scaledInt_zero (D : ℕ) : ScaledInt D 0 := ⟨0, by simp⟩

theorem scaledInt_one (D : ℕ) : ScaledInt D 1 := ⟨D, by simp⟩

theorem ScaledInt.add {D : ℕ} {p q : ℚ} (hp : ScaledInt D p) (hq : ScaledInt D q) :
    ScaledInt D (p + q) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  exact ⟨a + b, by push_cast; rw [add_mul, ha, hb]⟩

theorem ScaledInt.neg {D : ℕ} {p : ℚ} (hp : ScaledInt D p) : ScaledInt D (-p) := by
  obtain ⟨a, ha⟩ := hp
  exact ⟨-a, by push_cast; rw [neg_mul, ha]⟩

theorem ScaledInt.sub {D : ℕ} {p q : ℚ} (hp : ScaledInt D p) (hq : ScaledInt D q) :
    ScaledInt D (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem ScaledInt.int_mul {D : ℕ} {p : ℚ} (z : ℤ) (hp : ScaledInt D p) :
    ScaledInt D (z * p) := by
  obtain ⟨a, ha⟩ := hp
  exact ⟨z * a, by push_cast; rw [mul_assoc, ha]⟩

theorem ScaledInt.mul_int {D : ℕ} {p : ℚ} (z : ℤ) (hp : ScaledInt D p) :
    ScaledInt D (p * z) := by
  rw [mul_comm]
  exact hp.int_mul z

theorem ScaledInt.of_dvd {D D' : ℕ} {p : ℚ} (hp : ScaledInt D p) (h : D ∣ D') :
    ScaledInt D' p := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨c, rfl⟩ := h
  exact ⟨a * c, by push_cast; rw [← mul_assoc, ha]⟩

theorem ScaledInt.div {D c : ℕ} {p : ℚ} (hp : ScaledInt D p) (hc : c ≠ 0) :
    ScaledInt (c * D) (p / c) := by
  obtain ⟨a, ha⟩ := hp
  refine ⟨a, ?_⟩
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  push_cast
  rw [← ha]
  field_simp

theorem ScaledInt.sum {D : ℕ} {ι : Type*} (s : Finset ι) {f : ι → ℚ}
    (h : ∀ i ∈ s, ScaledInt D (f i)) : ScaledInt D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using scaledInt_zero D
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem ScaledInt.phaseRe {D : ℕ} {x y : ℚ} (hx : ScaledInt D x) (hy : ScaledInt D y)
    (w : ℕ) : ScaledInt D (iPowRe w x y) := by
  unfold iPowRe
  split_ifs
  exacts [hx, hy.neg, hx.neg, hy]

/-- **Operator with bounded denominators.** Every real and imaginary part of an entry becomes an
integer when multiplied by $D$. -/
def EntryScaled {k : ℕ} (D : ℕ) (E : GaussLocal k) : Prop :=
  ∀ y z, ScaledInt D (E y z).1 ∧ ScaledInt D (E y z).2

/-- **Denominators of the coefficients.** If every entry part of $M$ becomes an integer when
multiplied by $D$, every rational coefficient $c_{a,b}$ becomes an integer when multiplied by
$2^k D$. -/
theorem scaledInt_localCoeff {k D : ℕ} {E : GaussLocal k} (hE : EntryScaled D E)
    (a b : Fin k → ZMod 2) : ScaledInt (2 ^ k * D) (localCoeff E a b) := by
  unfold localCoeff
  have h := (ScaledInt.sum (D := D) Finset.univ fun y _ =>
    ((hE y (y + a)).1.phaseRe (hE y (y + a)).2 (∑ i, (a i).val * (b i).val)).int_mul
      ((-1 : ℤ) ^ (b ⬝ᵥ y).val)).div (c := 2 ^ k) (by positivity)
  push_cast at h
  exact h

theorem scaledInt_of_mem_localPauliHam {k D : ℕ} {addr : Fin k → ℕ} {E : GaussLocal k}
    (hE : EntryScaled D E) {t : ℚ × PauliString} (ht : t ∈ localPauliHam addr E) :
    ScaledInt (2 ^ k * D) t.1 := by
  obtain ⟨a, b, rfl⟩ := mem_localPauliHam ht
  exact scaledInt_localCoeff hE a b

/-! ## Building operators -/

/-- **Product of Gaussian rationals.** $(x + iy)(x' + iy')$. -/
def gMul (z w : ℚ × ℚ) : ℚ × ℚ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- **Identity operator.** -/
def oneG (k : ℕ) : GaussLocal k := fun y z => if y = z then (1, 0) else (0, 0)

/-- **Outer product of bit patterns.** $|p\rangle\langle q|$. -/
def outerG {k : ℕ} (p q : Fin k → ZMod 2) : GaussLocal k :=
  fun y z => if y = p ∧ z = q then (1, 0) else (0, 0)

/-- **Kronecker product.** The entry at $(y, z)$ is the product of the entry of the first
operator at the first $k$ bits and the entry of the second at the last $l$ bits. -/
def kronG {k l : ℕ} (E : GaussLocal k) (F : GaussLocal l) : GaussLocal (k + l) :=
  fun y z => gMul (E (fun i => y (Fin.castAdd l i)) (fun i => z (Fin.castAdd l i)))
    (F (fun j => y (Fin.natAdd k j)) (fun j => z (Fin.natAdd k j)))

/-- **Sum of operators.** -/
def addG {k : ℕ} (E F : GaussLocal k) : GaussLocal k := fun y z => E y z + F y z

/-- **Difference of operators.** -/
def subG {k : ℕ} (E F : GaussLocal k) : GaussLocal k := fun y z => E y z - F y z

/-- **Rational multiple of an operator.** -/
def smulG {k : ℕ} (c : ℚ) (E : GaussLocal k) : GaussLocal k :=
  fun y z => (c * (E y z).1, c * (E y z).2)

/-- **Conjugate transpose of an operator.** -/
def conjTG {k : ℕ} (E : GaussLocal k) : GaussLocal k := fun y z => ((E z y).1, -(E z y).2)

theorem gaussMatrix_oneG (k : ℕ) : gaussMatrix (oneG k) = 1 := by
  ext y z
  by_cases h : y = z
  · subst h
    simp [gaussMatrix, oneG, Complex.ext_iff]
  · simp [gaussMatrix, oneG, h, Matrix.one_apply_ne h, Complex.ext_iff]

theorem gaussMatrix_outerG {k : ℕ} (p q : Fin k → ZMod 2) :
    gaussMatrix (outerG p q) = localOuter p q := by
  ext y z
  simp only [gaussMatrix, outerG, localOuter]
  split_ifs <;> simp [Complex.ext_iff]

theorem gaussMatrix_kronG {k l : ℕ} (E : GaussLocal k) (F : GaussLocal l) :
    gaussMatrix (kronG E F) = localKron (gaussMatrix E) (gaussMatrix F) := by
  ext y z
  rw [localKron_apply]
  simp [gaussMatrix, kronG, gMul, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem gaussMatrix_addG {k : ℕ} (E F : GaussLocal k) :
    gaussMatrix (addG E F) = gaussMatrix E + gaussMatrix F := by
  ext y z
  simp [gaussMatrix, addG, Complex.ext_iff]

theorem gaussMatrix_subG {k : ℕ} (E F : GaussLocal k) :
    gaussMatrix (subG E F) = gaussMatrix E - gaussMatrix F := by
  ext y z
  simp [gaussMatrix, subG, Complex.ext_iff]

theorem gaussMatrix_smulG {k : ℕ} (c : ℚ) (E : GaussLocal k) :
    gaussMatrix (smulG c E) = (c : ℂ) • gaussMatrix E := by
  ext y z
  simp [gaussMatrix, smulG, Complex.ext_iff]

theorem gaussMatrix_conjTG {k : ℕ} (E : GaussLocal k) :
    gaussMatrix (conjTG E) = (gaussMatrix E)ᴴ := by
  ext y z
  simp [gaussMatrix, conjTG, Matrix.conjTranspose_apply, Complex.ext_iff]

theorem abs_gMul_le (z w : ℚ × ℚ) :
    |(gMul z w).1| + |(gMul z w).2| ≤ (|z.1| + |z.2|) * (|w.1| + |w.2|) := by
  simp only [gMul]
  have h1 := abs_sub (z.1 * w.1) (z.2 * w.2)
  have h2 := abs_add_le (z.1 * w.2) (z.2 * w.1)
  rw [abs_mul, abs_mul] at h1 h2
  nlinarith [abs_nonneg z.1, abs_nonneg z.2, abs_nonneg w.1, abs_nonneg w.2]

theorem entryL1_kronG_le {k l : ℕ} (E : GaussLocal k) (F : GaussLocal l) :
    entryL1 (kronG E F) ≤ entryL1 E * entryL1 F := by
  have hsplit : ∀ G : (Fin (k + l) → ZMod 2) → ℚ,
      ∑ y, G y = ∑ u : Fin k → ZMod 2, ∑ v : Fin l → ZMod 2, G (Fin.append u v) := by
    intro G
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.appendEquiv k l) _ _ fun p => rfl).symm
  have hA : ∀ u u' v v', |(kronG E F (Fin.append u v) (Fin.append u' v')).1| +
      |(kronG E F (Fin.append u v) (Fin.append u' v')).2| ≤
        (|(E u u').1| + |(E u u').2|) * (|(F v v').1| + |(F v v').2|) := by
    intro u u' v v'
    simpa [kronG, Fin.append_left, Fin.append_right] using abs_gMul_le (E u u') (F v v')
  calc entryL1 (kronG E F)
      = ∑ u, ∑ v, ∑ u', ∑ v', (|(kronG E F (Fin.append u v) (Fin.append u' v')).1| +
          |(kronG E F (Fin.append u v) (Fin.append u' v')).2|) := by
        unfold entryL1
        rw [hsplit]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hsplit _
    _ ≤ ∑ u, ∑ v, ∑ u', ∑ v', (|(E u u').1| + |(E u u').2|) * (|(F v v').1| + |(F v v').2|) := by
        gcongr with u _ v _ u' _ v' _
        exact hA u u' v v'
    _ = entryL1 E * entryL1 F := by
        unfold entryL1
        simp only [Finset.sum_mul_sum]

theorem entryL1_oneG (k : ℕ) : entryL1 (oneG k) = 2 ^ k := by
  have h : ∀ y z : Fin k → ZMod 2, |(oneG k y z).1| + |(oneG k y z).2| =
      if y = z then 1 else 0 := by
    intro y z
    unfold oneG
    split_ifs <;> simp
  simp only [entryL1, h, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, card_bitVec, nsmul_eq_mul, mul_one]
  push_cast
  rfl

theorem entryL1_outerG {k : ℕ} (p q : Fin k → ZMod 2) : entryL1 (outerG p q) = 1 := by
  have h : ∀ y z : Fin k → ZMod 2, |(outerG p q y z).1| + |(outerG p q y z).2| =
      if y = p then (if z = q then 1 else 0) else 0 := by
    intro y z
    unfold outerG
    by_cases hy : y = p <;> by_cases hz : z = q <;> simp [hy, hz]
  simp only [entryL1, h]
  simp

theorem entryL1_addG_le {k : ℕ} (E F : GaussLocal k) :
    entryL1 (addG E F) ≤ entryL1 E + entryL1 F := by
  unfold entryL1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [addG, Prod.fst_add, Prod.snd_add]
  linarith [abs_add_le (E y z).1 (F y z).1, abs_add_le (E y z).2 (F y z).2]

theorem entryL1_subG_le {k : ℕ} (E F : GaussLocal k) :
    entryL1 (subG E F) ≤ entryL1 E + entryL1 F := by
  unfold entryL1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [subG, Prod.fst_sub, Prod.snd_sub]
  linarith [abs_sub (E y z).1 (F y z).1, abs_sub (E y z).2 (F y z).2]

theorem entryL1_smulG {k : ℕ} (c : ℚ) (E : GaussLocal k) :
    entryL1 (smulG c E) = |c| * entryL1 E := by
  simp only [entryL1, smulG, abs_mul, Finset.mul_sum, mul_add]

theorem entryL1_conjTG {k : ℕ} (E : GaussLocal k) : entryL1 (conjTG E) = entryL1 E := by
  simp only [entryL1, conjTG, abs_neg]
  exact Finset.sum_comm

theorem entryScaled_oneG (D k : ℕ) : EntryScaled D (oneG k) := fun y z => by
  unfold oneG
  split_ifs
  exacts [⟨scaledInt_one D, scaledInt_zero D⟩, ⟨scaledInt_zero D, scaledInt_zero D⟩]

theorem entryScaled_outerG (D : ℕ) {k : ℕ} (p q : Fin k → ZMod 2) :
    EntryScaled D (outerG p q) := fun y z => by
  unfold outerG
  split_ifs
  exacts [⟨scaledInt_one D, scaledInt_zero D⟩, ⟨scaledInt_zero D, scaledInt_zero D⟩]

theorem EntryScaled.kronG {k l D : ℕ} {E : GaussLocal k} {F : GaussLocal l}
    (hE : EntryScaled D E) (hF : EntryScaled 1 F) : EntryScaled D (PauliForm.kronG E F) := by
  intro y z
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hF (fun j => y (Fin.natAdd k j)) (fun j => z (Fin.natAdd k j))
  obtain ⟨h1, h2⟩ := hE (fun i => y (Fin.castAdd l i)) (fun i => z (Fin.castAdd l i))
  simp only [Nat.cast_one, mul_one] at ha hb
  simp only [PauliForm.kronG, gMul, ha, hb]
  exact ⟨(h1.mul_int a).sub (h2.mul_int b), (h1.mul_int b).add (h2.mul_int a)⟩

theorem EntryScaled.addG {k D : ℕ} {E F : GaussLocal k} (hE : EntryScaled D E)
    (hF : EntryScaled D F) : EntryScaled D (PauliForm.addG E F) := fun y z =>
  ⟨(hE y z).1.add (hF y z).1, (hE y z).2.add (hF y z).2⟩

theorem EntryScaled.subG {k D : ℕ} {E F : GaussLocal k} (hE : EntryScaled D E)
    (hF : EntryScaled D F) : EntryScaled D (PauliForm.subG E F) := fun y z =>
  ⟨(hE y z).1.sub (hF y z).1, (hE y z).2.sub (hF y z).2⟩

theorem EntryScaled.conjTG {k D : ℕ} {E : GaussLocal k} (hE : EntryScaled D E) :
    EntryScaled D (PauliForm.conjTG E) := fun y z => ⟨(hE z y).1, (hE z y).2.neg⟩

theorem EntryScaled.half {k D : ℕ} {E : GaussLocal k} (hE : EntryScaled D E) :
    EntryScaled (2 * D) (smulG (1 / 2) E) := by
  intro y z
  have h2 : ∀ q : ℚ, (1 / 2 : ℚ) * q = q / ((2 : ℕ) : ℚ) := fun q => by push_cast; ring
  simp only [smulG, h2]
  exact ⟨(hE y z).1.div two_ne_zero, (hE y z).2.div two_ne_zero⟩

theorem EntryScaled.of_dvd {k D D' : ℕ} {E : GaussLocal k} (hE : EntryScaled D E)
    (h : D ∣ D') : EntryScaled D' E := fun y z => ⟨(hE y z).1.of_dvd h, (hE y z).2.of_dvd h⟩

end Cslib.Complexity.Classes.QMA.FeynmanKitaev.PauliForm
