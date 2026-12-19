/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.QuantumCodeDistance
import CSLibExt.Coding.QuantumCodeParameters

/-!
# Correction of located quantum errors

Fix the known set of erased qubits before choosing the recovery. Products of errors on that set
still act only there. Conversely, a Pauli on at most twice the unknown-error budget factors, up to
phase, into an adjoint product of two errors within budget. Arbitrary local matrices are included
by expanding the matrix units on the erased positions. This describes error operators on a fixed
register (after replacement); it does not model the physical loss or the readout of an erasure flag.

## Sources

* M. Grassl, Th. Beth and T. Pellizzari, *Codes for the quantum erasure channel*, Phys. Rev. A 56
  (1997), 33–38, §III.A, equations (1)–(4), arXiv:quant-ph/9610042.
* J. Preskill, *Lecture Notes for Physics 229*, Chapter 7, §7.3.2.
-/

@[expose] public section

open scoped Matrix
open Matrix MathlibExt.QuantumInformation.Finite.KnillLaflamme

namespace Cslib.CodingTheory.QuantumCode

open Cslib.CodingTheory.CSS

local notation "Bits" n => Fin n → ZMod 2
local notation "Op" n => Matrix (Bits n) (Bits n) ℂ

variable {n : ℕ}

/-- For a set `L` of qubit positions, the index pairs of the Pauli operators $X^a Z^b$ on `n` qubits
supported on `L`: the subtype $\{(a, b) \mid \forall i \notin L,\ a_i = 0 \wedge b_i = 0\}$ of pairs
of bit strings $a, b \in \mathbb{Z}_2^n$. -/
abbrev LocatedPauli (L : Finset (Fin n)) :=
  {e : (Bits n) × (Bits n) // ∀ i ∉ L, e.1 i = 0 ∧ e.2 i = 0}

/-- For a set `L` of qubit positions, the $\mathbb{C}$-linear span, among the complex matrices on
`n` qubits, of the Pauli operators $X^a Z^b$ with $(a, b)$ indexed by `LocatedPauli` at `L`, that
is, with $a_i = 0$ and $b_i = 0$ for every $i \notin L$. -/
noncomputable def locatedErrorSpace (L : Finset (Fin n)) : Submodule ℂ (Op n) :=
  Submodule.span ℂ (Set.range fun e : LocatedPauli L => pauli e.1.1 e.1.2)

private theorem weight_le_of_supported {a b : Bits n} {L : Finset (Fin n)}
    (h : ∀ i ∉ L, a i = 0 ∧ b i = 0) : pauliWeight a b ≤ L.card := by
  apply Finset.card_le_card
  intro i hi
  by_contra hout
  obtain ⟨ha, hb⟩ := h i hout
  exact (Finset.mem_filter.mp hi).2.elim (· ha) (· hb)

private theorem pauli_zero_zero_eq_one : pauli (0 : Bits n) 0 = 1 := by
  classical
  ext u v
  simp [pauli, CSS.sign_zero, Matrix.one_apply]

/-- Let `P` be an orthogonal projector ($P^{\mathsf H} = P$ and $P P = P$) on `n` qubits whose code
has distance at least `d`, and let `L` be a set of at most $d - 1$ qubits, where $d - 1$ is computed
in the natural numbers (so it is $0$ when $d = 0$). Then every matrix in the space
`locatedErrorSpace` at `L` is correctable on the code, all by one recovery channel. The recovery may
depend on `L`, not on the error in its span. -/
theorem isCorrectable_locatedErrorSpace_of_distance {P : Op n} (hP : Pᴴ = P) (hPP : P * P = P)
    {d : ℕ} (hd : HasDistanceAtLeast P d) (L : Finset (Fin n)) (hL : L.card ≤ d - 1) :
    IsCorrectable P (fun E : locatedErrorSpace L => (E : Op n)) := by
  have hf : IsCorrectable P (fun e : LocatedPauli L => pauli e.1.1 e.1.2) := by
    apply isCorrectable_of_knillLaflamme P hP hPP
    intro e f
    have hw : pauliWeight (e.1.1 + f.1.1) (e.1.2 + f.1.2) ≤ L.card := by
      apply weight_le_of_supported
      intro i hi
      obtain ⟨he, he'⟩ := e.2 i hi
      obtain ⟨hf, hf'⟩ := f.2 i hi
      simp [he, he', hf, hf']
    have hcomp : ∃ c : ℂ, P * pauli (e.1.1 + f.1.1) (e.1.2 + f.1.2) * P = c • P := by
      cases d with
      | zero => exact hasDistanceAtLeast_one hPP _ _ (by omega)
      | succ k => exact hd _ _ (by omega)
    obtain ⟨c, hc⟩ := hcomp
    refine ⟨CSS.sign (e.1.2 ⬝ᵥ (e.1.1 + f.1.1)) * c, ?_⟩
    rw [Matrix.mul_assoc P, conjTranspose_pauli_mul_pauli, Matrix.mul_smul, Matrix.smul_mul, hc,
      smul_smul]
  exact hf.of_forall_mem_span fun E => E.property

/-- Let `P` be an orthogonal projector ($P^{\mathsf H} = P$ and $P P = P$) on `n` qubits. If the
Pauli operators $X^a Z^b$ of weight at most `t` are correctable on the code, all by one recovery
channel, then the code has distance at least $2t + 1$. -/
theorem hasDistanceAtLeast_of_unknownErrors {P : Op n} (hP : Pᴴ = P) (hPP : P * P = P)
    {t : ℕ} (h : IsCorrectable P (fun e : {e : (Bits n) × (Bits n) //
      pauliWeight e.1 e.2 ≤ t} => pauli e.1.1 e.1.2)) : HasDistanceAtLeast P (2 * t + 1) := by
  classical
  intro a b hw
  let S := Finset.univ.filter fun i => a i ≠ 0 ∨ b i ≠ 0
  change S.card < 2 * t + 1 at hw
  obtain ⟨U, hU, hcard⟩ := Finset.exists_subset_card_eq (min_le_right t S.card)
  let left (v : Bits n) (i : Fin n) := if i ∈ U then v i else 0
  let right (v : Bits n) (i : Fin n) := if i ∈ U then 0 else v i
  have add_parts (v : Bits n) : left v + right v = v := by
    funext i
    by_cases hi : i ∈ U <;> simp [left, right, hi]
  have hleft : pauliWeight (left a) (left b) ≤ t := by
    refine (weight_le_of_supported (L := U) ?_).trans (hcard.le.trans (min_le_left _ _))
    intro i hi
    simp [left, hi]
  have hright : pauliWeight (right a) (right b) ≤ t := by
    refine (weight_le_of_supported (L := S \ U) ?_).trans ?_
    · intro i hi
      by_cases hmem : i ∈ U
      · simp [right, hmem]
      · have hn : i ∉ S := fun hs => hi (Finset.mem_sdiff.mpr ⟨hs, hmem⟩)
        simpa [right, hmem, S] using hn
    · rw [Finset.card_sdiff_of_subset hU, hcard]
      omega
  obtain ⟨c, hc⟩ := knillLaflamme_of_isCorrectable hP hPP h
    ⟨(left a, left b), hleft⟩ ⟨(right a, right b), hright⟩
  change P * (pauli (left a) (left b))ᴴ * pauli (right a) (right b) * P = c • P at hc
  rw [Matrix.mul_assoc P, conjTranspose_pauli_mul_pauli, add_parts, add_parts, Matrix.mul_smul,
    Matrix.smul_mul] at hc
  refine ⟨CSS.sign (left b ⬝ᵥ a) * c, ?_⟩
  have he := congrArg (fun X : Op n => CSS.sign (left b ⬝ᵥ a) • X) hc
  simpa only [smul_smul, sign_mul_self, one_smul] using he

/-- Let `P` be an orthogonal projector ($P^{\mathsf H} = P$ and $P P = P$) on `n` qubits such that
the Pauli operators $X^a Z^b$ of weight at most `t` are correctable on the code, all by one
recovery channel, and let `L` be a set of at most $2t$ qubits. Then every matrix in the space
`locatedErrorSpace` at `L` is correctable on the code, all by one recovery channel. -/
theorem isCorrectable_two_mul_located_of_unknownErrors {P : Op n} (hP : Pᴴ = P)
    (hPP : P * P = P) {t : ℕ} (h : IsCorrectable P (fun e : {e : (Bits n) × (Bits n) //
      pauliWeight e.1 e.2 ≤ t} => pauli e.1.1 e.1.2)) (L : Finset (Fin n))
    (hL : L.card ≤ 2 * t) : IsCorrectable P (fun E : locatedErrorSpace L => (E : Op n)) :=
  isCorrectable_locatedErrorSpace_of_distance hP hPP (hasDistanceAtLeast_of_unknownErrors hP hPP h)
    L (by simpa using hL)

/-- Extend a matrix on the specified qubits by identity on the others. Distinct outside bit
strings have zero matrix element; identical outside bit strings see the same local matrix. -/
noncomputable def onQubits (L : Finset (Fin n)) (M : Matrix (L → ZMod 2) (L → ZMod 2) ℂ) :
    Op n := Matrix.of fun u v => if ∀ i ∉ L, u i = v i then M (fun i => u i) (fun i => v i) else 0

private def extendBits (L : Finset (Fin n)) (x : L → ZMod 2) : Bits n :=
  fun i => if h : i ∈ L then x ⟨i, h⟩ else 0

-- Restrict the input columns of a Pauli matrix to one specified bit pattern on `s`.
private noncomputable def selected (a b y : Bits n) (s : Finset (Fin n)) : Op n := by
  classical
  exact Matrix.of fun u v => if ∀ i ∈ s, v i = y i then pauli a b u v else 0

private theorem sign_project (w y : ZMod 2) (z : ℂ) :
    (if w = y then z else 0) = (2 : ℂ)⁻¹ * z + (CSS.sign y / 2) * (CSS.sign w * z) := by
  have digit (d : ZMod 2) : d = 0 ∨ d = 1 := by
    fin_cases d
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases digit w with rfl | rfl <;> rcases digit y with rfl | rfl <;>
    simp [CSS.sign_zero, CSS.sign_one] <;> ring

private theorem selected_mem (L : Finset (Fin n)) (a b y : Bits n) (s : Finset (Fin n))
    (hs : s ⊆ L) (hsupp : ∀ i ∉ L, a i = 0 ∧ b i = 0) : selected a b y s ∈ locatedErrorSpace L := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty =>
    have he : selected a b y ∅ = pauli a b := by ext; simp [selected]
    rw [he]
    exact Submodule.subset_span ⟨⟨(a, b), hsupp⟩, rfl⟩
  | @insert i s hi ih =>
    have hiL : i ∈ L := hs (Finset.mem_insert_self _ _)
    have hsL : s ⊆ L := fun j hj => hs (Finset.mem_insert_of_mem hj)
    let e : Bits n := Pi.single i 1
    have he (k : Fin n) (hk : k ∉ L) : e k = 0 := by
      have hki : k ≠ i := fun h => hk (h ▸ hiL)
      simp [e, Pi.single_eq_of_ne hki]
    have hsum : selected a b y (insert i s) = (2 : ℂ)⁻¹ • selected a b y s +
        (CSS.sign (y i) / 2) • selected a (b + e) y s := by
      ext u v
      by_cases hpat : ∀ k ∈ s, v k = y k
      · simp only [selected, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
          Finset.forall_mem_insert, and_iff_left hpat, ite_eq_left hpat, smul_eq_mul]
        by_cases hrow : u = v + a
        · simpa [pauli, hrow, add_dotProduct, e, single_dotProduct, CSS.sign_add,
            mul_comm (CSS.sign (v i))] using sign_project (v i) (y i) (CSS.sign (b ⬝ᵥ v))
        · simp [pauli, hrow]
      · have hbad : ¬ ∀ k ∈ insert i s, v k = y k := fun hk =>
          hpat fun k hks => hk k (Finset.mem_insert_of_mem hks)
        simp only [selected, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
          ite_eq_right hpat, ite_eq_right hbad, smul_zero, add_zero]
    rw [hsum]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (ih b hsL hsupp))
      (Submodule.smul_mem _ _ (ih (b + e) hsL (fun k hk =>
        ⟨(hsupp k hk).1, by simp [(hsupp k hk).2, he k hk]⟩)))

private noncomputable def localUnit (L : Finset (Fin n)) (x y : L → ZMod 2) : Op n := by
  classical
  exact selected (extendBits L (x - y)) 0 (extendBits L y) L

private theorem localUnit_apply (L : Finset (Fin n)) (x y : L → ZMod 2) (u v : Bits n) :
    localUnit L x y u v = if (∀ i ∉ L, u i = v i) ∧ (fun i : L => u i) = x ∧
      (fun i : L => v i) = y then 1 else 0 := by
  classical
  have hm : (∀ i ∈ L, v i = extendBits L y i) ↔ (fun i : L => v i) = y := by
    constructor
    · intro h
      exact funext fun i => by simpa [extendBits, i.property] using h i i.property
    · intro h i hi
      simpa [extendBits, hi] using congrFun h ⟨i, hi⟩
  by_cases hv : (fun i : L => v i) = y
  · have hd : u = v + extendBits L (x - y) ↔
        (∀ i ∉ L, u i = v i) ∧ (fun i : L => u i) = x := by
      constructor
      · rintro rfl
        refine ⟨fun i hi => by simp [extendBits, hi], funext fun i => ?_⟩
        simp [extendBits, i.property, show v i = y i from congrFun hv i]
      · rintro ⟨hout, hu⟩
        funext i
        by_cases hi : i ∈ L
        · simp [extendBits, hi, show u i = x ⟨i, hi⟩ from congrFun hu ⟨i, hi⟩,
            show v i = y ⟨i, hi⟩ from congrFun hv ⟨i, hi⟩]
        · simp [extendBits, hi, hout i hi]
    simp [localUnit, selected, hm, hv, pauli, hd, CSS.sign_zero]
  · simp [localUnit, selected, hm, hv]

/-- Every matrix on the erased qubits, tensored with identity elsewhere, belongs to the supported
Pauli span. Thus arbitrary local Kraus operators, not only Paulis, satisfy the span condition. -/
theorem onQubits_mem_locatedErrorSpace (L : Finset (Fin n))
    (M : Matrix (L → ZMod 2) (L → ZMod 2) ℂ) :
    onQubits L M ∈ locatedErrorSpace L := by
  classical
  have he : onQubits L M = ∑ x, ∑ y, M x y • localUnit L x y := by
    ext u v
    by_cases hout : ∀ i ∉ L, u i = v i
    · simp only [onQubits, Matrix.of_apply, ite_eq_left hout, Matrix.sum_apply, Matrix.smul_apply,
        localUnit_apply, and_iff_right hout, smul_eq_mul, mul_ite, mul_one, mul_zero]
      symm
      rw [Finset.sum_eq_single (fun i : L => u i)]
      · simp
      · intro x _ hx
        simp [Ne.symm hx]
      · simp
    · simp [onQubits, Matrix.sum_apply, localUnit_apply, hout]
  rw [he]
  exact Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ =>
    Submodule.smul_mem _ _ (selected_mem L _ _ _ L (Finset.Subset.refl L) fun i hi =>
      ⟨by simp [extendBits, hi], rfl⟩)

/-- Let `P` be an orthogonal projector ($P^{\mathsf H} = P$ and $P P = P$) on `n` qubits whose code
has distance at least `d`, and let `L` be a set of at most $d - 1$ qubits, where $d - 1$ is computed
in the natural numbers. Then one recovery channel corrects every local matrix on `L` extended by the
identity on the complement (`onQubits` at `L`). In particular the recovery does not depend on a
choice of local Kraus family. -/
theorem isCorrectable_onQubits_of_distance {P : Op n} (hP : Pᴴ = P) (hPP : P * P = P)
    {d : ℕ} (hd : HasDistanceAtLeast P d) (L : Finset (Fin n)) (hL : L.card ≤ d - 1) :
    IsCorrectable P (onQubits L) := by
  obtain ⟨N, R, hR, hall⟩ := isCorrectable_locatedErrorSpace_of_distance hP hPP hd L hL
  exact ⟨N, R, hR, fun r M => hall r ⟨_, onQubits_mem_locatedErrorSpace L M⟩⟩

end Cslib.CodingTheory.QuantumCode
