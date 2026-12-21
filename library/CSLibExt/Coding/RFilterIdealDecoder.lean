/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.QuantumCodeParameters
public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.Kraus
import CSLibExt.Coding.PauliGroup
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Matrix.Basis

/-!
# Filters and ideal decoding of a quantum code

Use an orthonormal frame both for the filter (its range projector) and for encoding
(the frame itself). Follow the recovery from `isCorrectable_of_hasDistanceAtLeast`
by a trace-preserving extension of the inverse encoding on the code. The Kraus formula
on arbitrary logical operators is derived here; it models the input-output behavior,
not a gate-level implementation of the decoder.

## References

* [D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
  computation* (arXiv:0904.2557v1, §4.2, Definition 1, p. 19)][gottesman2010introduction].
-/

noncomputable section

open scoped Matrix
open Matrix CompletelyPositiveMap
open Cslib.CodingTheory.QuantumCode Cslib.CodingTheory.CSS

namespace WantedExt.QuantumInformation.RFilterIdealDecoderWanted

section

variable {H L : Type*} [Fintype H] [DecidableEq H] [Fintype L] [DecidableEq L]

-- Put an orthonormal basis of the given subspace in the columns of a matrix.
omit [DecidableEq H] in
private theorem exists_frame (S : Submodule ℂ (H → ℂ)) (h : Module.finrank ℂ S = Fintype.card L) :
    ∃ E : Matrix H L ℂ, Eᴴ * E = 1 ∧ LinearMap.range (Matrix.toLin' E) = S := by
  classical
  let e := (WithLp.linearEquiv 2 ℂ (H → ℂ)).symm
  let T := S.map e.toLinearMap
  have hd : Module.finrank ℂ T = Fintype.card L := (e.finrank_map_eq S).trans h
  let b := (stdOrthonormalBasis ℂ T).reindex (Fintype.equivFinOfCardEq hd.symm).symm
  let f := T.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let E := Matrix.toEuclideanLin.symm f.toLinearMap
  have hf : Matrix.toEuclideanLin E = f.toLinearMap := LinearEquiv.apply_symm_apply _ _
  refine ⟨E, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hf,
      Matrix.toLpLin_one, f.adjoint_comp_self']
  · have hr : LinearMap.range (Matrix.toEuclideanLin E) = T := by
      rw [hf]
      change LinearMap.range (T.subtype ∘ₗ b.repr.symm.toLinearEquiv.toLinearMap) = T
      rw [LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.mpr b.repr.symm.surjective), Submodule.range_subtype]
    ext x
    have hx : e x ∈ LinearMap.range (Matrix.toEuclideanLin E) ↔ x ∈ S := by
      rw [hr, show T = S.comap e.symm.toLinearMap from Submodule.map_equiv_eq_comap_symm e S]
      simp
    rw [← hx]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨WithLp.toLp 2 y, rfl⟩
    · rintro ⟨y, hy⟩
      exact ⟨y.ofLp, congrArg WithLp.ofLp hy⟩

-- Complete Eᴴ to a channel: send the complementary space to the fixed basis state z.
private theorem exists_readout (E : Matrix H L ℂ) (hE : Eᴴ * E = 1) (z : L) :
    ∃ B : Option H → Matrix L H ℂ, ∑ j, (B j)ᴴ * B j = 1 ∧
      ∀ j, ∃ c : ℂ, B j * E = c • (1 : Matrix L L ℂ) := by
  let F := 1 - E * Eᴴ
  have hFE : F * E = 0 := by
    simp only [F, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hE, Matrix.mul_one, sub_self]
  have hF : Fᴴ = F := by simp [F]
  let B : Option H → Matrix L H ℂ
    | none => Eᴴ
    | some i => Matrix.single z i (1 : ℂ) * F
  refine ⟨B, ?_, ?_⟩
  · have term (i : H) : (B (some i))ᴴ * B (some i) = F * Matrix.single i i 1 * F := by
      simp only [B, conjTranspose_mul, hF, conjTranspose_single, star_one]
      rw [← Matrix.mul_assoc, Matrix.mul_assoc F, single_mul_single_same, one_mul]
    rw [Fintype.sum_option, show B none = Eᴴ from rfl, conjTranspose_conjTranspose]
    simp only [term, ← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.sum_single_one, Matrix.mul_one]
    have hFF : F * F = F := by
      change F * (1 - E * Eᴴ) = F
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hFE, Matrix.zero_mul, sub_zero]
    rw [hFF]
    exact add_sub_cancel _ _
  · rintro (_ | i)
    · exact ⟨1, by simp [B, hE]⟩
    · exact ⟨0, by simp [B, Matrix.mul_assoc, hFE]⟩

variable {ι : Type*} [Fintype ι]

-- Applying a complete Kraus family to X preserves its Gram matrix in the sum.
omit [DecidableEq L] in
private theorem sum_gram (K : ι → Matrix L H ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    {J : Type*} (X : Matrix H J ℂ) :
    ∑ i, (K i * X)ᴴ * (K i * X) = Xᴴ * X := by
  calc
    _ = Xᴴ * (∑ i, (K i)ᴴ * K i) * X := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
    _ = Xᴴ * X := by rw [hK, Matrix.mul_one]

-- Each branch acts by a scalar, so its contribution is its Gram matrix times ρ.
private theorem decode_of_scalar (D : ι → Matrix L H ℂ) (hD : ∑ i, (D i)ᴴ * D i = 1)
    (X : Matrix H L ℂ) (hX : Xᴴ * X = 1)
    (h : ∀ i, ∃ c : ℂ, D i * X = c • (1 : Matrix L L ℂ)) (ρ : Matrix L L ℂ) :
    krausLinearMap D (X * ρ * Xᴴ) = ρ := by
  rw [krausLinearMap_apply]
  calc
    _ = (∑ i, (D i * X)ᴴ * (D i * X)) * ρ := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨c, hc⟩ := h i
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Xᴴ,
        ← conjTranspose_mul, hc, conjTranspose_smul]
      simp only [conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one]
      exact smul_comm (star c) c ρ
    _ = ρ := by rw [sum_gram D hD, hX, Matrix.one_mul]

end

/-- **The $r$-filter and the ideal decoder.** Fix an $[[n,1,2t+1]]$ code $Q$, not necessarily a
stabilizer code, given by `IsNKDQuantumCode n 1 (2*t+1) Q`. For $r \ge 0$ (modelled by $r : ℕ$)
the $r$-filter is the orthogonal projector $P_r$ onto the span of all $U|\psi\rangle$ with
$|\psi\rangle \in Q$ a codeword and $U = X^a Z^b$ (`pauli a b`) a Pauli error of weight
`pauliWeight a b ≤ r`: $P_r^H = P_r$, $P_r P_r = P_r$ and
$\mathrm{range}(P_r) = \mathrm{span}\,\{U|\psi\rangle\}$. The ideal decoder is the fixed
error-correcting decoding circuit with no faulty locations, modelled here as a quantum channel
from the $n$-qubit block to one qubit: an isometric encoding $E$ with $E^H E = I$ and
$\mathrm{range}(E) = Q$, together with a finite Kraus family
$R : \mathrm{Fin}\,K \to M_{2 \times 2^n}$ satisfying the trace-preservation condition
$\sum_k R_k^H R_k = I$, whose channel $\rho \mapsto \sum_k R_k \rho R_k^H$
(`CompletelyPositiveMap.krausLinearMap R`, hence completely positive) sends every
Pauli-corrupted encoded operator $U E \rho E^H U^H$ with `pauliWeight a b ≤ t` back to $\rho$,
for every logical operator $\rho$ and hence every density matrix, so a global phase added by a
degenerate error does not matter. The syndrome measurement and discarded ancillas of the decoding
circuit are absorbed into the Kraus operators. Such a channel exists because distance $2t+1$
yields the Knill–Laflamme conditions (`isCorrectable_of_hasDistanceAtLeast`). Basis states of $n$
qubits are indexed by `Fin n → ZMod 2` (and `Fin 1 → ZMod 2` for one qubit).

Source: D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), arXiv:0904.2557,
Section 4.2, Definition 1 and the discussion after it. -/
public def rFilterIdealDecoder (n t r : ℕ)
    (Q : Submodule ℂ ((Fin n → ZMod 2) → ℂ))
    (hQ : IsNKDQuantumCode n 1 (2 * t + 1) Q) :
    { p : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ ×
        (Matrix (Fin n → ZMod 2) (Fin 1 → ZMod 2) ℂ ×
          (Σ K : ℕ, Fin K → Matrix (Fin 1 → ZMod 2) (Fin n → ZMod 2) ℂ)) //
      p.1ᴴ = p.1 ∧
      p.1 * p.1 = p.1 ∧
      LinearMap.range (Matrix.toLin' p.1) =
        Submodule.span ℂ
          { y : (Fin n → ZMod 2) → ℂ |
            ∃ ψ : (Fin n → ZMod 2) → ℂ, ψ ∈ Q ∧
              ∃ a b : Fin n → ZMod 2,
                pauliWeight a b ≤ r ∧ y = (pauli a b) *ᵥ ψ } ∧
      p.2.1ᴴ * p.2.1 = 1 ∧
      LinearMap.range (Matrix.toLin' p.2.1) = Q ∧
      (∑ k : Fin p.2.2.1, (p.2.2.2 k)ᴴ * p.2.2.2 k) = 1 ∧
      ∀ ρ : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ,
        ∀ a b : Fin n → ZMod 2, pauliWeight a b ≤ t →
          CompletelyPositiveMap.krausLinearMap p.2.2.2
            ((pauli a b) * (p.2.1 * ρ * p.2.1ᴴ) * (pauli a b)ᴴ) = ρ } := by
  apply Classical.choice
  let S := Submodule.span ℂ
    { y : (Fin n → ZMod 2) → ℂ | ∃ ψ ∈ Q, ∃ a b : Fin n → ZMod 2,
      pauliWeight a b ≤ r ∧ y = pauli a b *ᵥ ψ }
  obtain ⟨W, hW, hWS⟩ := exists_frame (L := Fin (Module.finrank ℂ S)) S (by simp)
  obtain ⟨_, _, _, hdim, P, hP, hPP, hPQ, hd, _⟩ := hQ
  obtain ⟨E, hE, hEQ⟩ := exists_frame (L := Fin 1 → ZMod 2) Q (by simp [hdim])
  have hPE : P * E = E := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul]
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, hy⟩ : Matrix.toLin' E x ∈ LinearMap.range (Matrix.toLin' P) := by
      rw [hPQ, ← hEQ]
      exact ⟨x, rfl⟩
    rw [LinearMap.comp_apply, ← hy, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, hPP]
  -- First recover the codeword, then read out the logical qubit.
  obtain ⟨N, R, hR, hcorr⟩ := isCorrectable_of_hasDistanceAtLeast hP hPP hd
  obtain ⟨B, hB, hBE⟩ := exists_readout E hE 0
  let D := krausCompFamily R B
  let e := Fintype.equivFin (Fin N × Option (Fin n → ZMod 2))
  have hD : ∑ i, (D i)ᴴ * D i = 1 := by
    rw [Fintype.sum_prod_type]
    simpa only [D, krausCompFamily, sum_gram B hB] using hR
  refine ⟨⟨⟨W * Wᴴ, E, _, D ∘ e.symm⟩, ?_, ?_, ?_, hE, hEQ, ?_, ?_⟩⟩
  · simp
  · change W * Wᴴ * (W * Wᴴ) = W * Wᴴ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
  · change LinearMap.range (Matrix.toLin' (W * Wᴴ)) = S
    rw [Matrix.toLin'_mul, LinearMap.range_comp_of_range_eq_top _ _, hWS]
    exact LinearMap.range_eq_top.mpr (LinearMap.surjective_of_comp_eq_id (Matrix.toLin' W) _
      (by rw [← Matrix.toLin'_mul, hW, Matrix.toLin'_one]))
  · exact (Equiv.sum_comp e.symm fun i => (D i)ᴴ * D i).trans hD
  · intro ρ a b hw
    have hU : (pauli a b)ᴴ * pauli a b = 1 := by
      simpa [Cslib.CodingTheory.PauliGroup.toMatrix, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp
          (Cslib.CodingTheory.PauliGroup.toMatrix_mem_unitaryGroup ⟨0, a, b⟩)
    have hX : (pauli a b * E)ᴴ * (pauli a b * E) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pauli a b)ᴴ, hU,
        Matrix.one_mul, hE]
    change krausLinearMap (D ∘ e.symm) (pauli a b * (E * ρ * Eᴴ) * (pauli a b)ᴴ) = ρ
    rw [krausLinearMap_reindexEquiv, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ Eᴴ, ← conjTranspose_mul]
    refine decode_of_scalar D hD _ hX ?_ ρ
    rintro ⟨i, j⟩
    obtain ⟨c, hc⟩ := hcorr i ⟨(a, b), Nat.add_le_add_right (Nat.mul_le_mul_left 2 hw) 1⟩
    change R i * pauli a b * P = c • P at hc
    obtain ⟨d, hd⟩ := hBE j
    refine ⟨c * d, ?_⟩
    change B j * R i * (pauli a b * E) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R i), ← hPE, ← Matrix.mul_assoc _ P, hc,
      Matrix.smul_mul, hPE, Matrix.mul_smul, hd, smul_smul]

end WantedExt.QuantumInformation.RFilterIdealDecoderWanted
