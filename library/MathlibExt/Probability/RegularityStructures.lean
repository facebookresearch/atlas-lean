/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Hairer's regularity structures

A regularity structure $(A, T, G)$ consists of an index set $A$ of homogeneities, a model space
$T = \bigoplus_{\alpha \in A} T_\alpha$ graded by Banach spaces, and a structure group $G$ of
linear automorphisms of $T$ that fix the unit of $T_0$ and are upper triangular for the grading.
The polynomial regularity structure on $\mathbb{R}^d$ with a scaling $\mathfrak{s}$ is its basic
example: there $A = \mathbb{N}$, $T$ is the space of polynomials in $d$ variables graded by scaled
degree, and $G$ is the group of translations of the variables.

## Main definitions

* `RegularityStructure`: a regularity structure $(A, T, G)$.
* `polynomialRegularityStructure`: the polynomial regularity structure on $\mathbb{R}^d$.

## References

* M. Hairer, *A theory of regularity structures*, arXiv:1303.5113v1 (2013), Definition 2.1
  and Section 2.2.
* M. Hairer, *A theory of regularity structures*, Invent. Math. 198 (2014), 269–504 (not read).
* P. K. Friz and M. Hairer, *A Course on Rough Paths: With an Introduction to Regularity
  Structures*, 2nd ed., Universitext, Springer (2020), Chapter 13 (not read).
-/

@[expose] public section

open scoped DirectSum
open MvPolynomial

namespace MathlibExt.Probability.RegularityStructures

universe u

/-- **Hairer's regularity structure $(A, T, G)$.** A regularity structure consists of:

1. an index set $A \subset \mathbb{R}$ that is bounded below, contains $0$, and is locally finite:
   $A \cap (-\infty, \gamma]$ is finite for every real $\gamma$;
2. a model space $T = \bigoplus_{\alpha \in A} T_\alpha$, the direct sum of real Banach spaces
   $T_\alpha$, whose elements are the finite sums $\sum_\alpha \tau_\alpha$ with
   $\tau_\alpha \in T_\alpha$, such that $T_0$ is spanned by a nonzero unit $\mathbf{1}$;
3. a structure group $G$ of linear automorphisms $\Gamma$ of $T$, each of whose components
   $T_\alpha \to T_\beta$ is continuous, such that $\Gamma \mathbf{1} = \mathbf{1}$ and
   $\Gamma \tau - \tau \in \bigoplus_{\beta \in A,\, \beta < \alpha} T_\beta$ for every
   $\alpha \in A$ and every $\tau \in T_\alpha$.

Source: M. Hairer, *A theory of regularity structures*, arXiv:1303.5113v1 (2013), the version
read, Definition 2.1 (pp. 18–19), which is stated there for a group of linear operators on $T$,
with no continuity condition. -/
structure RegularityStructure : Type (u + 1) where
  /-- The index set $A \subset \mathbb{R}$ of a regularity structure. -/
  A : Set ℝ
  bddBelow_A : BddBelow A
  finite_A_inter_Iic : ∀ γ : ℝ, (A ∩ Set.Iic γ).Finite
  zero_mem_A : (0 : ℝ) ∈ A
  /-- The graded pieces $T_\alpha$, $\alpha \in A$, of the model space of a regularity structure. -/
  T : A → Type u
  /-- The norm of each graded piece $T_\alpha$ of the model space of a regularity structure. -/
  [instNormedAddCommGroup : ∀ α, NormedAddCommGroup (T α)]
  /-- The real normed space structure of each graded piece $T_\alpha$ of a regularity structure. -/
  [instNormedSpace : ∀ α, NormedSpace ℝ (T α)]
  [completeSpace_T : ∀ α, CompleteSpace (T α)]
  /-- The unit $\mathbf{1}$ of the piece $T_0$ of the model space of a regularity structure. -/
  unit : T ⟨0, zero_mem_A⟩
  unit_ne_zero : unit ≠ 0
  exists_eq_smul_unit : ∀ τ : T ⟨0, zero_mem_A⟩, ∃ c : ℝ, τ = c • unit
  /-- The structure group $G$ of a regularity structure, a group of linear automorphisms of the
  model space $T = \bigoplus_{\alpha \in A} T_\alpha$. -/
  G : Subgroup ((⨁ α, T α) ≃ₗ[ℝ] ⨁ α, T α)
  continuous_apply_of : ∀ Γ ∈ G, ∀ α β : A, Continuous fun τ : T α => Γ (DirectSum.of T α τ) β
  map_unit : ∀ Γ ∈ G,
    Γ (DirectSum.of T ⟨0, zero_mem_A⟩ unit) = DirectSum.of T ⟨0, zero_mem_A⟩ unit
  sub_apply_eq_zero : ∀ Γ ∈ G, ∀ (α : A) (τ : T α) (β : A), (α : ℝ) ≤ β →
    (Γ (DirectSum.of T α τ) - DirectSum.of T α τ) β = 0

attribute [instance] RegularityStructure.instNormedAddCommGroup
  RegularityStructure.instNormedSpace RegularityStructure.completeSpace_T

section Polynomial

variable {d : ℕ} {𝔰 : Fin d → ℕ}

-- The scaled degree `∑ i, 𝔰 i * k i` of a multi-index `k`.
@[nolint docBlame]
def scaledDegree (𝔰 : Fin d → ℕ) (k : Fin d → ℕ) : ℕ :=
  ∑ i, 𝔰 i * k i

-- The multi-indices of scaled degree `n` whose entries are at most `n`; for a scaling with
-- positive entries these are all multi-indices of scaled degree `n` (`mem_multiIndices`).
@[nolint docBlame]
def multiIndices (𝔰 : Fin d → ℕ) (n : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (n + 1)).filter fun k => scaledDegree 𝔰 k = n

-- The finite set `multiIndices 𝔰 n` holds exactly the multi-indices of scaled degree `n`.
theorem mem_multiIndices (h𝔰 : ∀ i, 0 < 𝔰 i) {n : ℕ} {k : Fin d → ℕ} :
    k ∈ multiIndices 𝔰 n ↔ scaledDegree 𝔰 k = n := by
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have h1 : k i ≤ 𝔰 i * k i := Nat.le_mul_of_pos_left _ (h𝔰 i)
  have h2 : 𝔰 i * k i ≤ scaledDegree 𝔰 k :=
    Finset.single_le_sum (f := fun j => 𝔰 j * k j) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

private theorem scaledDegree_add (k l : Fin d → ℕ) :
    scaledDegree 𝔰 (k + l) = scaledDegree 𝔰 k + scaledDegree 𝔰 l := by
  simp [scaledDegree, mul_add, Finset.sum_add_distrib]

private theorem scaledDegree_single (i : Fin d) :
    scaledDegree 𝔰 ⇑(Finsupp.single i 1) = 𝔰 i := by
  simp [scaledDegree, Finsupp.single_apply]

-- The index set `ℕ ⊂ ℝ` of the polynomial regularity structure.
@[nolint docBlame]
def natIndices : Set ℝ :=
  Set.range ((↑) : ℕ → ℝ)

private theorem natCast_floor_eq (α : natIndices) : ((⌊(α : ℝ)⌋₊ : ℕ) : ℝ) = α := by
  obtain ⟨n, hn⟩ := α.2
  rw [← hn, Nat.floor_natCast]

-- The piece of the polynomial model space at the index `α`: the coefficient vectors indexed by
-- the multi-indices of scaled degree `α`, with the largest absolute value as norm.
@[nolint docBlame]
abbrev PolyPiece (𝔰 : Fin d → ℕ) (α : natIndices) : Type :=
  ↥(multiIndices 𝔰 ⌊(α : ℝ)⌋₊) → ℝ

-- The polynomial with the given coefficient vectors.
@[nolint docBlame]
noncomputable def toPoly (𝔰 : Fin d → ℕ) : (⨁ α, PolyPiece 𝔰 α) →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  DirectSum.toModule ℝ natIndices _ fun α =>
    Fintype.linearCombination ℝ fun k : ↥(multiIndices 𝔰 ⌊(α : ℝ)⌋₊) =>
      monomial (Finsupp.equivFunOnFinite.symm k.1) 1

private theorem toPoly_of (α : natIndices) (x : PolyPiece 𝔰 α) :
    toPoly 𝔰 (DirectSum.of (PolyPiece 𝔰) α x) =
      ∑ k, x k • monomial (Finsupp.equivFunOnFinite.symm k.1) 1 := by
  rw [← DirectSum.lof_eq_of ℝ, toPoly, DirectSum.toModule_lof, Fintype.linearCombination_apply]

-- The index of the piece that holds the monomial `X ^ m`.
@[nolint docBlame]
def degreeIndex (𝔰 : Fin d → ℕ) (m : Fin d →₀ ℕ) : natIndices :=
  ⟨(scaledDegree 𝔰 ⇑m : ℝ), _, rfl⟩

-- The exponent of the monomial `X ^ m` is a multi-index of the piece `degreeIndex 𝔰 m`.
theorem mem_multiIndices_degreeIndex (h𝔰 : ∀ i, 0 < 𝔰 i) (m : Fin d →₀ ℕ) :
    ⇑m ∈ multiIndices 𝔰 ⌊((degreeIndex 𝔰 m : natIndices) : ℝ)⌋₊ := by
  simp only [degreeIndex, Nat.floor_natCast]
  exact (mem_multiIndices h𝔰).2 rfl

-- The coefficient vector of the monomial `X ^ m`.
@[nolint docBlame]
noncomputable def monomialVec (h𝔰 : ∀ i, 0 < 𝔰 i) (m : Fin d →₀ ℕ) : ⨁ α, PolyPiece 𝔰 α :=
  DirectSum.of (PolyPiece 𝔰) (degreeIndex 𝔰 m)
    (Pi.single ⟨⇑m, mem_multiIndices_degreeIndex h𝔰 m⟩ 1)

-- The coefficient vectors of a polynomial.
@[nolint docBlame]
noncomputable def ofPoly (h𝔰 : ∀ i, 0 < 𝔰 i) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] ⨁ α, PolyPiece 𝔰 α :=
  Finsupp.linearCombination ℝ (monomialVec h𝔰) ∘ₗ (basisMonomials (Fin d) ℝ).repr.toLinearMap

-- `ofPoly` sends the monomial `X ^ m` to its coefficient vector.
theorem ofPoly_monomial (h𝔰 : ∀ i, 0 < 𝔰 i) (m : Fin d →₀ ℕ) :
    ofPoly h𝔰 (monomial m 1) = monomialVec h𝔰 m := by
  have : (monomial m 1 : MvPolynomial (Fin d) ℝ) = basisMonomials (Fin d) ℝ m := by simp
  rw [this, ofPoly, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
    Finsupp.linearCombination_single, one_smul]

-- `toPoly` sends the coefficient vector of `X ^ m` back to `X ^ m`.
theorem toPoly_monomialVec (h𝔰 : ∀ i, 0 < 𝔰 i) (m : Fin d →₀ ℕ) :
    toPoly 𝔰 (monomialVec h𝔰 m) = monomial m 1 := by
  rw [monomialVec, ← DirectSum.lof_eq_of ℝ, toPoly, DirectSum.toModule_lof,
    Fintype.linearCombination_apply_single, one_smul, Finsupp.equivFunOnFinite_symm_coe]

private theorem of_single_congr {α β : natIndices} (h : α = β) (k : ↥(multiIndices 𝔰 ⌊(α : ℝ)⌋₊))
    (k' : ↥(multiIndices 𝔰 ⌊(β : ℝ)⌋₊)) (hk : k.1 = k'.1) (c : ℝ) :
    DirectSum.of (PolyPiece 𝔰) α (Pi.single k c) =
      DirectSum.of (PolyPiece 𝔰) β (Pi.single k' c) := by
  subst h
  obtain rfl : k = k' := Subtype.ext hk
  rfl

-- `toPoly` is a left inverse of `ofPoly`.
theorem toPoly_comp_ofPoly (h𝔰 : ∀ i, 0 < 𝔰 i) :
    toPoly 𝔰 ∘ₗ ofPoly h𝔰 = LinearMap.id :=
  (basisMonomials (Fin d) ℝ).ext fun m => by
    simp only [coe_basisMonomials, LinearMap.comp_apply, ofPoly_monomial, toPoly_monomialVec,
      LinearMap.id_apply]

-- `ofPoly` is a left inverse of `toPoly`.
theorem ofPoly_comp_toPoly (h𝔰 : ∀ i, 0 < 𝔰 i) :
    ofPoly h𝔰 ∘ₗ toPoly 𝔰 = LinearMap.id := by
  refine DirectSum.linearMap_ext ℝ fun α => LinearMap.pi_ext fun k c => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of]
  rw [toPoly_of]
  have hsum : ∑ k', (Pi.single k c : PolyPiece 𝔰 α) k' •
      (monomial (Finsupp.equivFunOnFinite.symm k'.1) 1 : MvPolynomial (Fin d) ℝ) =
      c • monomial (Finsupp.equivFunOnFinite.symm k.1) 1 := by
    rw [Fintype.sum_eq_single k fun k' hk' => by simp [hk']]
    simp
  rw [hsum, map_smul, ofPoly_monomial, monomialVec, ← DirectSum.of_smul, ← Pi.single_smul,
    smul_eq_mul, mul_one]
  refine of_single_congr (Subtype.ext ?_) _ _ ?_ c
  · simp only [degreeIndex, Finsupp.coe_equivFunOnFinite_symm]
    rw [(mem_multiIndices h𝔰).1 k.2]
    exact natCast_floor_eq α
  · simp

-- The model space of the polynomial regularity structure, identified with the polynomials.
@[nolint docBlame]
noncomputable def polyEquiv (h𝔰 : ∀ i, 0 < 𝔰 i) :
    (⨁ α, PolyPiece 𝔰 α) ≃ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  LinearEquiv.ofLinearMap (toPoly 𝔰) (ofPoly h𝔰) (toPoly_comp_ofPoly h𝔰) (ofPoly_comp_toPoly h𝔰)

-- The translation `X ↦ X + h` of the variables.
@[nolint docBlame]
noncomputable def translate (h : Fin d → ℝ) : MvPolynomial (Fin d) ℝ ≃ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + C (h i)) (aeval fun i => X i - C (h i))
    (algHom_ext fun i => by simp) (algHom_ext fun i => by simp)

-- `translate h` sends the variable `X i` to `X i + h i`.
theorem translate_X (h : Fin d → ℝ) (i : Fin d) : translate h (X i) = X i + C (h i) := by
  simp [translate]

private theorem translate_C (h : Fin d → ℝ) (c : ℝ) : translate h (C c) = C c := by
  rw [← algebraMap_eq]
  exact (translate h).commutes c

private theorem translate_zero_apply (p : MvPolynomial (Fin d) ℝ) : translate 0 p = p := by
  have : ((translate 0 : MvPolynomial (Fin d) ℝ ≃ₐ[ℝ] MvPolynomial (Fin d) ℝ) :
      MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ) = AlgHom.id ℝ _ :=
    algHom_ext fun i => by simp [translate_X]
  exact congrArg (fun f : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ => f p) this

private theorem translate_add_apply (h g : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ) :
    translate (h + g) p = translate h (translate g p) := by
  have : ((translate (h + g) : MvPolynomial (Fin d) ℝ ≃ₐ[ℝ] MvPolynomial (Fin d) ℝ) :
      MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ) =
      (translate h : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ).comp
        (translate g : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ) :=
    algHom_ext fun i => by simp [translate_X, translate_C, add_assoc]
  exact congrArg (fun f : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ => f p) this

-- The operator `Γ_h` on the polynomial model space induced by the translation by `h`.
@[nolint docBlame]
noncomputable def translationOp (h𝔰 : ∀ i, 0 < 𝔰 i) (h : Fin d → ℝ) :
    (⨁ α, PolyPiece 𝔰 α) ≃ₗ[ℝ] ⨁ α, PolyPiece 𝔰 α :=
  (polyEquiv h𝔰).trans ((translate h).toLinearEquiv.trans (polyEquiv h𝔰).symm)

-- `Γ_h` is the translation `translate h` read through `polyEquiv`.
theorem translationOp_apply (h𝔰 : ∀ i, 0 < 𝔰 i) (h : Fin d → ℝ) (x : ⨁ α, PolyPiece 𝔰 α) :
    translationOp h𝔰 h x = (polyEquiv h𝔰).symm (translate h (polyEquiv h𝔰 x)) :=
  rfl

-- The homomorphism `h ↦ Γ_h` from `(ℝ^d, +)`.
@[nolint docBlame]
noncomputable def translationHom (h𝔰 : ∀ i, 0 < 𝔰 i) :
    Multiplicative (Fin d → ℝ) →* ((⨁ α, PolyPiece 𝔰 α) ≃ₗ[ℝ] ⨁ α, PolyPiece 𝔰 α) where
  toFun h := translationOp h𝔰 (Multiplicative.toAdd h)
  map_one' := LinearEquiv.ext fun x => by
    simp [translationOp_apply, translate_zero_apply]
  map_mul' h g := LinearEquiv.ext fun x => by
    simp [translationOp_apply, translate_add_apply, LinearEquiv.mul_eq_trans]

-- All monomials of `p` have scaled degree less than `n`.
private def IsLower (𝔰 : Fin d → ℕ) (n : ℕ) (p : MvPolynomial (Fin d) ℝ) : Prop :=
  ∀ m : Fin d →₀ ℕ, n ≤ scaledDegree 𝔰 ⇑m → p.coeff m = 0

private theorem IsLower.add {n : ℕ} {p q : MvPolynomial (Fin d) ℝ} (hp : IsLower 𝔰 n p)
    (hq : IsLower 𝔰 n q) : IsLower 𝔰 n (p + q) := fun m hm => by
  simp [hp m hm, hq m hm]

private theorem IsLower.smul {n : ℕ} {p : MvPolynomial (Fin d) ℝ} (hp : IsLower 𝔰 n p) (c : ℝ) :
    IsLower 𝔰 n (c • p) := fun m hm => by
  simp [hp m hm]

private theorem IsLower.mono {n n' : ℕ} {p : MvPolynomial (Fin d) ℝ} (hp : IsLower 𝔰 n p)
    (hn : n ≤ n') : IsLower 𝔰 n' p := fun m hm => hp m (hn.trans hm)

private theorem isLower_sum {ι : Type*} (s : Finset ι) {n : ℕ} (f : ι → MvPolynomial (Fin d) ℝ)
    (hf : ∀ i ∈ s, IsLower 𝔰 n (f i)) : IsLower 𝔰 n (∑ i ∈ s, f i) := fun m hm => by
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi m hm

private theorem isLower_monomial {n : ℕ} {m : Fin d →₀ ℕ} (hm : scaledDegree 𝔰 ⇑m < n) (c : ℝ) :
    IsLower 𝔰 n (monomial m c) := fun m' hm' => by
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    omega
  · rfl

private theorem IsLower.X_mul {n : ℕ} {p : MvPolynomial (Fin d) ℝ} (hp : IsLower 𝔰 n p)
    (i : Fin d) :
    IsLower 𝔰 (n + 𝔰 i) (X i * p) := fun m hm => by
  classical
  rw [coeff_X_mul']
  split_ifs with hi
  · apply hp
    have hle : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    have hsplit : ⇑m = ⇑(m - Finsupp.single i (1 : ℕ)) + ⇑(Finsupp.single i (1 : ℕ)) := by
      rw [← Finsupp.coe_add, tsub_add_cancel_of_le hle]
    rw [hsplit, scaledDegree_add, scaledDegree_single] at hm
    omega
  · rfl

private theorem isLower_translate_monomial_sub (h𝔰 : ∀ i, 0 < 𝔰 i) (h : Fin d → ℝ)
    (m : Fin d →₀ ℕ) :
    IsLower 𝔰 (scaledDegree 𝔰 ⇑m) (translate h (monomial m 1) - monomial m 1) := by
  -- The step from `m` to `single i 1 + m`.
  have step : ∀ (i : Fin d) (m : Fin d →₀ ℕ),
      IsLower 𝔰 (scaledDegree 𝔰 ⇑m) (translate h (monomial m 1) - monomial m 1) →
      IsLower 𝔰 (scaledDegree 𝔰 ⇑(Finsupp.single i (1 : ℕ) + m))
        (translate h (monomial (Finsupp.single i (1 : ℕ) + m) 1) -
          monomial (Finsupp.single i (1 : ℕ) + m) 1) := by
    intro i m hm
    set q : MvPolynomial (Fin d) ℝ := monomial m 1
    set r := translate h q - q
    have key : translate h (monomial (Finsupp.single i (1 : ℕ) + m) 1) -
        monomial (Finsupp.single i (1 : ℕ) + m) 1 = X i * r + monomial m (h i) + h i • r := by
      rw [monomial_single_add, pow_one, map_mul, translate_X,
        show (monomial m (h i) : MvPolynomial (Fin d) ℝ) = C (h i) * monomial m 1 by
          rw [C_mul_monomial, mul_one], ← C_mul']
      simp only [r, q]
      ring
    rw [key, Finsupp.coe_add, scaledDegree_add, scaledDegree_single, add_comm (𝔰 i)]
    refine ((hm.X_mul i).add (isLower_monomial (by have := h𝔰 i; omega) _)).add
      ((hm.smul _).mono (Nat.le_add_right _ _))
  induction m using Finsupp.induction with
  | zero => intro m' _; simp
  | single_add a b f _ hb ih =>
    clear hb
    induction b with
    | zero => simpa using ih
    | succ b ihb =>
      have heq : Finsupp.single a (b + 1) + f =
          Finsupp.single a (1 : ℕ) + (Finsupp.single a b + f) := by
        rw [Finsupp.single_add, add_comm (Finsupp.single a b), add_assoc]
      rw [heq]
      exact step a _ ihb

-- `polyEquiv` sends a vector of one piece to the polynomial with those coefficients.
theorem polyEquiv_of (h𝔰 : ∀ i, 0 < 𝔰 i) (α : natIndices) (x : PolyPiece 𝔰 α) :
    polyEquiv h𝔰 (DirectSum.of (PolyPiece 𝔰) α x) =
      ∑ k, x k • monomial (Finsupp.equivFunOnFinite.symm k.1) 1 :=
  toPoly_of α x

private theorem polyEquiv_symm_apply_eq_zero (h𝔰 : ∀ i, 0 < 𝔰 i) {n : ℕ}
    {q : MvPolynomial (Fin d) ℝ} (hq : IsLower 𝔰 n q) (β : natIndices) (hβ : (n : ℝ) ≤ β) :
    (polyEquiv h𝔰).symm q β = 0 := by
  rw [polyEquiv, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap, ofPoly,
    LinearMap.comp_apply,
    LinearEquiv.coe_coe, Finsupp.linearCombination_apply, Finsupp.sum, DirectSum.sum_apply]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hc : q.coeff m ≠ 0 := Finsupp.mem_support_iff.1 hm
  have hlt : scaledDegree 𝔰 ⇑m < n := by
    by_contra hge
    exact hc (hq m (not_lt.1 hge))
  rw [DFinsupp.smul_apply, monomialVec, DirectSum.of_eq_of_ne, smul_zero]
  intro heq
  have : ((degreeIndex 𝔰 m : natIndices) : ℝ) = β := congrArg Subtype.val heq.symm
  simp only [degreeIndex] at this
  have hlt' : (scaledDegree 𝔰 ⇑m : ℝ) < n := by exact_mod_cast hlt
  linarith

private theorem zero_mem_multiIndices (h𝔰 : ∀ i, 0 < 𝔰 i) : (0 : Fin d → ℕ) ∈ multiIndices 𝔰 0 :=
  (mem_multiIndices h𝔰).2 (by simp [scaledDegree])

private theorem eq_zero_of_mem_multiIndices_zero (h𝔰 : ∀ i, 0 < 𝔰 i) {k : Fin d → ℕ}
    (hk : k ∈ multiIndices 𝔰 0) : k = 0 := by
  have hsum := (mem_multiIndices h𝔰).1 hk
  simp only [scaledDegree, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    mul_eq_zero] at hsum
  funext i
  exact (hsum i).resolve_left (h𝔰 i).ne'

-- `polyEquiv` sends the unit of the polynomial model space to the constant polynomial `1`.
theorem polyEquiv_unit (h𝔰 : ∀ i, 0 < 𝔰 i) :
    polyEquiv h𝔰 (DirectSum.of (PolyPiece 𝔰) ⟨0, 0, Nat.cast_zero⟩ fun _ => 1) = 1 := by
  have h0 : (0 : Fin d → ℕ) ∈ multiIndices 𝔰 ⌊((⟨0, 0, Nat.cast_zero⟩ : natIndices) : ℝ)⌋₊ := by
    simpa using zero_mem_multiIndices h𝔰
  rw [polyEquiv_of, Fintype.sum_eq_single ⟨0, h0⟩ fun k hk => absurd (Subtype.ext
    (eq_zero_of_mem_multiIndices_zero h𝔰 (by simpa using k.2))) hk]
  have : (Finsupp.equivFunOnFinite.symm (0 : Fin d → ℕ) : Fin d →₀ ℕ) = 0 :=
    Finsupp.ext fun i => by simp
  simp [this]

/-- **The polynomial regularity structure on $\mathbb{R}^d$.** For an integer $d \ge 0$ and a
scaling $\mathfrak{s} = (\mathfrak{s}_1, \dots, \mathfrak{s}_d)$ of positive integers, let the
scaled degree of a multi-index $k \in \mathbb{N}^d$ be
$|k|_{\mathfrak{s}} = \sum_{i=1}^d \mathfrak{s}_i k_i$, and write
$X^k = X_1^{k_1} \cdots X_d^{k_d}$. The polynomial regularity structure $(A, T, G)$ has:

1. the index set $A = \mathbb{N} \subset \mathbb{R}$;
2. the model space $T = \mathbb{R}[X_1, \dots, X_d]$, graded by the subspaces
   $T_n = \operatorname{span}\{X^k : |k|_{\mathfrak{s}} = n\}$, each identified with its
   coefficient vectors $(c_k)_{|k|_{\mathfrak{s}} = n}$ and normed by $\max_k |c_k|$, with unit
   $\mathbf{1} = X^0$;
3. the structure group $G = \{\Gamma_h : h \in \mathbb{R}^d\}$, where $\Gamma_h$ is the
   translation of the variables: $\Gamma_h P(X) = P(X + h)$ for every polynomial $P$, and in
   particular $\Gamma_h X^k = (X + h)^k$.

The source fixes no norm on $T_n$; the one used here is the largest absolute value of the
coefficients.

Source: M. Hairer, *A theory of regularity structures*, arXiv:1303.5113v1 (2013), the version
read, Section 2.2 (pp. 21–22), which is stated there for a scaling of relatively prime positive
integers. -/
noncomputable def polynomialRegularityStructure (d : ℕ) (𝔰 : Fin d → ℕ) (h𝔰 : ∀ i, 0 < 𝔰 i) :
    RegularityStructure.{0} where
  A := natIndices
  bddBelow_A := ⟨0, by rintro _ ⟨n, rfl⟩; exact Nat.cast_nonneg n⟩
  finite_A_inter_Iic γ := ((Set.finite_Iic ⌊γ⌋₊).image ((↑) : ℕ → ℝ)).subset <| by
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    exact ⟨n, Nat.le_floor hn, rfl⟩
  zero_mem_A := ⟨0, Nat.cast_zero⟩
  T := PolyPiece 𝔰
  unit := fun _ => 1
  unit_ne_zero := fun h0 => by
    have := congrFun h0 ⟨0, by simpa using zero_mem_multiIndices h𝔰⟩
    simp at this
  exists_eq_smul_unit τ := ⟨τ ⟨0, by simpa using zero_mem_multiIndices h𝔰⟩, funext fun k => by
    have hk : k = ⟨0, by simpa using zero_mem_multiIndices h𝔰⟩ :=
      Subtype.ext (eq_zero_of_mem_multiIndices_zero h𝔰 (by simpa using k.2))
    subst hk
    simp⟩
  G := (translationHom h𝔰).range
  continuous_apply_of Γ _ α β :=
    LinearMap.continuous_of_finiteDimensional
      ((DirectSum.component ℝ natIndices (PolyPiece 𝔰) β).comp
        (Γ.toLinearMap.comp (DirectSum.lof ℝ natIndices (PolyPiece 𝔰) α)))
  map_unit Γ hΓ := by
    obtain ⟨h, rfl⟩ := hΓ
    change translationOp h𝔰 (Multiplicative.toAdd h) _ = _
    rw [translationOp_apply, polyEquiv_unit, map_one, LinearEquiv.symm_apply_eq, polyEquiv_unit]
  sub_apply_eq_zero Γ hΓ α τ β hαβ := by
    obtain ⟨h, rfl⟩ := hΓ
    change (translationOp h𝔰 (Multiplicative.toAdd h) (DirectSum.of (PolyPiece 𝔰) α τ) -
      DirectSum.of (PolyPiece 𝔰) α τ) β = 0
    have hsub : translationOp h𝔰 (Multiplicative.toAdd h) (DirectSum.of (PolyPiece 𝔰) α τ) -
        DirectSum.of (PolyPiece 𝔰) α τ = (polyEquiv h𝔰).symm
          (translate (Multiplicative.toAdd h) (polyEquiv h𝔰 (DirectSum.of (PolyPiece 𝔰) α τ)) -
            polyEquiv h𝔰 (DirectSum.of (PolyPiece 𝔰) α τ)) := by
      rw [map_sub, LinearEquiv.symm_apply_apply, translationOp_apply]
    rw [hsub]
    refine polyEquiv_symm_apply_eq_zero h𝔰 (n := ⌊(α : ℝ)⌋₊) ?_ β
      (by rw [natCast_floor_eq]; exact hαβ)
    rw [polyEquiv_of, map_sum, ← Finset.sum_sub_distrib]
    refine isLower_sum _ _ fun k _ => ?_
    rw [map_smul, ← smul_sub]
    refine IsLower.smul ?_ _
    have hk := isLower_translate_monomial_sub h𝔰 (Multiplicative.toAdd h)
      (Finsupp.equivFunOnFinite.symm k.1)
    rwa [Finsupp.coe_equivFunOnFinite_symm, (mem_multiIndices h𝔰).1 k.2] at hk

end Polynomial

end MathlibExt.Probability.RegularityStructures
