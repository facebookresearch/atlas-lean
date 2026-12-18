/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.ExtensionComplexity
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Fin

/-!
# Faces and projections do not increase extension complexity

Appending linear equations to an extended formulation of `P ⊆ K^d` gives one of the
intersection of `P` with their solutions, with the same inequalities. Turning the original
variables into extra variables gives one of the image of `P` under an affine map, again with the
same inequalities. So neither operation increases the extension complexity, nor does passing to
an affine image of a face, which is the intersection of `P` with the equality set of a valid
inequality.

## References

* Samuel Fiorini, Serge Massar, Sebastian Pokutta, Hans Raj Tiwary, and Ronald de Wolf,
  *Exponential Lower Bounds for Polytopes in Combinatorial Optimization*, Journal of the ACM
  62(2), Article 17 (2015); arXiv:1111.0837v4, Lemma 9 and Appendix A.
-/

public section

namespace Cslib.Algorithms.Lean.ExtensionComplexity

open Matrix

variable {K : Type*} {d e k : ℕ}

section Blocks

-- Two vectors on `Fin (m + n)` are equal exactly when their two blocks are.
private theorem append_eq_append_iff {α : Type*} {m n : ℕ} {u u' : Fin m → α}
    {v v' : Fin n → α} : Fin.append u v = Fin.append u' v' ↔ u = u' ∧ v = v' := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun j => ?_⟩
    · simpa using congrFun h (Fin.castAdd n i)
    · simpa using congrFun h (Fin.natAdd m j)
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem append_le_append_iff {α : Type*} [Preorder α] {m n : ℕ} {u u' : Fin m → α}
    {v v' : Fin n → α} : Fin.append u v ≤ Fin.append u' v' ↔ u ≤ u' ∧ v ≤ v' := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd n i), fun j => by simpa using h (Fin.natAdd m j)⟩
  · rintro ⟨hu, hv⟩ i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa using hu i
    · simpa using hv j

private theorem append_add_append {α : Type*} [Add α] {m n : ℕ} (u u' : Fin m → α)
    (v v' : Fin n → α) : Fin.append u v + Fin.append u' v' = Fin.append (u + u') (v + v') := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

private theorem of_eta {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    Matrix.of (fun i => M i) = M :=
  rfl

private theorem of_eta₂ {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    Matrix.of (fun i j => M i j) = M :=
  rfl

variable [Field K]

-- Stacking the rows of two matrices stacks their products with a vector.
private theorem mulVec_appendRows {m n : ℕ} (A : Fin m → Fin d → K) (B : Fin n → Fin d → K)
    (x : Fin d → K) :
    Matrix.of (Fin.append A B) *ᵥ x = Fin.append (Matrix.of A *ᵥ x) (Matrix.of B *ᵥ x) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [Matrix.mulVec]

-- Placing two matrices side by side adds their products with the two blocks of a vector.
private theorem mulVec_appendCols {m n r : ℕ} (A : Fin r → Fin m → K) (B : Fin r → Fin n → K)
    (w : Fin (m + n) → K) :
    Matrix.of (fun i => Fin.append (A i) (B i)) *ᵥ w =
      Matrix.of A *ᵥ (fun i => w (Fin.castAdd n i)) +
        Matrix.of B *ᵥ (fun j => w (Fin.natAdd m j)) := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]

end Blocks

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

-- An extended formulation of `P` with the equations `C x = c` appended: one of the intersection
-- of `P` with their solutions, with the same inequalities.
@[nolint docBlame]
def ExtendedFormulation.inter {P : Set (Fin d → K)} (F : ExtendedFormulation P)
    (C : Matrix (Fin k) (Fin d) K) (c : Fin k → K) :
    ExtendedFormulation (P ∩ {x | C *ᵥ x = c}) where
  auxDim := F.auxDim
  ineqRows := F.ineqRows
  eqRows := F.eqRows + k
  ineqX := F.ineqX
  ineqY := F.ineqY
  ineqRhs := F.ineqRhs
  eqX := Matrix.of (Fin.append (fun i => F.eqX i) (fun i => C i))
  eqY := Matrix.of (Fin.append (fun i => F.eqY i) (fun _ => 0))
  eqRhs := Fin.append F.eqRhs c
  mem_iff x := by
    rw [Set.mem_inter_iff, F.mem_iff]
    simp only [Set.mem_ofPred_eq, mulVec_appendRows, of_eta, append_add_append,
      append_eq_append_iff]
    have h0 : (Matrix.of fun (_ : Fin k) => (0 : Fin F.auxDim → K)) = 0 := rfl
    simp only [h0, zero_mulVec, add_zero]
    constructor
    · rintro ⟨⟨y, hle, heq⟩, hc⟩
      exact ⟨y, hle, heq, hc⟩
    · rintro ⟨y, hle, heq, hc⟩
      exact ⟨⟨y, hle, heq⟩, hc⟩

-- An extended formulation of the image of `P` under `x ↦ A x + a`, whose extra variables are the
-- original variables followed by the old extra variables, with the same inequalities.
@[nolint docBlame]
def ExtendedFormulation.map {P : Set (Fin d → K)} (F : ExtendedFormulation P)
    (A : Matrix (Fin e) (Fin d) K) (a : Fin e → K) :
    ExtendedFormulation ((fun x => A *ᵥ x + a) '' P) where
  auxDim := d + F.auxDim
  ineqRows := F.ineqRows
  eqRows := e + F.eqRows
  ineqX := 0
  ineqY := Matrix.of fun i => Fin.append (fun j => F.ineqX i j) (fun j => F.ineqY i j)
  ineqRhs := F.ineqRhs
  eqX := Matrix.of (Fin.append (fun i => (1 : Matrix (Fin e) (Fin e) K) i) (fun _ => 0))
  eqY := Matrix.of (Fin.append (fun i => Fin.append (-A i) (fun _ => 0))
    (fun j => Fin.append (fun l => F.eqX j l) (fun l => F.eqY j l)))
  eqRhs := Fin.append a F.eqRhs
  mem_iff z := by
    have hA : (Matrix.of fun i => -A i) = -A := rfl
    have h0 : (Matrix.of fun (_ : Fin e) (_ : Fin F.auxDim) => (0 : K)) = 0 := rfl
    have h0' : (Matrix.of fun (_ : Fin F.eqRows) => (0 : Fin e → K)) = 0 := rfl
    simp only [Set.mem_image, F.mem_iff, zero_mulVec, zero_add, mulVec_appendRows,
      mulVec_appendCols, of_eta, of_eta₂, hA, h0, h0', one_mulVec, neg_mulVec, append_add_append,
      append_eq_append_iff, add_zero]
    constructor
    · rintro ⟨x, ⟨y, hle, heq⟩, rfl⟩
      refine ⟨Fin.append x y, ?_, ?_, ?_⟩
      · simpa using hle
      · simp
      · simpa using heq
    · rintro ⟨w, hle, hz, heq⟩
      refine ⟨fun i => w (Fin.castAdd F.auxDim i),
        ⟨fun j => w (Fin.natAdd d j), hle, heq⟩, ?_⟩
      rw [← hz]
      abel

-- A map sending each extended formulation of `P` to one of `Q` of the same size shows that
-- `Q` has extension complexity at most that of `P`.
private theorem extensionComplexity_le_of_forall {d' : ℕ} {P : Set (Fin d → K)}
    {Q : Set (Fin d' → K)} (f : ExtendedFormulation P → ExtendedFormulation Q)
    (hf : ∀ F, (f F).ineqRows = F.ineqRows) :
    extensionComplexity Q ≤ extensionComplexity P := by
  cases h : extensionComplexity P with
  | top => exact le_top
  | coe r =>
    obtain ⟨F, hF⟩ := extensionComplexity_le_iff.1 h.le
    exact extensionComplexity_le_iff.2 ⟨f F, (hf F).trans_le hF⟩

/-- **Faces and projections do not increase extension complexity.** Let $K$ be a linearly ordered
field and $P \subseteq K^d$, and write $\mathrm{xc}$ for the extension complexity.
1. For every matrix $C$ with $d$ columns and every vector $c$,
   $\mathrm{xc}(P \cap \{x : Cx = c\}) \le \mathrm{xc}(P)$.
2. For every affine map $\phi : K^d \to K^e$, $\mathrm{xc}(\phi(P)) \le \mathrm{xc}(P)$.
3. If $F = \{x \in P : a^\top x = \beta\}$ is the face of $P$ defined by an inequality
   $a^\top x \le \beta$ valid for $P$, then $\mathrm{xc}(\phi(F)) \le \mathrm{xc}(P)$ for every
   affine map $\phi : K^d \to K^e$.

The bound in item 3 does not use the validity of the inequality: items 1 and 2 give it for every
such slice of $P$, and validity is what makes the slice a face.

Source: derived here, for Lemma 9 of S. Fiorini, S. Massar, S. Pokutta, H. R. Tiwary and
R. de Wolf, *Exponential Lower Bounds for Polytopes in Combinatorial Optimization*, Journal of the
ACM 62(2) (2015), Article 17 (not read); numbering of arXiv:1111.0837v4 (the version read):
Lemma 9 (§3.3, p. 11) and the faces of Appendix A (p. 23), which are stated there for polytopes
in $\mathbb{R}^d$, with extensions mapped onto them by linear projections. -/
theorem extensionComplexity_inter_le_and_image_le (P : Set (Fin d → K)) :
    (∀ {k : ℕ} (C : Matrix (Fin k) (Fin d) K) (c : Fin k → K),
      extensionComplexity (P ∩ {x | C *ᵥ x = c}) ≤ extensionComplexity P) ∧
    (∀ {e : ℕ} (φ : (Fin d → K) →ᵃ[K] (Fin e → K)),
      extensionComplexity (φ '' P) ≤ extensionComplexity P) ∧
    (∀ (a : Fin d → K) (β : K), (∀ x ∈ P, a ⬝ᵥ x ≤ β) →
      ∀ {e : ℕ} (φ : (Fin d → K) →ᵃ[K] (Fin e → K)),
        extensionComplexity (φ '' (P ∩ {x | a ⬝ᵥ x = β})) ≤ extensionComplexity P) := by
  have hinter : ∀ (Q : Set (Fin d → K)) {k : ℕ} (C : Matrix (Fin k) (Fin d) K)
      (c : Fin k → K), extensionComplexity (Q ∩ {x | C *ᵥ x = c}) ≤ extensionComplexity Q :=
    fun Q k C c => extensionComplexity_le_of_forall (fun F => F.inter C c) fun _ => rfl
  have himage : ∀ (Q : Set (Fin d → K)) {e : ℕ} (φ : (Fin d → K) →ᵃ[K] (Fin e → K)),
      extensionComplexity (φ '' Q) ≤ extensionComplexity Q := by
    intro Q e φ
    have hφ : (φ : (Fin d → K) → Fin e → K) =
        fun x => LinearMap.toMatrix' φ.linear *ᵥ x + φ 0 := by
      funext x
      rw [LinearMap.toMatrix'_mulVec]
      exact congrFun (AffineMap.decomp φ) x
    rw [hφ]
    exact extensionComplexity_le_of_forall (fun F => F.map _ _) fun _ => rfl
  refine ⟨fun C c => hinter P C c, fun φ => himage P φ, fun a β _ e φ => ?_⟩
  have hface : P ∩ {x | a ⬝ᵥ x = β} =
      P ∩ {x | (Matrix.of fun (_ : Fin 1) => a) *ᵥ x = fun _ => β} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, funext fun _ => by simpa [Matrix.mulVec] using h⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, by simpa [Matrix.mulVec] using congrFun h 0⟩
  rw [hface]
  exact (himage _ φ).trans (hinter P _ _)

end Cslib.Algorithms.Lean.ExtensionComplexity
