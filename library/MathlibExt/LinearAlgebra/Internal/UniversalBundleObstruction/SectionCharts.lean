/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.ExpandingExtension
public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.ReindexSumMatrix
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public noncomputable section

/-!
# Global sections in two matrix charts
-/

namespace MathlibExt.LinearAlgebra.SectionPencil.Internal

open Module Matrix ExtensionGluingMatrix.Internal

universe u

local notation "Πₛ[" t "] " D:arg =>
  Submodule.pi Set.univ (fun _ : Fin t ↦ Subalgebra.toSubmodule D)
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {m n : ℕ}

-- Two coefficient rings and a common overring in the function field.
structure Charts (k K : Type u) [Field k] [Field K] [Algebra k K] where
  -- Coefficient ring in the first chart.
  A : Subalgebra k K
  -- Coefficient ring in the second chart.
  B : Subalgebra k K
  -- Coefficient ring on the overlap.
  C : Subalgebra k K
  left : A ≤ C
  right : B ≤ C

-- Sections in two chart trivialisations, expressed in the second frame.
def Charts.sections (X : Charts k K) (M : Matrix (Fin n) (Fin n) K) : Submodule k (Fin n → K) :=
  Πₛ[n] X.B ⊓ (Πₛ[n] X.A).comap (M.mulVecLin.restrictScalars k)

-- The two chart conditions on a section.
theorem Charts.mem_sections (X : Charts k K) (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    v ∈ X.sections M ↔ (∀ j, v j ∈ X.B) ∧ (∀ j, M.mulVec v j ∈ X.A) := by
  simp [sections, Submodule.mem_pi]

-- A linear functional takes integral values on the chart if it does so on all sections.
def Tests (D : Subalgebra k K) (P : Submodule k (Fin n → K)) : Prop :=
  ∀ f : (Fin n → K) →ₗ[K] K, (∀ x ∈ P, f x ∈ D) → ∀ x ∈ Πₛ[n] D, f x ∈ D

-- A matrix `M` that is invertible over the overlap ring `C` such that every `y ∈ C^n` has some
-- `x ∈ B^n` with `y + M x ∈ A^n`, and such that a `K`-linear functional taking values in `B` on all
-- sections does so on `B^n`, and one taking values in `A` on the images under `M` of all sections
-- does so on `A^n`.
structure Generated (X : Charts k K) (M : Matrix (Fin n) (Fin n) K) : Prop where
  entries : ∀ i j, M i j ∈ X.C
  inverse : ∃ N, N * M = 1 ∧ M * N = 1 ∧ ∀ i j, N i j ∈ X.C
  acyclic : ∀ y ∈ Πₛ[n] X.C, ∃ x ∈ Πₛ[n] X.B, y + M.mulVec x ∈ Πₛ[n] X.A
  testB : Tests X.B (X.sections M)
  testA : Tests X.A ((X.sections M).map (M.mulVecLin.restrictScalars k))

-- The block injection into the first summand.
def leftIn (K : Type u) [Field K] (m n : ℕ) : (Fin m → K) →ₗ[K] (Fin (m + n) → K) where
  toFun v := Fin.append v 0
  map_add' x y := by funext i; cases i using Fin.addCases <;> simp
  map_smul' a x := by funext i; cases i using Fin.addCases <;> simp

private theorem leftIn_injective : Function.Injective (leftIn K m n) := by
  intro x y h
  funext i
  simpa [leftIn] using congrFun h (Fin.castAdd n i)

private theorem leftIn_range : LinearMap.range (leftIn K m n) =
    LinearMap.ker (LinearMap.funLeft K K (Fin.natAdd m : Fin n → _)) := by
  ext x
  constructor
  · rintro ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    simp [leftIn, LinearMap.funLeft]
  · intro hx
    refine ⟨fun i ↦ x (Fin.castAdd n i), ?_⟩
    change Fin.append (fun i ↦ x (Fin.castAdd n i)) (0 : Fin n → K) = x
    rw [← (show LinearMap.funLeft K K (Fin.natAdd m : Fin n → _) x = 0 from hx)]
    exact Fin.append_castAdd_natAdd (f := x)

-- Splitting the condition of having coefficients in a subalgebra.
private theorem append_mem_vec (D : Subalgebra k K) (x : Fin m → K) (y : Fin n → K) :
    Fin.append x y ∈ Πₛ[(m + n)] D ↔ x ∈ Πₛ[m] D ∧ y ∈ Πₛ[n] D := by
  simp only [Submodule.mem_pi, Set.mem_univ, forall_const]
  constructor
  · intro h
    exact ⟨fun i ↦ by simpa using h (Fin.castAdd n i), fun i ↦ by simpa using h (Fin.natAdd m i)⟩
  · rintro ⟨hx, hy⟩ i
    cases i using Fin.addCases with
    | left j => simpa using hx j
    | right j => simpa using hy j

-- Addition of tuples respects their block split.
private theorem append_add_append (x x' : Fin m → K) (y y' : Fin n → K) :
    Fin.append x y + Fin.append x' y' = Fin.append (x + x') (y + y') := by
  funext i
  cases i using Fin.addCases <;> simp

-- Multiplication by a matrix preserves integrality of entries.
private theorem mulVec_mem {D : Subalgebra k K} {M : Matrix (Fin m) (Fin n) K}
    (hm : ∀ i j, M i j ∈ D) {x : Fin n → K} (hx : x ∈ Πₛ[n] D) : M.mulVec x ∈ Πₛ[m] D :=
  fun i _ ↦ D.sum_mem (t := Finset.univ) (f := fun j ↦ M i j * x j)
    (fun j _ ↦ D.mul_mem (hm i j) (hx j trivial))

-- Block triangular gluing.
abbrev upper (M : Matrix (Fin m) (Fin m) K) (N : Matrix (Fin n) (Fin n) K)
    (J : Matrix (Fin m) (Fin n) K) := reidx (fromBlocks M J 0 N)

-- Action of upper triangular gluing on a split tuple.
theorem upper_mulVec (M : Matrix (Fin m) (Fin m) K) (N : Matrix (Fin n) (Fin n) K)
    (J : Matrix (Fin m) (Fin n) K) (x : Fin m → K) (y : Fin n → K) :
    (upper M N J).mulVec (Fin.append x y) =
      Fin.append (M.mulVec x + J.mulVec y) (N.mulVec y) := by
  have he : (Fin.append x y) ∘ finSumFinEquiv = Sum.elim x y := by
    funext i; cases i <;> simp
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  change (∑ a, (upper M N J) (finSumFinEquiv j) a * Fin.append x y a) = _
  rw [← Equiv.sum_comp finSumFinEquiv]
  cases j <;> simp [upper, reidx, Fintype.sum_sum_type, mulVec, dotProduct]

variable {X : Charts k K} {M : Matrix (Fin m) (Fin m) K} {N : Matrix (Fin n) (Fin n) K}
  {J : Matrix (Fin m) (Fin n) K}

private theorem append_zero_add (x : Fin m → K) (y : Fin n → K) :
    leftIn K m n x + Fin.append (0 : Fin m → K) y = Fin.append x y := by
  change Fin.append x 0 + Fin.append 0 y = _
  rw [append_add_append, add_zero, zero_add]

private theorem test_sum {D : Subalgebra k K} {P : Submodule k (Fin m → K)}
    {Q : Submodule k (Fin n → K)} {T : Submodule k (Fin (m + n) → K)}
    (hp : Tests D P) (hq : Tests D Q) (hleft : ∀ x ∈ P, leftIn K m n x ∈ T)
    (hright : ∀ y ∈ Q, ∃ x ∈ Πₛ[m] D, Fin.append x y ∈ T) : Tests D T := by
  intro f hf z hz
  have hl : ∀ x ∈ Πₛ[m] D, f (leftIn K m n x) ∈ D :=
    hp (f.comp (leftIn K m n)) (fun x hx ↦ hf _ (hleft x hx))
  let i : (Fin n → K) →ₗ[K] (Fin (m + n) → K) :=
    { toFun := fun y ↦ Fin.append (0 : Fin m → K) y
      map_add' := fun x y ↦ by rw [append_add_append, add_zero]
      map_smul' := by
        intro a x
        funext j
        cases j using Fin.addCases <;> simp }
  have hr : ∀ y ∈ Πₛ[n] D, f (i y) ∈ D := by
    apply hq (f.comp i)
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hright y hy
    have hpair := hf _ hxy
    rw [← append_zero_add, map_add] at hpair
    change f (Fin.append (0 : Fin m → K) y) ∈ D
    simpa only [add_sub_cancel_left] using D.sub_mem hpair (hl x hx)
  let x := fun j ↦ z (Fin.castAdd n j)
  let y := LinearMap.funLeft K K (Fin.natAdd m : Fin n → _) z
  have he : leftIn K m n x + i y = z :=
    (append_zero_add x y).trans (Fin.append_castAdd_natAdd (f := z))
  rw [← he, map_add]
  exact D.add_mem (hl x fun j ↦ hz _) (hr y fun j ↦ hz _)

private theorem section_iff {x : Fin m → K} {y : Fin n → K} :
    Fin.append x y ∈ X.sections (upper M N J) ↔
    (x ∈ Πₛ[m] X.B ∧ y ∈ Πₛ[n] X.B) ∧
    (M.mulVec x + J.mulVec y ∈ Πₛ[m] X.A ∧ N.mulVec y ∈ Πₛ[n] X.A) := by
  change (_ ∈ Πₛ[_] X.B ∧ (upper M N J).mulVec (Fin.append x y) ∈ Πₛ[_] X.A) ↔ _
  rw [upper_mulVec, append_mem_vec, append_mem_vec]

private theorem section_left (x : Fin m → K) :
    leftIn K m n x ∈ X.sections (upper M N J) ↔ x ∈ X.sections M := by
  change Fin.append x (0 : Fin n → K) ∈ _ ↔ _
  rw [section_iff, mulVec_zero, mulVec_zero, add_zero]
  simp only [Submodule.zero_mem, and_true]
  rfl

private theorem lift_section (hm : Generated X M) (hj : ∀ i j, J i j ∈ X.C)
    (y : Fin n → K) (hy : y ∈ X.sections N) :
    ∃ x, Fin.append x y ∈ X.sections (upper M N J) := by
  obtain ⟨x, hx, hxy⟩ := hm.acyclic _ (mulVec_mem hj (x := y) fun i _ ↦ X.right (hy.1 i trivial))
  rw [add_comm] at hxy
  exact ⟨x, section_iff.mpr ⟨⟨hx, hy.1⟩, hxy, hy.2⟩⟩

-- The two section spaces form an extension whenever the first Čech quotient vanishes.
theorem Generated.extension (hm : Generated X M) (N : Matrix (Fin n) (Fin n) K)
    (hj : ∀ i j, J i j ∈ X.C) : Extension (X.sections M) (X.sections N)
    (X.sections (upper M N J)) (leftIn K m n)
      (LinearMap.funLeft K K (Fin.natAdd m : Fin n → _)) where
  injective := leftIn_injective
  exact := leftIn_range
  preimage := by ext x; exact section_left x
  image := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change z ∈ X.sections (upper M N J) at hz
      rw [← Fin.append_castAdd_natAdd (f := z), section_iff] at hz
      exact ⟨hz.1.2, hz.2.2⟩
    · intro hy
      obtain ⟨x, hx⟩ := lift_section hm hj y hy
      refine ⟨_, hx, ?_⟩
      ext i
      simp [LinearMap.funLeft]

private theorem upper_mem {D : Subalgebra k K} (hm : ∀ i j, M i j ∈ D)
    (hn : ∀ i j, N i j ∈ D) (hj : ∀ i j, J i j ∈ D) : ∀ i j, upper M N J i j ∈ D := by
  intro i j
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
  simp only [upper, reidx, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  cases u <;> cases v <;> first | exact hm _ _ | exact hj _ _ | exact hn _ _ | exact D.zero_mem

private theorem mat_mul_mem {D : Subalgebra k K} {r : ℕ} {F : Matrix (Fin m) (Fin r) K}
    {G : Matrix (Fin r) (Fin n) K} (hF : ∀ i j, F i j ∈ D) (hG : ∀ i j, G i j ∈ D)
    (i : Fin m) (j : Fin n) : (F * G) i j ∈ D := by
  rw [Matrix.mul_apply]
  exact D.sum_mem (fun l _ ↦ D.mul_mem (hF _ _) (hG _ _))

-- Generated charts are preserved by upper triangular extensions whose off-diagonal block has
-- entries in the overlap ring.
theorem Generated.upper (hm : Generated X M) (hn : Generated X N) (hj : ∀ i j, J i j ∈ X.C) :
    Generated X (upper M N J) where
  entries := upper_mem hm.entries hn.entries hj
  inverse := by
    obtain ⟨M', hM', hM, hM₀⟩ := hm.inverse
    obtain ⟨N', hN', hN, hN₀⟩ := hn.inverse
    refine ⟨SectionPencil.Internal.upper M' N' (-(M' * J * N')), ?_, ?_,
      upper_mem hM₀ hN₀ (fun i j ↦ X.C.neg_mem (mat_mul_mem (mat_mul_mem hM₀ hj) hN₀ i j))⟩
    · erw [SectionPencil.Internal.upper, SectionPencil.Internal.upper,
        ← map_mul (reindexAlgEquiv K K (finSumFinEquiv (m := m) (n := n))),
        fromBlocks_multiply]
      simp [hM', hN', Matrix.mul_assoc, ← fromBlocks_one]
    · erw [SectionPencil.Internal.upper, SectionPencil.Internal.upper,
        ← map_mul (reindexAlgEquiv K K (finSumFinEquiv (m := m) (n := n))),
        fromBlocks_multiply]
      simp [hM, hN, ← Matrix.mul_assoc, ← fromBlocks_one]
  acyclic := by
    intro z hz
    let x := fun i ↦ z (Fin.castAdd n i)
    let y := LinearMap.funLeft K K (Fin.natAdd m : Fin n → _) z
    obtain ⟨b, hb, hb'⟩ := hn.acyclic y (fun j ↦ hz _)
    have hc : x + J.mulVec b ∈ Πₛ[m] X.C := (Πₛ[m] X.C).add_mem (fun j ↦ hz _)
      (mulVec_mem hj (fun j _ ↦ X.right (hb j trivial)))
    obtain ⟨a, ha, ha'⟩ := hm.acyclic _ hc
    refine ⟨Fin.append a b, (append_mem_vec _ _ _).mpr ⟨ha, hb⟩, ?_⟩
    rw [← Fin.append_castAdd_natAdd (f := z), upper_mulVec, append_add_append, append_mem_vec]
    exact ⟨by rw [add_comm (M.mulVec a), ← add_assoc]; exact ha', hb'⟩
  testB := by
    apply test_sum hm.testB hn.testB (fun x hx ↦ (section_left _).mpr hx)
    intro y hy
    obtain ⟨x, hx⟩ := lift_section hm hj y hy
    exact ⟨x, (section_iff.mp hx).1.1, hx⟩
  testA := by
    apply test_sum hm.testA hn.testA
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨_, (section_left _).mpr hx, ?_⟩
      change (SectionPencil.Internal.upper M N J).mulVec (Fin.append x 0) =
        Fin.append (M.mulVec x) 0
      rw [upper_mulVec, mulVec_zero, mulVec_zero, add_zero]
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx⟩ := lift_section hm hj y hy
      exact ⟨_, (section_iff.mp hx).2.1, _, hx, upper_mulVec _ _ _ _ _⟩

end MathlibExt.LinearAlgebra.SectionPencil.Internal
