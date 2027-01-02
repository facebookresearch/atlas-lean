/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.SectionCharts

@[expose] public noncomputable section

/-!
# Upper triangular charts with prescribed section slope
-/

namespace MathlibExt.LinearAlgebra.SectionPencil.Internal

open Module Matrix

universe u

local notation "Πₛ[" t "] " D:arg =>
  Submodule.pi Set.univ (fun _ : Fin t ↦ Subalgebra.toSubmodule D)
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {m n : ℕ}
  {X : Charts k K} {M : Matrix (Fin m) (Fin m) K} {N : Matrix (Fin n) (Fin n) K}

-- A generated chart matrix `M` with an expanding space of sections of finite dimension `h`, one
-- column of which is `a` times the corresponding coordinate vector and one row of which is `a'`
-- times the corresponding coordinate, with `a, a' ∈ D`.
structure Flagged (X : Charts k K) (D : Set K) (M : Matrix (Fin n) (Fin n) K) (h : ℕ) : Prop
    extends Generated X M where
  first : ∃ j : Fin n, ∃ a ∈ D, M.mulVec (Pi.single j 1) = a • Pi.single j 1
  last : ∃ j : Fin n, ∃ a ∈ D, ∀ v, M.mulVec v j = a * v j
  finite : FiniteDimensional k (X.sections M)
  dim : finrank k (X.sections M) = h
  expands : Expands K (X.sections M)

private theorem single_vec (D : Subalgebra k K) (i : Fin n) : Pi.single i (1 : K) ∈ Πₛ[n] D := by
  intro j _
  rw [Pi.single_apply]
  split <;> simp

private theorem last_mul (i : Fin m) (J : Matrix (Fin m) (Fin n) K) (x : Fin (m + n) → K)
    (a : K) (ha : ∀ v, M.mulVec v i = a * v i) :
    (upper M N J).mulVec x (Fin.castAdd n i) =
      a * x (Fin.castAdd n i) + J.mulVec (fun j ↦ x (Fin.natAdd m j)) i := by
  conv_lhs =>
    rw [← Fin.append_castAdd_natAdd (f := x), upper_mulVec, Fin.append_left, Pi.add_apply, ha]

private theorem nonsplit (hg : Generated X N) (i : Fin m) (j : Fin n)
    (J : Matrix (Fin m) (Fin n) K) (a b : K) (ha : ∀ v, M.mulVec v i = a * v i)
    (hb : N.mulVec (Pi.single j 1) = b • Pi.single j 1)
    (hgap : ∀ y ∈ X.B, ∀ z ∈ X.A, a * y + J i j ≠ b * z)
    (s : (Fin n → K) →ₗ[K] (Fin (m + n) → K))
    (hs : (LinearMap.funLeft K K (Fin.natAdd m : Fin n → _)).comp s = LinearMap.id)
    (hsec : ∀ v ∈ X.sections N, s v ∈ X.sections (upper M N J)) : False := by
  let u : Fin n → K := Pi.single j 1
  let f := (LinearMap.proj (Fin.castAdd n i)).comp s
  have hB : f u ∈ X.B := hg.testB f (fun v hv ↦ (hsec v hv).1 _ trivial) u (single_vec _ _)
  obtain ⟨N', hN', -, -⟩ := hg.inverse
  let g := (LinearMap.proj (Fin.castAdd n i)).comp
    ((upper M N J).mulVecLin.comp (s.comp N'.mulVecLin))
  have hA : g u ∈ X.A := by
    refine hg.testA g ?_ u (single_vec _ _)
    rintro _ ⟨v, hv, rfl⟩
    change (upper M N J).mulVec (s (N'.mulVec (N.mulVec v))) (Fin.castAdd n i) ∈ X.A
    rw [Matrix.mulVec_mulVec, hN', Matrix.one_mulVec]
    exact (hsec v hv).2 _ trivial
  apply hgap _ hB _ hA
  conv_rhs => rw [← smul_eq_mul, ← map_smul]
  change a * (s u) (Fin.castAdd n i) + J i j =
    (upper M N J).mulVec (s (N'.mulVec (b • u))) (Fin.castAdd n i)
  rw [← (show N.mulVec u = b • u from hb), Matrix.mulVec_mulVec, hN', Matrix.one_mulVec,
    last_mul i J _ a ha,
    show (fun j ↦ s u (Fin.natAdd m j)) = u from LinearMap.congr_fun hs u]
  simp [u]

private theorem first_upper {j : Fin m} {a : K}
    (ha : M.mulVec (Pi.single j 1) = a • Pi.single j 1) (J : Matrix (Fin m) (Fin n) K) :
    (upper M N J).mulVec (Pi.single (Fin.castAdd n j) 1) = a • Pi.single (Fin.castAdd n j) 1 := by
  have he : Pi.single (Fin.castAdd n j) (1 : K) =
      Fin.append (Pi.single j 1) (0 : Fin n → K) := by
    funext i
    cases i using Fin.addCases
    · simp only [Pi.single_apply, Fin.castAdd_inj, Fin.append_left]
    · simp only [Pi.single_apply, Fin.append_right, Pi.zero_apply, ite_eq_right_iff, one_ne_zero,
        imp_false]
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
  rw [he, upper_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, ha]
  funext l
  cases l using Fin.addCases <;> simp

private theorem last_upper {j : Fin n} {a : K} (ha : ∀ v, N.mulVec v j = a * v j)
    (J : Matrix (Fin m) (Fin n) K) (v : Fin (m + n) → K) :
    (upper M N J).mulVec v (Fin.natAdd m j) = a * v (Fin.natAdd m j) := by
  conv_lhs =>
    rw [← Fin.append_castAdd_natAdd (f := v), upper_mulVec, Fin.append_right, ha]

variable {D : Set K} {h l : ℕ}

-- Let `M` and `N` be flagged of ranks `m`, `n` with section spaces of dimensions `h`, `l`, and
-- `m l = n h + 1`. If for all `a, b ∈ D` some element of the overlap ring `C` lies outside
-- `a B + b A`, then there is a flagged matrix of rank `m + n` with section space of dimension `h +
-- l`.
theorem Flagged.mediant (hM : Flagged X D M h) (hN : Flagged X D N l)
    (hadj : m * l = n * h + 1)
    (hgap : ∀ a ∈ D, ∀ b ∈ D, ∃ g ∈ X.C, ∀ y ∈ X.B, ∀ z ∈ X.A, a * y + g ≠ b * z) :
    ∃ T : Matrix (Fin (m + n)) (Fin (m + n)) K, Flagged X D T (h + l) := by
  obtain ⟨i, a, ha, hi⟩ := hM.last
  obtain ⟨j, b, hb, hj⟩ := hN.first
  obtain ⟨g, hg, he⟩ := hgap _ ha _ hb
  let J : Matrix (Fin m) (Fin n) K := Matrix.of fun s t ↦ if s = i ∧ t = j then g else 0
  have hJ (s t) : J s t ∈ X.C := by simp only [J, of_apply]; split <;> simp [hg]
  have hns := nonsplit hN.toGenerated i j J a b hi hj (by simpa [J] using he)
  have hf := hM.finite
  have hf' := hN.finite
  have extn := hM.toGenerated.extension N hJ
  have := extn.finite
  refine ⟨upper M N J, hM.toGenerated.upper hN.toGenerated hJ, ?_, ?_, extn.finite, ?_, ?_⟩
  · obtain ⟨u, w, hw, huw⟩ := hM.first
    exact ⟨Fin.castAdd n u, w, hw, first_upper huw J⟩
  · obtain ⟨u, w, hw, huw⟩ := hN.last
    exact ⟨Fin.natAdd m u, w, hw, last_upper huw J⟩
  · rw [extn.dim _, extn.preimage, extn.image, hM.dim, hN.dim]
  · apply extn.expands hM.expands hN.expands _ _ _ hns
    · simpa only [finrank_pi, Fintype.card_fin] using Nat.zero_lt_of_lt i.isLt
    · simpa only [finrank_pi, Fintype.card_fin] using Nat.zero_lt_of_lt j.isLt
    · simpa only [finrank_pi, Fintype.card_fin, hM.dim, hN.dim] using hadj

end MathlibExt.LinearAlgebra.SectionPencil.Internal
