/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

module `LeanEval.RepresentationTheory.ExceptionalLieTensorSquare` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e), problem `e8_irrep_tensor_square_decomp` (manifest
`manifests/problems/e8_irrep_tensor_square_decomp.toml`, rev 1, submitted by Kim Morrison).
Copyright 2026 Lean FRO, LLC.
Licensed under the Apache License, Version 2.0 (the "License"). You may obtain a copy of the
License at https://www.apache.org/licenses/LICENSE-2.0. The adapted portions are distributed on an
"AS IS" basis, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the
License for the specific language governing permissions and limitations. lean-eval ships no NOTICE
file.

The adapted portions are the statement and docstring of `e8_irrep_tensor_square_decomp`.
Changes made: ATLAS converted the `@[eval_problem]` theorem into a Batteries `theorem_wanted`,
placed it in the `MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted` namespace, and
subsequently moved it to this module and converted it into a proved theorem. The mathematical
statement is unchanged.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.Table

/-!
# The tensor square of the irreducible `e₈`-module of dimension `779247`

The irreducible module of `LieAlgebra.e₈ ℂ` with highest weight `ω₁ + ω₈` has dimension `779247`,
and its tensor square has exactly `40` isotypic components, one for every dominant weight below
`2 (ω₁ + ω₈)`. The Lie algebra is given by the Serre construction, and the tensor square is a module
over its universal enveloping algebra through the scoped instance `lieModuleToEnvelopingModule`. The
main theorem is `e8_irrep_tensor_square_decomp`.
-/

@[expose] public section

open Module Set Function
open scoped TensorProduct
open MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted.RepresentationTheory

namespace MathlibExt.Algebra.Lie.E8TensorSquare

section
attribute [local instance 100] LieRing.ofAssociativeRing
-- The enveloping algebra acts on tensor products through the Lie bracket, not on the left factor.
attribute [-instance] IsScalarTower.to_smulCommClass IsScalarTower.to_smulCommClass'

-- The nonnegative combinations of the fundamental weights below twice the highest weight.
private theorem box_aux : ∀ n0 ∈ Finset.Icc (0 : ℤ) 4, ∀ n1 ∈ Finset.Icc (0 : ℤ) 2,
    ∀ n2 ∈ Finset.Icc (0 : ℤ) 2, ∀ n3 ∈ Finset.Icc (0 : ℤ) 1, ∀ n4 ∈ Finset.Icc (0 : ℤ) 1,
    ∀ n5 ∈ Finset.Icc (0 : ℤ) 2, ∀ n6 ∈ Finset.Icc (0 : ℤ) 2, ∀ n7 ∈ Finset.Icc (0 : ℤ) 4,
    2 * n0 + 3 * n1 + 4 * n2 + 6 * n3 + 5 * n4 + 4 * n5 + 3 * n6 + 2 * n7 ≤ 8 →
    (∀ j, (n0 • fw 0 + n1 • fw 1 + n2 • fw 2 + n3 • fw 3 + n4 • fw 4 + n5 • fw 5 + n6 • fw 6 +
      n7 • fw 7) j ≤ 2 * lam j) →
    n0 • fw 0 + n1 • fw 1 + n2 • fw 2 + n3 • fw 3 + n4 • fw 4 + n5 • fw 5 + n6 • fw 6 +
      n7 • fw 7 ∈ wts := by decide +kernel

-- The dominant weights below twice the highest weight are in the table.
private theorem mem_wts {x : Q} (hx : Dominant x) (h : ∀ j, x j ≤ 2 * lam j) : x ∈ wts := by
  obtain ⟨n, hn⟩ : ∃ n : Fin 8 → ℤ, ∀ i, n i = ip (al i) x := ⟨_, fun _ => rfl⟩
  have hx' : x = n 0 • fw 0 + n 1 • fw 1 + n 2 • fw 2 + n 3 • fw 3 + n 4 • fw 4 + n 5 • fw 5 +
      n 6 • fw 6 + n 7 • fw 7 := by
    simp only [hn]
    rw [← Fin.sum_univ_eight (fun i => ip (al i) x • fw i)]
    exact eq_sum_fw x
  have hn0 : ∀ i, 0 ≤ n i := fun i => by rw [hn]; exact hx i
  have h7 : 2 * n 0 + 3 * n 1 + 4 * n 2 + 6 * n 3 + 5 * n 4 + 4 * n 5 + 3 * n 6 + 2 * n 7 ≤ 8 := by
    have h1 := h 7
    rw [hx'] at h1
    simp [fw, lam] at h1
    linarith
  have a0 := hn0 0; have a1 := hn0 1; have a2 := hn0 2; have a3 := hn0 3
  have a4 := hn0 4; have a5 := hn0 5; have a6 := hn0 6; have a7 := hn0 7
  rw [hx'] at h ⊢
  exact box_aux _ (Finset.mem_Icc.2 ⟨a0, by omega⟩) _ (Finset.mem_Icc.2 ⟨a1, by omega⟩)
    _ (Finset.mem_Icc.2 ⟨a2, by omega⟩) _ (Finset.mem_Icc.2 ⟨a3, by omega⟩)
    _ (Finset.mem_Icc.2 ⟨a4, by omega⟩) _ (Finset.mem_Icc.2 ⟨a5, by omega⟩)
    _ (Finset.mem_Icc.2 ⟨a6, by omega⟩) _ (Finset.mem_Icc.2 ⟨a7, by omega⟩) h7 h

-- The tensor square of `VL` has exactly `40` isotypic components.
private theorem ncard_VV : (isotypicComponents U VV).ncard = 40 := by
  have h := T.ncard_isotypicComponents C_injective weighted_VV (∑ j, 2 * lam j)
    (fun x hx => Finset.sum_le_sum fun j _ => hx j) wts.toFinset (fun x => by
      rw [List.mem_toFinset]
      constructor
      · intro hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        exact (table_isWitness e he).exists_singular
      · rintro ⟨v, hv0, hv⟩
        obtain ⟨h1, h2⟩ := singular_VV hv hv0
        exact mem_wts h1 h2)
  rw [h, List.toFinset_card_of_nodup wts_nodup, wts_length]

end

end MathlibExt.Algebra.Lie.E8TensorSquare

namespace MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted
namespace RepresentationTheory

open MathlibExt.Algebra.Lie

/-- **Tensor square of an irreducible $\mathfrak{e}_8$-representation of dimension $779247$.**
There exist a complex vector space $V$ and a representation of the exceptional Lie algebra
$\mathfrak{e}_8$ over $\mathbb{C}$ on $V$ such that $V$ has dimension $779247$ over $\mathbb{C}$,
$V$ is irreducible, and the tensor square $V \otimes_{\mathbb{C}} V$, with the representation
$x \cdot (v \otimes w) = (x \cdot v) \otimes w + v \otimes (x \cdot w)$ viewed as a module over the
universal enveloping algebra of $\mathfrak{e}_8$, has exactly $40$ isotypic components.

Source: Classical: representation theory of the exceptional Lie algebra e₈. Via
leanprover/lean-eval@38361be, problem `e8_irrep_tensor_square_decomp`. -/
public theorem e8_irrep_tensor_square_decomp :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : LieRingModule (LieAlgebra.e₈ ℂ) V) (_ : LieModule ℂ (LieAlgebra.e₈ ℂ) V),
      Module.finrank ℂ V = 779247 ∧
      LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) V ∧
      (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
        (V ⊗[ℂ] V)).ncard = 40 :=
  ⟨E8TensorSquare.VL, inferInstance, inferInstance, inferInstance, inferInstance,
    E8TensorSquare.finrank_VL, E8TensorSquare.irreducible_VL, E8TensorSquare.ncard_VV⟩

end RepresentationTheory

end MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted
