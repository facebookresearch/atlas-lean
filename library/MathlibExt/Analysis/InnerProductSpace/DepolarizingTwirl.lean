/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`AxQM/ToMathlib/Analysis/InnerProductSpace/DepolarizingTwirl.lean` (Axiomatic-AI/AxQM, branch
`independent`, commit 2ccf167efca86eb5164f1df8cedb72b84626b479):
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Winston Yin, Frank Koppens

The adapted portions are the statement of `exists_conjStarAlgEquiv_oneDesign`, with its section
variables, and its docstring, which AxQM states, without proof, as
`LinearIsometryEquiv.exists_conjStarAlgEquiv_oneDesign`, and the heading and the first paragraph of
the module documentation, which follow AxQM's module documentation. Changes made: the theorem is
renamed into this file's namespace; AxQM's hypothesis `[Nontrivial E]` is removed, since the
statement also holds on the zero space, so AxQM's statement is the special case of a nontrivial
space; its docstring is that of the wanted declaration it replaces, which added a `Source:`
paragraph to AxQM's, with "nontrivial" dropped and the zero space noted; the first paragraph of the
module documentation states the existence of the family, names the scalars and cites the exercise
for that statement; the proof and the rest of the module documentation are new. The attribution
notices of AxQM's NOTICE file that pertain to these portions are reproduced in
`WantedExt/Sources/AxQM.md`.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The depolarizing twirl: a finite unitary `1`-design

On a finite-dimensional inner product space `E` over `𝕜 = ℝ` or `ℂ`, of dimension `d`,
some finite family of unitaries `Uⱼ` with probabilities `pⱼ` averages every operator `A` to
`∑ⱼ pⱼ Uⱼ A Uⱼ† = (tr A / d) • I` (Nielsen and Chuang, *Quantum Computation and Quantum
Information*, Exercise 11.19). Such a family is a finite unitary `1`-design, and
`A ↦ (tr A / d) • I` is the completely depolarizing channel. The exercise concerns a nontrivial
space, `d ≥ 1`, which is the case of interest; on the zero space, `d = 0`, every operator is `0`
and the statement holds trivially, with the single unitary `I`; the construction below is for
`d ≥ 1`.

The proof fixes an orthonormal basis `b` indexed by `Fin d`. For a sign pattern `s : Fin d → Bool`
and a shift `m : Fin d`, let `W` be the unitary that sends `b k` to `-b (k + m)` when `s k` holds
and to `b (k + m)` otherwise, with `k + m` taken modulo `d`. The family is that of the inverses
`W⁻¹`, each with weight `1 / (2 ^ d * d)`. In the basis `b`, the entry `(l, k)` of `W⁻¹ A W` is
the entry `(l + m, k + m)` of `A` times the signs at `l` and at `k`. Averaging over the sign
patterns kills the entries off the diagonal, as the signs at two distinct indices cancel on
average; averaging over the shifts then replaces each diagonal entry by the mean of the diagonal,
`tr A / d`. The matrices of the unitaries in the basis `b` have entries `0`, `1` and `-1` only, so
the family works over `ℝ` as well as over `ℂ`.

## Main results

* `exists_conjStarAlgEquiv_oneDesign`: on every finite-dimensional inner product space over
  `𝕜 = ℝ` or `ℂ`, a finite unitary `1`-design realising the completely depolarizing channel
  exists.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.DepolarizingTwirl

section Twirl

open scoped _root_.InnerProductSpace

-- The sign `-1` or `1` of a Boolean.
private def sgn {𝕜 : Type*} [Neg 𝕜] [One 𝕜] (x : Bool) : 𝕜 := if x then -1 else 1

private theorem conj_sgn {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] (x : Bool) :
    starRingEnd 𝕜 (sgn x) = sgn x := by
  cases x <;> simp [sgn]

private theorem sgn_mul_self {𝕜 : Type*} [Ring 𝕜] (x : Bool) : (sgn x : 𝕜) * sgn x = 1 := by
  cases x <;> simp [sgn]

variable {𝕜 E G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype G]

-- Multiplication by the sign of a Boolean, as a linear isometry of `𝕜`.
private noncomputable def sgnIso (x : Bool) : 𝕜 ≃ₗᵢ[𝕜] 𝕜 :=
  if x then LinearIsometryEquiv.neg 𝕜 else LinearIsometryEquiv.refl 𝕜 𝕜

private theorem sgnIso_one (x : Bool) : sgnIso x (1 : 𝕜) = sgn x := by
  cases x <;> simp [sgnIso, sgn]

section DecidableEq

variable [DecidableEq G]

private theorem repr_symm_single (b : OrthonormalBasis G 𝕜 E) (k : G) (c : 𝕜) :
    b.repr.symm (EuclideanSpace.single k c) = c • b k := by
  rw [← b.repr_symm_single k, ← map_smul]
  congr 1
  ext j
  simp [PiLp.single_apply]

-- The sum over all sign patterns of the product of the signs at `l` and at `k`: flipping the sign
-- at `l` pairs off the patterns when `l ≠ k`.
private theorem sum_sgn_mul_sgn (l k : G) :
    ∑ s : G → Bool, (sgn (s l) : 𝕜) * sgn (s k) = if l = k then 2 ^ Fintype.card G else 0 := by
  split_ifs with h
  · subst h
    simp [sgn_mul_self, Fintype.card_bool]
  · refine Finset.sum_involution (fun s _ => Function.update s l (!s l)) (fun s _ => ?_)
      (fun s _ _ hs => ?_) (fun _ _ => Finset.mem_univ _) (fun s _ => ?_)
    · rw [Function.update_self, Function.update_of_ne (Ne.symm h)]
      rcases Bool.eq_false_or_eq_true (s l) with h' | h' <;>
        rcases Bool.eq_false_or_eq_true (s k) with h'' | h'' <;> simp [h', h'', sgn]
    · have := congrFun hs l
      simp at this
    · simp

end DecidableEq

variable [AddGroup G]

-- The unitary `b k ↦ sgn (s k) • b (k + m)`: a sign flip of the basis `b` followed by a
-- translation of its indices.
private noncomputable def twirlUnitary (b : OrthonormalBasis G 𝕜 E) (s : G → Bool) (m : G) :
    E ≃ₗᵢ[𝕜] E :=
  b.repr.trans <| (LinearIsometryEquiv.piLpCongrRight 2 fun k => sgnIso (s k)).trans <|
    (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (Equiv.addRight m)).trans b.repr.symm

private theorem twirlUnitary_apply (b : OrthonormalBasis G 𝕜 E) (s : G → Bool) (m k : G) :
    twirlUnitary b s m (b k) = (sgn (s k) : 𝕜) • b (k + m) := by
  classical
  simp only [twirlUnitary, LinearIsometryEquiv.trans_apply, OrthonormalBasis.repr_self]
  rw [LinearIsometryEquiv.piLpCongrRight_single, LinearIsometryEquiv.piLpCongrLeft_single,
    sgnIso_one]
  exact repr_symm_single b _ _

-- The entries of the conjugate of `A` by the inverse of `twirlUnitary b s m`.
private theorem inner_conj_twirlUnitary [CompleteSpace E] (b : OrthonormalBasis G 𝕜 E)
    (s : G → Bool) (m : G) (A : E →L[𝕜] E) (l k : G) :
    ⟪b l, (twirlUnitary b s m).symm.conjStarAlgEquiv A (b k)⟫_𝕜 =
      sgn (s l) * sgn (s k) * ⟪b (l + m), A (b (k + m))⟫_𝕜 := by
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
    ← LinearIsometryEquiv.inner_map_eq_flip, twirlUnitary_apply, twirlUnitary_apply, map_smul,
    inner_smul_left, inner_smul_right, conj_sgn, mul_assoc]

-- The unweighted sum of the conjugates of `A` over all sign patterns and translations.
private theorem sum_conj_twirlUnitary [DecidableEq G] [CompleteSpace E]
    (b : OrthonormalBasis G 𝕜 E) (A : E →L[𝕜] E) :
    ∑ i : (G → Bool) × G, (twirlUnitary b i.1 i.2).symm.conjStarAlgEquiv A =
      ((2 : 𝕜) ^ Fintype.card G * LinearMap.trace 𝕜 E (A : E →ₗ[𝕜] E)) • (1 : E →L[𝕜] E) := by
  refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun k => ?_)
  refine InnerProductSpace.ext_inner_left_basis b.toBasis fun l => ?_
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, sum_apply, inner_sum,
    smul_apply, one_apply_eq_self, inner_smul_right, inner_conj_twirlUnitary]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_sgn_mul_sgn, b.inner_eq_ite]
  split_ifs with h
  · subst h
    rw [LinearMap.trace_eq_sum_inner _ b, mul_one, ← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.addLeft l) fun j => ⟪b j, A (b j)⟫_𝕜
  · simp

end Twirl

section
open Module _root_.InnerProductSpace ContinuousLinearMap
open LinearIsometryEquiv
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E]
/-- **There is a finite unitary `1`-design realising the completely depolarizing channel**
(Nielsen & Chuang, Exercise 11.19, existential form). On any finite-dimensional inner product
space of dimension `d = finrank 𝕜 E`, there exist a finite family of unitaries
`Uⱼ : E ≃ₗᵢ[𝕜] E` and a probability distribution `pⱼ` such that for **every** operator `A`,

`∑ⱼ pⱼ Uⱼ A Uⱼ† = (tr A / d) • I`.

The exercise's nontrivial case, `d ≥ 1`, is the special case of interest; on the zero space,
`d = 0`, both sides are `0`.

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Exercise 11.19;
formalized by Axiomatic AI as `LinearIsometryEquiv.exists_conjStarAlgEquiv_oneDesign` in
`AxQM/ToMathlib/Analysis/InnerProductSpace/DepolarizingTwirl.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167; difficulty band moderate).
-/
theorem exists_conjStarAlgEquiv_oneDesign :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → (E ≃ₗᵢ[𝕜] E)) (p : ι → ℝ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        ∀ A : E →L[𝕜] E, ∑ i, (p i : 𝕜) • (U i).conjStarAlgEquiv A
          = (LinearMap.trace 𝕜 E (A : E →ₗ[𝕜] E) / (Module.finrank 𝕜 E : 𝕜)) • (1 : E →L[𝕜] E) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- `d = 0`: every operator on the zero space is `0`, so `U = id`, `p = 1` works.
    refine ⟨Unit, inferInstance, fun _ => LinearIsometryEquiv.refl 𝕜 E, fun _ => 1,
      fun _ => zero_le_one, by simp, fun A => ?_⟩
    ext x
    exact Subsingleton.elim _ _
  have hd : 0 < finrank 𝕜 E := finrank_pos
  have : NeZero (finrank 𝕜 E) := ⟨hd.ne'⟩
  have hd' : (finrank 𝕜 E : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  -- The inverses of the unitaries `b k ↦ ± b (k + m)` of an orthonormal basis `b` indexed by
  -- `Fin d`, over all sign patterns and all shifts `m` modulo `d`, with uniform weights.
  refine ⟨(Fin (finrank 𝕜 E) → Bool) × Fin (finrank 𝕜 E), inferInstance,
    fun i => (twirlUnitary (stdOrthonormalBasis 𝕜 E) i.1 i.2).symm,
    fun _ => ((2 : ℝ) ^ finrank 𝕜 E * finrank 𝕜 E)⁻¹, fun _ => by positivity, ?_, fun A => ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  · rw [← Finset.smul_sum, sum_conj_twirlUnitary, smul_smul, Fintype.card_fin]
    congr 1
    push_cast
    field_simp
end

end MathlibExt.Analysis.InnerProductSpace.DepolarizingTwirl
