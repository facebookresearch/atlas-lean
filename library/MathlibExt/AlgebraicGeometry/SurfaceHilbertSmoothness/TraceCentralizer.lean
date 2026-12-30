/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.CyclicAlgebraChart
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Trace duality for the linearized commuting equation

The annihilator of the linearized equation corresponds under the trace
pairing to the simultaneous centralizer. For commuting operators with a
cyclic vector, ordered monomials span the centralizer and its dimension
equals the matrix size. This also characterizes the errors that can be corrected.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes.MatrixTriple

open Matrix

universe u

variable {k : Type u} [Field k] {n : ℕ}

local notation "E" => Matrix (Fin n) (Fin n) k

/-- First-order change of the commutator when the two operators vary. -/
def variation (t : MatrixTriple k n) : E × E →ₗ[k] E where
  toFun P := (P.1 * t.Y - t.Y * P.1) + (t.X * P.2 - P.2 * t.X)
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, add_mul, mul_add]; abel
  map_smul' r P := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_sub]

/-- Testing the trace against matrix units determines every entry,
by `Matrix.trace_mul_single`. -/
private lemma zero_of_trace (T : E) (h : ∀ A : E, trace (T * A) = 0) : T = 0 := by
  ext i j
  simpa [Matrix.trace_mul_single] using h (Matrix.single j i 1)

/-- The trace pairing identifies square matrices with their linear dual,
by `LinearEquiv.ofInjectiveOfFinrankEq`. -/
private def traceEquiv : E ≃ₗ[k] Module.Dual k E :=
  let L : E →ₗ[k] Module.Dual k E :=
    { toFun T := (traceLinearMap _ k k).comp (LinearMap.mulLeft k T)
      map_add' T U := by
        ext A
        change trace ((T + U) * A) = trace (T * A) + trace (U * A)
        rw [add_mul, trace_add]
      map_smul' r T := by
        ext A
        change trace ((r • T) * A) = r • trace (T * A)
        rw [smul_mul_assoc, trace_smul] }
  LinearEquiv.ofInjectiveOfFinrankEq L
    (LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr fun T h ↦
      zero_of_trace T (fun A ↦ DFunLike.congr_fun h A)) Subspace.dual_finrank_eq.symm

variable (t : MatrixTriple k n)

/-- The transpose of the linearized equation under trace duality, by
`Matrix.trace_mul_comm`. -/
private lemma trace_variation (T A B : E) :
    trace (T * t.variation (A, B)) =
      trace ((t.Y * T - T * t.Y) * A) + trace ((T * t.X - t.X * T) * B) := by
  change trace (T * ((A * t.Y - t.Y * A) + (t.X * B - B * t.X))) = _
  rw [mul_add, trace_add, mul_sub, mul_sub, sub_mul, sub_mul, trace_sub, trace_sub, trace_sub,
    trace_sub]
  simp only [← mul_assoc]
  rw [trace_mul_comm (T * A) t.Y, trace_mul_comm (T * B) t.X, ← mul_assoc, ← mul_assoc]

/-- The annihilator consists exactly of trace functionals coming from the
simultaneous centralizer, by `Submodule.mem_dualAnnihilator`. -/
private lemma trace_mem_iff (T : E) :
    traceEquiv T ∈ (LinearMap.range t.variation).dualAnnihilator ↔
      Commute T t.X ∧ Commute T t.Y := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h
    have hv (A B : E) : trace (T * t.variation (A, B)) = 0 :=
      h _ ⟨(A, B), rfl⟩
    simp only [trace_variation] at hv
    exact ⟨sub_eq_zero.mp (zero_of_trace _ fun B ↦ by simpa using hv 0 B),
      (sub_eq_zero.mp (zero_of_trace _ fun A ↦ by simpa using hv A 0)).symm⟩
  · rintro ⟨hx, hy⟩ _ ⟨⟨A, B⟩, rfl⟩
    change trace (T * t.variation (A, B)) = 0
    simp [trace_variation, hx.eq, hy.eq]

/-- The span of the ordered monomials in the two operators. -/
private def words : Submodule k E :=
  Submodule.span k (Set.range fun m : ℕ × ℕ ↦ t.X ^ m.1 * t.Y ^ m.2)

/-- Multiplication on the left by either operator preserves the span of
ordered monomials when the two operators commute. -/
private lemma words_stable (hc : Commute t.X t.Y) (T : E) (hT : T ∈ t.words) :
    t.X * T ∈ t.words ∧ t.Y * T ∈ t.words := by
  induction hT using Submodule.span_induction with
  | mem U hU =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hU
    exact ⟨Submodule.subset_span ⟨(a + 1, b), by simp [pow_succ', mul_assoc]⟩,
      Submodule.subset_span ⟨(a, b + 1), by
        simp only [pow_succ', ← mul_assoc, (hc.pow_left a).eq]⟩⟩
  | zero => simp
  | add U V _ _ hu hv =>
    rw [mul_add, mul_add]
    exact ⟨add_mem hu.1 hv.1, add_mem hu.2 hv.2⟩
  | smul r U _ hu =>
    rw [mul_smul_comm, mul_smul_comm]
    exact ⟨Submodule.smul_mem _ _ hu.1, Submodule.smul_mem _ _ hu.2⟩

/-- Every vector is the value of an ordered polynomial in a commuting
cyclic pair on its distinguished vector, by stability of that span. -/
private lemma words_surjective (ht : t.Cyclic) (hc : Commute t.X t.Y) (w : Fin n → k) :
    ∃ T ∈ t.words, T *ᵥ t.v = w := by
  let L := (mulVecBilin k k (m := Fin n) (n := Fin n) (A := k)).flip t.v
  have h : t.words.map L = ⊤ := by
    refine ht _ ⟨1, Submodule.subset_span ⟨(0, 0), by simp⟩, one_mulVec _⟩ ?_ ?_
    · rintro _ ⟨T, hT, rfl⟩
      exact ⟨_, (t.words_stable hc T hT).1, (mulVec_mulVec t.v t.X T).symm⟩
    · rintro _ ⟨T, hT, rfl⟩
      exact ⟨_, (t.words_stable hc T hT).2, (mulVec_mulVec t.v t.Y T).symm⟩
  exact show w ∈ t.words.map L by rw [h]; trivial

/-- Polynomials in commuting operators centralize them. -/
private lemma commute_of_mem_words (hc : Commute t.X t.Y) (T : E) (hT : T ∈ t.words) :
    Commute T t.X ∧ Commute T t.Y := by
  induction hT using Submodule.span_induction with
  | mem U hU =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hU
    exact ⟨((Commute.refl _).pow_right a |>.mul_right (hc.pow_right b)).symm,
      ((hc.symm.pow_right a).mul_right ((Commute.refl _).pow_right b)).symm⟩
  | zero => exact ⟨Commute.zero_left _, Commute.zero_left _⟩
  | add U V _ _ hu hv => exact ⟨hu.1.add_left hv.1, hu.2.add_left hv.2⟩
  | smul r U _ hu => exact ⟨hu.1.smul_left r, hu.2.smul_left r⟩

/-- On the annihilator, evaluation of the trace representative at the cyclic
vector is an isomorphism. -/
private def annihilatorEquiv (ht : t.Cyclic) (hc : Commute t.X t.Y) :
    (LinearMap.range t.variation).dualAnnihilator ≃ₗ[k] (Fin n → k) := by
  let U := (LinearMap.range t.variation).dualAnnihilator
  let L : U →ₗ[k] (Fin n → k) :=
    ((mulVecBilin k k).flip t.v).comp (traceEquiv.symm.toLinearMap.comp U.subtype)
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro a b he
    have hT (φ : U) := (t.trace_mem_iff (traceEquiv.symm φ.val)).mp
      (by rw [LinearEquiv.apply_symm_apply]; exact φ.property)
    apply Subtype.ext
    apply traceEquiv.symm.injective
    refine sub_eq_zero.mp (ht.eq_zero _ ((hT a).1.sub_left (hT b).1)
      ((hT a).2.sub_left (hT b).2) ?_)
    rw [sub_mulVec, sub_eq_zero]
    exact he
  · intro w
    obtain ⟨T, hT, rfl⟩ := t.words_surjective ht hc w
    refine ⟨⟨traceEquiv T, (t.trace_mem_iff T).mpr (t.commute_of_mem_words hc T hT)⟩, ?_⟩
    change traceEquiv.symm (traceEquiv T) *ᵥ t.v = _
    rw [LinearEquiv.symm_apply_apply]

/-- For a commuting cyclic pair of size `n`, the kernel of the linearized
equation has dimension `n² + n`, by rank-nullity and
`Subspace.finrank_add_finrank_dualAnnihilator_eq`. -/
theorem finrank_ker_variation (ht : t.Cyclic) (hc : Commute t.X t.Y) :
    Module.finrank k t.variation.ker = n * n + n := by
  have hd := (t.annihilatorEquiv ht hc).finrank_eq
  rw [Module.finrank_fin_fun] at hd
  have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range t.variation)
  have hr := LinearMap.finrank_range_add_finrank_ker t.variation
  rw [hd] at ha
  simp only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin,
    mul_one] at ha hr
  omega

/-- Over a field, a matrix lies in the image of the linearized commutator
at a commuting cyclic pair if it pairs to zero under trace with all
ordered monomials of nonnegative exponents. Use
`Submodule.exists_le_ker_of_notMem` to test membership in the range. -/
theorem mem_range_variation (ht : t.Cyclic) (hc : Commute t.X t.Y) (C : E)
    (h : ∀ a b : ℕ, trace (t.X ^ a * t.Y ^ b * C) = 0) :
    C ∈ LinearMap.range t.variation := by
  by_contra hn
  obtain ⟨φ, hφ, hl⟩ := Submodule.exists_le_ker_of_notMem hn
  let f : (LinearMap.range t.variation).dualAnnihilator :=
    ⟨φ, (Submodule.mem_dualAnnihilator _).mpr fun _ hw ↦ hl hw⟩
  let e := t.annihilatorEquiv ht hc
  obtain ⟨T, hT, he⟩ := t.words_surjective ht hc (e f)
  have heq : (⟨traceEquiv T, (t.trace_mem_iff T).mpr
      (t.commute_of_mem_words hc T hT)⟩ : (LinearMap.range t.variation).dualAnnihilator) = f := by
    apply e.injective
    change traceEquiv.symm (traceEquiv T) *ᵥ t.v = e f
    rwa [LinearEquiv.symm_apply_apply]
  have hzero : trace (T * C) = 0 := by
    clear heq he
    induction hT using Submodule.span_induction with
    | mem U hu =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hu
      exact h a b
    | zero => simp
    | add U V _ _ hu hv => rw [add_mul, trace_add, hu, hv, add_zero]
    | smul r U _ hu => rw [smul_mul_assoc, trace_smul, hu, smul_zero]
  apply hφ
  rw [← show traceEquiv T = φ from congrArg Subtype.val heq]
  exact hzero

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes.MatrixTriple
