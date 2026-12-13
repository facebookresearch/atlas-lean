/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Approximation.BoundedRationalLimits
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter Polynomial
open scoped Topology

-- Denominators of degree zero cannot create exceptional points. On the real unit interval
-- use complex coefficients and the real-axis embedding when applying the first theorem.
private lemma bounded_poly_limit (p : ℕ → ℂ[X]) (f : ℝ → ℂ) (d : ℕ)
    (hd : ∀ k, (p k).natDegree ≤ d)
    (hl : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun k => (p k).eval (x : ℂ)) atTop (𝓝 (f x))) :
    ∃ P : ℂ[X], P.natDegree ≤ d ∧ ∀ x ∈ Icc (0 : ℝ) 1, P.eval (x : ℂ) = f x := by
  let S := Complex.ofReal '' Icc (0 : ℝ) 1
  have hS : S.Infinite := Set.Infinite.image Complex.ofReal_injective.injOn
    (Icc_infinite (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨P, Q, hP, hQ, hn, he⟩ := exists_cross_of_tendsto_bounded_quotients hS
    (f := f ∘ Complex.re) hd (q := fun _ => (1 : ℂ[X])) (n := 0) (by simp) (by simp) (by
      rintro _ ⟨x, hx, rfl⟩; simpa using hl x hx)
  have hc := eq_C_of_natDegree_le_zero hQ
  have h₀ : Q.coeff 0 ≠ 0 := by intro hz; rw [hz, C_0] at hc; exact hn hc
  refine ⟨C (Q.coeff 0)⁻¹ * P, (natDegree_C_mul_le _ _).trans hP, fun x hx => ?_⟩
  have hh := he (x : ℂ) (mem_image_of_mem Complex.ofReal hx)
  have hval : Q.eval (x : ℂ) = Q.coeff 0 := by conv_lhs => rw [hc, eval_C]
  rw [eval_mul, eval_C, hh, hval]; simp [h₀, mul_left_comm]

-- Jiří Lebl, Basic Analysis II, v6.3, §11.7, Exercise 11.7.3, p. 189: both the fixed degree
-- bound and the divergence of degrees for a nonpolynomial uniform limit. The printed hint
-- uses evaluation at d+1 points to control the coefficients; here we use the joint
-- coefficient compactness theorem above with constant denominators.
example (p : ℕ → ℂ[X]) (f : ℝ → ℂ)
    (h : TendstoUniformlyOn (fun k (x : ℝ) => (p k).eval (x : ℂ)) f atTop (Icc 0 1)) :
    (∀ d : ℕ, (∀ k, (p k).natDegree ≤ d) → ∃ P : ℂ[X], P.natDegree ≤ d ∧
      ∀ x ∈ Icc (0 : ℝ) 1, P.eval (x : ℂ) = f x) ∧
    ((¬ ∃ P : ℂ[X], ∀ x ∈ Icc (0 : ℝ) 1, P.eval (x : ℂ) = f x) →
      Tendsto (fun k => (p k).natDegree) atTop atTop) := by
  constructor
  · exact fun d hd => bounded_poly_limit p f d hd fun _ hx => h.tendsto_at hx
  · intro hn; apply tendsto_atTop.mpr; intro d; by_contra hd
    obtain ⟨φ, hφ, hb⟩ := extraction_of_frequently_atTop (not_eventually.mp hd)
    obtain ⟨P, _, hp⟩ := bounded_poly_limit (p ∘ φ) f d (fun k => le_of_lt (lt_of_not_ge (hb k)))
      (fun _ hx => (h.tendsto_at hx).comp hφ.tendsto_atTop)
    exact hn ⟨P, hp⟩

-- On the whole real line any pole-free quotient of type (1,1) is affine: a nonconstant
-- linear denominator would have a real zero. Test the continuous-limit theorem directly.
example (p q : ℕ → ℝ[X]) (f : ℝ → ℝ) (hf : Continuous f)
    (hp : ∀ k, (p k).natDegree ≤ 1) (hq : ∀ k, (q k).natDegree ≤ 1)
    (hd : ∀ k x, (q k).eval x ≠ 0)
    (ht : ∀ x, Tendsto (fun k => (p k).eval x / (q k).eval x) atTop (𝓝 (f x))) :
    ∃ a b : ℝ, ∀ x, f x = a * x + b := by
  obtain ⟨P, Q, hP, hQ, h₀, he⟩ := exists_quotient_of_tendsto_of_continuousOn infinite_univ
    PerfectSpace.univ_preperfect hf.continuousOn hp hq (fun k x _ => hd k x) (fun x _ => ht x)
  have hdeg : Q.natDegree ≠ 1 := by
    intro hh; obtain ⟨x, hx⟩ := exists_root_of_natDegree_eq_one hh; exact h₀ x (mem_univ _) hx
  have hC := eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega)
  refine ⟨P.coeff 1 / Q.coeff 0, P.coeff 0 / Q.coeff 0, fun x => ?_⟩
  rw [he x (mem_univ _)]
  have hp' := congrArg (eval x) (eq_X_add_C_of_natDegree_le_one hP)
  have hq' := congrArg (eval x) hC
  simp only [eval_add, eval_mul, eval_C, eval_X] at hp' hq'; rw [hp', hq']; ring

-- Degree-(0,2) quotients e/(x²+e), e=1/(k+1), converge pointwise on the whole line to a
-- spike. On {0} ∪ [1,∞) even the *restricted limit* is continuous, but there is no pole-free
-- rational representative of any degree there. Thus continuity alone cannot replace the
-- no-isolated-points hypothesis in the cancellation step.
example : let e (k : ℕ) := 1 / ((k : ℝ) + 1)
    let f (x : ℝ) := if x = 0 then 1 else (0 : ℝ)
    let S : Set ℝ := {0} ∪ Ici 1
    (∀ x : ℝ, Tendsto (fun k => e k / (x^2 + e k)) atTop (𝓝 (f x))) ∧ ContinuousOn f S ∧
      ¬ ∃ P Q : ℝ[X], (∀ x ∈ S, Q.eval x ≠ 0) ∧ ∀ x ∈ S, f x = P.eval x / Q.eval x := by
  intro e f S
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · intro x; by_cases hx : x = 0
    · subst x; have hpos k : 0 < e k := by dsimp [e]; positivity
      simp [f, (hpos _).ne']
    · have hc : Tendsto (fun _ : ℕ => x ^ 2) atTop (𝓝 (x ^ 2)) := tendsto_const_nhds
      simpa [f, hx, Pi.div_def] using he.div (hc.add he) (by simp [hx])
  constructor
  · apply (continuousOn_singleton f 0).union_of_isClosed _ isClosed_singleton isClosed_Ici
    apply (continuousOn_const (c := (0 : ℝ))).congr; intro x hx
    have : x ≠ 0 := by have : 1 ≤ x := hx; linarith
    simp [f, this]
  · rintro ⟨P, Q, hQ, h⟩
    have hp : P = 0 := P.eq_zero_of_infinite_isRoot ((Ioi_infinite (1 : ℝ)).mono fun x hx => by
      have hmem : x ∈ S := Or.inr (show 1 ≤ x from le_of_lt hx)
      have hn : x ≠ 0 := by have : 1 < x := hx; linarith
      have hh := (eq_div_iff (hQ x hmem)).mp (h x hmem)
      simpa [f, hn, eq_comm] using hh)
    have hh := h 0 (Or.inl rfl); simp [f, hp] at hh
