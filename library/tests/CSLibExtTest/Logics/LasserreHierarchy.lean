/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.LasserreHierarchy
import CSLibExt.Logics.SumsOfSquares
import Mathlib.Tactic.LinearCombination

open MvPolynomial Cslib.Logic.LasserreHierarchy

local notation "P[" n "]" => MvPolynomial (Fin n) ℝ

/-! ### The feasible set

The constraint $x_1 + x_2 - 2 x_1 x_2 = 0$ on $\{0,1\}^2$ says $x_1 = x_2$. -/

private noncomputable def sameBits : Fin 1 → P[2] := fun _ => X 0 + X 1 - 2 * X 0 * X 1

example : (fun _ => true : Fin 2 → Bool) ∈ feasibleSet sameBits := by
  intro j
  simp [sameBits, bit]
  norm_num

example : ![true, false] ∉ feasibleSet sameBits := by
  intro h
  have := h 0
  simp [sameBits, bit] at this

/-! ### Reduction before truncation

On one variable, the constraint $x_1^3 = 0$ has degree $3$, but its multilinear reduction $x_1$
has degree $1$, so $d = 2$ is admissible for the objective $x_1$. The reduced constraint then
forces $\tilde{\mathbb E}[x_1] = 0$, and the degree-$2$ value is the true maximum $0$. -/

private noncomputable def cube : Fin 1 → P[1] := fun _ => X 0 ^ 3

example : (cube 0).totalDegree = 3 := by
  simp [cube, totalDegree_X_pow]

private theorem multilinearize_cube (j : Fin 1) : multilinearize (cube j) = X 0 := by
  simp [cube]

private theorem admissible_cube : Admissible (X 0 : P[1]) cube 2 where
  two_le := le_rfl
  totalDegree_objective_le := by simp
  totalDegree_constraint_le j := by simp [multilinearize_cube]

example : sosValue (X 0 : P[1]) cube 2 admissible_cube = 0 := by
  refine le_antisymm (iSup_le fun E => ?_) ?_
  · have hdeg : (multilinearize (cube 0)).totalDegree + (1 : P[1]).totalDegree ≤ 2 := by
      simp [multilinearize_cube]
    have he : (⟨multilinearize (X 0), admissible_cube.multilinearize_mem_restrictTotalDegree⟩ :
        restrictTotalDegree (Fin 1) ℝ 2) =
        ⟨multilinearize (cube 0) * 1, mul_mem_restrictTotalDegree hdeg⟩ := by
      ext1
      simp [multilinearize_cube]
    rw [he, E.map_constraint_mul 0 1 hdeg]
    simp
  · have hx : ∀ j, eval (fun i => bit ℝ ((fun _ => false : Fin 1 → Bool) i))
        (multilinearize (cube j)) = 0 := by
      simp [multilinearize_cube, bit]
    refine le_iSup_of_le (PseudoExpectation.ofPoint 2 (fun _ => false) hx) (le_of_eq ?_)
    simp [bit]

example : feasibleMax (X 0 : P[1]) cube = 0 := by
  refine le_antisymm (iSup₂_le fun x hx => ?_) ?_
  · have h := hx 0
    cases hx0 : x 0 <;> simp_all [cube, bit]
  · refine le_iSup₂_of_le (fun _ => false) (fun j => by simp [cube, bit]) (le_of_eq ?_)
    simp [bit]

-- A bound on the value transfers to the feasible points: here `x₁ ≤ 0` wherever `x₁³ = 0`.
example (x : Fin 1 → Bool) (hx : x ∈ feasibleSet cube)
    (hc : sosValue (X 0) cube 2 admissible_cube ≤ ((0 : ℝ) : EReal)) :
    eval (fun i => bit ℝ (x i)) (X 0 : P[1]) ≤ 0 :=
  eval_le_of_sosValue_le _ _ _ admissible_cube hc hx

/-! ### An unbounded relaxation of odd degree

For $p = x_1 x_2 x_3$ with $n = d = 3$ and no constraints, the map
$\tilde{\mathbb E}_t[g] = g(0) + t \cdot [x_1 x_2 x_3]\, g$, where $[x_1 x_2 x_3]\, g$ is the
coefficient of $x_1 x_2 x_3$ in $g$, is a degree-$3$ pseudo-expectation for every real $t$: no
product $(x_i^2 - x_i) r$ with $\deg r \le 1$ and no square $s^2$ with $\deg s \le 1$ has that
monomial. So $\mathrm{SoS}_3 = +\infty$, while the true maximum is $1$. -/

private noncomputable def top : Fin 3 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1

private theorem top_apply (i : Fin 3) : top i = 1 := by
  fin_cases i <;> simp [top]

private theorem sum_top : ∑ i ∈ top.support, top i = 3 := by
  have hs : top.support = Finset.univ := by
    ext i
    simp [top_apply]
  simp [hs, top_apply]

private theorem triple_eq : (X 0 * X 1 * X 2 : P[3]) = monomial top 1 := by
  simp only [X, monomial_mul_monomial, mul_one]
  rfl

private theorem multilinearize_triple :
    multilinearize (X 0 * X 1 * X 2 : P[3]) = X 0 * X 1 * X 2 := by
  have h : squarefreeExponent top = top := by
    ext i
    simp [squarefreeExponent, top_apply]
  rw [triple_eq, multilinearize_monomial, h]

private abbrev noConstraint : Fin 0 → P[3] := Fin.elim0

private theorem admissible_triple : Admissible (X 0 * X 1 * X 2 : P[3]) noConstraint 3 where
  two_le := by norm_num
  totalDegree_objective_le := by
    rw [multilinearize_triple, triple_eq, totalDegree_monomial _ one_ne_zero]
    exact sum_top.le
  totalDegree_constraint_le j := j.elim0

private theorem coeff_top_eq_zero {g : P[3]} (hg : g.totalDegree ≤ 2) : g.coeff top = 0 :=
  coeff_eq_zero_of_totalDegree_lt (by rw [sum_top]; omega)

/-- The degree-$3$ pseudo-expectation $\tilde{\mathbb E}_t$. -/
private noncomputable def shifted (t : ℝ) :
    PseudoExpectation (fun j => multilinearize (noConstraint j)) 3 where
  toLinearMap :=
    ((aeval (0 : Fin 3 → ℝ) : P[3] →ₐ[ℝ] ℝ).toLinearMap + t • lcoeff ℝ top) ∘ₗ
      (restrictTotalDegree (Fin 3) ℝ 3).subtype
  map_one := by
    simp [coeff_top_eq_zero (g := 1) (by simp)]
  map_booleanAxiom_mul i r hr := by
    have hXr : (X i * r : P[3]).coeff top = 0 :=
      coeff_top_eq_zero ((totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega))
    have hXXr : (X i * (X i * r) : P[3]).coeff top = 0 := by
      classical
      rw [coeff_X_mul', coeff_X_mul']
      simp [top_apply]
    simp [booleanAxiom, sub_mul, pow_two, mul_assoc, hXr, hXXr]
  map_constraint_mul j := j.elim0
  map_sq_nonneg s hs := by
    have h2 : (s ^ 2).coeff top = 0 := coeff_top_eq_zero ((totalDegree_pow s 2).trans (by omega))
    simpa [h2] using sq_nonneg (eval 0 s)

example : sosValue (X 0 * X 1 * X 2 : P[3]) noConstraint 3 admissible_triple = ⊤ := by
  refine (EReal.eq_top_iff_forall_lt _).mpr fun y => ?_
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one y)) ?_
  refine le_iSup_of_le (shifted (y + 1)) (le_of_eq ?_)
  have hc : (X 0 * X 1 * X 2 : P[3]).coeff top = 1 := by
    simp [triple_eq, coeff_monomial]
  simp [shifted, multilinearize_triple, hc]

example : feasibleMax (X 0 * X 1 * X 2 : P[3]) noConstraint = 1 := by
  refine le_antisymm (iSup₂_le fun x _ => ?_) ?_
  · have h : ∀ b : Bool, 0 ≤ bit ℝ b ∧ bit ℝ b ≤ 1 := by
      intro b
      cases b <;> norm_num [bit]
    simp only [map_mul, eval_X]
    obtain ⟨h0, h0'⟩ := h (x 0)
    obtain ⟨h1, h1'⟩ := h (x 1)
    obtain ⟨h2, h2'⟩ := h (x 2)
    have : bit ℝ (x 0) * bit ℝ (x 1) * bit ℝ (x 2) ≤ 1 := by
      calc bit ℝ (x 0) * bit ℝ (x 1) * bit ℝ (x 2) ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    exact_mod_cast this
  · refine le_iSup₂_of_le (fun _ => true) (fun j => j.elim0) (le_of_eq ?_)
    simp [bit]

/-! ### No certificate at the relaxation value

Take $n = d = 2$, the objective $p = x_2 - x_1$ and the constraint
$q_1 = x_1 + x_2 - 2 x_1 x_2$, whose feasible set is $\{(0,0), (1,1)\}$. The relaxation value is
$\mathrm{SoS}_2 = 0$, the true maximum. Still $p \le 0$ has no degree-$2$ certificate
`Cslib.Logic.SoS.MixedDerivation`: its multipliers would be constants $\gamma, \eta_1, \eta_2$
making $x_1 - x_2 - \gamma q_1 - \eta_1 (x_1^2 - x_1) - \eta_2 (x_2^2 - x_2)$ a sum of squares,
hence nonnegative on $\mathbb R^2$, and no such polynomial is. -/

private noncomputable def slope : P[2] := X 1 - X 0

private theorem multilinearize_slope : multilinearize slope = X 1 - X 0 := by
  simp [slope]

private theorem two_mul_X_mul_X :
    (2 * X 0 * X 1 : P[2]) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 2 := by
  rw [show (2 : P[2]) = C 2 from (map_ofNat C 2).symm, mul_assoc, X, X, monomial_mul_monomial,
    C_mul_monomial, one_mul, mul_one]

private theorem multilinearize_sameBits (j : Fin 1) :
    multilinearize (sameBits j) = X 0 + X 1 - 2 * X 0 * X 1 := by
  have h : squarefreeExponent (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) =
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
    ext i
    fin_cases i <;> simp [squarefreeExponent]
  simp only [sameBits, multilinearize_sub, multilinearize_add, multilinearize_X, two_mul_X_mul_X,
    multilinearize_monomial, h]

private theorem totalDegree_sameBits : (X 0 + X 1 - 2 * X 0 * X 1 : P[2]).totalDegree = 2 := by
  have hsum : ((Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).sum fun _ e => e) = 2 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
  rw [two_mul_X_mul_X]
  refine le_antisymm ?_ ?_
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans ?_) ?_)
    · simp
    · exact (totalDegree_monomial_le _ _).trans hsum.le
  · have h := le_totalDegree
      (p := (X 0 + X 1 - monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 2 : P[2]))
      (s := Finsupp.single 0 1 + Finsupp.single 1 1) ?_
    · rwa [hsum] at h
    · rw [mem_support_iff]
      simp [coeff_X, coeff_monomial]

private theorem totalDegree_boolean (i : Fin 2) : (X i ^ 2 - X i : P[2]).totalDegree = 2 := by
  refine le_antisymm ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_
  · simp [totalDegree_X_pow]
  · simp
  · have h := le_totalDegree (p := (X i ^ 2 - X i : P[2])) (s := Finsupp.single i 2) ?_
    · simpa [Finsupp.sum_single_index] using h
    · rw [mem_support_iff]
      simp [coeff_X_pow, coeff_X, Finsupp.single_eq_single_iff]

private theorem exists_eq_C {f a : P[2]} (hf : f.totalDegree = 2) (h : (a * f).totalDegree ≤ 2) :
    ∃ c, a = C c := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  rw [totalDegree_mul_of_isDomain ha hf0, hf] at h
  exact ⟨_, totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩

private theorem eval_nonneg_of_isSumSq {s : P[2]} (hs : IsSumSq s) (y : Fin 2 → ℝ) :
    0 ≤ eval y s := by
  induction hs with
  | zero => simp
  | sq_add a _ ih =>
    rw [map_add, map_mul]
    exact add_nonneg (mul_self_nonneg _) ih

-- A quadratic `L t - η t²` that is nonnegative for every real `t` has `L = 0`.
private theorem eq_zero_of_forall_nonneg {L η : ℝ} (h : ∀ t : ℝ, 0 ≤ L * t - η * t ^ 2) :
    L = 0 := by
  have hk : 0 < 1 + η ^ 2 := by positivity
  have hq : 0 < 1 + η + η ^ 2 := by nlinarith [sq_nonneg (2 * η + 1)]
  have h1 := h (-L / (1 + η ^ 2))
  have e : L * (-L / (1 + η ^ 2)) - η * (-L / (1 + η ^ 2)) ^ 2 =
      -(L ^ 2 * (1 + η + η ^ 2)) / (1 + η ^ 2) ^ 2 := by
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity), zero_mul] at h1
  have hL : L ^ 2 = 0 := by nlinarith [sq_nonneg L, mul_nonneg (sq_nonneg L) hq.le]
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hL

private theorem admissible_slope : Admissible slope sameBits 2 where
  two_le := le_rfl
  totalDegree_objective_le := by
    rw [multilinearize_slope]
    exact (totalDegree_sub _ _).trans (by simp)
  totalDegree_constraint_le j := by
    rw [multilinearize_sameBits, totalDegree_sameBits]

example : sosValue slope sameBits 2 admissible_slope = 0 := by
  refine le_antisymm (iSup_le fun E => ?_) ?_
  · have mem {g : P[2]} (hg : g.totalDegree ≤ 2) : g ∈ restrictTotalDegree (Fin 2) ℝ 2 :=
      (mem_restrictTotalDegree _ _ _).mpr hg
    have d1 (i : Fin 2) : (X i : P[2]).totalDegree ≤ 2 := by simp
    have d2 (i : Fin 2) : (X i ^ 2 : P[2]).totalDegree ≤ 2 := by simp [totalDegree_X_pow]
    have d01 : (X 0 * X 1 : P[2]).totalDegree ≤ 2 := (totalDegree_mul _ _).trans (by simp)
    have hB (i : Fin 2) :
        E.toLinearMap ⟨X i ^ 2, mem (d2 i)⟩ = E.toLinearMap ⟨X i, mem (d1 i)⟩ := by
      have h := E.map_booleanAxiom_mul i 1 (by simp)
      have he : (⟨booleanAxiom ℝ i * 1, booleanAxiom_mul_mem_restrictTotalDegree i (by simp)⟩ :
          restrictTotalDegree (Fin 2) ℝ 2) = ⟨X i ^ 2, mem (d2 i)⟩ - ⟨X i, mem (d1 i)⟩ := by
        ext1
        simp [booleanAxiom]
      rw [he, map_sub, sub_eq_zero] at h
      exact h
    have hdeg : (multilinearize (sameBits 0)).totalDegree + (1 : P[2]).totalDegree ≤ 2 := by
      simp [multilinearize_sameBits, totalDegree_sameBits]
    have hq : E.toLinearMap ⟨X 0, mem (d1 0)⟩ + E.toLinearMap ⟨X 1, mem (d1 1)⟩ -
        2 * E.toLinearMap ⟨X 0 * X 1, mem d01⟩ = 0 := by
      have h := E.map_constraint_mul 0 1 hdeg
      have he : (⟨multilinearize (sameBits 0) * 1, mul_mem_restrictTotalDegree hdeg⟩ :
          restrictTotalDegree (Fin 2) ℝ 2) =
          ⟨X 0, mem (d1 0)⟩ + ⟨X 1, mem (d1 1)⟩ - (2 : ℝ) • ⟨X 0 * X 1, mem d01⟩ := by
        ext1
        simp [multilinearize_sameBits, smul_eq_C_mul, mul_assoc]
        exact (map_ofNat C 2).symm
      rw [he, map_sub, map_add, map_smul, smul_eq_mul] at h
      exact h
    have hsq (α β : ℝ) : 0 ≤ α ^ 2 * E.toLinearMap ⟨X 0, mem (d1 0)⟩ +
        2 * α * β * E.toLinearMap ⟨X 0 * X 1, mem d01⟩ +
        β ^ 2 * E.toLinearMap ⟨X 1, mem (d1 1)⟩ := by
      have hs : 2 * (C α * X 0 + C β * X 1 : P[2]).totalDegree ≤ 2 := by
        have : (C α * X 0 + C β * X 1 : P[2]).totalDegree ≤ 1 :=
          (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp))
            ((totalDegree_mul _ _).trans (by simp)))
        omega
      have h := E.map_sq_nonneg _ hs
      have he : (⟨(C α * X 0 + C β * X 1) ^ 2, pow_mem_restrictTotalDegree hs⟩ :
          restrictTotalDegree (Fin 2) ℝ 2) =
          (α ^ 2) • ⟨X 0 ^ 2, mem (d2 0)⟩ + (2 * α * β) • ⟨X 0 * X 1, mem d01⟩ +
            (β ^ 2) • ⟨X 1 ^ 2, mem (d2 1)⟩ := by
        ext1
        simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_C_mul, map_pow, map_mul,
          map_ofNat]
        ring
      rw [he, map_add, map_add, map_smul, map_smul, map_smul, hB 0, hB 1] at h
      simpa only [smul_eq_mul] using h
    have hval : E.toLinearMap
        ⟨multilinearize slope, admissible_slope.multilinearize_mem_restrictTotalDegree⟩ =
        E.toLinearMap ⟨X 1, mem (d1 1)⟩ - E.toLinearMap ⟨X 0, mem (d1 0)⟩ := by
      rw [← map_sub]
      congr 1
      ext1
      simp [multilinearize_slope]
    rw [hval]
    set a := E.toLinearMap ⟨X 0, mem (d1 0)⟩
    set b := E.toLinearMap ⟨X 1, mem (d1 1)⟩
    set c := E.toLinearMap ⟨X 0 * X 1, mem d01⟩
    have hb : 0 ≤ b := by simpa using hsq 0 1
    have hkey : 0 ≤ -((b - a) ^ 2 * (b + 1)) := by
      have e : -((b - a) ^ 2 * (b + 1)) = (-(2 * b + 1)) ^ 2 * a +
          2 * (-(2 * b + 1)) * (a + b + 1) * c + (a + b + 1) ^ 2 * b := by
        linear_combination (-(2 * b + 1)) * (a + b + 1) * hq
      rw [e]
      exact hsq _ _
    have hba : (b - a) ^ 2 = 0 := by
      nlinarith [sq_nonneg (b - a), mul_nonneg (sq_nonneg (b - a)) hb]
    have : b - a = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hba
    rw [this]
    simp
  · have hx : ∀ j, eval (fun i => bit ℝ ((fun _ => false : Fin 2 → Bool) i))
        (multilinearize (sameBits j)) = 0 := by
      simp [multilinearize_sameBits, bit]
    refine le_iSup_of_le (PseudoExpectation.ofPoint 2 (fun _ => false) hx) (le_of_eq ?_)
    simp [multilinearize_slope, bit]

example : ¬ ∃ (s : P[2]) (g : Fin 1 → P[2]) (h : Fin 2 → P[2]),
    Cslib.Logic.SoS.MixedDerivation ∅ (fun j => multilinearize (sameBits j)) 2
      (-multilinearize slope) (-0) s (Fin.elim0 : Fin 0 → P[2]) Fin.elim0 g h := by
  rintro ⟨s, g, h, hD⟩
  obtain ⟨⟨hs, -⟩, -, hg, hh, heq⟩ := Cslib.Logic.SoS.mixedDerivation_iff.mp hD
  obtain ⟨γ, hγ⟩ := exists_eq_C (by rw [multilinearize_sameBits, totalDegree_sameBits]) (hg 0)
  obtain ⟨η₀, hη₀⟩ := exists_eq_C (totalDegree_boolean 0) (hh 0)
  obtain ⟨η₁, hη₁⟩ := exists_eq_C (totalDegree_boolean 1) (hh 1)
  have key (y : Fin 2 → ℝ) : 0 ≤ y 0 - y 1 - γ * (y 0 + y 1 - 2 * y 0 * y 1) -
      η₀ * (y 0 ^ 2 - y 0) - η₁ * (y 1 ^ 2 - y 1) := by
    have e := congrArg (eval y) heq
    simp only [Fin.sum_univ_zero, Fin.sum_univ_one, Fin.sum_univ_two, hγ, hη₀, hη₁,
      multilinearize_sameBits, multilinearize_slope, map_add, map_sub, map_mul, map_neg, map_pow,
      eval_C, eval_X, map_ofNat, neg_zero, add_zero] at e
    have := eval_nonneg_of_isSumSq hs y
    linarith
  have line₀ (t : ℝ) : 0 ≤ (1 - γ + η₀) * t - η₀ * t ^ 2 := by
    have := key ![t, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    linarith
  have line₁ (t : ℝ) : 0 ≤ (-1 - γ + η₁) * t - η₁ * t ^ 2 := by
    have := key ![0, t]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    linarith
  have h₀ : η₀ = γ - 1 := by linarith [eq_zero_of_forall_nonneg line₀]
  have h₁ : η₁ = γ + 1 := by linarith [eq_zero_of_forall_nonneg line₁]
  have := key ![-γ / 2, 1 - γ / 2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h₀, h₁] at this
  nlinarith [this]

/-! ### Exactness at the hierarchy threshold

Test `sosValue_eq_feasibleMax` and `sosValue_eq_feasibleMax_of_unconstrained` across constrained,
unconstrained, zero-variable, and infeasible systems. -/

-- For $p = x_1 x_2 x_3$ with $n = 3$ and no constraints, exactness holds at $d = 6$ (in contrast
-- to $d = 3$ above, where the relaxation is $+\infty$), giving $\mathrm{SoS}_6 = 1$.
example :
    ∃ hd : Admissible (X 0 * X 1 * X 2 : P[3]) noConstraint 6,
      sosValue (X 0 * X 1 * X 2 : P[3]) noConstraint 6 hd = 1 := by
  have hd : Admissible (X 0 * X 1 * X 2 : P[3]) noConstraint 6 :=
    { two_le := by norm_num
      totalDegree_objective_le := by
        rw [multilinearize_triple, triple_eq, totalDegree_monomial _ one_ne_zero]
        exact sum_top.le.trans (by norm_num)
      totalDegree_constraint_le := fun j => j.elim0 }
  refine ⟨hd, (sosValue_eq_feasibleMax_of_unconstrained _ _ 6 hd (by norm_num)).trans ?_⟩
  refine le_antisymm (iSup₂_le fun x _ => ?_) ?_
  · have h : ∀ b : Bool, 0 ≤ bit ℝ b ∧ bit ℝ b ≤ 1 := by
      intro b
      cases b <;> norm_num [bit]
    simp only [map_mul, eval_X]
    obtain ⟨h0, h0'⟩ := h (x 0)
    obtain ⟨h1, h1'⟩ := h (x 1)
    obtain ⟨h2, h2'⟩ := h (x 2)
    have : bit ℝ (x 0) * bit ℝ (x 1) * bit ℝ (x 2) ≤ 1 := by
      calc bit ℝ (x 0) * bit ℝ (x 1) * bit ℝ (x 2) ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    exact_mod_cast this
  · refine le_iSup₂_of_le (fun _ => true) (fun j => j.elim0) (le_of_eq ?_)
    simp [bit]

-- Degenerate case $n = 0, m = 0$: the feasible set is a singleton and exactness gives the constant.
example :
    ∃ hd : Admissible (C 5 : P[0]) (Fin.elim0 : Fin 0 → P[0]) 2,
      sosValue (C 5 : P[0]) (Fin.elim0 : Fin 0 → P[0]) 2 hd = (5 : ℝ) := by
  have hd : Admissible (C 5 : P[0]) (Fin.elim0 : Fin 0 → P[0]) 2 :=
    { two_le := le_rfl
      totalDegree_objective_le :=
        (totalDegree_multilinearize_le _).trans (by simp)
      totalDegree_constraint_le := fun j => j.elim0 }
  refine ⟨hd, (sosValue_eq_feasibleMax_of_unconstrained _ _ 2 hd (by norm_num)).trans ?_⟩
  refine le_antisymm (iSup₂_le fun x _ => by simp) ?_
  refine le_iSup₂_of_le (Fin.elim0 : Fin 0 → Bool) (fun j => j.elim0) (le_of_eq ?_)
  simp

-- Constrained exactness on $x_1^3 = 0$ at $d = 2 \cdot 1 + \deg \tilde q_1 = 3$ gives $0$.
example :
    ∃ hd : Admissible (X 0 : P[1]) cube 3,
      sosValue (X 0 : P[1]) cube 3 hd = 0 := by
  have hd : Admissible (X 0 : P[1]) cube 3 :=
    { two_le := by norm_num
      totalDegree_objective_le := by simp
      totalDegree_constraint_le := fun j => by simp [multilinearize_cube] }
  have hdeg : 2 * 1 + Finset.univ.sup (fun j => (multilinearize (cube j)).totalDegree) ≤ 3 := by
    simp [multilinearize_cube]
  refine ⟨hd, (sosValue_eq_feasibleMax _ _ 3 hd hdeg).trans ?_⟩
  refine le_antisymm (iSup₂_le fun x hx => ?_) ?_
  · have h := hx 0
    cases hx0 : x 0 <;> simp_all [cube, bit]
  · refine le_iSup₂_of_le (fun _ => false) (fun j => by simp [cube, bit]) (le_of_eq ?_)
    simp [bit]

-- Constrained exactness on $x_1 + x_2 - 2 x_1 x_2 = 0$ ($n = 2$, $\deg \tilde q_1 = 2$) at $d = 6$.
example :
    ∃ hd : Admissible slope sameBits 6,
      sosValue slope sameBits 6 hd = 0 := by
  have hd : Admissible slope sameBits 6 :=
    { two_le := by norm_num
      totalDegree_objective_le := by
        rw [multilinearize_slope]
        exact (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
      totalDegree_constraint_le := fun j => by
        rw [multilinearize_sameBits, totalDegree_sameBits]
        norm_num }
  have hdeg : 2 * 2 +
      Finset.univ.sup (fun j => (multilinearize (sameBits j)).totalDegree) ≤ 6 := by
    simp [multilinearize_sameBits, totalDegree_sameBits]
  refine ⟨hd, (sosValue_eq_feasibleMax _ _ 6 hd hdeg).trans ?_⟩
  refine le_antisymm (iSup₂_le fun x hx => ?_) ?_
  · have h := hx 0
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp_all [slope, sameBits, bit]
  · refine le_iSup₂_of_le (fun _ => false) (fun j => by simp [sameBits, bit]) (le_of_eq ?_)
    simp [slope, bit]

-- Empty feasible set ($q_1 = 1$, $n = 1$): exactness gives $\mathrm{SoS}_2 = -\infty$.
example :
    ∃ hd : Admissible (0 : P[1]) (fun _ : Fin 1 => (1 : P[1])) 2,
      sosValue (0 : P[1]) (fun _ : Fin 1 => (1 : P[1])) 2 hd = ⊥ := by
  have hd : Admissible (0 : P[1]) (fun _ : Fin 1 => (1 : P[1])) 2 :=
    { two_le := le_rfl
      totalDegree_objective_le := by simp
      totalDegree_constraint_le := fun _ => by simp }
  have hdeg : 2 * 1 +
      Finset.univ.sup (fun _ : Fin 1 => (multilinearize (1 : P[1])).totalDegree) ≤ 2 := by
    simp
  refine ⟨hd, (sosValue_eq_feasibleMax _ _ 2 hd hdeg).trans ?_⟩
  refine le_antisymm (iSup₂_le fun x hx => ?_) bot_le
  have h := hx 0
  simp at h

-- Empty feasible set with zero variables ($q_1 = 1$, $n = 0$): exactness gives
-- $\mathrm{SoS}_2 = -\infty$.
example :
    ∃ hd : Admissible (0 : P[0]) (fun _ : Fin 1 => (1 : P[0])) 2,
      sosValue (0 : P[0]) (fun _ : Fin 1 => (1 : P[0])) 2 hd = ⊥ := by
  have hd : Admissible (0 : P[0]) (fun _ : Fin 1 => (1 : P[0])) 2 :=
    { two_le := le_rfl
      totalDegree_objective_le := by simp
      totalDegree_constraint_le := fun _ => by simp }
  have hdeg : 2 * 0 +
      Finset.univ.sup (fun _ : Fin 1 => (multilinearize (1 : P[0])).totalDegree) ≤ 2 := by
    simp
  refine ⟨hd, (sosValue_eq_feasibleMax _ _ 2 hd hdeg).trans ?_⟩
  refine le_antisymm (iSup₂_le fun x hx => ?_) bot_le
  have h := hx 0
  simp at h
