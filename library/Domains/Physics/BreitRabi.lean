/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Breit–Rabi energies for electronic spin one-half

The total magnetic quantum number partitions the product basis into two singletons and
pairs. Restricting the Hamiltonian to each pair reduces the spectral computation to a
quadratic equation. -/

open Matrix Filter Topology
open scoped Kronecker

namespace WantedExt.Physics

private abbrev Index (n : ℕ) := Fin (n + 1) × Fin 2

-- The level increases by one when the electron has positive spin projection.
private def level {n : ℕ} (p : Index n) : Fin (n + 2) :=
  ⟨p.1.val + (if p.2 = 0 then 1 else 0), by split <;> omega⟩

private def edge (n : ℕ) : Fin 2 → Index n := ![(Fin.last n, 0), (0, 1)]
private def pair {n : ℕ} (k : Fin n) : Fin 2 → Index n := ![(k.castSucc, 0), (k.succ, 1)]
private def edgeLevel (n : ℕ) : Fin 2 → Fin (n + 2) := ![Fin.last (n + 1), 0]
private def midLevel {n : ℕ} (k : Fin n) : Fin (n + 2) := k.castSucc.succ
private noncomputable def weight {n : ℕ} (l : Fin (n + 2)) : ℝ := -((n : ℝ) / 2 + 1 / 2) + l.val

private lemma weight_inj (n : ℕ) : Function.Injective (fun l : Fin (n + 2) => (weight l : ℂ)) := by
  intro l j h
  have h' := Complex.ofReal_injective h
  simp only [weight, add_right_inj, Nat.cast_inj] at h'
  exact Fin.ext h'

-- The fibers at the two ends are singletons; all others have the two displayed indices.
private lemma edgeFiber {n : ℕ} (a : Fin 2) (p : Index n) :
    level p = edgeLevel n a ↔ p = edge n a := by
  obtain ⟨i, j⟩ := p
  fin_cases a <;> fin_cases j <;>
    simp [edgeLevel, edge, level, Prod.ext_iff, Fin.ext_iff, -Fin.val_eq_zero_iff]
  omega

private lemma midFiber {n : ℕ} (k : Fin n) (p : Index n) :
    level p = midLevel k ↔ p ∈ Set.range (pair k) := by
  obtain ⟨i, j⟩ := p
  fin_cases j <;>
    simp [level, midLevel, pair, Prod.ext_iff, Fin.ext_iff, -Fin.val_eq_zero_iff]

private lemma pair_inj {n : ℕ} (k : Fin n) : Function.Injective (pair k) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [pair]

private lemma level_cases {n : ℕ} (l : Fin (n + 2)) :
    (∃ a, l = edgeLevel n a) ∨ ∃ k : Fin n, l = midLevel k := by
  by_cases h : l.val = 0
  · exact .inl ⟨1, Fin.ext h⟩
  by_cases h' : l.val = n + 1
  · exact .inl ⟨0, Fin.ext h'⟩
  exact .inr ⟨⟨l.val - 1, by omega⟩, Fin.ext (by simp [midLevel]; omega)⟩

private lemma level_surj (n : ℕ) : Function.Surjective (@level n) := by
  intro l
  obtain ⟨a, rfl⟩ | ⟨k, rfl⟩ := level_cases l
  · exact ⟨_, (edgeFiber a _).2 rfl⟩
  · exact ⟨_, (midFiber k _).2 ⟨0, rfl⟩⟩

private noncomputable def zNuc (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  diagonal fun i => ((-((n : ℝ) / 2) + (i.val : ℝ) : ℝ) : ℂ)

private noncomputable def raising (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := of fun i j =>
  if i.val = j.val + 1 then (Real.sqrt (((n : ℝ) - j.val) * (j.val + 1)) : ℂ) else 0

private noncomputable def jDiag : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 0; 0, -1 / 2]
private def jPlus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
private noncomputable def iz (n : ℕ) := zNuc n ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
private noncomputable def jz (n : ℕ) := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ⊗ₖ jDiag
private noncomputable def ham (n : ℕ) (A μ gJ gI B : ℝ) :=
  (A : ℂ) • (zNuc n ⊗ₖ jDiag + (1 / 2 : ℂ) •
    (raising n ⊗ₖ jPlus.transpose + (raising n).transpose ⊗ₖ jPlus)) +
    ((μ * B : ℝ) : ℂ) • ((gJ : ℂ) • jz n - (gI : ℂ) • iz n)

-- In the product basis, the total projection is diagonal with entries indexed by level.
private lemma projection_eq (n : ℕ) :
    iz n + jz n = diagonal (fun p : Index n => (weight (level p) : ℂ)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> by_cases h : i = j <;>
    simp [iz, jz, jDiag, zNuc, kroneckerMap_apply, h, level, weight] <;> ring

-- No term of the Hamiltonian connects distinct levels: the ladder operators flip both spins.
private lemma ham_off {n : ℕ} (A μ gJ gI B : ℝ) (p r : Index n) (h : level p ≠ level r) :
    ham n A μ gJ gI B p r = 0 := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := r
  have h' := Ne.symm h
  fin_cases a <;> fin_cases b <;>
    simp_all [level, ham, iz, jz, zNuc, jDiag, jPlus, raising, kroneckerMap_apply, diagonal_apply,
      Fin.ext_iff, -Fin.val_eq_zero_iff]

private lemma edge_entry {n : ℕ} (A μ gJ gI B : ℝ) (a : Fin 2) :
    ham n A μ gJ gI B (edge n a) (edge n a) =
      ((A * (n : ℝ) / 4 + (![1, -1] : Fin 2 → ℝ) a * μ * B * (gJ / 2 - n / 2 * gI) : ℝ) : ℂ) := by
  fin_cases a <;>
    simp [ham, iz, jz, zNuc, jDiag, jPlus, edge, raising, kroneckerMap_apply] <;> ring

private lemma pair_entries {n : ℕ} (k : Fin n) (A μ gJ gI B : ℝ) :
    let m : ℝ := -(n / 2 : ℝ) + 1 / 2 + k.val
    let c := -A / 4 - gI * μ * B * m
    let z := (A * m + (gJ + gI) * μ * B) / 2
    let q := A / 2 * Real.sqrt (((n : ℝ) / 2 + 1 / 2) ^ 2 - m ^ 2)
    (ham n A μ gJ gI B).submatrix (pair k) (pair k) =
      !![((c + z : ℝ) : ℂ), (q : ℂ); (q : ℂ), ((c - z : ℝ) : ℂ)] := by
  dsimp only
  have hr : ((n : ℝ) / 2 + 1 / 2) ^ 2 - (-(n / 2 : ℝ) + 1 / 2 + k.val) ^ 2 =
      (n - (k.val : ℝ)) * (k.val + 1) := by ring
  rw [hr]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [ham, iz, jz, zNuc, jDiag, jPlus, pair, raising, kroneckerMap_apply] <;> ring

-- For a diagonal observable, an eigenspace consists exactly of vectors supported on its fiber.
private lemma diagonal_space {ι κ : Type*} [Fintype ι] [DecidableEq ι] (L : ι → κ)
    (d : κ → ℂ) (hd : Function.Injective d) (l : κ) :
    Module.End.eigenspace (toLin' (diagonal fun i => d (L i))) (d l) =
      Pi.spanSubset ℂ {i | L i = l} := by
  ext v
  rw [Module.End.mem_eigenspace_iff, Pi.mem_spanSubset_iff, funext_iff]
  simp only [toLin'_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Set.mem_ofPred_eq]
  constructor
  · intro h i hi
    by_contra hn
    exact hi (hd (mul_right_cancel₀ hn (h i)))
  · intro h i
    by_cases hi : L i = l
    · rw [hi]
    · simp [h i hi]

private lemma unique_components {ι κ : Type*} [Finite ι] [Fintype κ]
    (L : ι → κ) (v : ι → ℂ) : ∃! w : κ → ι → ℂ,
      (∀ l, w l ∈ Pi.spanSubset ℂ {i | L i = l}) ∧ v = ∑ l, w l := by
  classical
  let w (l : κ) (i : ι) := if L i = l then v i else 0
  refine ⟨w, ⟨fun l => Pi.mem_spanSubset_iff.mpr (fun i hi => ite_eq_right hi), ?_⟩, ?_⟩
  · ext i
    simp [w, Finset.sum_apply]
  · rintro u ⟨hu, hsum⟩
    funext l i
    have hout (j : κ) (hj : L i ≠ j) := (Pi.mem_spanSubset_iff.mp (hu j)) i hj
    by_cases hi : L i = l
    · simp only [w, ite_eq_left hi]
      rw [hsum, Finset.sum_apply]
      symm
      exact Finset.sum_eq_single l (fun j _ hj => hout j (hi ▸ Ne.symm hj)) (by simp)
    · exact (hout l hi).trans (ite_eq_right hi).symm

-- On each fiber, matrix-vector multiplication restricts to the corresponding submatrix.
private lemma restrict_action {ι κ : Type*} [Fintype ι] [Fintype κ] (b : κ → ι)
    (hb : Function.Injective b) (T : Matrix ι ι ℂ)
    (hz : ∀ i j, j ∉ Set.range b → T (b i) j = 0) (v : ι → ℂ) (i : κ) :
    ((T.submatrix b b) *ᵥ (v ∘ b)) i = (T *ᵥ v) (b i) := by
  apply Fintype.sum_of_injective b hb
  · intro j hj
    simp [hz i j hj]
  · intro j
    rfl

private lemma lift_eigenvalue {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (b : κ → ι) (hb : Function.Injective b) (T : Matrix ι ι ℂ)
    (hr : ∀ i j, j ∉ Set.range b → T (b i) j = 0)
    (hc : ∀ i j, j ∉ Set.range b → T j (b i) = 0) (e : ℂ)
    (h : Module.End.HasEigenvalue (T.submatrix b b).toLin' e) :
    Module.End.HasEigenvalue T.toLin' e := by
  obtain ⟨v, hv, hn⟩ := h.exists_hasEigenvector
  let u := Function.extend b v (fun _ => 0)
  have hu (i) : u (b i) = v i := hb.extend_apply _ _ _
  have he : u ∘ b = v := funext hu
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := u)
  constructor
  · rw [Module.End.mem_eigenspace_iff] at hv ⊢
    ext j
    by_cases hj : j ∈ Set.range b
    · obtain ⟨i, rfl⟩ := hj
      change (T *ᵥ u) (b i) = e * u (b i)
      rw [← restrict_action b hb T hr, he, hu]
      exact congrFun hv i
    · have hj0 := Function.extend_apply' v (fun _ => (0 : ℂ)) j hj
      change ∑ x, T j x * u x = e * u j
      rw [show u j = 0 from hj0, mul_zero]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : x ∈ Set.range b
      · obtain ⟨i, rfl⟩ := hx
        rw [hc i j hj, zero_mul]
      · rw [show u x = 0 from Function.extend_apply' _ _ _ hx, mul_zero]
  · intro h0
    exact hn (he ▸ by simp [h0])

-- A stretched eigenvector is a single coordinate. On the row too, only this coordinate survives.
private lemma edge_vector {n : ℕ} (T : Matrix (Index n) (Index n) ℂ)
    (hoff : ∀ p r, level p ≠ level r → T p r = 0) (a : Fin 2) :
    T *ᵥ Pi.single (edge n a) 1 = T (edge n a) (edge n a) • Pi.single (edge n a) 1 := by
  have hl := (edgeFiber a (edge n a)).2 rfl
  funext i
  by_cases h : i = edge n a
  · simp [h]
  · simp [Pi.single_eq_of_ne h, hoff i _ (hl ▸ mt (edgeFiber a i).1 h)]

private lemma edge_row {n : ℕ} (T : Matrix (Index n) (Index n) ℂ)
    (hoff : ∀ p r, level p ≠ level r → T p r = 0) (a : Fin 2) (v : Index n → ℂ) :
    (T *ᵥ v) (edge n a) = T (edge n a) (edge n a) * v (edge n a) := by
  apply Finset.sum_eq_single
  · intro j _ hj
    have he := (edgeFiber a (edge n a)).2 rfl
    change T (edge n a) j * v j = 0
    rw [hoff _ j (fun hh => hj ((edgeFiber a j).1 (hh.symm.trans he))), zero_mul]
  · simp

-- A full eigenvector is nonzero on some block; conversely a block eigenvector extends by zero.
private lemma full_spectrum {n : ℕ} (T : Matrix (Index n) (Index n) ℂ)
    (hoff : ∀ p r, level p ≠ level r → T p r = 0) (e : ℂ) :
    Module.End.HasEigenvalue T.toLin' e ↔ (∃ a, e = T (edge n a) (edge n a)) ∨
      ∃ k : Fin n, Module.End.HasEigenvalue (T.submatrix (pair k) (pair k)).toLin' e := by
  have hout (k : Fin n) (i j) (hj : j ∉ Set.range (pair k)) : level (pair k i) ≠ level j := by
    rw [(midFiber k _).2 ⟨i, rfl⟩]
    exact fun h => hj ((midFiber k j).1 h.symm)
  constructor
  · intro h
    obtain ⟨v, hv, hn⟩ := h.exists_hasEigenvector
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hn
    rw [Module.End.mem_eigenspace_iff] at hv
    obtain ⟨a, ha⟩ | ⟨k, hk⟩ := level_cases (level p)
    · obtain rfl := (edgeFiber a p).1 ha
      refine .inl ⟨a, mul_right_cancel₀ hp ?_⟩
      exact ((congrFun hv _).symm.trans (edge_row T hoff a v))
    · obtain ⟨i, rfl⟩ := (midFiber k p).1 hk
      refine .inr ⟨k, Module.End.hasEigenvalue_of_hasEigenvector (x := v ∘ pair k) ⟨?_, ?_⟩⟩
      · apply Module.End.mem_eigenspace_iff.2
        funext j
        exact (restrict_action _ (pair_inj k) T (fun a b h => hoff _ _ (hout k a b h)) _ j).trans
          (congrFun hv _)
      · exact fun h0 => hp (congrFun h0 i)
  · rintro (⟨a, rfl⟩ | ⟨k, h⟩)
    · refine Module.End.hasEigenvalue_of_hasEigenvector (x := Pi.single (edge n a) 1)
        ⟨Module.End.mem_eigenspace_iff.2 (edge_vector T hoff a), ?_⟩
      intro h
      simpa using congrFun h (edge n a)
    · exact lift_eigenvalue _ (pair_inj k) T (fun a b h => hoff _ _ (hout k a b h))
        (fun a b h => hoff _ _ (Ne.symm (hout k a b h))) _ h

private lemma edge_space {n : ℕ} (a : Fin 2) :
    Pi.spanSubset ℂ {p : Index n | level p = edgeLevel n a} =
      Submodule.span ℂ {Pi.single (edge n a) 1} := by
  have h : {p : Index n | level p = edgeLevel n a} = {edge n a} := Set.ext (edgeFiber a)
  simp [h, Pi.spanSubset]

private lemma pair_space {n : ℕ} (k : Fin n) :
    Pi.spanSubset ℂ {p : Index n | level p = midLevel k} =
      Submodule.span ℂ {Pi.single (pair k 0) 1, Pi.single (pair k 1) 1} := by
  have h : {p : Index n | level p = midLevel k} = Set.range (pair k) := Set.ext (midFiber k)
  have hp : Set.range (pair k) = {pair k 0, pair k 1} := by
    ext p
    simp [Set.mem_range, Fin.exists_fin_two, eq_comm]
  simp [h, hp, Pi.spanSubset]

private lemma pair_rank {n : ℕ} (k : Fin n) :
    Module.finrank ℂ (Pi.spanSubset ℂ {p : Index n | level p = midLevel k}) = 2 := by
  have h : {p : Index n | level p = midLevel k} = Set.range (pair k) := Set.ext (midFiber k)
  rw [h, Pi.spanSubset, ← Set.range_comp]
  simpa using finrank_span_eq_card ((Pi.basisFun ℂ (Index n)).linearIndependent.comp _ (pair_inj k))

-- The characteristic polynomial factors once the length of the traceless part is known.
private lemma two_spectrum (c z q r : ℝ) (hr : r ^ 2 = z ^ 2 + q ^ 2) (e : ℂ) :
    Module.End.HasEigenvalue (toLin' !![((c + z : ℝ) : ℂ), (q : ℂ); (q : ℂ), ((c - z : ℝ) : ℂ)]) e ↔
    e = ((c + r : ℝ) : ℂ) ∨ e = ((c - r : ℝ) : ℂ) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', charpoly_fin_two,
    Polynomial.IsRoot.def, trace_fin_two, det_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, cons_val_zero, cons_val_one, of_apply,
    Complex.ofReal_add, Complex.ofReal_sub]
  have h : (r : ℂ) ^ 2 = (z : ℂ) ^ 2 + (q : ℂ) ^ 2 := by exact_mod_cast hr
  rw [← sub_eq_zero (a := e) (b := (c : ℂ) + r), ← sub_eq_zero (a := e) (b := (c : ℂ) - r),
    ← mul_eq_zero]
  apply (congrArg (fun w : ℂ => w = 0) ?_).to_iff
  linear_combination h

-- The square root is a hypotenuse with a strictly positive transverse component.
private noncomputable def root (b t : ℝ) := Real.sqrt (1 + 2 * b * t + t ^ 2)

private lemma root_sq (b t : ℝ) (hb : b ^ 2 < 1) : (root b t) ^ 2 = 1 + 2 * b * t + t ^ 2 :=
  Real.sq_sqrt (by nlinarith [sq_nonneg (t + b)])

private lemma root_pos (b t : ℝ) (hb : b ^ 2 < 1) : 0 < root b t :=
  Real.sqrt_pos.2 (by nlinarith [sq_nonneg (t + b)])

-- Rationalizing the difference avoids subtracting two divergent quantities.
private lemma root_limits (b u : ℝ) (hb : b ^ 2 < 1) :
    let L := comap (fun t : ℝ => |t|) atTop
    Tendsto (fun t => root b t - |t| - b * Real.sign t) L (𝓝 0) ∧
    Tendsto (fun t => (t + b) / root b t - Real.sign t) L (𝓝 0) ∧
    Tendsto (fun t => u / root b t) L (𝓝 0) := by
  intro L
  have hL : Tendsto (fun t : ℝ => |t|) L atTop := tendsto_comap
  have hshift : Tendsto (fun t : ℝ => |t + b|) L atTop := by
    apply tendsto_atTop_mono _ (tendsto_atTop_add_const_right L (-|b|) hL)
    intro t
    have ht : |t| ≤ |t + b| + |b| := by simpa using abs_sub (t + b) b
    linarith
  have hdom (t : ℝ) : |t + b| ≤ root b t := by
    nlinarith [root_sq b t hb, root_pos b t hb, sq_abs (t+b), abs_nonneg (t+b)]
  have hroot := tendsto_atTop_mono hdom hshift
  have hden : Tendsto (fun t : ℝ => root b t + |t + b|) L atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_right (abs_nonneg (t+b))) hroot
  have herr : Tendsto (fun t : ℝ => root b t - |t + b|) L (𝓝 0) := by
    apply (tendsto_const_nhds (x := 1 - b ^ 2) |>.div_atTop hden).congr
    intro t
    apply (div_eq_iff (ne_of_gt (add_pos_of_pos_of_nonneg (root_pos b t hb) (abs_nonneg _)))).2
    nlinarith [root_sq b t hb, sq_abs (t+b)]
  refine ⟨herr.congr' ?_, ?_, tendsto_const_nhds.div_atTop hroot⟩
  · filter_upwards [hL.eventually_gt_atTop |b|] with t ht
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      rw [Real.sign_of_pos (by linarith [abs_nonneg b] : 0 < t), abs_of_nonneg h,
        abs_of_nonneg (by linarith [neg_abs_le b] : 0 ≤ t + b)]
      ring
    · rw [abs_of_neg h] at ht
      rw [Real.sign_of_neg h, abs_of_neg h, abs_of_neg (by linarith [le_abs_self b] : t+b < 0)]
      ring
  · have hquot := herr.div_atTop hroot
    change Tendsto _ (comap abs atTop) _ at hquot ⊢
    rw [comap_abs_atTop, tendsto_sup] at hquot ⊢
    constructor
    · apply hquot.1.congr'
      filter_upwards [eventually_lt_atBot (min 0 (-b))] with t ht
      rw [abs_of_neg (by linarith [min_le_right (0:ℝ) (-b)] : t+b < 0),
        Real.sign_of_neg (lt_of_lt_of_le ht (min_le_left ..))]
      field_simp [ne_of_gt (root_pos b t hb)]
      ring
    · apply (show Tendsto (fun t : ℝ => -((root b t - |t+b|) / root b t)) atTop (𝓝 0) by
        simpa using hquot.2.neg).congr'
      filter_upwards [eventually_gt_atTop (max 0 (-b))] with t ht
      rw [abs_of_pos (by linarith [le_max_right (0:ℝ) (-b)] : 0 < t+b),
        Real.sign_of_pos (lt_of_le_of_lt (le_max_left ..) ht)]
      field_simp [ne_of_gt (root_pos b t hb)]
      ring

-- Squaring the traceless eigenvalue cancels the two occurrences of the magnetic projection squared.
private lemma block_length (I m A f : ℝ) (hD : 0 < 2 * I + 1) (hA : 0 < A)
    (hm : 0 ≤ (I + 1 / 2) ^ 2 - m ^ 2) (hb : (2 * m / (2 * I + 1)) ^ 2 < 1) :
    let Δ := A * (I + 1 / 2)
    (Δ / 2 * root (2 * m / (2 * I + 1)) (f / Δ)) ^ 2 =
      ((A * m + f) / 2) ^ 2 + (A / 2 * Real.sqrt ((I + 1 / 2) ^ 2 - m ^ 2)) ^ 2 := by
  intro Δ
  rw [mul_pow, root_sq _ _ hb, mul_pow, Real.sq_sqrt hm]
  dsimp [Δ]
  rw [show I + 1 / 2 = (2 * I + 1) / 2 by ring]
  generalize 2 * I + 1 = D at hD ⊢
  field_simp
  ring

private lemma rad_deriv (b : ℝ) : HasDerivAt (root b) b 0 := by
  have hp : HasDerivAt (fun t : ℝ => 1 + 2 * b * t + t ^ 2) (2 * b) 0 := by
    exact (((hasDerivAt_const_mul (x := (0 : ℝ)) (2 * b)).const_add 1).add
      (hasDerivAt_pow 2 0)).congr_deriv (by norm_num)
  exact (hp.sqrt (by norm_num)).congr_deriv (by norm_num)

private lemma energy_deriv (D Δ m s gI gJ μ : ℝ) (hD : D ≠ 0) (hΔ : Δ ≠ 0) (hμ : μ ≠ 0) :
    HasDerivAt (fun B : ℝ => -Δ / (2 * D) - gI * μ * m * B +
      s * Δ / 2 * root (2 * m / D) ((gJ + gI) * μ * B / Δ))
      ((-gI + s * (gJ + gI) / D) * μ * m) 0 := by
  -- In field units Δ/μ, the dimensionless slope is the sum of the two g-factors.
  have hx : HasDerivAt (fun B : ℝ => (gJ + gI) * μ * B / Δ) ((gJ + gI) / (Δ / μ)) 0 := by
    apply ((hasDerivAt_const_mul (x := (0 : ℝ)) ((gJ + gI) * μ)).div_const Δ).congr_deriv
    field_simp
  have hr := (rad_deriv (2 * m / D)).comp_of_eq 0 hx (by simp)
  apply (((hasDerivAt_const _ _).sub (hasDerivAt_const_mul (gI * μ * m))).add
    (hr.const_mul (s * Δ / 2))).congr_deriv
  field_simp
  ring

/-- The Breit–Rabi formula in units `ℏ = 1`, with nuclear spin `I = n / 2`, `n > 0`,
electronic spin `J = 1/2`, positive hyperfine constant `A` and Bohr magneton `μ`, and arbitrary
real `gJ`, `gI` and magnetic field `B`. The product basis is `|m_I, m_J⟩`, with
`m_I = -I + i` and electronic indices `0, 1` denoting `+1/2, -1/2`. The nuclear raising
matrix has the normalized spin coefficients `sqrt ((n - i) * (i + 1))`; its transpose is
the lowering matrix. Thus `dot` is `I_z J_z + (I₊ J₋ + I₋ J₊)/2 = I · J`, and
`H B = A I · J + μ B (gJ J_z - gI I_z)`. The negative nuclear Zeeman convention gives
`x B = (gJ + gI) μ B / Δ`, with `Δ = A (I + 1/2)`.

The eigenspaces of `F_z = I_z + J_z` form a direct sum of invariant blocks. For `s ∈ {+1, −1}`, the
stretched block `m = s*(I + 1/2)` is one-dimensional, with energy
`I*Δ/(2*I+1) + s*μ*B*(gJ/2 − I*gI)`. For `m = −I + 1/2, …, I − 1/2`, the ordered product basis is
`|m − 1/2, +1/2⟩`, `|m + 1/2, −1/2⟩`. Write `r_m(t) = sqrt(1 + 4*m*t/(2*I+1) + t^2)`. The two
energies are `E_s(B) = −Δ/(2*(2*I+1)) − gI*μ*m*B + s*Δ*r_m(x B)/2`, with `E_−(B) < E_+(B)`; together
with the stretched energies these exhaust the spectrum. The signs label the upper and lower energy
branches, not a total-spin measurement at nonzero field. At zero field `r_m(0) = 1`, so
`E_s(0) = −Δ/(2*(2*I+1)) + s*Δ/2`; the derivative with respect to `B` there is
`(−gI + s*(gJ+gI)/(2*I+1))*μ*m`. As `|t| → ∞`, `r_m(t) − |t| − 2*m*sign(t)/(2*I+1) → 0`. In the
normalized traceless block, the first diagonal entry minus `sign(t)` and the off-diagonal entry both
tend to zero. These limits use the dimensionless parameter `t` itself and do not require
`gJ + gI ≠ 0`.

Source: the supplied Breit–Rabi statement, citing G. Breit and I. I. Rabi,
“Measurement of Nuclear Spin”, Physical Review 38 (1931), 2082–2083,
https://doi.org/10.1103/PhysRev.38.2082.2; C. J. Foot, *Atomic Physics*, Oxford University
Press (2005), §6.3, Eq. (6.30), pp. 113–116; G. K. Woodgate, *Elementary Atomic Structure*,
2nd ed., Oxford University Press (1980), Chapter 9. These works are cited for attribution;
the source statement was supplied, and the works were not independently consulted. -/
public theorem breit_rabi_formula (n : ℕ) (hn : 0 < n)
    (A μ gJ gI : ℝ) (hA : 0 < A) (hμ : 0 < μ) :
    let I : ℝ := (n : ℝ) / 2
    let Δ : ℝ := A * (I + 1 / 2)
    let s : Fin 2 → ℝ := ![1, -1]
    let Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      diagonal (fun i => ((-I + (i.val : ℝ) : ℝ) : ℂ))
    let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := of fun i j =>
      if i.val = j.val + 1 then
        (Real.sqrt (((n : ℝ) - (j.val : ℝ)) * ((j.val : ℝ) + 1)) : ℂ) else 0
    let Jz : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 0; 0, -1 / 2]
    let Jp : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let Iz := Z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let JZ := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ⊗ₖ Jz
    let dot := Z ⊗ₖ Jz + (1 / 2 : ℂ) • (R ⊗ₖ Jp.transpose + R.transpose ⊗ₖ Jp)
    let Fz := Iz + JZ
    let H : ℝ → Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) ℂ := fun B =>
      (A : ℂ) • dot + ((μ * B : ℝ) : ℂ) • ((gJ : ℂ) • JZ - (gI : ℂ) • Iz)
    let M : Fin (n + 2) → ℝ := fun l => -(I + 1 / 2) + (l.val : ℝ)
    let m : Fin n → ℝ := fun k => -I + 1 / 2 + (k.val : ℝ)
    let space : ℝ → Submodule ℂ (Fin (n + 1) × Fin 2 → ℂ) := fun a =>
      Module.End.eigenspace (toLin' Fz) (a : ℂ)
    let stretched : Fin 2 → Fin (n + 1) × Fin 2 := ![(Fin.last n, 0), (0, 1)]
    let basis : Fin n → Fin 2 → Fin (n + 1) × Fin 2 := fun k =>
      ![(k.castSucc, 0), (k.succ, 1)]
    let K : Fin n → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun k B =>
      (H B).submatrix (basis k) (basis k)
    let x : ℝ → ℝ := fun B => (gJ + gI) * μ * B / Δ
    let rad : Fin n → ℝ → ℝ := fun k t =>
      Real.sqrt (1 + 4 * m k / (2 * I + 1) * t + t ^ 2)
    let E : Fin n → Fin 2 → ℝ → ℝ := fun k a B =>
      -Δ / (2 * (2 * I + 1)) - gI * μ * m k * B + s a * Δ / 2 * rad k (x B)
    let ES : Fin 2 → ℝ → ℝ := fun a B =>
      I / (2 * I + 1) * Δ + s a * μ * B * (gJ / 2 - I * gI)
    let c : Fin n → ℝ → ℝ := fun k B => -A / 4 - gI * μ * B * m k
    let z : Fin n → ℝ → ℝ := fun k B => (A * m k + (gJ + gI) * μ * B) / 2
    let q : Fin n → ℝ := fun k => A / 2 * Real.sqrt ((I + 1 / 2) ^ 2 - m k ^ 2)
    0 < I ∧ 0 < Δ ∧
    Module.finrank ℂ (Fin (n + 1) × Fin 2 → ℂ) = 2 * (n + 1) ∧
    (∀ B : ℝ, Commute Fz (H B)) ∧
    (∀ ε : ℂ, Module.End.HasEigenvalue (toLin' Fz) ε ↔
      ∃ l : Fin (n + 2), ε = (M l : ℂ)) ∧
    (∀ l : Fin (n + 2), Module.finrank ℂ (space (M l)) =
      if l.val = 0 ∨ l.val = n + 1 then 1 else 2) ∧
    (∀ v : Fin (n + 1) × Fin 2 → ℂ,
      ∃! w : Fin (n + 2) → (Fin (n + 1) × Fin 2 → ℂ),
        (∀ l, w l ∈ space (M l)) ∧ v = ∑ l, w l) ∧
    (∀ (B : ℝ) (l : Fin (n + 2)) (v : Fin (n + 1) × Fin 2 → ℂ),
      v ∈ space (M l) → (H B) *ᵥ v ∈ space (M l)) ∧
    (∀ a : Fin 2,
      space (s a * (I + 1 / 2)) = Submodule.span ℂ {Pi.single (stretched a) 1} ∧
      Module.finrank ℂ (space (s a * (I + 1 / 2))) = 1 ∧
      ∀ B : ℝ, (H B) *ᵥ Pi.single (stretched a) 1 =
        (ES a B : ℂ) • Pi.single (stretched a) 1) ∧
    (∀ k : Fin n, |m k| ≤ I - 1 / 2 ∧
      space (m k) = Submodule.span ℂ {Pi.single (basis k 0) 1, Pi.single (basis k 1) 1} ∧
      Module.finrank ℂ (space (m k)) = 2 ∧
      ∀ B : ℝ,
        K k B = !![((c k B + z k B : ℝ) : ℂ), (q k : ℂ);
          (q k : ℂ), ((c k B - z k B : ℝ) : ℂ)] ∧
        E k 1 B < E k 0 B ∧
        ∀ ε : ℂ, Module.End.HasEigenvalue (toLin' (K k B)) ε ↔
          ∃ a : Fin 2, ε = (E k a B : ℂ)) ∧
    (∀ (B : ℝ) (ε : ℂ), Module.End.HasEigenvalue (toLin' (H B)) ε ↔
      (∃ a : Fin 2, ε = (ES a B : ℂ)) ∨
        ∃ (k : Fin n) (a : Fin 2), ε = (E k a B : ℂ)) ∧
    (∀ k : Fin n, rad k 0 = 1 ∧ HasDerivAt (rad k) (2 * m k / (2 * I + 1)) 0) ∧
    (∀ (k : Fin n) (a : Fin 2),
      E k a 0 = -Δ / (2 * (2 * I + 1)) + s a * Δ / 2 ∧
      HasDerivAt (E k a) ((-gI + s a * (gJ + gI) / (2 * I + 1)) * μ * m k) 0) ∧
    (∀ k : Fin n,
      Tendsto (fun t : ℝ => rad k t - |t| - 2 * m k / (2 * I + 1) * Real.sign t)
        (Filter.comap (fun t : ℝ => |t|) atTop) (𝓝 0) ∧
      Tendsto (fun t : ℝ => (t + 2 * m k / (2 * I + 1)) / rad k t - Real.sign t)
        (Filter.comap (fun t : ℝ => |t|) atTop) (𝓝 0) ∧
      Tendsto (fun t : ℝ => (2 * q k / Δ) / rad k t)
        (Filter.comap (fun t : ℝ => |t|) atTop) (𝓝 0)) := by
  intro I Δ s Z R Jz Jp Iz JZ dot Fz H M m space stretched basis K x rad E ES c z q
  have hI : 0 < I := by dsimp [I]; positivity
  have hD : 0 < 2 * I + 1 := by linarith
  have hΔ : 0 < Δ := mul_pos hA (by linarith)
  have hdim : Module.finrank ℂ (Index n → ℂ) = 2 * (n + 1) := by simp [Nat.mul_comm]
  have hF : Fz = diagonal (fun p : Index n => (weight (level p) : ℂ)) := projection_eq n
  have hoff (B : ℝ) := ham_off (n := n) A μ gJ gI B
  have hcomm (B : ℝ) : Commute Fz (H B) := by
    rw [hF, commute_iff_eq]
    ext p r
    rw [diagonal_mul, mul_diagonal]
    by_cases h : level p = level r
    · rw [h, mul_comm]
    · rw [show H B p r = 0 from hoff B _ _ h, mul_zero, zero_mul]
  have hspace (l : Fin (n + 2)) : space (M l) = Pi.spanSubset ℂ {p : Index n | level p = l} := by
    change Module.End.eigenspace Fz.toLin' (weight l : ℂ) = _
    rw [hF, diagonal_space level _ (weight_inj n)]
  have he (a : Fin 2) : M (edgeLevel n a) = s a * (I + 1 / 2) := by
    fin_cases a <;> simp [M, s, edgeLevel, I]
    ring
  have hm (k : Fin n) : M (midLevel k) = m k := by simp [M, m, midLevel]; ring
  have he_rank (a : Fin 2) : Module.finrank ℂ (space (M (edgeLevel n a))) = 1 := by
    rw [hspace, edge_space, finrank_span_singleton]
    intro h
    simpa using congrFun h (edge n a)
  have he_energy (a : Fin 2) (B : ℝ) : H B (stretched a) (stretched a) = (ES a B : ℂ) := by
    change ham n A μ gJ gI B (edge n a) (edge n a) = _
    rw [edge_entry]
    apply congrArg Complex.ofReal
    dsimp only [ES, I, Δ, s]
    have hd : 2 * ((n : ℝ) / 2) + 1 ≠ 0 := hD.ne'
    field_simp
    ring
  have hbound (k : Fin n) : |m k| ≤ I - 1 / 2 := by
    have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    rw [abs_le]
    dsimp [m, I]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k.val]
  let b (k : Fin n) := 2 * m k / (2 * I + 1)
  have hb (k : Fin n) : b k ^ 2 < 1 := by
    have h := abs_le.mp (hbound k)
    have hp : -1 < b k := (lt_div_iff₀ hD).2 (by linarith [h.1])
    have hq : b k < 1 := (div_lt_iff₀ hD).2 (by linarith [h.2])
    nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < b k + 1 by linarith)]
  have hrad (k : Fin n) : rad k = root (b k) := by
    funext t
    dsimp [rad, root, b]
    congr 1
    ring
  have hc (k : Fin n) (B : ℝ) : -Δ / (2 * (2 * I + 1)) - gI * μ * m k * B = c k B := by
    dsimp only [c, Δ]
    field_simp
    ring
  have hK (k : Fin n) (B : ℝ) : K k B =
      !![((c k B + z k B : ℝ) : ℂ), (q k : ℂ); (q k : ℂ), ((c k B - z k B : ℝ) : ℂ)] :=
    pair_entries k A μ gJ gI B
  have hspec (k : Fin n) (B : ℝ) (ε : ℂ) : Module.End.HasEigenvalue (toLin' (K k B)) ε ↔
      ∃ a, ε = (E k a B : ℂ) := by
    have hab := abs_le.mp (hbound k)
    have hq : 0 ≤ (I + 1 / 2) ^ 2 - m k ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ I + 1 / 2 - m k by linarith [hab.2])
        (show 0 ≤ I + 1 / 2 + m k by linarith [hab.1])]
    rw [hK, two_spectrum _ _ _ (Δ / 2 * root (b k) (x B))
      (block_length I (m k) A ((gJ + gI) * μ * B) hD hA hq (hb k)), Fin.exists_fin_two]
    simp only [E, hc, hrad]
    simp [s, sub_eq_add_neg, neg_div, neg_mul]
  refine ⟨hI, hΔ, hdim, hcomm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε
    rw [hF, hasEigenvalue_toLin'_diagonal_iff]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨level p, rfl⟩
    · rintro ⟨l, rfl⟩
      obtain ⟨p, rfl⟩ := level_surj n l
      exact ⟨p, rfl⟩
  · intro l
    obtain ⟨a, rfl⟩ | ⟨k, rfl⟩ := level_cases l
    · rw [he_rank]
      fin_cases a <;> simp [edgeLevel]
    · rw [hspace, pair_rank]
      simp [midLevel, show k.val ≠ n by omega]
  · intro v
    simpa only [hspace] using unique_components level v
  · intro B l v hv
    change _ ∈ Module.End.eigenspace Fz.toLin' _ at hv ⊢
    rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hv ⊢
    rw [mulVec_mulVec, (hcomm B).eq, ← mulVec_mulVec, hv, mulVec_smul]
  · intro a
    rw [← he]
    refine ⟨(hspace _).trans (edge_space a), he_rank a, fun B => ?_⟩
    rw [← he_energy]
    exact edge_vector (H B) (hoff B) a
  · intro k
    refine ⟨hbound k, ?_, ?_, fun B => ⟨hK k B, ?_, hspec k B⟩⟩
    · rw [← hm, hspace, pair_space]; rfl
    · rw [← hm, hspace, pair_rank]
    · have hr := root_pos (b k) (x B) (hb k)
      simp [E, s, hrad]
      nlinarith [mul_pos hΔ hr]
  · intro B ε
    rw [full_spectrum (H B) (hoff B)]
    simp only [show ∀ a, H B (edge n a) (edge n a) = (ES a B : ℂ) from fun a => he_energy a B]
    exact or_congr_right (exists_congr fun k => hspec k B ε)
  · intro k
    rw [hrad]
    exact ⟨by simp [root], rad_deriv _⟩
  · intro k a
    constructor
    · simp [E, x, rad]
    · simp only [E, hrad]
      exact energy_deriv _ _ _ _ _ _ _ hD.ne' hΔ.ne' hμ.ne'
  · intro k
    rw [hrad]
    exact root_limits (b k) (2 * q k / Δ) (hb k)

end WantedExt.Physics
