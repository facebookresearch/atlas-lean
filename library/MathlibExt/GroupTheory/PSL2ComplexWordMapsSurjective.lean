/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WordMapsSurjectivityKourovka16Problem68
import MathlibExt.GroupTheory.SL2ZFreeSubgroup
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Word maps on the complex projective special linear group

We use a polynomial pair which specializes to the two free integral shears at `I` and preserves
a positive Hermitian form at real parameters strictly between zero and one. Consequently no
nonidentity word can have constant trace: trace two would force the word to be the identity on
that interval and hence at `I`. A count of roots of the derivative gives an unramified point
above one of the two exceptional traces; differentiating the determinant excludes a scalar
matrix there. All nonscalar matrices of the same trace are conjugate by their cyclic bases.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 16.68 (J. Mycielski). UnsolvedMath record
UM-00701260 (`KOU-16.68`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

public section

namespace MathlibExt.GroupTheory.WordMapsSurjectivityKourovka16Problem68Wanted

open Matrix Polynomial
open scoped MatrixGroups ComplexConjugate

private abbrev S := SL(2, ℂ)
private abbrev PS := PSL(2, ℂ)
private abbrev P := Polynomial ℂ
private abbrev SP := SL(2, P)
private abbrev W := FreeGroup (Fin 2)

private noncomputable abbrev ev (z : ℂ) : SP →* S := SpecialLinearGroup.map (evalRingHom z)
private abbrev proj : S →* PS := QuotientGroup.mk' (Subgroup.center S)

private theorem map_lift {G H : Type*} [Group G] [Group H] (h : G →* H) (s : Fin 2 → G)
    (w : W) : h (FreeGroup.lift s w) = FreeGroup.lift (fun i ↦ h (s i)) w := by
  have e : h.comp (FreeGroup.lift s) = FreeGroup.lift (fun i ↦ h (s i)) := by
    ext i
    simp
  exact DFunLike.congr_fun e w

-- For both generators the determinant is a² + k(1+a)uv = 1, where a = 1 - kuv.
private noncomputable def block (u v k : P) : SP :=
  let a := 1 - k * u * v
  .mk !![a, u; -(k * (1 + a)) * v, a] (by simp [a, det_fin_two]; ring)

-- At zero the pair is trivial; at the imaginary unit it becomes the integral shears.
private noncomputable abbrev upper : P := -X * (X + C Complex.I)
private noncomputable abbrev lower : P := -X * (X - C Complex.I)
private noncomputable abbrev weight : P := C (1/2 : ℂ) * X ^ 2
private noncomputable abbrev family : Fin 2 → SP :=
  ![block upper lower weight, block lower upper weight]

private theorem at_zero (j : Fin 2) : ev 0 (family j) = 1 := by
  apply SpecialLinearGroup.ext
  intro i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    norm_num [family, upper, lower, weight, block, ev, SpecialLinearGroup.map, Matrix.one_apply]

private theorem at_I (j : Fin 2) : ev Complex.I (family j) =
    SpecialLinearGroup.map (Int.castRingHom ℂ) (SL2ZFreeSubgroup.generators j) := by
  apply SpecialLinearGroup.ext
  intro i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    norm_num [family, upper, lower, weight, block, ev, SpecialLinearGroup.map,
      SL2ZFreeSubgroup.generators, SpecialLinearGroup.transvection_coe, Matrix.transvection,
      Matrix.one_apply, Matrix.single_apply, Complex.I_sq, mul_add, add_mul, Complex.I_mul_I]

-- These matrices have the shape [[a,b],[-s conjugate(b),conjugate(a)]].
private noncomputable def compactForm (s : ℝ) : Subgroup S where
  carrier := {M | M 1 1 = conj (M 0 0) ∧ M 1 0 = -(s : ℂ) * conj (M 0 1)}
  one_mem' := by simp
  mul_mem' := by
    rintro A B ⟨ha, hb⟩ ⟨hc, hd⟩
    constructor <;>
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd] <;> ring
  inv_mem' := by
    rintro A ⟨ha, hb⟩
    constructor <;> simp [SpecialLinearGroup.coe_inv, adjugate_fin_two, ha, hb]

private noncomputable abbrev realWeight (t : ℝ) :=
  (1/2 : ℝ) * t^2 * (2 - (1/2 : ℝ) * t^4 * (t^2 + 1))

private theorem realWeight_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < realWeight t := by
  have ht2 : t^2 < 1 := by nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)]
  have ht4 : t^4 < 1 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht2.le), ht2]
  have hprod : t^4 * (t^2 + 1) < 2 := by
    calc
      _ < 1 * (t^2 + 1) := mul_lt_mul_of_pos_right ht4 (by positivity)
      _ < 2 := by linarith
  dsimp [realWeight]
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos ht.1)) (by linarith)

private theorem family_mem (t : ℝ) (j : Fin 2) : ev t (family j) ∈ compactForm (realWeight t) := by
  change _ = conj _ ∧ _ = -((realWeight t : ℝ) : ℂ) * conj _
  have htwo : conj (2 : ℂ) = 2 := map_ofNat _ _
  fin_cases j <;> constructor <;>
    simp [family, block, upper, lower, weight, ev, SpecialLinearGroup.map, realWeight] <;>
    ring_nf <;> norm_num [Complex.I_sq, htwo]

private theorem compact_trace_two {s : ℝ} (hs : 0 < s) {M : S} (hM : M ∈ compactForm s)
    (ht : M.val.trace = 2) : M = 1 := by
  obtain ⟨ha, hb⟩ := hM
  have hd := SpecialLinearGroup.det_coe M
  rw [det_fin_two, ha, hb] at hd
  rw [trace_fin_two, ha] at ht
  have hre : (M 0 0).re + (M 0 0).re = 2 := by simpa using congrArg Complex.re ht
  have hr : (M 0 0).re = 1 := by linarith
  have hsum : (M 0 0).im ^ 2 + s * ((M 0 1).re ^ 2 + (M 0 1).im ^ 2) = 0 := by
    linear_combination (norm := (simp [Complex.mul_re, Complex.mul_im, hr]; ring1))
      congrArg Complex.re hd
  have hsq := add_nonneg (sq_nonneg (M 0 1).re) (sq_nonneg (M 0 1).im)
  have hI : (M 0 0).im = 0 := by nlinarith [mul_nonneg hs.le hsq, sq_nonneg (M 0 0).im]
  have hz : (M 0 1).re ^ 2 + (M 0 1).im ^ 2 = 0 := by
    rw [hI, zero_pow (by decide : 2 ≠ 0), zero_add] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hs.ne'
  have h₀ : M 0 0 = 1 := Complex.ext (by simpa using hr) (by simpa using hI)
  have h₁ : M 0 1 = 0 := Complex.ext (by simp; nlinarith [sq_nonneg (M 0 1).im])
    (by simp; nlinarith [sq_nonneg (M 0 1).re])
  apply SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ha, hb, h₀, h₁]

private theorem trace_ev (M : SP) (z : ℂ) : (ev z M).val.trace = M.val.trace.eval z := by
  simp [trace_fin_two, ev, SpecialLinearGroup.map]

private theorem trace_degree (w : W) (hw : w ≠ 1) :
    0 < (FreeGroup.lift family w).val.trace.natDegree := by
  classical
  let M := FreeGroup.lift family w
  change 0 < M.val.trace.natDegree
  by_contra! h
  have hc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  have e0 : ev 0 M = 1 := by
    rw [show M = FreeGroup.lift family w from rfl, map_lift]
    have hz : FreeGroup.lift (fun _ : Fin 2 ↦ (1 : S)) = 1 := by ext i; simp
    simpa only [at_zero, hz] using (show (1 : W →* S) w = 1 from rfl)
  have hf (z : ℂ) : (ev z M).val.trace = 2 := by
    calc
      _ = M.val.trace.eval z := trace_ev _ _
      _ = M.val.trace.eval 0 := by rw [hc]; simp
      _ = 2 := by rw [← trace_ev, e0]; simp
  have hr (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : ev t M = 1 := by
    apply compact_trace_two (realWeight_pos ht) _ (hf _)
    rw [show M = FreeGroup.lift family w from rfl, map_lift]
    let s (j : Fin 2) : compactForm (realWeight t) := ⟨_, family_mem t j⟩
    exact (map_lift (compactForm (realWeight t)).subtype s w ▸ (FreeGroup.lift s w).property)
  have hinf : (Complex.ofReal '' Set.Ioo (0 : ℝ) 1).Infinite :=
    (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).image Complex.ofReal_injective.injOn
  have hM : M = 1 := by
    apply SpecialLinearGroup.ext
    intro i j
    apply sub_eq_zero.mp
    by_contra hn
    have hzero : (Complex.ofReal '' Set.Ioo (0 : ℝ) 1) ⊆
        ↑((M i j - (1 : SP) i j).roots.toFinset) := by
      rintro z ⟨t, ht, rfl⟩
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hn).mpr
      have e := congrArg (fun A : S ↦ A i j) ((hr t ht).trans (map_one (ev t)).symm)
      change (M i j - (1 : SP) i j).eval (t : ℂ) = 0
      rw [eval_sub]
      exact sub_eq_zero.mpr e
    exact hinf ((Finset.finite_toSet _).subset hzero)
  apply hw
  apply SL2ZFreeSubgroup.shearMap_injective
  rw [map_one]
  let castSL := SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℂ)
  have hcast : castSL (SL2ZFreeSubgroup.shearMap w) = castSL 1 := by
    rw [map_one, ← map_one (ev Complex.I), ← hM]
    change castSL (FreeGroup.lift SL2ZFreeSubgroup.generators w) =
      ev Complex.I (FreeGroup.lift family w)
    simp only [map_lift, at_I, castSL]
  apply SpecialLinearGroup.ext
  intro i j
  have he := congrArg (fun A : S ↦ A i j) hcast
  exact_mod_cast (show ((SL2ZFreeSubgroup.shearMap w i j : ℤ) : ℂ) =
    ((1 : SL(2, ℤ)) i j : ℂ) from he)

private theorem fiber_degree {f : P} (hd : 0 < f.natDegree) (c : ℂ) :
    (f - C c).natDegree = f.natDegree := natDegree_sub_eq_left_of_natDegree_lt (by simpa using hd)

private theorem hits_trace {f : P} (hd : 0 < f.natDegree) (c : ℂ) : ∃ z, f.eval z = c := by
  have h := (IsAlgClosed.splits (f - C c)).natDegree_eq_card_roots
  rw [fiber_degree hd] at h
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (h ▸ hd))
  exact ⟨z, by simpa [IsRoot, sub_eq_zero] using isRoot_of_mem_roots hz⟩

-- A root of multiplicity n+1 contributes at least n roots of the derivative.
private theorem drop_one {p : P} (hp : p.derivative ≠ 0) (z : ℂ) :
    p.rootMultiplicity z ≤ p.derivative.rootMultiplicity z + 1 := by
  cases hm : p.rootMultiplicity z with
  | zero => omega
  | succ n =>
    have he := pow_rootMultiplicity_dvd p z
    rw [hm] at he
    obtain ⟨q, hq⟩ := he
    have hdiv : (X - C z)^n ∣ p.derivative := by
      rw [hq, derivative_mul, derivative_pow]
      refine ⟨C ((n + 1 : ℕ) : ℂ) * q + (X - C z) * derivative q, ?_⟩
      simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
        Nat.succ_sub_one, pow_succ (X - C z) n]
      ring
    have hj := (le_rootMultiplicity_iff hp).mpr hdiv
    omega

-- Distinct fibers have disjoint roots. If both exceptional fibers were everywhere critical,
-- their combined root multiset, of size 2d, would fit into two copies of the derivative roots.
private theorem regular_exceptional {f : P} (hd : 0 < f.natDegree) :
    ∃ z, (f.eval z = 2 ∨ f.eval z = -2) ∧ f.derivative.eval z ≠ 0 := by
  classical
  by_contra! h
  have hD : f.derivative ≠ 0 := by
    intro he
    have hconst : f.natDegree = 0 := by simpa using (derivative_eq_zero.mp he)
    omega
  let g (c : ℂ) := f - C c
  have hdeg (c : ℂ) : (g c).natDegree = f.natDegree := fiber_degree hd c
  have hcard (c : ℂ) : (g c).roots.card = f.natDegree :=
    ((IsAlgClosed.splits (g c)).natDegree_eq_card_roots).symm.trans (hdeg c)
  have hroot (c z : ℂ) (hz : z ∈ (g c).roots) : f.eval z = c := by
    simpa [g, IsRoot, sub_eq_zero] using isRoot_of_mem_roots hz
  have hbound (c z : ℂ) (hc : c = 2 ∨ c = -2) :
      (g c).roots.count z ≤ 2 * f.derivative.roots.count z := by
    by_cases hz : z ∈ (g c).roots
    · have hder : (g c).derivative = f.derivative := by simp [g]
      have h1 := drop_one (p := g c) (by rwa [hder]) z
      rw [hder] at h1
      have hv := h z (by simpa [hroot c z hz] using hc)
      have hm : z ∈ f.derivative.roots := (mem_roots hD).mpr hv
      have hpos := Multiset.count_pos.mpr hm
      simp only [count_roots] at hpos ⊢
      omega
    · simp [Multiset.count_eq_zero.mpr hz]
  have hle : (g 2).roots + (g (-2)).roots ≤ f.derivative.roots + f.derivative.roots := by
    apply Multiset.le_iff_count.mpr
    intro z
    simp only [Multiset.count_add]
    by_cases hz : z ∈ (g 2).roots
    · have hnot : z ∉ (g (-2)).roots := fun hn ↦ (by norm_num : (2 : ℂ) ≠ -2)
          ((hroot _ _ hz).symm.trans (hroot _ _ hn))
      rw [Multiset.count_eq_zero.mpr hnot, add_zero, ← two_mul]
      exact hbound _ _ (Or.inl rfl)
    · rw [Multiset.count_eq_zero.mpr hz, zero_add, ← two_mul]
      exact hbound _ _ (Or.inr rfl)
  have hcount := Multiset.card_le_card hle
  simp only [Multiset.card_add, hcard] at hcount
  have hb := card_roots' f.derivative
  have hlt := natDegree_derivative_lt hd.ne'
  omega

private def Scalar (A : S) : Prop := A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 = A 1 1

-- Differentiate ad - bc = 1 at a scalar specialization: a ≠ 0 and a(a′ + d′) = 0.
private theorem scalar_critical (M : SP) (z : ℂ) (hs : Scalar (ev z M)) :
    M.val.trace.derivative.eval z = 0 := by
  obtain ⟨hb, hc, ha⟩ := hs
  change (M 0 1).eval z = 0 at hb
  change (M 1 0).eval z = 0 at hc
  change (M 0 0).eval z = (M 1 1).eval z at ha
  have hdet := SpecialLinearGroup.det_coe M
  rw [det_fin_two] at hdet
  have h₀ : (M 0 0).eval z * (M 0 0).eval z = 1 := by
    simpa [hb, hc, ← ha] using congrArg (fun p : P ↦ p.eval z) hdet
  have hne : (M 0 0).eval z ≠ 0 := by intro e; simp [e] at h₀
  have h₁ : (M 0 0).derivative.eval z * (M 0 0).eval z +
      (M 0 0).eval z * (M 1 1).derivative.eval z = 0 := by
    simpa [derivative_mul, hb, hc, ← ha, add_comm] using
      congrArg (fun p : P ↦ p.derivative.eval z) hdet
  rw [trace_fin_two, derivative_add, eval_add]
  have he : (M 0 0).eval z * ((M 0 0).derivative.eval z + (M 1 1).derivative.eval z) = 0 := by
    linear_combination h₁
  exact (mul_eq_zero.mp he).resolve_left hne

private theorem scalar_trace {A : S} (hs : Scalar A) : A.val.trace = 2 ∨ A.val.trace = -2 := by
  obtain ⟨hb, hc, ha⟩ := hs
  have hdet := SpecialLinearGroup.det_coe A
  rw [det_fin_two, hb, hc, ← ha] at hdet
  have e : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by linear_combination hdet
  rw [trace_fin_two, ← ha]
  rcases mul_eq_zero.mp e with h | h
  · left; linear_combination 2 * h
  · right; linear_combination 2 * h

private noncomputable def companion (t : ℂ) : S := .mk !![0, -1; 1, t] (by simp [det_fin_two])

-- A cyclic basis (v, Av), scaled to determinant one, works for both Jordan types.
private theorem cyclic_basis (A : S) (hs : ¬ Scalar A) : IsConj A (companion A.val.trace) := by
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  have hdet : a * d - b * c = 1 := (det_fin_two A.val).symm.trans A.prop
  have hv : ∃ x y : ℂ, x * (c * x + d * y) - y * (a * x + b * y) ≠ 0 := by
    by_cases hc : c = 0
    · by_cases hb : b = 0
      · have had : a ≠ d := fun he ↦ hs ⟨hb, hc, he⟩
        exact ⟨1, 1, by simpa [hc, hb, sub_ne_zero] using Ne.symm had⟩
      · exact ⟨0, 1, by simpa using hb⟩
    · exact ⟨1, 0, by simpa using hc⟩
  obtain ⟨x, y, hxy⟩ := hv
  let D := x * (c * x + d * y) - y * (a * x + b * y)
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq D⁻¹ two_pos
  have hkD : k ^ 2 * D = 1 := by rw [hk, inv_mul_cancel₀ hxy]
  let B : S := .mk !![k * x, k * (a * x + b * y); k * y, k * (c * x + d * y)] (by
    simp only [det_fin_two_of]
    dsimp [D] at hkD
    linear_combination hkD)
  have hAB : A * B = B * companion A.val.trace := by
    have ht : A.val.trace = a + d := trace_fin_two _
    apply SpecialLinearGroup.ext
    intro i j
    change (A.val * B.val) i j = (B.val * (companion A.val.trace).val) i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ht]
    fin_cases i <;> fin_cases j
    · change a * (k * x) + b * (k * y) = k * x * 0 + k * (a * x + b * y) * 1
      ring
    · change a * (k * (a * x + b * y)) + b * (k * (c * x + d * y)) =
          k * x * (-1) + k * (a * x + b * y) * (a + d)
      linear_combination -k * x * hdet
    · change c * (k * x) + d * (k * y) = k * y * 0 + k * (c * x + d * y) * 1
      ring
    · change c * (k * (a * x + b * y)) + d * (k * (c * x + d * y)) =
          k * y * (-1) + k * (c * x + d * y) * (a + d)
      linear_combination -k * y * hdet
  exact isConj_iff.mpr ⟨B⁻¹, by rw [inv_inv, mul_assoc, hAB, inv_mul_cancel_left]⟩

private noncomputable def negId : S := .mk !![-1, 0; 0, -1] (by norm_num [det_fin_two])

private theorem scalar_proj {A : S} (h : Scalar A) : proj A = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Subgroup.mem_center_iff.mpr
  intro B
  obtain ⟨hb, hc, ha⟩ := h
  apply SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hb, hc, ha, mul_comm]

private theorem neg_proj (A : S) : proj (negId * A) = proj A := by
  rw [map_mul, scalar_proj (A := negId) (by constructor <;> simp [negId]), one_mul]

private theorem neg_trace (A : S) : (negId * A).val.trace = -A.val.trace := by
  have h : negId.val = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [negId, Matrix.one_apply]
  rw [SpecialLinearGroup.coe_mul, h, neg_mul, one_mul, trace_neg]

private def Hit (w : W) (A : S) : Prop := ∃ h : W →* PS, h w = proj A

private theorem transfer {w : W} {A B : S} (h : Hit w A) (hA : ¬ Scalar A) (hB : ¬ Scalar B)
    (ht : A.val.trace = B.val.trace) : Hit w B := by
  have hconj := (cyclic_basis A hA).trans (ht ▸ (cyclic_basis B hB).symm)
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  obtain ⟨e, he⟩ := h
  exact ⟨(MulAut.conj (proj g)).toMonoidHom.comp e, by simp [he, ← hg, MulAut.conj_apply]⟩

private theorem hits_matrix (w : W) (hw : w ≠ 1) (T : S) : Hit w T := by
  by_cases ht : proj T = 1
  · exact ⟨1, by simpa using ht.symm⟩
  have hT : ¬ Scalar T := fun hs ↦ ht (scalar_proj hs)
  let M := FreeGroup.lift family w
  let f := M.val.trace
  have hd : 0 < f.natDegree := trace_degree w hw
  have H (z : ℂ) : Hit w (ev z M) := ⟨proj.comp ((ev z).comp (FreeGroup.lift family)), rfl⟩
  by_cases he : T.val.trace = 2 ∨ T.val.trace = -2
  · obtain ⟨z, hz, hr⟩ := regular_exceptional hd
    have hA : ¬ Scalar (ev z M) := fun h ↦ hr (scalar_critical M z h)
    by_cases hm : (ev z M).val.trace = T.val.trace
    · exact transfer (H z) hA hT hm
    have hs : (ev z M).val.trace = (negId * T).val.trace := by
      rw [trace_ev] at hm ⊢
      rw [neg_trace]
      change f.eval z = _
      change f.eval z ≠ _ at hm
      rcases hz with h | h <;> rcases he with e | e <;> simp_all
    obtain ⟨g, hg⟩ := transfer (H z) hA (fun h ↦ ht ((neg_proj T).symm.trans (scalar_proj h))) hs
    exact ⟨g, hg.trans (neg_proj T)⟩
  · obtain ⟨z, hz⟩ := hits_trace hd T.val.trace
    have htr : (ev z M).val.trace = T.val.trace := (trace_ev M z).trans hz
    exact transfer (H z) (fun h ↦ he (htr ▸ scalar_trace h)) hT htr

/--
**Nontrivial word maps on $\mathrm{PSL}(2, \mathbb{C})$ are surjective (Kourovka 16.68(b)).**
For every nontrivial element $w$ of the free group $F_2$ on two generators, the word map
$\mathrm{PSL}(2, \mathbb{C}) \times \mathrm{PSL}(2, \mathbb{C}) \to \mathrm{PSL}(2, \mathbb{C})$,
$(x, y) \mapsto w(x, y)$, is surjective. That is, Mycielski's question has an affirmative answer
for $\mathrm{PSL}(2, \mathbb{C})$.

Nilradical (Theorem 1) proves that for every algebraically closed field $K$ of characteristic
zero, in particular $\mathbb{C}$, every nontrivial word $w \in F_2$ induces a surjective map
$\mathrm{PSL}(2, K)^2 \to \mathrm{PSL}(2, K)$; the Kourovka Notebook (21st issue) records the
affirmative answer for $\mathrm{PSL}(2, \mathbb{C})$ (AI solution confirmed by A. Thom).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 16.68 (J. Mycielski); resolution:
Nilradical v1.0.0, Word maps on PSL2: real and complex cases, result notes (21 September 2026); A.
Thom, Convergent sequences in discrete groups, Canad. Math. Bull. 56 (2013), 424-433, Nilradical,
Theorem 1 (every w ≠ 1 in F_2 induces a surjective map PSL_2(K)² → PSL_2(K) for K algebraically
closed of characteristic 0) and Theorem 2 (an explicit W ≠ 1 with tr W(A, B) > 7/4 for all A, B ∈
SL_2(ℝ)); Thom, Corollary 1.2 (for every n and ε > 0 a word w ≠ 1 with ‖1 - w(u, v)‖ ≤ ε for all u,
v ∈ U(n)), for SO(3, ℝ); the Kourovka Notebook (21st issue) marks 16.68 solved (AI solution
confirmed by A. Thom; SO(3, ℝ) from Thom 2013),
https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/nilradical-kourovka-16-68-69.pdf.
-/
public theorem psl2ComplexWordMapsSurjective_holds : psl2ComplexWordMapsSurjective := by
  intro w hw t
  obtain ⟨T, rfl⟩ := QuotientGroup.mk_surjective t
  obtain ⟨g, hg⟩ := hits_matrix w hw T
  refine ⟨(g (FreeGroup.of 0), g (FreeGroup.of 1)), ?_⟩
  have he : FreeGroup.lift ![g (FreeGroup.of 0), g (FreeGroup.of 1)] = g := by
    ext i
    fin_cases i <;> simp
  exact (DFunLike.congr_fun he w).trans hg

end MathlibExt.GroupTheory.WordMapsSurjectivityKourovka16Problem68Wanted
