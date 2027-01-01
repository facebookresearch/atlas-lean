/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.LocalSplit.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

/-!
# Testing summands on functions on the plane

On either weight, each sign of the torus invariants is determined by evaluation at `(1,1)`.
For one choice of weight per sign the line consists of polynomials. The alternating average
kills their translates, but it does not kill every homogeneous function.
-/

namespace LocalSplit

open Finset

noncomputable section

private abbrev V := Plane → K

private lemma vec (v : Plane) : ![v 0, v 1] = v := by
  funext i; fin_cases i <;> rfl

private lemma dil (x y : K) : (2 : K) • ![x, y] = ![2 * x, 2 * y] := by
  funext i; fin_cases i <;> rfl

private lemma diag (x y : K) : Matrix.vecMul ![x, y] d.val = ![2 * x, 6 * y] := by
  funext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, d, mul_comm]

private lemma flip (x y : K) : Matrix.vecMul ![x, y] w.val = ![y, -x] := by
  funext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, w,
    show (10 : K) = -1 by decide]

private lemma turn (x y : K) : Matrix.vecMul ![x, y] t.val = ![y, -x + 5 * y] := by
  funext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, t,
    show (10 : K) = -1 by decide, mul_comm]

private lemma powers : ∀ x : K, x ≠ 0 → ∃ i : Fin 10, (2 : K) ^ (i : ℕ) = x := by
  decide +kernel

private lemma slopes : ∀ x : K, x ≠ 0 →
    ∃ i : Fin 5, (3 : K) ^ (i : ℕ) = x ∨ -(3 : K) ^ (i : ℕ) = x := by decide +kernel

private lemma line_zero {F : V} {z s : K} (hz : z ≠ 0) (hz' : z ≠ 1)
    (hF : shift z F = F) (hd : action K d F = F) (hw : action K w F = s • F)
    (h : F ![1, 1] = 0) : F = 0 := by
  have hs (x y : K) : z * F ![2 * x, 2 * y] = F ![x, y] := by
    rw [← dil]; exact congrFun hF ![x, y]
  have hD (x y : K) : F ![2 * x, 6 * y] = F ![x, y] := by
    rw [← diag]; exact congrFun hd ![x, y]
  have hW (x y : K) : F ![y, -x] = s * F ![x, y] := by
    rw [← flip]; exact congrFun hw ![x, y]
  have axis (x : K) : F ![x, 0] = 0 := by
    have hu := hs x 0
    rw [mul_zero, ← mul_zero (6 : K), hD, mul_zero] at hu
    exact (mul_eq_zero.mp (show (z - 1) * F ![x, 0] = 0 by
      rw [sub_mul, one_mul, hu, sub_self])).resolve_left (sub_ne_zero.mpr hz')
  have slope (y : K) (hy : F ![1, y] = 0) (i : ℕ) : F ![1, 3 ^ i * y] = 0 := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have hu := hs 1 (3 ^ (i + 1) * y)
      rw [pow_succ' (3 : K), mul_assoc (3 : K), ← mul_assoc (2 : K) (3 : K),
        show (2 : K) * 3 = 6 by decide, hD, ih] at hu
      simpa only [pow_succ' (3 : K), mul_assoc, mul_zero] using hu.symm
  have unit (y : K) : F ![1, y] = 0 := by
    by_cases hy : y = 0
    · rw [hy, axis]
    obtain ⟨i, hi | hi⟩ := slopes y hy
    · simpa only [mul_one, hi] using slope 1 h i
    · have hn : F ![1, -1] = 0 := by rw [hW, h, mul_zero]
      simpa only [mul_neg, mul_one, hi] using slope (-1) hn i
  have scale (y : K) (i : ℕ) : F ![2 ^ i, 2 ^ i * y] = 0 := by
    induction i with
    | zero => simpa using unit y
    | succ i ih =>
      have hu := hs (2 ^ i) (2 ^ i * y)
      rw [ih, ← mul_assoc, ← pow_succ'] at hu
      exact (mul_eq_zero.mp hu).resolve_left hz
  have all (x y : K) : F ![x, y] = 0 := by
    by_cases hx : x = 0
    · rw [hx, ← neg_neg y, hW, axis, mul_zero]
    obtain ⟨i, hi⟩ := powers x hx
    simpa only [hi, mul_div_cancel₀ _ hx] using scale (y / x) i
  funext v
  simpa only [vec, Pi.zero_apply] using all (v 0) (v 1)

private lemma on_line {b : R} {z s : K} (hz : z ^ 5 = 1) (hd : basisElem d * b = b)
    (hw : action K w * act residue b = s • act residue b) {F : V}
    (hF : F ∈ LinearMap.range (act residue b * weight residue z)) :
    shift z F = F ∧ action K d F = F ∧ action K w F = s • F := by
  obtain ⟨f, rfl⟩ := hF
  have hD : action K d * act residue b = act residue b := by
    rw [← act_basis residue, ← map_mul, hd]
  refine ⟨?_, ?_, ?_⟩
  · rw [(weight_comm residue z b).eq, ← mul_apply_eq_comp, ← mul_assoc, weight_fixed _ hz]
  · rw [← mul_apply_eq_comp, ← mul_assoc, hD]
  · rw [← mul_apply_eq_comp, ← mul_assoc, hw, smul_mul_assoc, LinearMap.smul_apply]

private lemma trace_zero {b : R} {s : K} (hb : IsIdempotentElem b) (hd : basisElem d * b = b)
    (hw : action K w * act residue b = s • act residue b)
    (ht : LinearMap.trace K _ (act residue b * weight residue 3) = 0) :
    act residue b * weight residue 3 = 0 := by
  let P := act residue b * weight residue 3
  let ev : LinearMap.range P →ₗ[K] K :=
    (LinearMap.proj (R := K) (φ := fun _ : Plane => K) ![1, 1]).domRestrict P.range
  have hi : Function.Injective ev := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    obtain ⟨h₁, h₂, h₃⟩ := on_line (z := 3) (by decide) hd hw f.property
    exact Subtype.ext (line_zero (by decide) (by decide) h₁ h₂ h₃ hf)
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_self] at hle
  have hp : IsIdempotentElem P := weighted_idem _ (by decide) hb
  rw [(LinearMap.IsIdempotentElem.isProj_range P hp).trace] at ht
  apply LinearMap.range_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  exact (Nat.le_one_iff_eq_zero_or_eq_one.mp hle).resolve_right fun h => by
    rw [h, Nat.cast_one] at ht
    exact one_ne_zero ht

private lemma kills_sum (q : V) : act residue alt (q + action K t q) = 0 := by
  rw [map_add, ← mul_apply_eq_comp, ← act_basis residue t, ← map_mul, alt_t, map_neg,
    LinearMap.neg_apply, add_neg_cancel]

-- The following two identities invert 1 + t on binary forms of degrees two and four.
private lemma quad (a b c : K) :
    act residue alt (fun v => a * v 1 ^ 2 + b * v 0 * v 1 + c * v 0 ^ 2) = 0 := by
  let q : V := fun v => b * v 1 ^ 2 + (9*a + 6*b + 2*c) * v 0 * v 1 + (10*b + c) * v 0 ^ 2
  rw [← kills_sum q]
  congr 1
  funext v
  obtain ⟨x, y, rfl⟩ : ∃ x y : K, v = ![x, y] := ⟨_, _, (vec v).symm⟩
  rw [Pi.add_apply, show action K t q ![x, y] = q ![y, -x + 5*y] by rw [← turn]; rfl]
  simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold K at *
  ring_nf
  reduce_mod_char
  ring_nf
  reduce_mod_char

private lemma quartic (a b c e f : K) :
    act residue alt (fun v => a * v 1 ^ 4 + b * v 0 * v 1 ^ 3 + c * v 0 ^ 2 * v 1 ^ 2 +
      e * v 0 ^ 3 * v 1 + f * v 0 ^ 4) = 0 := by
  let q : V := fun v => (10*b + 6*c + 10*e) * v 1 ^ 4 +
    (4*a + 9*b + 6*c + 7*f) * v 0 * v 1 ^ 3 + (3*a + 2*b + 6*c + 9*e + 8*f) * v 0 ^ 2 * v 1 ^ 2 +
    (4*a + 5*c + 3*e + 7*f) * v 0 ^ 3 * v 1 + (b + 5*c + e + f) * v 0 ^ 4
  rw [← kills_sum q]
  congr 1
  funext v
  obtain ⟨x, y, rfl⟩ : ∃ x y : K, v = ![x, y] := ⟨_, _, (vec v).symm⟩
  rw [Pi.add_apply, show action K t q ![x, y] = q ![y, -x + 5*y] by rw [← turn]; rfl]
  simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold K at *
  ring_nf
  reduce_mod_char
  ring_nf
  reduce_mod_char

private def mon (n : ℕ) : V := fun v => (v 0 * v 1) ^ n

private lemma translate (g : G) (n : ℕ) (hn : n = 1 ∨ n = 2) :
    act residue alt (action K g (mon n)) = 0 := by
  let a := g.val 1 0 * g.val 1 1
  let b := g.val 0 0 * g.val 1 1 + g.val 0 1 * g.val 1 0
  let c := g.val 0 0 * g.val 0 1
  have h (v : Plane) : action K g (mon n) v =
      (a * v 1 ^ 2 + b * v 0 * v 1 + c * v 0 ^ 2) ^ n := by
    change mon n (Matrix.vecMul v g.val) = _
    simp only [mon, Matrix.vecMul, dotProduct, Fin.sum_univ_two, a, b, c]
    ring
  rcases hn with rfl | rfl
  · rw [← quad a b c]; congr 1; funext v; rw [h, pow_one]
  · rw [← quartic (a^2) (2*a*b) (b^2 + 2*a*c) (2*b*c) (c^2)]
    congr 1; funext v; rw [h]; ring

private lemma kills_translate (n : ℕ) (hn : n = 1 ∨ n = 2) (r : R) :
    act residue alt (act residue r (mon n)) = 0 := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, add_zero]
  | single g x => rw [act_single, LinearMap.smul_apply, map_smul, translate g n hn, smul_zero]

private lemma vanish {b : R} {z s : K} {n : ℕ} (hb : IsIdempotentElem b)
    (hd : basisElem d * b = b) (hw : action K w * act residue b = s • act residue b)
    (hf : ∃ r u : R, b = r * alt * u) (hz : z ^ 5 = 1) (hz' : z ≠ 1)
    (hn : n = 1 ∨ n = 2) (hzn : z * 4 ^ n = 1) (hs : (-1 : K) ^ n = s) :
    act residue b * weight residue z = 0 := by
  have hm : shift z (mon n) = mon n := by
    funext v
    change z * ((2 * v 0) * (2 * v 1)) ^ n = (v 0 * v 1) ^ n
    rw [mul_mul_mul_comm, show (2 : K) * 2 = 4 by decide, mul_pow, ← mul_assoc, hzn, one_mul]
  have hmD : action K d (mon n) = mon n := by
    funext v
    obtain ⟨x, y, rfl⟩ : ∃ x y : K, v = ![x, y] := ⟨_, _, (vec v).symm⟩
    change mon n (Matrix.vecMul ![x, y] d.val) = _
    rw [diag]; change ((2 * x) * (6 * y)) ^ n = (x * y) ^ n
    rw [mul_mul_mul_comm, show (2 : K) * 6 = 1 by decide, one_mul]
  have hmW : action K w (mon n) = s • mon n := by
    funext v
    obtain ⟨x, y, rfl⟩ : ∃ x y : K, v = ![x, y] := ⟨_, _, (vec v).symm⟩
    change mon n (Matrix.vecMul ![x, y] w.val) = _
    rw [flip]; change (y * -x) ^ n = s * (x * y) ^ n
    rw [mul_neg, mul_comm y, neg_pow, hs]
  apply LinearMap.ext
  intro f
  let F := (act residue b * weight residue z) f
  let a := F ![1, 1]
  obtain ⟨h₁, h₂, h₃⟩ := on_line hz hd hw (F := F) ⟨f, rfl⟩
  have hv : F = a • mon n := by
    apply sub_eq_zero.mp
    apply line_zero (z := z) (s := s) _ hz'
    · rw [map_sub, h₁, map_smul, hm]
    · rw [map_sub, h₂, map_smul, hmD]
    · rw [map_sub, h₃, map_smul, hmW, smul_comm a s, smul_sub]
    · simp [mon, a]
    · exact left_ne_zero_of_mul_eq_one hzn
  have hfix : act residue b F = F := by
    unfold F
    rw [← mul_apply_eq_comp, ← mul_assoc, ← map_mul, hb.eq]
  change F = 0
  rw [← hfix, hv, map_smul]
  obtain ⟨r, u, hu⟩ := hf
  rw [hu, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, kills_translate n hn,
    map_zero, smul_zero]

/-- Any idempotent in a sign corner factoring through the alternating projection is
invisible in weight two. -/
public theorem corner_zero {b : R} (hb : IsIdempotentElem b)
    (he : plus * b = b ∨ minus * b = b) (hf : ∃ r u : R, b = r * alt * u) :
    act residue b * weight residue 3 = 0 := by
  rcases he with he | he
  · have hd : basisElem d * b = b := by rw [← he, ← mul_assoc, d_plus]
    have hw : action K w * act residue b = (1 : K) • act residue b := by
      rw [one_smul, ← act_basis residue, ← map_mul, ← he, ← mul_assoc, w_plus]
    apply trace_zero hb hd hw
    rw [trace_transfer hb, vanish (z := 9) (n := 2) hb hd hw hf (by decide) (by decide)
      (Or.inr rfl) (by decide) (by decide), map_zero]
  · have hd : basisElem d * b = b := by rw [← he, ← mul_assoc, d_minus]
    have hw : action K w * act residue b = (-1 : K) • act residue b := by
      have h : basisElem w * b = -b := by rw [← he, ← mul_assoc, w_minus, neg_mul minus b]
      rw [← act_basis residue, ← map_mul, h, map_neg]
      exact (neg_one_smul K (act residue b)).symm
    exact vanish (n := 1) hb hd hw hf (by decide) (by decide) (Or.inl rfl) (by decide) (by decide)

private def axis (v : Plane) : K := if v 1 = 0 then v 0 ^ 2 else 0

private lemma axis_fixed : shift (3 : K) axis = axis := by
  funext v
  change 3 * axis ((2 : K) • v) = axis v
  have h : ∀ x y : K, 3 * (if 2 * y = 0 then (2 * x) ^ 2 else 0) =
      if y = 0 then x ^ 2 else 0 := by decide +kernel
  exact h (v 0) (v 1)

private lemma term_axis (i : ℕ) :
    act residue ((-basisElem t) ^ i) axis ![1, 0] =
      (-1 : K) ^ i * axis (Matrix.vecMul ![1, 0] (t ^ i).val) := by
  have h (j : ℕ) (f : V) : act residue ((-1 : R) ^ j) f = (-1 : K) ^ j • f := by
    induction j generalizing f with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', map_mul, map_neg, map_one, mul_apply_eq_comp, LinearMap.neg_apply,
        one_apply_eq_self, ih, pow_succ', neg_one_mul, neg_smul]
  rw [neg_pow (basisElem t) i, ← map_pow, map_mul, mul_apply_eq_comp, h, act_basis]
  rfl

/-- The alternating projection acts nontrivially on functions homogeneous of degree two. -/
public theorem alt_ne_zero : act residue alt * weight residue 3 ≠ 0 := by
  intro h
  have hz : act residue alt axis = 0 := by
    have he := DFunLike.congr_fun h axis
    rw [mul_apply_eq_comp, weight_apply residue axis_fixed] at he
    exact he
  have he : (12 : ℕ) • alt = ∑ i ∈ range 12, (-basisElem t) ^ i := by
    rw [← Nat.cast_smul_eq_nsmul A, alt, avg, smul_smul, (unitCast 12 (by decide)).mul_val_inv,
      one_smul]
  have hv := congrArg (fun x : R => act residue x axis ![1, 0]) he
  simp only [map_nsmul, LinearMap.smul_apply, hz, smul_zero, Pi.zero_apply, map_sum,
    LinearMap.sum_apply, Finset.sum_apply, term_axis] at hv
  have hn : (0 : K) ≠ ∑ i ∈ range 12,
      (-1 : K) ^ i * axis (Matrix.vecMul ![1, 0] (t ^ i).val) := by
    simp only [sum_range_succ, sum_range_zero]
    decide +kernel
  exact hn hv

end

end LocalSplit
