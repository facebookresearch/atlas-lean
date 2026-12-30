/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinary

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MathlibExt.InformationTheory.LogSum

/-!
# Exponent nine for coset covers over the two-element field

The number nine is an admissible asymptotic coset-cover exponent over the two-element field.

The entropy method used here is due to W. T. Gowers, B. Green, F. Manners and T. Tao, *On a
conjecture of Marton*, arXiv:2311.05762 (not read; unverified), and the exponent to J.-J. Liao,
arXiv:2404.09639 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryWanted

open Finset Real

/-! ### Entropy of nonnegative functions on finite types -/

section Entropy

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Unnormalised entropy: total mass times the entropy of the normalised law. -/
private noncomputable def ent (f : α → ℝ) : ℝ := ∑ a, negMulLog (f a) - negMulLog (∑ a, f a)

/-- Subadditivity of entropy, without normalisation. -/
private theorem sum_negMulLog_add_le (F : α → β → ℝ) (hF : ∀ a b, 0 ≤ F a b) :
    ∑ a, ∑ b, negMulLog (F a b) + negMulLog (∑ a, ∑ b, F a b) ≤
      ∑ a, negMulLog (∑ b, F a b) + ∑ b, negMulLog (∑ a, F a b) := by
  classical
  set r : α → ℝ := fun a ↦ ∑ b, F a b
  set c : β → ℝ := fun b ↦ ∑ a, F a b
  have hr a b : F a b ≤ r a := single_le_sum (fun b _ ↦ hF a b) (mem_univ b)
  have hc a b : F a b ≤ c b := single_le_sum (fun a _ ↦ hF a b) (mem_univ a)
  have hr0 a : 0 ≤ r a := sum_nonneg fun b _ ↦ hF a b
  have hc0 b : 0 ≤ c b := sum_nonneg fun a _ ↦ hF a b
  set m : ℝ := ∑ a, r a
  have hm : m = ∑ b, c b := sum_comm
  have hm0 : 0 ≤ m := sum_nonneg fun a _ ↦ hr0 a
  rcases hm0.eq_or_lt with h0 | h0
  · have hra a : r a = 0 := (sum_eq_zero_iff_of_nonneg fun a _ ↦ hr0 a).1 h0.symm a (mem_univ a)
    have hF0 a b : F a b = 0 := le_antisymm ((hr a b).trans (hra a).le) (hF a b)
    simp [r, m, hF0]
  -- The tangent-line bound `log x ≤ x - 1` at `x = r a * c b / (m * F a b)`.
  have key a b : F a b * (log (r a) + log (c b) - log m - log (F a b)) ≤
      r a * c b / m - F a b := by
    rcases (hF a b).eq_or_lt with h | h
    · rw [← h]
      simpa using div_nonneg (mul_nonneg (hr0 a) (hc0 b)) hm0
    have h1 := h.trans_le (hr a b)
    have h2 := h.trans_le (hc a b)
    have h3 := log_le_sub_one_of_pos (x := r a * c b / (m * F a b)) (by positivity)
    rw [log_div (by positivity) (by positivity), log_mul h1.ne' h2.ne',
      log_mul h0.ne' h.ne'] at h3
    calc _ ≤ F a b * (r a * c b / (m * F a b) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) h.le
      _ = _ := by field_simp
  have hsum := sum_le_sum fun a (_ : a ∈ univ) ↦ sum_le_sum fun b (_ : b ∈ univ) ↦ key a b
  have e1 : ∑ a, ∑ b, (r a * c b / m - F a b) = 0 := by
    simp only [sum_sub_distrib, ← sum_div, ← mul_sum, ← sum_mul, ← hm]
    change m * m / m - m = 0
    field_simp
    ring
  have e2 : ∑ a, ∑ b, F a b * (log (r a) + log (c b) - log m - log (F a b)) =
      ∑ a, r a * log (r a) + ∑ b, c b * log (c b) - m * log m
        - ∑ a, ∑ b, F a b * log (F a b) := by
    have h1 : ∑ a, ∑ b, F a b * log (r a) = ∑ a, r a * log (r a) := by
      simp only [← sum_mul, r]
    have h2 : ∑ a, ∑ b, F a b * log (c b) = ∑ b, c b * log (c b) := by
      rw [sum_comm]
      simp only [← sum_mul, c]
    have h3 : ∑ a, ∑ b, F a b * log m = m * log m := by
      simp only [← sum_mul, m, r]
    simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, h1, h2, h3]
  rw [e1, e2] at hsum
  simp only [negMulLog, neg_mul, sum_neg_distrib]
  linarith

private theorem ent_mul (c : ℝ) (f : α → ℝ) : ent (fun a ↦ c * f a) = c * ent f := by
  simp only [ent, ← mul_sum, negMulLog_mul, sum_add_distrib, ← sum_mul]
  ring

private theorem ent_zero : ent (fun _ : α ↦ (0 : ℝ)) = 0 := by simp [ent]

private theorem ent_comp_equiv (e : β ≃ α) (f : α → ℝ) : ent (fun b ↦ f (e b)) = ent f := by
  simp only [ent, e.sum_comp f, e.sum_comp fun a ↦ negMulLog (f a)]

/-- Conditioning does not increase entropy. -/
private theorem sum_ent_le (F : β → α → ℝ) (hF : ∀ b a, 0 ≤ F b a) :
    ∑ b, ent (F b) ≤ ent (fun a ↦ ∑ b, F b a) := by
  have h := sum_negMulLog_add_le F hF
  have h2 : ∑ a, ∑ b, F b a = ∑ b, ∑ a, F b a := sum_comm
  simp only [ent, sum_sub_distrib, h2]
  linarith

/-- The entropy of a product function. -/
private theorem sum_negMulLog_mul (f : α → ℝ) (g : β → ℝ) :
    ∑ a, ∑ b, negMulLog (f a * g b) =
      (∑ b, g b) * ∑ a, negMulLog (f a) + (∑ a, f a) * ∑ b, negMulLog (g b) := by
  simp only [negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum]

private theorem ent_le_log_card (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (h1 : ∑ a, f a = 1)
    (S : Finset α) (hS : ∀ a ∉ S, f a = 0) : ent f ≤ log #S := by
  have hsum : ∑ a ∈ S, f a = 1 := by
    rw [← h1]; exact sum_subset (subset_univ S) fun a _ ha ↦ hS a ha
  have h := sum_mul_log_sum_div_sum_le_sum_mul_log_div S f (fun _ ↦ 1) (fun a _ ↦ hf a)
    fun _ _ ↦ one_pos
  have h2 : ∑ a, negMulLog (f a) = ∑ a ∈ S, negMulLog (f a) :=
    (sum_subset (subset_univ S) fun a _ ha ↦ by simp [hS a ha]).symm
  simp only [hsum, div_one, sum_const, nsmul_eq_mul, mul_one, one_mul, one_div, log_inv] at h
  rw [ent, h1, h2, negMulLog_one, sub_zero]
  simp only [negMulLog, neg_mul, sum_neg_distrib]
  linarith

end Entropy

/-! ### Convolution on a binary space -/

section Conv

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

/-- The law of the sum of independent variables with laws `f` and `g` on a binary space. -/
private def conv (f g : G → ℝ) (x : G) : ℝ := ∑ y, f y * g (x + y)

omit [Fintype G] in
private theorem add_add_self (x y : G) : x + y + y = x := by
  rw [add_assoc, ZModModule.add_self, add_zero]

omit [Fintype G] in
private theorem add_add_self' (x y : G) : x + (x + y) = y := by
  rw [← add_assoc, ZModModule.add_self, zero_add]

omit [Module (ZMod 2) G] in
private theorem sum_shift (f : G → ℝ) (c : G) : ∑ x, f (c + x) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addLeft c) f

omit [Module (ZMod 2) G] in
private theorem sum_shift' (f : G → ℝ) (c : G) : ∑ x, f (x + c) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight c) f

private theorem conv_comm (f g : G → ℝ) : conv f g = conv g f := by
  funext x
  rw [conv, ← sum_shift _ x]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [mul_comm, add_add_self']

omit [Module (ZMod 2) G] in
private theorem conv_nonneg {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : G) :
    0 ≤ conv f g x := sum_nonneg fun y _ ↦ mul_nonneg (hf y) (hg _)

omit [Module (ZMod 2) G] in
private theorem sum_conv (f g : G → ℝ) : ∑ x, conv f g x = (∑ x, f x) * ∑ x, g x := by
  simp only [conv]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← mul_sum, sum_shift']

omit [Module (ZMod 2) G] in
private theorem conv_mul_mul (a b : ℝ) (f g : G → ℝ) :
    conv (fun x ↦ a * f x) (fun x ↦ b * g x) = fun x ↦ a * b * conv f g x :=
  funext fun _ ↦ (Fintype.sum_congr _ _ fun _ ↦ mul_mul_mul_comm ..).trans (mul_sum ..).symm

omit [Module (ZMod 2) G] in
private theorem conv_sum_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → G → ℝ)
    (g : κ → G → ℝ) (x : G) :
    ∑ i, ∑ j, conv (f i) (g j) x = conv (fun y ↦ ∑ i, f i y) (fun y ↦ ∑ j, g j y) x := by
  simp only [conv, sum_mul_sum]
  rw [sum_comm' (t' := univ) (s' := fun _ ↦ univ) (by simp), sum_comm]
  simp_rw [sum_comm (s := (univ : Finset G))]

private theorem conv_conv (f g h k : G → ℝ) (x : G) :
    conv (conv f g) (conv h k) x =
      ∑ a, ∑ y, ∑ b, f a * g y * (h b * k (x + (y + a) + b)) := by
  simp only [conv, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_shift' _ a]
  simp only [add_add_self]

private theorem conv_middle (f g h k : G → ℝ) :
    conv (conv f g) (conv h k) = conv (conv f h) (conv g k) := by
  funext x
  rw [conv_conv, conv_conv]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [show x + (y + a) + b = x + (b + a) + y by abel]
  ring

omit [Module (ZMod 2) G] in
/-- The entropy of one of two independent variables given their sum. -/
private theorem sum_ent_slice (f g : G → ℝ) :
    ∑ s, ent (fun x ↦ f x * g (s + x)) =
      (∑ x, g x) * ent f + (∑ x, f x) * ent g - ent (conv f g) := by
  have h1 : ∑ s, ∑ x, negMulLog (f x * g (s + x)) = ∑ x, ∑ y, negMulLog (f x * g y) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ ↦ sum_shift' (fun y ↦ negMulLog (f x * g y)) x
  rw [sum_negMulLog_mul] at h1
  have h2 : ∑ s, negMulLog (∑ x, f x * g (s + x)) = ∑ s, negMulLog (conv f g s) := rfl
  simp only [ent, sum_sub_distrib]
  rw [h1, h2, sum_conv, negMulLog_mul]
  ring

omit [AddCommGroup G] [Module (ZMod 2) G] in
/-- The entropy of a pair of independent copies, without normalisation. -/
private theorem sum_negMulLog_pair (k : G → ℝ) (hk : ∀ a, 0 ≤ k a) :
    ∑ a, ∑ b, negMulLog ((∑ x, k x)⁻¹ * (k a * k b)) =
      negMulLog (∑ x, k x) + 2 * ent k := by
  set m := ∑ x, k x with hm
  rcases (sum_nonneg fun x (_ : x ∈ univ) ↦ hk x).eq_or_lt with h | h
  · have hk0 a : k a = 0 := (sum_eq_zero_iff_of_nonneg fun x _ ↦ hk x).1 h.symm a (mem_univ a)
    simp [ent, hk0, m]
  · have hm0 : m ≠ 0 := h.ne'
    have h1 : ∑ a, ∑ b, negMulLog (m⁻¹ * (k a * k b)) =
        negMulLog m⁻¹ * (m * m) + m⁻¹ * (2 * m * ∑ a, negMulLog (k a)) := by
      simp only [negMulLog_mul m⁻¹, sum_add_distrib, ← mul_sum, ← sum_mul, sum_negMulLog_mul,
        ← hm]
      ring
    rw [h1, ent, ← hm]
    simp only [negMulLog, log_inv]
    field_simp
    ring

/-- The entropic Balog–Szemerédi–Gowers inequality on a binary space, without normalisation:
`K z a` is the joint law of `Z` and `A`, and the third variable is `Z + A`. -/
private theorem sum_ent_conv_self_le (K : G → G → ℝ) (hK : ∀ z a, 0 ≤ K z a) :
    ∑ z, (∑ a, K z a)⁻¹ * ent (conv (K z) (K z)) ≤
      2 * (ent (fun a ↦ ∑ z, K z a) + ent (fun b ↦ ∑ z, K z (z + b))) -
        ent (fun z ↦ ∑ a, K z a) - 2 * ∑ z, ent (K z) := by
  set m : G → ℝ := fun z ↦ ∑ a, K z a with hm
  have hm0 z : 0 ≤ m z := sum_nonneg fun a _ ↦ hK z a
  have hcancel z a : (m z)⁻¹ * (K z a * m z) = K z a := by
    rcases (hm0 z).eq_or_lt with h | h
    · have : K z a = 0 := (sum_eq_zero_iff_of_nonneg fun x _ ↦ hK z x).1 h.symm a (mem_univ a)
      simp [this]
    · field_simp
  set N : G → G → G → ℝ := fun d a b ↦ (m (a + b))⁻¹ * (K (a + b) a * K (a + b) (d + b))
  set R : G → G → ℝ := fun a b ↦ ∑ z, (m z)⁻¹ * (K z a * K z (z + b))
  have hN d a b : 0 ≤ N d a b := mul_nonneg (inv_nonneg.2 (hm0 _)) (mul_nonneg (hK _ _) (hK _ _))
  have hR a b : 0 ≤ R a b :=
    sum_nonneg fun z _ ↦ mul_nonneg (inv_nonneg.2 (hm0 _)) (mul_nonneg (hK _ _) (hK _ _))
  have hN1 d a : ∑ b, N d a b = R a (d + a) := by
    rw [← sum_shift _ a]
    refine sum_congr rfl fun z _ ↦ ?_
    simp only [N, add_add_self']
    rw [show d + (a + z) = z + (d + a) by abel]
  have hN2 d b : ∑ a, N d a b = R (d + b) b := by
    rw [← sum_shift' _ b]
    refine sum_congr rfl fun z _ ↦ ?_
    simp only [N, add_add_self]
    ring
  have hR1 a : ∑ b, R a b = ∑ z, K z a := by
    simp only [R]
    rw [sum_comm]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [← mul_sum, ← mul_sum, sum_shift (K z) z]
    exact hcancel z a
  have hR2 b : ∑ a, R a b = ∑ z, K z (z + b) := by
    simp only [R]
    rw [sum_comm]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [← mul_sum, ← sum_mul, mul_comm (∑ a, K z a)]
    exact hcancel z (z + b)
  -- The entropy of the four conditionally independent coordinates.
  have h5 : ∑ d, ∑ a, ∑ b, negMulLog (N d a b) = ∑ z, (negMulLog (m z) + 2 * ent (K z)) := by
    simp only [hm, ← sum_negMulLog_pair _ (hK _)]
    rw [sum_comm, sum_comm (s := (univ : Finset G)) (t := univ)
      (f := fun z a ↦ ∑ b, negMulLog ((∑ x, K z x)⁻¹ * (K z a * K z b)))]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_comm, ← sum_shift _ a]
    refine sum_congr rfl fun z _ ↦ ?_
    simp only [N, add_add_self']
    exact sum_shift' (fun y ↦ negMulLog ((m z)⁻¹ * (K z a * K z y))) (a + z)
  have h6 : ∑ z, (m z)⁻¹ * ent (conv (K z) (K z)) ≤ ent (fun d ↦ ∑ a, ∑ b, N d a b) := by
    refine le_of_eq_of_le (sum_congr rfl fun z _ ↦ ?_) ((sum_ent_le
      (fun z d ↦ (m z)⁻¹ * conv (K z) (K z) (d + z)) fun z d ↦
        mul_nonneg (inv_nonneg.2 (hm0 _)) (conv_nonneg (hK z) (hK z) _)).trans_eq ?_)
    · rw [ent_mul, ← ent_comp_equiv (Equiv.addRight z) (conv (K z) (K z))]
      rfl
    · congr 1
      funext d
      simp only [hN1, R, conv, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ ↦ sum_congr rfl fun z _ ↦ ?_
      rw [show d + z + a = z + (d + a) by abel]
  have hR3 : ∑ a, ∑ b, R a b = ∑ z, m z := by
    simp only [hR1]
    exact sum_comm
  have h1 := sum_le_sum fun d (_ : d ∈ univ) ↦ sum_negMulLog_add_le (N d) (hN d)
  have h4 := sum_negMulLog_add_le R hR
  have e1 : ∑ d, ∑ a, negMulLog (∑ b, N d a b) = ∑ a, ∑ b, negMulLog (R a b) := by
    simp only [hN1]
    rw [sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_shift' (fun y ↦ negMulLog (R a y)) a
  have e2 : ∑ d, ∑ b, negMulLog (∑ a, N d a b) = ∑ a, ∑ b, negMulLog (R a b) := by
    simp only [hN2]
    rw [sum_comm, sum_comm (f := fun a b ↦ negMulLog (R a b))]
    exact sum_congr rfl fun b _ ↦ sum_shift' (fun y ↦ negMulLog (R y b)) b
  have e3 : ∑ d, ∑ a, ∑ b, N d a b = ∑ z, m z := by
    simp only [hN1]
    rw [sum_comm, ← hR3]
    exact sum_congr rfl fun a _ ↦ sum_shift' (fun y ↦ R a y) a
  have e4 : ∑ a, ∑ z, K z a = ∑ z, m z := sum_comm
  have e5 : ∑ b, ∑ z, K z (z + b) = ∑ z, m z := by
    rw [sum_comm]
    exact sum_congr rfl fun z _ ↦ sum_shift (K z) z
  simp only [sum_add_distrib, e1, e2, h5, ← mul_sum] at h1
  simp only [hR1, hR2] at h4
  refine h6.trans ?_
  simp only [ent, e3, e4, e5] at h1 h4 ⊢
  linarith

end Conv

/-! ### The divergence functional -/

section Functional

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

/-- Probability laws on a finite type, as real functions. -/
private def laws (G : Type*) [Fintype G] : Set (G → ℝ) := {f | (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1}

omit [AddCommGroup G] [Module (ZMod 2) G] in
private theorem isCompact_laws : IsCompact (laws G) := by
  refine (isCompact_Icc (a := fun _ : G ↦ (0 : ℝ)) (b := fun _ ↦ 1)).of_isClosed_subset ?_ ?_
  · simp only [laws, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · exact fun f hf ↦ ⟨hf.1, fun x ↦ hf.2 ▸ single_le_sum (fun y _ ↦ hf.1 y) (mem_univ x)⟩

/-- Cross-entropy of `f` relative to `W`. -/
private noncomputable def cross (f W : G → ℝ) : ℝ := -∑ x, f x * log (W x)

/-- A compact family of positive weights that is stable under convolution with laws. -/
private structure RefFamily (S : Set (G → ℝ)) : Prop where
  compact : IsCompact S
  nonempty : S.Nonempty
  pos : ∀ W ∈ S, ∀ x, 0 < W x
  conv_mem : ∀ W ∈ S, ∀ g ∈ laws G, conv W g ∈ S

/-- The least cross-entropy of `f` relative to a weight in the family. -/
private noncomputable def cost (S : Set (G → ℝ)) (f : G → ℝ) : ℝ := sInf (cross f '' S)

variable {S : Set (G → ℝ)}

omit [AddCommGroup G] [Module (ZMod 2) G] in
private theorem cross_mul (c : ℝ) (f W : G → ℝ) :
    cross (fun x ↦ c * f x) W = c * cross f W := by
  simp only [cross, mul_assoc, ← mul_sum, mul_neg]

omit [Module (ZMod 2) G] in
private theorem exists_cost_eq (hS : RefFamily S) (f : G → ℝ) :
    ∃ W ∈ S, cost S f = cross f W ∧ ∀ V ∈ S, cost S f ≤ cross f V := by
  have hc : ContinuousOn (cross f) S := by
    refine (continuousOn_finsetSum _ fun x _ ↦ continuousOn_const.mul ?_).neg
    exact (continuous_apply x).continuousOn.log fun W hW ↦ (hS.pos W hW x).ne'
  obtain ⟨W, hW, hmin⟩ := hS.compact.exists_isMinOn hS.nonempty hc
  have hl : IsLeast (cross f '' S) (cross f W) :=
    ⟨Set.mem_image_of_mem _ hW, Set.forall_mem_image.2 fun V hV ↦ hmin hV⟩
  exact ⟨W, hW, hl.csInf_eq, fun V hV ↦ hl.csInf_eq.trans_le (hmin hV)⟩

omit [Module (ZMod 2) G] in
private theorem sum_cost_le (hS : RefFamily S) {ι : Type*} [Fintype ι] (F : ι → G → ℝ) :
    ∑ i, cost S (F i) ≤ cost S (fun x ↦ ∑ i, F i x) := by
  obtain ⟨W, hW, h, -⟩ := exists_cost_eq hS (fun x ↦ ∑ i, F i x)
  have h1 : ∑ i, cross (F i) W = cross (fun x ↦ ∑ i, F i x) W := by
    simp only [cross, sum_neg_distrib, sum_mul]
    rw [sum_comm]
  rw [h, ← h1]
  refine sum_le_sum fun i _ ↦ ?_
  obtain ⟨-, -, -, h2⟩ := exists_cost_eq hS (F i)
  exact h2 W hW

omit [Module (ZMod 2) G] in
/-- Convolution with a law does not increase divergence. -/
private theorem cross_conv_le (f g W : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : g ∈ laws G)
    (hW : ∀ x, 0 < W x) :
    cross (conv f g) (conv W g) ≤ cross f W + ent (conv f g) - ent f := by
  classical
  have hpos x : 0 < conv W g x := by
    refine (sum_nonneg fun y _ ↦ mul_nonneg (hW y).le (hg.1 _)).lt_of_ne' fun h ↦ ?_
    have h0 y : g (x + y) = 0 := by
      have := (sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_nonneg (hW y).le (hg.1 _)).1 h y
        (mem_univ y)
      exact (mul_eq_zero.1 this).resolve_left (hW y).ne'
    have h1 := hg.2
    rw [← sum_shift g x] at h1
    simp [h0] at h1
  have key x : conv f g x * log (conv f g x / conv W g x) ≤
      ∑ y, f y * log (f y / W y) * g (x + y) := by
    set s : Finset G := univ.filter fun y ↦ g (x + y) ≠ 0
    have hs (φ : G → ℝ) : ∑ y ∈ s, φ y * g (x + y) = ∑ y, φ y * g (x + y) :=
      sum_filter_of_ne fun y _ h ↦ right_ne_zero_of_mul h
    have h := sum_mul_log_sum_div_sum_le_sum_mul_log_div s (fun y ↦ f y * g (x + y))
      (fun y ↦ W y * g (x + y)) (fun y _ ↦ mul_nonneg (hf y) (hg.1 _))
      fun y hy ↦ mul_pos (hW y) ((hg.1 _).lt_of_ne' (mem_filter.1 hy).2)
    rw [hs, hs] at h
    refine h.trans_eq ?_
    rw [← hs]
    refine sum_congr rfl fun y hy ↦ ?_
    rw [mul_div_mul_right _ _ (mem_filter.1 hy).2]
    ring
  have h := sum_le_sum fun x (_ : x ∈ univ) ↦ key x
  have hlog a b : 0 < b → a * log (a / b) = a * log a - a * log b := by
    intro hb
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [log_div ha hb.ne']; ring
  have e1 : ∑ x, ∑ y, f y * log (f y / W y) * g (x + y) = ∑ y, f y * log (f y / W y) := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [← mul_sum, sum_shift' g y, hg.2, mul_one]
  rw [e1] at h
  simp only [fun x ↦ hlog (conv f g x) _ (hpos x), fun y ↦ hlog (f y) _ (hW y),
    sum_sub_distrib] at h
  simp only [cross, ent, sum_conv, hg.2, mul_one, negMulLog, neg_mul, sum_neg_distrib]
  linarith

omit [Module (ZMod 2) G] in
private theorem conv_const_mul (c : ℝ) (f g : G → ℝ) :
    conv f (fun x ↦ c * g x) = fun x ↦ c * conv f g x := by
  simpa using conv_mul_mul 1 c f g

omit [AddCommGroup G] [Module (ZMod 2) G] in
/-- A nonnegative function is zero or a positive multiple of a law. -/
private theorem eq_zero_or_law (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    f = (fun _ ↦ 0) ∨ 0 < ∑ x, f x ∧
      ∃ g ∈ laws G, f = fun x ↦ (∑ x, f x) * g x := by
  rcases (sum_nonneg fun x (_ : x ∈ univ) ↦ hf x).eq_or_lt with h | h
  · exact .inl (funext fun x ↦ (sum_eq_zero_iff_of_nonneg fun x _ ↦ hf x).1 h.symm x (mem_univ x))
  · refine .inr ⟨h, fun x ↦ (∑ x, f x)⁻¹ * f x, ⟨fun x ↦ by have := hf x; positivity, ?_⟩, ?_⟩
    · rw [← mul_sum, inv_mul_cancel₀ h.ne']
    · funext x
      field_simp

omit [Module (ZMod 2) G] in
private theorem cost_zero (hS : RefFamily S) : cost S (fun _ ↦ 0) = 0 := by
  obtain ⟨W, -, h, -⟩ := exists_cost_eq hS (fun _ ↦ 0)
  simp [h, cross]

omit [Module (ZMod 2) G] in
private theorem cost_conv_le (hS : RefFamily S) (f g : G → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) :
    cost S (conv f g) ≤ (∑ x, g x) * cost S f + ent (conv f g) - (∑ x, g x) * ent f := by
  rcases eq_zero_or_law g hg with h | ⟨h, g', hg', he⟩
  · have h0 : conv f g = fun _ ↦ 0 := by funext x; simp [conv, h]
    rw [h0, cost_zero hS, ent_zero]
    simp [h]
  · obtain ⟨W, hW, hc, -⟩ := exists_cost_eq hS f
    set m := ∑ x, g x
    obtain ⟨-, -, -, h2⟩ := exists_cost_eq hS (conv f g)
    refine (h2 _ (hS.conv_mem W hW g' hg')).trans ?_
    have h3 := mul_le_mul_of_nonneg_left (cross_conv_le f g' W hf hg' (hS.pos W hW)) h.le
    rw [hc, he, conv_const_mul, cross_mul, ent_mul]
    linarith

/-- The functional to minimise. -/
private noncomputable def energy (S : Set (G → ℝ)) (η : ℝ) (p q : G → ℝ) : ℝ :=
  ent (conv p q) - (1 + η) / 2 * (ent p + ent q) + η * (cost S p + cost S q)

/-- A pair of laws whose energy is least, in the homogeneous form that applies to conditioned
laws. -/
private def IsMinimizer (S : Set (G → ℝ)) (η : ℝ) (p q : G → ℝ) : Prop :=
  ∀ f g : G → ℝ, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
    (∑ x, f x) * (∑ x, g x) * energy S η p q ≤
      ent (conv f g) - (1 + η) / 2 * ((∑ x, g x) * ent f + (∑ x, f x) * ent g) +
        η * ((∑ x, g x) * cost S f + (∑ x, f x) * cost S g)

omit [Module (ZMod 2) G] in
private theorem exists_isMinimizer (hS : RefFamily S) {η : ℝ} (hη : 0 ≤ η) :
    ∃ p ∈ laws G, ∃ q ∈ laws G, IsMinimizer S η p q := by
  classical
  set Ψ : ((G → ℝ) × (G → ℝ)) × ((G → ℝ) × (G → ℝ)) → ℝ := fun t ↦
    ent (conv t.1.1 t.1.2) - (1 + η) / 2 * (ent t.1.1 + ent t.1.2) +
      η * (cross t.1.1 t.2.1 + cross t.1.2 t.2.2)
  set C := (laws G ×ˢ laws G) ×ˢ (S ×ˢ S)
  have hC : IsCompact C :=
    (isCompact_laws.prod isCompact_laws).prod (hS.compact.prod hS.compact)
  have hne : C.Nonempty := by
    have : (laws G).Nonempty :=
      ⟨fun x ↦ if x = 0 then 1 else 0, fun x ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩
    exact (this.prod this).prod (hS.nonempty.prod hS.nonempty)
  have hcont : ContinuousOn Ψ C := by
    have h1 : Continuous fun t : ((G → ℝ) × (G → ℝ)) × ((G → ℝ) × (G → ℝ)) ↦
        ent (conv t.1.1 t.1.2) - (1 + η) / 2 * (ent t.1.1 + ent t.1.2) := by
      simp only [ent, conv]
      fun_prop
    refine h1.continuousOn.add (continuousOn_const.mul (.add ?_ ?_))
    · refine (continuousOn_finsetSum _ fun x _ ↦ ContinuousOn.mul (by fun_prop) ?_).neg
      exact ContinuousOn.log (by fun_prop) fun t ht ↦ (hS.pos _ ht.2.1 x).ne'
    · refine (continuousOn_finsetSum _ fun x _ ↦ ContinuousOn.mul (by fun_prop) ?_).neg
      exact ContinuousOn.log (by fun_prop) fun t ht ↦ (hS.pos _ ht.2.2 x).ne'
  obtain ⟨⟨⟨p, q⟩, ⟨V, W⟩⟩, ⟨⟨hp, hq⟩, hV, hW⟩, hmin⟩ := hC.exists_isMinOn hne hcont
  refine ⟨p, hp, q, hq, fun f g hf hg ↦ ?_⟩
  rcases eq_zero_or_law f hf with h | ⟨hm, f', hf', hfe⟩
  · have h0 : conv f g = fun _ ↦ 0 := by funext x; simp [conv, h]
    rw [h0, h]
    simp [ent_zero, cost_zero hS]
  rcases eq_zero_or_law g hg with h | ⟨hn, g', hg', hge⟩
  · have h0 : conv f g = fun _ ↦ 0 := by funext x; simp [conv, h]
    rw [h0, h]
    simp [ent_zero, cost_zero hS]
  obtain ⟨V', hV', hcf, -⟩ := exists_cost_eq hS f
  obtain ⟨W', hW', hcg, -⟩ := exists_cost_eq hS g
  have h1 : Ψ ((p, q), (V, W)) ≤ Ψ ((f', g'), (V', W')) :=
    hmin (show ((f', g'), (V', W')) ∈ C from ⟨⟨hf', hg'⟩, hV', hW'⟩)
  have h2 : energy S η p q ≤ Ψ ((p, q), (V, W)) := by
    obtain ⟨-, -, -, h3⟩ := exists_cost_eq hS p
    obtain ⟨-, -, -, h4⟩ := exists_cost_eq hS q
    exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add (h3 V hV) (h4 W hW)) hη) _
  set m := ∑ x, f x
  set n := ∑ x, g x
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) (mul_pos hm hn).le
  refine h3.trans_eq ?_
  rw [hcf, hcg, hfe, hge, conv_mul_mul, ent_mul, ent_mul, ent_mul, cross_mul, cross_mul]
  ring

end Functional

/-! ### The distance of a minimising pair vanishes -/

section Minimizer

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

/-- The law of the first of two independent variables on the event that their sum is `s`. -/
private def slice (f g : G → ℝ) (s x : G) : ℝ := f x * g (s + x)

omit [Module (ZMod 2) G] [Fintype G] in
private theorem slice_nonneg {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (s x : G) :
    0 ≤ slice f g s x := mul_nonneg (hf x) (hg _)

omit [Module (ZMod 2) G] in
private theorem sum_slice {f g : G → ℝ} (hg : g ∈ laws G) (x : G) : ∑ s, slice f g s x = f x := by
  simp only [slice, ← mul_sum, sum_shift' g x, hg.2, mul_one]

omit [Module (ZMod 2) G] in
private theorem sum_ent_slice' {f g : G → ℝ} (hf : f ∈ laws G) (hg : g ∈ laws G) :
    ∑ s, ent (slice f g s) = ent f + ent g - ent (conv f g) := by
  have h := sum_ent_slice f g
  rw [hf.2, hg.2, one_mul, one_mul] at h
  exact h

omit [Module (ZMod 2) G] in
private theorem conv_mem_laws {f g : G → ℝ} (hf : f ∈ laws G) (hg : g ∈ laws G) :
    conv f g ∈ laws G :=
  ⟨conv_nonneg hf.1 hg.1, by rw [sum_conv, hf.2, hg.2, one_mul]⟩

/-- The two ways of pairing four independent variables, two with law `p` and two with law `q`,
have the same joint entropy with the total. -/
private theorem sum_ent_conv_slice (p q : G → ℝ) (hp : p ∈ laws G) (hq : q ∈ laws G) :
    ∑ w, ∑ z, ent (conv (slice p q w) (slice q p z)) + 2 * ent (conv p q) =
      ∑ s, ∑ t, ent (conv (slice p p s) (slice q q t)) + ent (conv p p) + ent (conv q q) := by
  have key r t s : conv (slice p q (r + t)) (slice q p (r + s)) r =
      conv (slice p p s) (slice q q t) r := by
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [slice]
    rw [show r + s + (r + x) = r + (r + (s + x)) by abel, add_add_self',
      show t + (r + x) = r + t + x by abel]
    ring
  have h1 : ∑ w, ∑ z, ∑ r, negMulLog (conv (slice p q w) (slice q p z) r) =
      ∑ s, ∑ t, ∑ r, negMulLog (conv (slice p p s) (slice q q t) r) := by
    have h2 (φ : G → G → G → ℝ) : ∑ w, ∑ z, ∑ r, φ w z r = ∑ r, ∑ w, ∑ z, φ w z r := by
      rw [sum_comm (s := (univ : Finset G)) (t := univ) (f := fun r w ↦ ∑ z, φ w z r)]
      exact sum_congr rfl fun w _ ↦ sum_comm
    refine (h2 _).trans ((sum_congr rfl fun r _ ↦ ?_).trans (h2 _).symm)
    calc ∑ w, ∑ z, negMulLog (conv (slice p q w) (slice q p z) r)
        = ∑ t, ∑ s, negMulLog (conv (slice p q (r + t)) (slice q p (r + s)) r) := by
          rw [← sum_shift _ r]
          exact sum_congr rfl fun t _ ↦ (sum_shift _ r).symm
      _ = _ := by simp only [key]; exact sum_comm
  have h3 (f g h k : G → ℝ) (hf : f ∈ laws G) (hg : g ∈ laws G) (hh : h ∈ laws G)
      (hk : k ∈ laws G) : ∑ w, ∑ z, ent (conv (slice f g w) (slice h k z)) =
      ∑ w, ∑ z, ∑ r, negMulLog (conv (slice f g w) (slice h k z) r) -
        ent (conv f g) - ent (conv h k) := by
    have h4 w z : ∑ r, conv (slice f g w) (slice h k z) r = conv f g w * conv h k z :=
      sum_conv _ _
    simp only [ent, h4, sum_sub_distrib, sum_negMulLog_mul, (conv_mem_laws hf hg).2,
      (conv_mem_laws hh hk).2, negMulLog_one]
    ring
  rw [h3 p q q p hp hq hq hp, h3 p p q q hp hp hq hq, h1, conv_comm q p]
  ring

private theorem sum_conv_slice (p q : G → ℝ) (w z : G) :
    ∑ x, conv (slice p q w) (slice q p z) x = conv p q w * conv p q z :=
  (sum_conv _ _).trans (congrArg (conv p q w * ·) (congrFun (conv_comm q p) z))

/-- The entropic Balog–Szemerédi–Gowers inequality for the sums of two of four independent
variables, given the third sum and the total. -/
private theorem sum_ent_conv_conv_slice_le (p q : G → ℝ) (hp : p ∈ laws G) (hq : q ∈ laws G) :
    ∑ w, ∑ z, (conv p q w * conv p q z)⁻¹ *
        ent (conv (conv (slice p q w) (slice q p z)) (conv (slice p q w) (slice q p z))) ≤
      2 * ent (conv p q) + 2 * ent (conv p p) + 2 * ent (conv q q) -
        3 * ent (conv (conv p q) (conv p q)) -
        2 * ∑ w, ∑ z, ent (conv (slice p q w) (slice q p z)) := by
  have hreindex (φ : G → G → ℝ) : ∑ w, ∑ z, φ w z = ∑ s, ∑ z, φ (s + z) z := by
    rw [sum_comm, sum_comm (s := (univ : Finset G)) (t := univ) (f := fun s z ↦ φ (s + z) z)]
    exact sum_congr rfl fun z _ ↦ (sum_shift' (fun w ↦ φ w z) z).symm
  refine (hreindex _).trans_le ?_
  rw [hreindex fun w z ↦ ent (conv (slice p q w) (slice q p z))]
  have h s := sum_ent_conv_self_le (fun z ↦ conv (slice p q (s + z)) (slice q p z))
    fun z ↦ conv_nonneg (slice_nonneg hp.1 hq.1 _) (slice_nonneg hq.1 hp.1 _)
  have hA s t : ∑ z, conv (slice p q (s + z)) (slice q p z) t =
      slice (conv p q) (conv p q) s t := by
    simp only [slice, conv, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_shift' _ (t + x)]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [add_add_self, show s + (y + (t + x)) + x = s + t + y + x + x by abel, add_add_self]
    ring
  have hB s b : ∑ z, conv (slice p q (s + z)) (slice q p z) (z + b) =
      slice (conv p p) (conv q q) s b := by
    simp only [slice, conv, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_shift' _ (b + x)]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [show y + (b + x) + b + x = y + (b + x) + (b + x) by abel, add_add_self,
      show s + (y + (b + x)) + x = s + b + y + x + x by abel, add_add_self,
      show y + (b + x) + y = b + x + y + y by abel, add_add_self]
    ring
  have hP := conv_mem_laws hp hq
  have h1 := sum_le_sum fun s (_ : s ∈ univ) ↦ h s
  simp only [hA, hB, sum_conv_slice, sum_sub_distrib, ← mul_sum, sum_add_distrib] at h1
  have h2 : ∑ s, ent (fun z ↦ conv p q (s + z) * conv p q z) =
      ∑ s, ent (slice (conv p q) (conv p q) s) :=
    sum_congr rfl fun s _ ↦ congrArg ent (funext fun z ↦ mul_comm _ _)
  have h3 := sum_ent_slice' hP hP
  have h4 := sum_ent_slice' (conv_mem_laws hp hp) (conv_mem_laws hq hq)
  rw [conv_middle p p q q] at h4
  change ∑ s, ∑ z, _ ≤ 2 * (∑ s, ent (slice _ _ s) + ∑ s, ent (slice _ _ s)) - _ - _ at h1
  rw [h2, h3, h4] at h1
  linarith

variable {S : Set (G → ℝ)}

omit [Module (ZMod 2) G] in
private theorem IsMinimizer.le_sum {η : ℝ} {p q : G → ℝ} (h : IsMinimizer S η p q)
    (f g : G → G → ℝ) (hf : ∀ i x, 0 ≤ f i x) (hg : ∀ i x, 0 ≤ g i x)
    (hf1 : ∑ i, ∑ x, f i x = 1) (hg1 : ∑ i, ∑ x, g i x = 1) :
    energy S η p q ≤ ∑ i, ∑ j, ent (conv (f i) (g j)) -
      (1 + η) / 2 * (∑ i, ent (f i) + ∑ j, ent (g j)) +
        η * (∑ i, cost S (f i) + ∑ j, cost S (g j)) := by
  have h1 := sum_le_sum fun i (_ : i ∈ univ) ↦ sum_le_sum fun j (_ : j ∈ univ) ↦
    h (f i) (g j) (hf i) (hg j)
  simpa only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hf1, hg1, one_mul] using h1

/-- The linear programme behind the exponent: `h₁, h₂` are the entropies of the two variables,
`σ, σ₁, σ₂` those of the pair sums, `τ` that of the total, `E` and `E'` conditional entropies,
and the remaining letters are values of the functional. -/
private theorem two_mul_le_of_energy {η h₁ h₂ σ σ₁ σ₂ τ E E' c₁ c₂ c c₁₁ c₂₂ d₁ d₂ d₃ d₄ C : ℝ}
    (hη : 0 < η) (hη8 : 8 * η < 1)
    (m1 : σ - (1 + η) / 2 * (h₁ + h₂) + η * (c₁ + c₂) ≤
      τ - (1 + η) / 2 * (σ + σ) + η * (c + c))
    (m2 : σ - (1 + η) / 2 * (h₁ + h₂) + η * (c₁ + c₂) ≤
      E - (1 + η) / 2 * (h₁ + h₂ - σ + (h₂ + h₁ - σ)) + η * (d₁ + d₂))
    (m3 : σ - (1 + η) / 2 * (h₁ + h₂) + η * (c₁ + c₂) ≤
      τ - (1 + η) / 2 * (σ₁ + σ₂) + η * (c₁₁ + c₂₂))
    (m4 : σ - (1 + η) / 2 * (h₁ + h₂) + η * (c₁ + c₂) ≤
      E' - (1 + η) / 2 * (h₁ + h₁ - σ₁ + (h₂ + h₂ - σ₂)) + η * (d₃ + d₄))
    (m5 : σ - (1 + η) / 2 * (h₁ + h₂) + η * (c₁ + c₂) ≤
      2 * σ + 2 * σ₁ + 2 * σ₂ - 3 * τ - 2 * E - (1 + η) * E + 2 * η * C)
    (hc : c ≤ c₁ + σ - h₁) (hc' : c ≤ c₂ + σ - h₂) (hc₁ : c₁₁ ≤ c₁ + σ₁ - h₁)
    (hc₂ : c₂₂ ≤ c₂ + σ₂ - h₂) (hd₁ : d₁ ≤ c₁) (hd₂ : d₂ ≤ c₂) (hd₃ : d₃ ≤ c₁) (hd₄ : d₄ ≤ c₂)
    (hE : E + 2 * σ = E' + σ₁ + σ₂) (hC : C ≤ c) (hC₁ : C ≤ c₁ + E - (h₁ + h₂ - σ))
    (hC₂ : C ≤ c₂ + E - (h₁ + h₂ - σ)) : 2 * σ ≤ h₁ + h₂ := by
  have a1 : 2 * σ - E - τ ≤ η * (2 * σ - h₁ - h₂) := by
    have := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hc hc') (add_le_add hd₁ hd₂)) hη.le
    linarith
  have a2 : σ₁ + σ₂ - E - τ ≤ η * (σ₁ + σ₂ - h₁ - h₂) := by
    have := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hc₁ hc₂) (add_le_add hd₃ hd₄)) hη.le
    linarith
  have a3 : (2 * σ - h₁ - h₂) / 2 ≤
      2 * σ + 2 * σ₁ + 2 * σ₂ - 3 * τ - 3 * E + η * (2 * σ - h₁ - h₂) := by
    have h : 2 * C ≤ (c₁ + σ - h₁ + (c₂ + σ - h₂)) / 2 +
        (c₁ + E - (h₁ + h₂ - σ) + (c₂ + E - (h₁ + h₂ - σ))) / 2 := by linarith
    have := mul_le_mul_of_nonneg_left h hη.le
    linarith
  have b1 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ 1 - η)
  have b2 := mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ 1 - 3 * η)
  have b3 : (1 - η) * (1 - 8 * η) * (2 * σ - h₁ - h₂) ≤ 0 := by linarith
  have b4 : 0 < (1 - η) * (1 - 8 * η) := mul_pos (by linarith) (by linarith)
  linarith [nonpos_of_mul_nonpos_right b3 b4]

/-- The laws of a minimising pair are at distance zero. -/
private theorem IsMinimizer.two_mul_ent_conv_le (hS : RefFamily S) {η : ℝ} (hη : 0 < η)
    (hη8 : 8 * η < 1) {p q : G → ℝ} (hp : p ∈ laws G) (hq : q ∈ laws G)
    (hmin : IsMinimizer S η p q) : 2 * ent (conv p q) ≤ ent p + ent q := by
  have hP := conv_mem_laws hp hq
  have hmass (f g : G → ℝ) (hf : f ∈ laws G) (hg : g ∈ laws G) :
      ∑ s, ∑ x, slice f g s x = 1 := (conv_mem_laws hf hg).2
  have hcost (f g : G → ℝ) (hg : g ∈ laws G) : ∑ s, cost S (slice f g s) ≤ cost S f := by
    simpa only [sum_slice hg] using sum_cost_le hS (slice f g)
  -- Bounds for the functional on sums.
  have hc1 := cost_conv_le hS p q hp.1 hq.1
  have hc2 := cost_conv_le hS q p hq.1 hp.1
  have hc3 := cost_conv_le hS p p hp.1 hp.1
  have hc4 := cost_conv_le hS q q hq.1 hq.1
  rw [conv_comm q p] at hc2
  simp only [hp.2, hq.2, one_mul] at hc1 hc2 hc3 hc4
  -- Minimality for sums and for conditioned variables.
  have m1 := hmin _ _ hP.1 hP.1
  have m3 := hmin _ _ (conv_mem_laws hp hp).1 (conv_mem_laws hq hq).1
  rw [conv_middle p p q q] at m3
  simp only [hP.2, (conv_mem_laws hp hp).2, (conv_mem_laws hq hq).2, one_mul] at m1 m3
  have m2 := hmin.le_sum (slice p q) (slice q p) (slice_nonneg hp.1 hq.1)
    (slice_nonneg hq.1 hp.1) (hmass p q hp hq) (hmass q p hq hp)
  have m4 := hmin.le_sum (slice p p) (slice q q) (slice_nonneg hp.1 hp.1)
    (slice_nonneg hq.1 hq.1) (hmass p p hp hp) (hmass q q hq hq)
  rw [sum_ent_slice' hp hq, sum_ent_slice' hq hp, conv_comm q p] at m2
  rw [sum_ent_slice' hp hp, sum_ent_slice' hq hq] at m4
  have hF := sum_ent_conv_slice p q hp hq
  have hB := sum_ent_conv_conv_slice_le p q hp hq
  set F : G → G → G → ℝ := fun w z ↦ conv (slice p q w) (slice q p z)
  have hF0 w z x : 0 ≤ F w z x :=
    conv_nonneg (slice_nonneg hp.1 hq.1 w) (slice_nonneg hq.1 hp.1 z) x
  have hFm w z : ∑ x, F w z x = conv p q w * conv p q z := sum_conv_slice p q w z
  -- Minimality for the first sum given the other sum and the total.
  have m5 : energy S η p q ≤ ∑ w, ∑ z, (conv p q w * conv p q z)⁻¹ * ent (conv (F w z) (F w z)) -
      (1 + η) * ∑ w, ∑ z, ent (F w z) + 2 * η * ∑ w, ∑ z, cost S (F w z) := by
    have h w z : conv p q w * conv p q z * energy S η p q ≤
        (conv p q w * conv p q z)⁻¹ * ent (conv (F w z) (F w z)) -
          (1 + η) * ent (F w z) + 2 * η * cost S (F w z) := by
      have h1 := hmin _ _ (hF0 w z) (hF0 w z)
      rw [hFm] at h1
      rcases (mul_nonneg (hP.1 w) (hP.1 z)).eq_or_lt with h2 | h2
      · have h3 : F w z = fun _ ↦ 0 := by
          have h4 := (hFm w z).trans h2.symm
          rw [sum_eq_zero_iff_of_nonneg fun x _ ↦ hF0 w z x] at h4
          exact funext fun x ↦ h4 x (mem_univ x)
        simp [← h2, h3, ent_zero, cost_zero hS]
      · have h3 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 h2).le
        generalize conv p q w * conv p q z = m at h2 h3 ⊢
        refine (le_of_eq ?_).trans (h3.trans_eq ?_)
        · field_simp
        · field_simp
          ring
    have h1 := sum_le_sum fun w (_ : w ∈ univ) ↦ sum_le_sum fun z (_ : z ∈ univ) ↦ h w z
    simpa only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hP.2, one_mul] using h1
  have c1 : ∑ w, ∑ z, cost S (F w z) ≤ cost S (conv p q) := by
    refine (sum_le_sum fun w _ ↦ sum_cost_le hS (F w)).trans
      ((sum_cost_le hS fun w x ↦ ∑ z, F w z x).trans_eq ?_)
    simp only [F, conv_sum_sum, sum_slice hq, sum_slice hp]
  have c2 : ∑ w, ∑ z, cost S (F w z) ≤
      cost S p + ∑ w, ∑ z, ent (F w z) - (ent p + ent q - ent (conv p q)) := by
    have h := sum_le_sum fun w (_ : w ∈ univ) ↦ sum_le_sum fun z (_ : z ∈ univ) ↦
      cost_conv_le hS (slice p q w) (slice q p z) (slice_nonneg hp.1 hq.1 w)
        (slice_nonneg hq.1 hp.1 z)
    simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, hmass q p hq hp,
      one_mul, sum_ent_slice' hp hq] at h
    linarith [hcost p q hq]
  have c3 : ∑ w, ∑ z, cost S (F w z) ≤
      cost S q + ∑ w, ∑ z, ent (F w z) - (ent p + ent q - ent (conv p q)) := by
    have h := sum_le_sum fun w (_ : w ∈ univ) ↦ sum_le_sum fun z (_ : z ∈ univ) ↦
      cost_conv_le hS (slice q p z) (slice p q w) (slice_nonneg hq.1 hp.1 z)
        (slice_nonneg hp.1 hq.1 w)
    simp only [conv_comm (slice q p _), sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul,
      hmass p q hp hq, one_mul, sum_ent_slice' hq hp] at h
    rw [conv_comm q p] at h
    linarith [hcost q p hp]
  exact two_mul_le_of_energy hη hη8 m1 m2 m3 m4 (m5.trans (by linarith [hB])) hc1 hc2 hc3 hc4
    (hcost p q hq) (hcost q p hp) (hcost p p hp) (hcost q q hq) hF c1 c2 c3

end Minimizer

/-! ### Laws at distance zero -/

section Rigidity

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

omit [Module (ZMod 2) G] in
private theorem sum_mul_sum_negMulLog {f g : G → ℝ} (hg : g ∈ laws G) :
    ∑ x, ∑ y, g y • negMulLog (f (x + y)) = ∑ x, negMulLog (f x) := by
  rw [sum_comm]
  simp only [smul_eq_mul, ← mul_sum, sum_shift' (fun x ↦ negMulLog (f x)), ← sum_mul, hg.2,
    one_mul]

omit [Module (ZMod 2) G] in
private theorem negMulLog_conv_ge {f g : G → ℝ} (hf : f ∈ laws G) (hg : g ∈ laws G) (x : G) :
    ∑ y, g y • negMulLog (f (x + y)) ≤ negMulLog (conv g f x) :=
  concaveOn_negMulLog.le_map_sum (fun y _ ↦ hg.1 y) hg.2 fun y _ ↦ hf.1 (x + y)

omit [AddCommGroup G] [Module (ZMod 2) G] in
private theorem ent_eq_of_law {f : G → ℝ} (hf : f ∈ laws G) : ent f = ∑ x, negMulLog (f x) := by
  rw [ent, hf.2, negMulLog_one, sub_zero]

omit [Module (ZMod 2) G] in
private theorem ent_le_ent_conv {f g : G → ℝ} (hf : f ∈ laws G) (hg : g ∈ laws G) :
    ent f ≤ ent (conv g f) := by
  rw [ent_eq_of_law hf, ent_eq_of_law (conv_mem_laws hg hf), ← sum_mul_sum_negMulLog hg]
  exact sum_le_sum fun x _ ↦ negMulLog_conv_ge hf hg x

omit [Module (ZMod 2) G] in
/-- If adding an independent variable does not increase entropy, the law of the sum is a
translate. -/
private theorem eq_conv_of_ent_conv_le {f g : G → ℝ} (hf : f ∈ laws G) (hg : g ∈ laws G)
    (h : ent (conv g f) ≤ ent f) {y : G} (hy : g y ≠ 0) (x : G) : f (x + y) = conv g f x := by
  rw [ent_eq_of_law hf, ent_eq_of_law (conv_mem_laws hg hf),
    ← sum_mul_sum_negMulLog (f := f) hg] at h
  have h1 := (sum_eq_sum_iff_of_le fun x _ ↦ negMulLog_conv_ge hf hg x).1
    (le_antisymm (sum_le_sum fun x _ ↦ negMulLog_conv_ge hf hg x) h) x (mem_univ x)
  have h2 := (strictConcaveOn_negMulLog.map_sum_eq_iff_of_nonneg (fun y _ ↦ hg.1 y) hg.2
    fun y _ ↦ hf.1 (x + y)).1 h1.symm
  have h3 : ∑ z, g z * f (x + z) = ∑ z, g z * f (x + y) := by
    refine sum_congr rfl fun z _ ↦ ?_
    by_cases hz : g z = 0
    · simp [hz]
    · rw [h2 (mem_univ z) hz (mem_univ y) hy]
  rw [conv, h3, ← sum_mul, hg.2, one_mul]

omit [AddCommGroup G] [Module (ZMod 2) G] in
private theorem exists_ne_zero_of_law {f : G → ℝ} (hf : f ∈ laws G) : ∃ x, f x ≠ 0 := by
  by_contra! h
  simpa [h] using hf.2

/-- Laws at distance zero are uniform on cosets of one subspace. -/
private theorem exists_submodule_of_two_mul_ent_conv_le {p q : G → ℝ} (hp : p ∈ laws G)
    (hq : q ∈ laws G) (h : 2 * ent (conv p q) ≤ ent p + ent q) :
    ∃ (H : Submodule (ZMod 2) G) (a b : G), ent (conv p q) = log (Nat.card H) ∧
      ent p = log (Nat.card H) ∧ ent q = log (Nat.card H) ∧
        (∀ x, p x ≠ 0 → x + a ∈ H) ∧ ∀ x, q x ≠ 0 → x + b ∈ H := by
  classical
  set P := conv p q with hPdef
  have hP : P ∈ laws G := conv_mem_laws hp hq
  have h1 := ent_le_ent_conv hp hq
  have h2 := ent_le_ent_conv hq hp
  rw [conv_comm q p, ← hPdef] at h1
  rw [← hPdef] at h2
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_law hp
  obtain ⟨y₀, hy₀⟩ := exists_ne_zero_of_law hq
  obtain ⟨z₀, hz₀⟩ := exists_ne_zero_of_law hP
  have k1 {y : G} (hy : q y ≠ 0) (x : G) : p (x + y) = P x := by
    rw [eq_conv_of_ent_conv_le hp hq (by rw [conv_comm q p]; linarith) hy, conv_comm q p]
  have k2 {y : G} (hy : p y ≠ 0) (x : G) : q (x + y) = P x :=
    eq_conv_of_ent_conv_le hq hp (by linarith) hy x
  -- The stabiliser of the law of the sum.
  let K : AddSubgroup G :=
    { carrier := {t | ∀ x, P (x + t) = P x}
      zero_mem' := fun x ↦ by rw [add_zero]
      add_mem' := fun {s t} hs ht x ↦ by rw [← add_assoc, ht, hs]
      neg_mem' := fun {t} ht x ↦ by rw [ZModModule.neg_eq_self]; exact ht x }
  let H : Submodule (ZMod 2) G := AddSubgroup.toZModSubmodule 2 K
  have hH t : t ∈ H ↔ ∀ x, P (x + t) = P x := Iff.rfl
  have hsupp z : P z ≠ 0 ↔ z + z₀ ∈ H := by
    refine ⟨fun hz x ↦ ?_, fun hz ↦ ?_⟩
    · have e1 : q (z + x₀) ≠ 0 := by rwa [k2 hx₀]
      have e2 : q (z₀ + x₀) ≠ 0 := by rwa [k2 hx₀]
      rw [← k1 e1, ← k1 e2]
      congr 1
      rw [show x + (z + z₀) + (z + x₀) = x + (z₀ + x₀) + z + z by abel, add_add_self]
    · have := (hH _).1 hz z₀
      rw [show z₀ + (z + z₀) = z + z₀ + z₀ by abel, add_add_self] at this
      rwa [this]
  have hval z : P z = if z + z₀ ∈ H then P z₀ else 0 := by
    split_ifs with hz
    · have := (hH _).1 hz z₀
      rwa [show z₀ + (z + z₀) = z + z₀ + z₀ by abel, add_add_self] at this
    · exact not_not.1 fun h ↦ hz ((hsupp z).1 h)
  have hsum (φ : ℝ → ℝ) (hφ : φ 0 = 0) : ∑ z, φ (P z) = Nat.card H * φ (P z₀) := by
    rw [← sum_shift' _ z₀]
    have : ∀ z, φ (P (z + z₀)) = if z ∈ H then φ (P z₀) else 0 := fun z ↦ by
      rw [hval, add_add_self]
      split_ifs <;> simp [hφ]
    simp only [this, ← sum_filter, sum_const, nsmul_eq_mul]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hone : (Nat.card H : ℝ) * P z₀ = 1 := by
    rw [← hsum (fun x ↦ x) rfl]
    exact hP.2
  have hent : ent P = log (Nat.card H) := by
    rw [ent_eq_of_law hP, hsum negMulLog negMulLog_zero, negMulLog, ← mul_assoc, mul_neg, hone,
      eq_one_div_of_mul_eq_one_right hone, one_div, log_inv]
    ring
  refine ⟨H, y₀ + z₀, x₀ + z₀, hent, by linarith, by linarith, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← add_assoc, ← hsupp, ← k1 hy₀, add_add_self]
    exact hx
  · rw [← add_assoc, ← hsupp, ← k2 hx₀, add_add_self]
    exact hx

end Rigidity

/-! ### Weights attached to a finite set -/

section Weights

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

open scoped Classical in
/-- The largest number of elements of `A` in a coset of `H`. -/
private noncomputable def cosetMax (A : Finset G) (H : Submodule (ZMod 2) G) : ℕ :=
  univ.sup fun x ↦ #{a ∈ A | a + x ∈ H}

open scoped Classical in
private theorem exists_card_eq_cosetMax (A : Finset G) (H : Submodule (ZMod 2) G) :
    ∃ x, #{a ∈ A | a + x ∈ H} = cosetMax A H := by
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup (univ : Finset G) univ_nonempty
    fun x ↦ #{a ∈ A | a + x ∈ H}
  exact ⟨x, hx.symm⟩

private theorem one_le_cosetMax {A : Finset G} (hA : A.Nonempty) (H : Submodule (ZMod 2) G) :
    1 ≤ cosetMax A H := by
  classical
  obtain ⟨a, ha⟩ := hA
  refine le_trans ?_ (le_sup (f := fun x ↦ #{a ∈ A | a + x ∈ H}) (mem_univ a))
  exact card_pos.2 ⟨a, mem_filter.2 ⟨ha, by rw [ZModModule.add_self]; exact H.zero_mem⟩⟩

open scoped Classical in
/-- Positive weights whose mass on each coset is at most twice the largest density of `A` there. -/
private def refWeights (A : Finset G) : Set (G → ℝ) :=
  {W | (∀ x, ((#A : ℝ) * Fintype.card G)⁻¹ ≤ W x) ∧
    ∀ (H : Submodule (ZMod 2) G) (x : G), ∑ z with z + x ∈ H, W z ≤ 2 * cosetMax A H / #A}

open scoped Classical in
/-- The uniform law on `A`, raised by a small constant. -/
private noncomputable def baseWeight (A : Finset G) (z : G) : ℝ :=
  (if z ∈ A then (#A : ℝ)⁻¹ else 0) + ((#A : ℝ) * Fintype.card G)⁻¹

private theorem baseWeight_mem {A : Finset G} (hA : A.Nonempty) :
    baseWeight A ∈ refWeights A := by
  classical
  have hA0 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine ⟨fun x ↦ ?_, fun H x ↦ ?_⟩
  · have : (0 : ℝ) ≤ if x ∈ A then (#A : ℝ)⁻¹ else 0 := by split_ifs <;> positivity
    simp only [baseWeight]
    linarith
  · have h1 : ∑ z with z + x ∈ H, (if z ∈ A then (#A : ℝ)⁻¹ else 0) =
        #{a ∈ A | a + x ∈ H} * (#A : ℝ)⁻¹ := by
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul]
      congr 3
      ext z
      simp [and_comm]
    have h2 : (#{a ∈ A | a + x ∈ H} : ℝ) ≤ cosetMax A H := by
      exact_mod_cast le_sup (f := fun x ↦ #{a ∈ A | a + x ∈ H}) (mem_univ x)
    have h3 : (#{z : G | z + x ∈ H} : ℝ) ≤ Fintype.card G := by exact_mod_cast card_le_univ _
    have h4 : (1 : ℝ) ≤ cosetMax A H := by exact_mod_cast one_le_cosetMax hA H
    simp only [baseWeight, sum_add_distrib, h1, sum_const, nsmul_eq_mul]
    rw [mul_inv, div_eq_mul_inv]
    have h5 : (#{z : G | z + x ∈ H} : ℝ) * ((#A : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) ≤
        1 * (#A : ℝ)⁻¹ := by
      rw [mul_comm (#A : ℝ)⁻¹, ← mul_assoc]
      gcongr
      rwa [← div_eq_mul_inv, div_le_one hG]
    have h6 := mul_le_mul_of_nonneg_right (add_le_add h2 h4) (inv_pos.2 hA0).le
    linarith

private theorem refFamily_refWeights {A : Finset G} (hA : A.Nonempty) :
    RefFamily (refWeights A) := by
  classical
  have hA0 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hpos W (hW : W ∈ refWeights A) x : 0 < W x := (by positivity : (0 : ℝ) <
    ((#A : ℝ) * Fintype.card G)⁻¹).trans_le (hW.1 x)
  refine ⟨?_, ⟨_, baseWeight_mem hA⟩, hpos, fun W hW g hg ↦ ⟨fun x ↦ ?_, fun H x ↦ ?_⟩⟩
  · refine (isCompact_Icc (a := fun _ : G ↦ (0 : ℝ))
      (b := fun _ ↦ 2 * cosetMax A (⊥ : Submodule (ZMod 2) G) / #A)).of_isClosed_subset ?_ ?_
    · simp only [refWeights, Set.ofPred_and, Set.ofPred_forall]
      refine (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
        (isClosed_iInter fun H ↦ isClosed_iInter fun x ↦ isClosed_le ?_ continuous_const)
      fun_prop
    · refine fun W hW ↦ ⟨fun x ↦ (hpos W hW x).le, fun x ↦ le_trans ?_ (hW.2 ⊥ x)⟩
      exact single_le_sum (fun z _ ↦ (hpos W hW z).le)
        (mem_filter.2 ⟨mem_univ x, by rw [ZModModule.add_self]; exact zero_mem _⟩)
  · rw [conv_comm]
    calc ((#A : ℝ) * Fintype.card G)⁻¹ = ∑ y, g y * ((#A : ℝ) * Fintype.card G)⁻¹ := by
          rw [← sum_mul, hg.2, one_mul]
      _ ≤ _ := sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hW.1 _) (hg.1 y)
  · calc ∑ z with z + x ∈ H, conv W g z = ∑ y, g y * ∑ z with z + x ∈ H, W (z + y) := by
          rw [conv_comm]
          simp only [conv, mul_sum]
          exact sum_comm
      _ = ∑ y, g y * ∑ z with z + (y + x) ∈ H, W z := by
          refine sum_congr rfl fun y _ ↦ congrArg _ ?_
          simp only [sum_filter]
          rw [← sum_shift' _ y]
          refine sum_congr rfl fun z _ ↦ ?_
          rw [add_add_self, add_assoc]
      _ ≤ ∑ y, g y * (2 * cosetMax A H / #A) :=
          sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hW.2 H _) (hg.1 y)
      _ = _ := by rw [← sum_mul, hg.2, one_mul]

/-- A law supported on a coset of `H` has large cost when `A` is thin on cosets of `H`. -/
private theorem le_cost_refWeights {A : Finset G} (hA : A.Nonempty) {p : G → ℝ} (hp : p ∈ laws G)
    (H : Submodule (ZMod 2) G) (a : G) (h : ∀ x, p x ≠ 0 → x + a ∈ H) :
    ent p - log (2 * cosetMax A H / #A) ≤ cost (refWeights A) p := by
  classical
  have hS := refFamily_refWeights hA
  obtain ⟨W, hW, hc, -⟩ := exists_cost_eq hS p
  set s : Finset G := univ.filter fun z ↦ z + a ∈ H
  have hs (φ : G → ℝ) : ∑ x ∈ s, p x * φ x = ∑ x, p x * φ x :=
    sum_filter_of_ne fun x _ hx ↦ h x (left_ne_zero_of_mul hx)
  have h1 : ∑ x ∈ s, p x = 1 := by simpa [hp.2] using hs fun _ ↦ 1
  have h2 := sum_mul_log_sum_div_sum_le_sum_mul_log_div s p W (fun x _ ↦ hp.1 x)
    fun x _ ↦ hS.pos W hW x
  have hs0 : s.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.1 h0] at h1
    simp at h1
  have h3 : 0 < ∑ x ∈ s, W x := sum_pos (fun x _ ↦ hS.pos W hW x) hs0
  rw [h1, hs, one_mul, one_div, log_inv] at h2
  have h4 : ∑ x, p x * log (p x / W x) = cross p W - ent p := by
    rw [ent_eq_of_law hp, cross]
    simp only [negMulLog, neg_mul, sum_neg_distrib]
    rw [sub_neg_eq_add, neg_add_eq_sub, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_ne (p x) 0 with h0 | h0
    · simp [h0]
    · rw [log_div h0 (hS.pos W hW x).ne', mul_sub]
  rw [h4] at h2
  have h5 := log_le_log h3 (hW.2 H a)
  rw [hc]
  linarith

open scoped Pointwise in
/-- Some subspace has a coset on which `A` is dense, with a loss polynomial in the doubling. -/
private theorem exists_submodule_log_card_le [DecidableEq G] (A : Finset G) (hA : A.Nonempty)
    {η : ℝ} (hη : 0 < η) (hη8 : 8 * η < 1) : ∃ H : Submodule (ZMod 2) G,
      η * (log (Nat.card H) + log #A - 2 * log (2 * cosetMax A H)) ≤
        log #(A + A) - log #A := by
  have hA0 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hS := refFamily_refWeights hA
  obtain ⟨p, hp, q, hq, hmin⟩ := exists_isMinimizer hS hη.le
  obtain ⟨H, a, b, h1, h2, h3, ha, hb⟩ := exists_submodule_of_two_mul_ent_conv_le hp hq
    (IsMinimizer.two_mul_ent_conv_le hS hη hη8 hp hq hmin)
  refine ⟨H, ?_⟩
  set U : G → ℝ := fun z ↦ if z ∈ A then (#A : ℝ)⁻¹ else 0 with hU
  have hU1 : U ∈ laws G := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · simp only [hU]
      split_ifs <;> positivity
    · simp only [hU, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hA0.ne'
  have hUs (φ : G → ℝ) : ∑ z, U z * φ z = ∑ z ∈ A, (#A : ℝ)⁻¹ * φ z := by
    simp only [hU, ite_mul, zero_mul, sum_ite_mem, univ_inter]
  have hUent : ent U = log #A := by
    rw [ent_eq_of_law hU1]
    simp only [negMulLog, neg_mul, sum_neg_distrib, hUs fun z ↦ log (U z)]
    rw [sum_congr rfl fun z hz ↦ by simp only [hU, ite_eq_left hz]; rfl, sum_const, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hA0.ne', one_mul, log_inv, neg_neg]
  have hUcost : cost (refWeights A) U ≤ log #A := by
    obtain ⟨-, -, -, h⟩ := exists_cost_eq hS U
    refine (h _ (baseWeight_mem hA)).trans ?_
    rw [cross, hUs fun z ↦ log (baseWeight A z), ← sum_neg_distrib]
    calc ∑ z ∈ A, -((#A : ℝ)⁻¹ * log (baseWeight A z)) ≤ ∑ z ∈ A, (#A : ℝ)⁻¹ * log #A := by
          refine sum_le_sum fun z hz ↦ ?_
          have h5 : (#A : ℝ)⁻¹ ≤ baseWeight A z := by
            simp only [baseWeight, ite_eq_left hz]
            linarith [(by positivity : (0 : ℝ) < ((#A : ℝ) * Fintype.card G)⁻¹)]
          have h6 := log_le_log (by positivity) h5
          rw [log_inv] at h6
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = log #A := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hA0.ne', one_mul]
  have hUconv : ent (conv U U) ≤ log #(A + A) := by
    refine ent_le_log_card _ (conv_nonneg hU1.1 hU1.1) (conv_mem_laws hU1 hU1).2 _ fun x hx ↦ ?_
    refine sum_eq_zero fun y _ ↦ ?_
    simp only [hU]
    split_ifs with h4 h5
    · refine absurd (mem_add.2 ⟨_, h5, y, h4, ?_⟩) hx
      rw [add_add_self]
    all_goals simp
  have h4 := hmin U U hU1.1 hU1.1
  simp only [hU1.2, one_mul, hUent] at h4
  have h5 := le_cost_refWeights hA hp H a ha
  have h6 := le_cost_refWeights hA hq H b hb
  have hm : (0 : ℝ) < cosetMax A H := by exact_mod_cast one_le_cosetMax hA H
  rw [log_div (by positivity) hA0.ne'] at h5 h6
  rw [h2] at h5
  rw [h3] at h6
  rw [energy, h1, h2, h3] at h4
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h5 h6) hη.le
  have h8 := mul_le_mul_of_nonneg_left (add_le_add hUcost hUcost) hη.le
  linarith

end Weights

/-! ### Covering by cosets -/

section Covering

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]

private theorem exists_submodule_card_le [Finite G] (H : Submodule (ZMod 2) G) {N : ℕ} (hN : N ≠ 0)
    (h : N < Nat.card H) : ∃ V : Submodule (ZMod 2) G, V ≤ H ∧ Nat.card V ≤ N ∧
      N < 2 * Nat.card V := by
  have hcard (V : Submodule (ZMod 2) G) : Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hd : Nat.log 2 N ≤ Module.finrank (ZMod 2) H := by
    rw [hcard] at h
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_log_le_self 2 hN).trans h.le)
  obtain ⟨s, hs, hli⟩ := exists_finset_linearIndependent_of_le_finrank hd
  refine ⟨(Submodule.span (ZMod 2) (s : Set H)).map H.subtype, Submodule.map_subtype_le _ _, ?_⟩
  rw [hcard, Submodule.finrank_map_subtype_eq, finrank_span_finset_eq_card hli, hs]
  exact ⟨Nat.pow_log_le_self 2 hN, by
    rw [← pow_succ']; exact Nat.lt_pow_succ_log_self one_lt_two N⟩

variable [DecidableEq G]

open scoped Pointwise

private theorem covByVAdd_of_card_add_le (A B : Finset G) (H : Submodule (ZMod 2) G) (x : G)
    (hB : B.Nonempty) (hBH : ∀ b ∈ B, b + x ∈ H) {r : ℝ} (h : (#(A + B) : ℝ) ≤ r * #B) :
    CovByVAdd G r (A : Set G) (H : Set G) := by
  obtain ⟨F, -, hF, hAF⟩ := ruzsa_covering_add hB h
  refine ⟨F, hF, fun a ha ↦ ?_⟩
  obtain ⟨f, hf, c, hc, rfl⟩ := mem_add.1 (hAF ha)
  obtain ⟨b, hb, b', hb', rfl⟩ := mem_sub.1 hc
  exact Set.vadd_mem_vadd hf (by simpa using H.sub_mem (hBH b hb) (hBH b' hb'))

/-- A set of doubling at most `K` is covered by polynomially many cosets of a subspace no larger
than the set. -/
private theorem exists_covByVAdd [Finite G] (A : Finset G) (hA : A.Nonempty) {K η : ℝ}
    (hη : 0 < η) (hη8 : 8 * η < 1) (hK : 1 ≤ K) (h : (#(A + A) : ℝ) ≤ K * #A) :
    ∃ H : Submodule (ZMod 2) G, Nat.card H ≤ #A ∧
      CovByVAdd G (8 * K * K ^ η⁻¹) (A : Set G) (H : Set G) := by
  classical
  have := Fintype.ofFinite G
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hA0 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hAA : (0 : ℝ) < #(A + A) := by exact_mod_cast (hA.add hA).card_pos
  obtain ⟨H, hH⟩ := exists_submodule_log_card_le A hA hη hη8
  obtain ⟨x, hx⟩ := exists_card_eq_cosetMax A H
  have hm := one_le_cosetMax hA H
  set m := cosetMax A H
  set B : Finset G := {a ∈ A | a + x ∈ H}
  have hBx : #B = m := by convert hx
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB : B.Nonempty := card_pos.1 (by omega)
  have hHcard (V : Submodule (ZMod 2) G) : #{z : G | z ∈ V} = Nat.card V := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hH0 : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have hmA : (m : ℝ) ≤ #A := by exact_mod_cast hBx ▸ card_filter_le A _
  have hmH : (m : ℝ) ≤ Nat.card H := by
    rw [← hBx, ← hHcard H]
    exact_mod_cast card_le_card_of_injOn (· + x)
      (fun a ha ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2⟩)
      fun a _ b _ hab ↦ add_right_cancel hab
  set R := K ^ η⁻¹
  have hR : 0 < R := rpow_pos_of_pos hK0 _
  -- Both `A` and `H` are at most `4 * R` times as large as the dense piece `B`.
  have hprod : (Nat.card H : ℝ) * #A ≤ (2 * m) ^ 2 * R := by
    have h1 : log #(A + A) - log #A ≤ log K := by
      have := log_le_log hAA h
      rw [log_mul hK0.ne' hA0.ne'] at this
      linarith
    have h2 : log (Nat.card H) + log #A - 2 * log (2 * m) ≤ η⁻¹ * log K := by
      rw [← div_eq_inv_mul, le_div_iff₀' hη]
      exact hH.trans h1
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul hH0.ne' hA0.ne',
      log_mul (by positivity) hR.ne', log_pow, log_rpow hK0]
    push_cast
    linarith
  have hAm : (#A : ℝ) ≤ 4 * m * R := by
    refine le_of_mul_le_mul_left ?_ hm0
    calc (m : ℝ) * #A ≤ Nat.card H * #A := by gcongr
      _ ≤ _ := hprod
      _ = _ := by ring
  have hHm : (Nat.card H : ℝ) ≤ 4 * m * R := by
    refine le_of_mul_le_mul_right ?_ hm0
    calc (Nat.card H : ℝ) * m ≤ Nat.card H * #A := by gcongr
      _ ≤ _ := hprod
      _ = _ := by ring
  have hcov : CovByVAdd G (K * #A / m) (A : Set G) (H : Set G) := by
    refine covByVAdd_of_card_add_le A B H x hB (fun b hb ↦ (mem_filter.1 hb).2) ?_
    rw [hBx, div_mul_cancel₀ _ hm0.ne']
    refine le_trans ?_ h
    exact_mod_cast card_le_card (add_subset_add_left (filter_subset _ _))
  by_cases hHA : Nat.card H ≤ #A
  · refine ⟨H, hHA, hcov.mono ?_⟩
    rw [div_le_iff₀ hm0]
    calc K * #A ≤ K * (4 * m * R) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos (mul_pos hK0 hm0) hR]
  · obtain ⟨V, hVH, hVA, hAV⟩ := exists_submodule_card_le H hA.card_pos.ne' (not_le.1 hHA)
    have hV0 : (0 : ℝ) < Nat.card V := by exact_mod_cast Nat.card_pos
    have hcov' : CovByVAdd G (Nat.card H / Nat.card V : ℝ) (H : Set G) (V : Set G) := by
      have h1 := covByVAdd_of_card_add_le (r := Nat.card H / Nat.card V) {z : G | z ∈ H}
        {z : G | z ∈ V} V 0 ⟨0, by simp⟩ (by simp) (by
          rw [hHcard, div_mul_cancel₀ _ hV0.ne', ← hHcard H]
          refine Nat.cast_le.2 (card_le_card fun z hz ↦ ?_)
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hz
          simp only [mem_filter, mem_univ, true_and] at ha hb ⊢
          exact H.add_mem ha (hVH hb))
      simpa using h1
    refine ⟨V, hVA, (hcov.trans hcov').mono ?_⟩
    have hAV' : (#A : ℝ) ≤ 2 * Nat.card V := by exact_mod_cast hAV.le
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    calc K * #A * Nat.card H ≤ K * (2 * Nat.card V) * (4 * m * R) := by gcongr
      _ = _ := by ring

end Covering

/-- **Statement of Liao's exponent-9 coset-cover bound.** The proposition that $9$ is an admissible
asymptotic coset-cover exponent: for every $\varepsilon > 0$ there is $K_0 \ge 1$ such that for
every real $K \ge K_0$, every $n \in \mathbb{N}$ and every nonempty finite set
$A \subseteq \mathbb{F}_2^n$ with $|A + A| \le K|A|$, there is a subspace $H$ of $\mathbb{F}_2^n$
with $|H| \le |A|$ such that $A$ is covered by at most $K^{9 + \varepsilon}$ translates
of $H$.

Source: J.-J. Liao, arXiv:2404.09639, Theorem 1.1. -/
def liao2024UpperBound9 : Prop :=
  IsAsymptoticCosetCoverExponent 9

/-- **Liao's coset-cover bound with exponent 9.** The number $9$ is an admissible
asymptotic coset-cover exponent: for every $\varepsilon > 0$ there is $K_0 \ge 1$ such that for
every real $K \ge K_0$, every $n \in \mathbb{N}$ and every nonempty finite set
$A \subseteq \mathbb{F}_2^n$ with $|A + A| \le K|A|$, there is a subspace $H$ of $\mathbb{F}_2^n$
with $|H| \le |A|$ such that $A$ is covered by at most $K^{9 + \varepsilon}$ translates
of $H$.

Source: J.-J. Liao, arXiv:2404.09639, Theorem 1.1. -/
public theorem liao2024UpperBound9_holds : liao2024UpperBound9 := by
  intro ε hε
  have hK₀ : (1 : ℝ) ≤ 8 ^ (2 / ε) := one_le_rpow (by norm_num) (by positivity)
  refine ⟨8 ^ (2 / ε), hK₀, fun K hK n A hA h ↦ ?_⟩
  have hK0 : 0 < K := zero_lt_one.trans_le (hK₀.trans hK)
  obtain ⟨H, hH, hcov⟩ := exists_covByVAdd A hA (η := (8 + ε / 2)⁻¹) (by positivity)
    (by rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith) (hK₀.trans hK) h
  refine ⟨H, hH, hcov.mono ?_⟩
  have h8 : 8 ≤ K ^ (ε / 2) := by
    calc (8 : ℝ) = (8 ^ (2 / ε)) ^ (ε / 2) := by
          rw [← rpow_mul (by norm_num), show 2 / ε * (ε / 2) = 1 by field_simp, rpow_one]
      _ ≤ _ := rpow_le_rpow (by positivity) hK (by positivity)
  have h9 : K ^ (9 + ε) = K ^ (ε / 2) * K * K ^ (8 + ε / 2) := by
    rw [← rpow_add_one hK0.ne', ← rpow_add hK0]
    congr 1
    ring
  rw [inv_inv, rpow_eq_pow, h9]
  gcongr

end MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryWanted
