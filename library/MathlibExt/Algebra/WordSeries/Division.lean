/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.WordSeries.Layer
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import MathlibExt.Algebra.WordSeries.Permutations
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Exact division of comparable factors

Iterate the improvement of a quotient layer. Since the coefficient field is finite, the
coefficient equations defining a quotient cut out nested closed sets in a compact product.
-/

namespace WordSeries.Series

variable {a b c d : Series}

private theorem approximate (ha : a ≠ 0) (hd : d ≠ 0) (h : a * b = c * d)
    (le : a.ord ≤ c.ord) (n : ℕ) : ∃ e, (c - a * e).Below (a.ord + n) := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [mul_zero, sub_zero, Nat.add_zero]
    exact fun w hw => c.below_ord w (hw.trans_le le)
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    by_cases hc : c - a * e = 0
    · exact ⟨e, by rw [hc]; exact fun _ _ => rfl⟩
    have eq : a * (b - e * d) = (c - a * e) * d := by
      rw [mul_sub, sub_mul, h, mul_assoc]
    have hb : b - e * d ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at eq
      exact (mul_ne_zero hc hd) eq.symm
    have ho : a.ord + n ≤ (c - a * e).ord := by
      obtain ⟨w, hw, hw'⟩ := leading _ hc
      exact le_of_not_gt fun lt => one_ne_zero (hw'.symm.trans (he w (hw.trans_lt lt)))
    obtain ⟨f, hf⟩ := improve ha hb hc hd eq (by omega)
    refine ⟨e + f, ?_⟩
    rw [mul_add, ← sub_sub]
    exact fun w hw => hf w (by omega)

private def solutions (a c : Series) (n : ℕ) : Set (Word → Bit) :=
  {f | (∀ w, ¬ Valid w → f w = 0) ∧
    (∀ (p : Word) (i : Block) (s : Word), (∀ t, Valid (p ++ (i, t) :: s)) →
      ∑ t, f (p ++ (i, t) :: s) = 0) ∧
    ∀ w : Word, Valid w → w.length < n → conv a.coeff f w = c.coeff w}

private theorem closed_solutions (a c : Series) (n : ℕ) : IsClosed (solutions a c n) := by
  simp only [solutions, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun w => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply w) continuous_const) (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun p => isClosed_iInter fun i => isClosed_iInter fun s =>
      isClosed_iInter fun _ => isClosed_eq (continuous_finsetSum _ fun t _ => ?_) continuous_const
    exact continuous_apply _
  · refine isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq ?_ continuous_const
    refine continuous_finsetSum _ fun k _ => ?_
    exact (show Continuous (fun z : Bit => a.coeff (w.take k) * z) from
      continuous_of_discreteTopology).comp (continuous_apply (w.drop k))

/-- For nonzero `a` and `d` with `a * b = c * d`, the left factor `a` divides `c` on the
left whenever its order is at most the order of `c`. -/
public theorem divide (ha : a ≠ 0) (hd : d ≠ 0) (h : a * b = c * d) (le : a.ord ≤ c.ord) :
    ∃ e, a * e = c := by
  have down (n : ℕ) : solutions a c (n + 1) ⊆ solutions a c n :=
    fun _ hf => ⟨hf.1, hf.2.1, fun w hw hn => hf.2.2 w hw (by omega)⟩
  have sol (n : ℕ) : (solutions a c n).Nonempty := by
    obtain ⟨e, he⟩ := approximate ha hd h le n
    refine ⟨e.coeff, e.support, e.parity, fun w hw hn => ?_⟩
    have eq := he w (by omega)
    rw [sub_coeff, sub_eq_zero, mul_coeff _ _ hw] at eq
    exact eq.symm
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    _ down sol (closed_solutions a c 0).isCompact (closed_solutions a c)
  have hs := Set.mem_iInter.mp hf
  refine ⟨⟨f, (hs 0).1, (hs 0).2.1⟩, ext_valid fun w hw => ?_⟩
  rw [mul_coeff _ _ hw]
  exact (hs (w.length + 1)).2.2 w hw (Nat.lt_succ_self _)

open scoped nonZeroDivisors

/-- The multiplicative monoid of nonzero binary series admits a faithful permutation action. -/
public theorem embeds : ∃ (G : Type) (_ : Group G) (f : Series⁰ →* G), Function.Injective f := by
  let v (x : Series⁰) := (x : Series).ord
  have hm (x y : Series⁰) : v (x * y) = v x + v y :=
    (order_product (nonZeroDivisors.coe_ne_zero x) (nonZeroDivisors.coe_ne_zero y)).2
  have hd (x y z t : Series⁰) (h : x * y = z * t) (hv : v x ≤ v z) : ∃ e, x * e = z := by
    obtain ⟨e, he⟩ := divide (nonZeroDivisors.coe_ne_zero x) (nonZeroDivisors.coe_ne_zero t)
      (b := (y : Series)) (c := (z : Series)) (congrArg Subtype.val h) hv
    have hn : e ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at he
      exact nonZeroDivisors.coe_ne_zero z he.symm
    exact ⟨⟨e, mem_nonZeroDivisors_of_ne_zero hn⟩, Subtype.ext he⟩
  have hu (x : Series⁰) : v x = 0 ↔ IsUnit x := by
    rw [isUnit_iff_exists_inv]
    constructor
    · intro hx
      exact hd x 1 1 x (by simp) (by omega)
    · rintro ⟨y, hy⟩
      have h1 := hm 1 1
      rw [one_mul] at h1
      have hxy := hm x y
      rw [hy] at hxy
      omega
  obtain ⟨f, hf⟩ := RigidMonoid.embeds v hm hu hd
  exact ⟨_, inferInstance, f, hf⟩

end WordSeries.Series
