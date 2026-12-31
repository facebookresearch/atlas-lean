/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficientsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# WEAK PARTITION with coefficients bounded by a fixed K belongs to NP

Fix a natural number `K`. A certificate for an instance with sizes `a₀, …, aₙ₋₁` is a list of
pairs `(pⱼ, qⱼ)` of natural numbers in binary. It stands for the coefficient vector with
`xⱼ = pⱼ - qⱼ` for `j < n`, where a missing pair counts as `(0, 0)`.

The verifier checks that every size is positive, that `pⱼ ≤ K` and `qⱼ ≤ K` for every `j < n`,
that `pⱼ ≠ qⱼ` for some `j < n`, and that `∑ⱼ pⱼ aⱼ = ∑ⱼ qⱼ aⱼ`, the sums being over `j < n`. The
certificate that `exists_check` builds from a solution takes for `pⱼ` and `qⱼ` the positive and the
negative part of `xⱼ`.

* `weakPartitionBoundedCoefficientsDec_mem_NP`: the problem belongs to NP for every natural
  number `K`.
* `weakPartitionBoundedCoefficients_mem_NP`: the problem belongs to NP for every positive
  integer `K`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficients

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.Partition (PartitionInstance)
open MetaMathlibExt.Complexity.NPComplete.WeakPartition (WellFormed)
open FrameLoop (polyDecodable_nat polyDecodable_prod polyDecodable_list)

/-! ### The verifier -/

-- The check of a certificate `z.2` against the sizes `z.1`, all in natural numbers.
private def check (K : ℕ) (z : PartitionInstance × List (ℕ × ℕ)) : Bool :=
  z.1.all (fun a => decide (0 < a)) &&
    (List.range z.1.length).all (fun j =>
      decide ((z.2.getD j (0, 0)).1 ≤ K) && decide ((z.2.getD j (0, 0)).2 ≤ K)) &&
    (List.range z.1.length).any (fun j =>
      !decide ((z.2.getD j (0, 0)).1 = (z.2.getD j (0, 0)).2)) &&
    decide (((List.range z.1.length).map fun j => (z.2.getD j (0, 0)).1 * z.1.getD j 0).sum =
      ((List.range z.1.length).map fun j => (z.2.getD j (0, 0)).2 * z.1.getD j 0).sum)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check (K : ℕ) : PolyRaw (check K) := by
  unfold check
  fun_prop

-- What the check accepts, with sums over the positions of the sizes.
private theorem check_iff {K : ℕ} {as : PartitionInstance} {b : List (ℕ × ℕ)} :
    check K (as, b) = true ↔ WellFormed as ∧
      (∀ j : Fin as.length, (b.getD j (0, 0)).1 ≤ K ∧ (b.getD j (0, 0)).2 ≤ K) ∧
      (∃ j : Fin as.length, (b.getD j (0, 0)).1 ≠ (b.getD j (0, 0)).2) ∧
      ∑ j : Fin as.length, (b.getD j (0, 0)).1 * as.get j =
        ∑ j : Fin as.length, (b.getD j (0, 0)).2 * as.get j := by
  have hs (f : ℕ → ℕ) : ((List.range as.length).map fun j => f j * as.getD j 0).sum =
      ∑ j : Fin as.length, f j * as.get j := by
    refine (Finset.sum_range fun j => f j * as.getD j 0).trans ?_
    exact Finset.sum_congr rfl fun j _ => by
      rw [List.getD_eq_getElem as 0 j.isLt, List.get_eq_getElem]
  simp only [check, hs fun j => (b.getD j (0, 0)).1, hs fun j => (b.getD j (0, 0)).2,
    Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Fin.forall_iff, Fin.exists_iff, WellFormed,
    and_assoc, exists_prop, ne_eq]

/-! ### Soundness and completeness -/

-- The vector of the differences `p - q` has the weighted sum `0` exactly when the weighted sums of
-- `p` and of `q` agree.
private theorem sum_sub_mul_eq_zero {n : ℕ} (p q a : Fin n → ℕ) :
    ∑ j, ((p j : ℤ) - q j) * (a j : ℤ) = 0 ↔ ∑ j, p j * a j = ∑ j, q j * a j := by
  simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  norm_cast

private theorem sound {K : ℕ} {as : PartitionInstance} {b : List (ℕ × ℕ)}
    (h : check K (as, b) = true) :
    WellFormed as ∧ WeakPartitionBoundedCoefficientsFeasible K as := by
  obtain ⟨hw, hK, ⟨j, hj⟩, hs⟩ := check_iff.1 h
  refine ⟨hw, fun j => ((b.getD j (0, 0)).1 : ℤ) - (b.getD j (0, 0)).2, fun h0 => hj ?_,
    fun j => ?_, (sum_sub_mul_eq_zero _ _ _).2 hs⟩
  · exact_mod_cast sub_eq_zero.1 (congrFun h0 j)
  · have := hK j
    dsimp only
    rw [abs_le]
    omega

-- If every size is positive and some nonzero coefficient vector with entries of absolute value at
-- most `K` has the weighted sum `0`, then the check accepts the list of the positive and negative
-- parts of its entries. The encoding of that list is at most `6 s + 3` times as long as that of the
-- sizes, where `s` is the number of binary digits of `K`.
private theorem exists_check {K : ℕ} {as : PartitionInstance} (hw : WellFormed as)
    (hf : WeakPartitionBoundedCoefficientsFeasible K as) :
    ∃ b, check K (as, b) = true ∧
      (bitEncode b).length ≤ (6 * K.size + 3) * (bitEncode as).length := by
  obtain ⟨x, hx, hK, hs⟩ := hf
  have hK (j) : (x j).toNat ≤ K ∧ (-x j).toNat ≤ K := by
    have := abs_le.1 (hK j)
    omega
  have hb (j : Fin as.length) : (List.ofFn fun j => ((x j).toNat, (-x j).toNat)).getD j (0, 0) =
      ((x j).toNat, (-x j).toNat) := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  refine ⟨List.ofFn fun j => ((x j).toNat, (-x j).toNat), check_iff.2 ⟨hw, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [hb] using hK
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    refine ⟨j, ?_⟩
    rw [hb]
    simp only [Pi.zero_apply] at hj
    omega
  · simp only [hb]
    refine (sum_sub_mul_eq_zero _ _ _).1 (hs ▸ Finset.sum_congr rfl fun j _ => ?_)
    rw [Int.toNat_sub_toNat_neg]
  · refine (PolyRaw.length_encode_list_le _ (3 * K.size + 1) fun e he => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 he
      have h₁ := Nat.size_le_size (hK j).1
      have h₂ := Nat.size_le_size (hK j).2
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    · rw [List.length_ofFn]
      nlinarith [PolyRaw.length_le_encode_list as]

/-! ### Membership in NP -/

/-- **WEAK PARTITION with coefficients bounded by $K$ is in NP for every natural number $K$.**
Let $K$ be a natural number, and consider the decision problem that accepts a bit string exactly
when it decodes, under the canonical bitstring encoding, to a list of natural numbers (the sizes)
$s_1, \dots, s_n$, all positive, for which some integer vector $x = (x_1, \dots, x_n) \ne 0$ with
$|x_i| \le K$ for every $i$ has $\sum_i x_i s_i = 0$. This problem belongs to NP: there are a
polynomial $p$ with natural-number coefficients and a polynomial-time computable verifier $R$ such
that the problem accepts a bit string $y$ exactly when $R(y, w)$ holds for some bit string $w$
whose length is at most $p$ evaluated at the length of $y$.

Source: derived here. -/
public theorem weakPartitionBoundedCoefficientsDec_mem_NP (K : ℕ) :
    weakPartitionBoundedCoefficientsDec K ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (polyCanonical_list hn) (polyDecodable_list dn)
    (polyCanonical_list (polyCanonical_prod hn hn)) (polyDecodable_list (polyDecodable_prod dn dn))
    (P := fun as => WellFormed as ∧ WeakPartitionBoundedCoefficientsFeasible K as)
    (fun x => ?_) (polyRaw_check K) (fun _ _ => sound)
    (Polynomial.C (6 * K.size + 3) * Polynomial.X) fun as h => ?_
  · unfold weakPartitionBoundedCoefficientsDec
    cases bitDecode (α := PartitionInstance) x <;> simp
  · simpa using exists_check h.1 h.2

-- The hypothesis `1 ≤ K` is not needed: `weakPartitionBoundedCoefficientsDec_mem_NP` proves the
-- membership for every natural number `K`.
set_option linter.unusedVariables false in
/-- **WEAK PARTITION with coefficients bounded by `K` belongs to NP for every fixed `K : ℕ`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time (extending NP
membership to `K = 0` is derived here). -/
public theorem weakPartitionBoundedCoefficients_mem_NP (K : ℕ) :
    weakPartitionBoundedCoefficientsDec K ∈ Cslib.Complexity.NP :=
  weakPartitionBoundedCoefficientsDec_mem_NP K

end MetaMathlibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficients
