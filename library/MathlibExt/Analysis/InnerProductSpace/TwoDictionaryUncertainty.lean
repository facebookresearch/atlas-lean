/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uncertainty for sparse representations in two dictionaries

Take two representations of the same nonzero signal in families of unit vectors. Pair the
signal with one atom in the first family. The diagonal term recovers its coefficient; the
other terms are controlled by the coherence of the first family. Pairing against the second
representation bounds the same quantity by the cross inner products. Sum only over nonzero
coefficients and repeat with the families exchanged.
-/

@[expose] public section

open Finset
open scoped _root_.InnerProductSpace NNReal

namespace MathlibExt.Analysis.InnerProductSpace.DictionaryUncertainty

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Mutual coherence of a finite labeled dictionary.** The largest absolute inner product
of atoms with distinct labels, taken to be zero when there are fewer than two labels.

Source: P. Kuppinger, G. Durisi and H. Bölcskei, *Uncertainty relations and sparse signal
recovery for pairs of general signal sets*, *IEEE Transactions on Information Theory* 58 (2012),
263–277, [DOI](https://doi.org/10.1109/TIT.2011.2167215), read in
[arXiv:1102.0522v1, Eq. (2), p. 5](https://arxiv.org/pdf/1102.0522v1#page=5). The paper uses
unit columns. Here the definition applies to arbitrary vectors without normalization, with the
empty-pair convention above. -/
noncomputable def dictionaryCoherence [Fintype I] (u : I → E) : ℝ := by
  classical
  exact (((univ : Finset I).offDiag.sup fun p ↦ ‖⟪u p.1, u p.2⟫_ℂ‖₊) : ℝ≥0).toReal

private lemma le_coherence [Fintype I] (u : I → E) {i j : I} (h : i ≠ j) :
    ‖⟪u i, u j⟫_ℂ‖ ≤ dictionaryCoherence u := by
  classical
  exact NNReal.coe_le_coe.mpr (le_sup (f := fun p : I × I ↦ ‖⟪u p.1, u p.2⟫_ℂ‖₊)
    (show (i, j) ∈ (univ : Finset I).offDiag by simp [h]))

private lemma coherence_nonneg [Fintype I] (u : I → E) : 0 ≤ dictionaryCoherence u :=
  NNReal.zero_le_coe

/-- **Upper bounds for mutual coherence.** A nonnegative scalar bounds the coherence exactly
when it bounds every off-diagonal inner-product magnitude.

Source: P. Kuppinger, G. Durisi and H. Bölcskei, *Uncertainty relations and sparse signal
recovery for pairs of general signal sets*, *IEEE Transactions on Information Theory* 58 (2012),
263–277, [DOI](https://doi.org/10.1109/TIT.2011.2167215), read in
[arXiv:1102.0522v1, Eq. (2), p. 5](https://arxiv.org/pdf/1102.0522v1#page=5). Equation (2)
supplies the maximum definition; this equivalence follows from that definition and is not a
separately stated theorem of the paper. -/
theorem dictionaryCoherence_le_iff [Fintype I] (u : I → E) {c : ℝ} (hc : 0 ≤ c) :
    dictionaryCoherence u ≤ c ↔ ∀ i j, i ≠ j → ‖⟪u i, u j⟫_ℂ‖ ≤ c := by
  classical
  refine ⟨fun h i j hij ↦ (le_coherence u hij).trans h, fun h ↦ ?_⟩
  let v : ℝ≥0 := (univ : Finset I).offDiag.sup fun p ↦ ‖⟪u p.1, u p.2⟫_ℂ‖₊
  change (v : ℝ) ≤ ((⟨c, hc⟩ : ℝ≥0) : ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro p hp
  exact NNReal.coe_le_coe.mp (h p.1 p.2 (mem_offDiag.mp hp).2.2)

-- The support restriction is done by the caller. The bound here only uses pairwise estimates.
private lemma one_sided [Fintype I] [Fintype J] (u : I → E) (v : J → E) (x : I → ℂ) (y : J → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) (a d : ℝ) (hd : 0 ≤ d)
    (huu : ∀ i j, i ≠ j → ‖⟪u i, u j⟫_ℂ‖ ≤ a) (huv : ∀ i j, ‖⟪u i, v j⟫_ℂ‖ ≤ d)
    (hs : ∑ i, x i • u i = ∑ j, y j • v j) :
    max 0 (1 - a * ((Fintype.card I : ℝ) - 1)) * (∑ i, ‖x i‖) ≤
      Fintype.card I * d * (∑ j, ‖y j‖) := by
  classical
  let X := ∑ i, ‖x i‖
  let Y := ∑ j, ‖y j‖
  have hx : 0 ≤ X := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hy : 0 ≤ Y := sum_nonneg fun _ _ ↦ norm_nonneg _
  have per (i : I) : ‖x i‖ ≤ d * Y + a * (X - ‖x i‖) := by
    have h := congrArg (fun z ↦ ⟪u i, z⟫_ℂ) hs
    simp only [inner_sum, inner_smul_right] at h
    let f := fun k ↦ x k * ⟪u i, u k⟫_ℂ
    have hself : f i = x i := by simp [f, inner_self_eq_norm_sq_to_K, hu]
    have he := sum_erase_add (s := univ) f (mem_univ i)
    rw [hself] at he
    change (∑ k, f k) = _ at h
    have hi : x i = (∑ j, y j * ⟪u i, v j⟫_ℂ) - ∑ k ∈ univ.erase i, f k := by
      rw [← h, ← he]; abel
    have hoff : ‖∑ k ∈ univ.erase i, f k‖ ≤ a * (X - ‖x i‖) := calc
      _ ≤ ∑ k ∈ univ.erase i, ‖f k‖ := norm_sum_le ..
      _ ≤ ∑ k ∈ univ.erase i, ‖x k‖ * a := by
        apply sum_le_sum; intro k hk
        rw [show ‖f k‖ = ‖x k‖ * ‖⟪u i, u k⟫_ℂ‖ from norm_mul ..]
        exact mul_le_mul_of_nonneg_left (huu i k (ne_of_mem_erase hk).symm) (norm_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, sum_erase_eq_sub (mem_univ i), mul_comm]
    have hcross : ‖∑ j, y j * ⟪u i, v j⟫_ℂ‖ ≤ d * Y := calc
      _ ≤ ∑ j, ‖y j * ⟪u i, v j⟫_ℂ‖ := norm_sum_le ..
      _ ≤ ∑ j, ‖y j‖ * d := by
        apply sum_le_sum; intro j _; rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (huv i j) (norm_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
    calc ‖x i‖ = _ := congrArg norm hi
         _ ≤ _ := norm_sub_le ..
         _ ≤ _ := add_le_add hcross hoff
  have all := sum_le_sum (s := univ) fun i _ ↦ per i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul] at all
  change X ≤ _ + a * (_ - X) at all
  rw [max_mul_of_nonneg _ _ hx, zero_mul]
  apply max_le
  · positivity
  · linarith only [all, show (Fintype.card I : ℝ) * (d * Y) + a * (Fintype.card I * X - X) - X =
      Fintype.card I * d * Y - (1 - a * ((Fintype.card I : ℝ) - 1)) * X by ring]

private lemma restrict_sum [Fintype I] (u : I → E) (x : I → ℂ) :
    (∑ i : (Function.support x).toFinite.toFinset, x i.val • u i.val) = ∑ i, x i • u i := by
  classical
  rw [Finset.sum_coe_sort ((Function.support x).toFinite.toFinset) (fun i ↦ x i • u i)]
  apply sum_subset (subset_univ _)
  intro i _ hi
  have hz : x i = 0 := by simpa [Function.mem_support] using hi
  simp [hz]

private lemma coeff_pos [Fintype I] (u : I → E) (x : I → ℂ) (hn : ∑ i, x i • u i ≠ 0) :
    0 < ∑ i, ‖x i‖ := by
  by_contra! h
  apply hn; apply sum_eq_zero; intro i _
  have hi := single_le_sum (fun j _ ↦ norm_nonneg (x j)) (mem_univ i)
  have hz : x i = 0 := norm_eq_zero.mp (le_antisymm (hi.trans h) (norm_nonneg _))
  simp [hz]

/-- **Two-dictionary uncertainty bound using only cross inner products.**
Suppose a nonzero signal has coefficient supports of sizes $s,t$ in two unit-norm dictionaries
of coherences $a,b$. If every cross inner product has modulus at most $c\ge0$, then
$[1-a(s-1)]_+[1-b(t-1)]_+\le c^2st$, where $[z]_+=\max(0,z)$.

Source: derived here from the estimates in P. Kuppinger, G. Durisi and H. Bölcskei,
*Uncertainty relations and sparse signal recovery for pairs of general signal sets*, IEEE
Transactions on Information Theory 58 (2012), 263–277 (https://doi.org/10.1109/TIT.2011.2167215),
read in arXiv:1102.0522v1, Appendix A, (23)–(31), pp. 17–18
(https://arxiv.org/pdf/1102.0522v1#page=17). Their lemma uses the coherence of the concatenated
dictionary; only cross pairs are needed in (27). The source works in $\mathbb C^M$, assumes a
spanning concatenation, orders $a\le b$ without loss of generality and takes $d>0$ (p. 6).
Here the families are finite in any complex inner-product space. We treat only nonzero signals;
(8) also covers some zero-signal cases. The division-free source bound is (31), p. 18. -/
theorem two_dictionary_uncertainty_of_cross_bound [Fintype I] [Fintype J]
    (u : I → E) (v : J → E) (x : I → ℂ) (y : J → ℂ) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1)
    {d : ℝ} (hd : 0 ≤ d) (huv : ∀ i j, ‖⟪u i, v j⟫_ℂ‖ ≤ d)
    (hs : ∑ i, x i • u i = ∑ j, y j • v j) (hn : ∑ i, x i • u i ≠ 0) :
    let s := ((Function.support x).ncard : ℝ)
    let t := ((Function.support y).ncard : ℝ)
    max 0 (1 - dictionaryCoherence u * (s - 1)) * max 0 (1 - dictionaryCoherence v * (t - 1)) ≤
      d ^ 2 * s * t := by
  classical
  let A (i : (Function.support x).toFinite.toFinset) := u i.val
  let B (j : (Function.support y).toFinite.toFinset) := v j.val
  let p (i : (Function.support x).toFinite.toFinset) := x i.val
  let q (j : (Function.support y).toFinite.toFinset) := y j.val
  have he : ∑ i, p i • A i = ∑ j, q j • B j :=
    (restrict_sum u x).trans (hs.trans (restrict_sum v y).symm)
  have hp : 0 < ∑ i, ‖p i‖ := coeff_pos A p (fun h ↦ hn ((restrict_sum u x).symm.trans h))
  have hq : 0 < ∑ j, ‖q j‖ :=
    coeff_pos B q (fun h ↦ hn ((restrict_sum u x).symm.trans (he.trans h)))
  have hA : ∀ i j, i ≠ j → ‖⟪A i, A j⟫_ℂ‖ ≤ dictionaryCoherence u :=
    fun _ _ h ↦ le_coherence u (fun eq ↦ h (Subtype.ext eq))
  have hB : ∀ i j, i ≠ j → ‖⟪B i, B j⟫_ℂ‖ ≤ dictionaryCoherence v :=
    fun _ _ h ↦ le_coherence v (fun eq ↦ h (Subtype.ext eq))
  have hAB := one_sided A B p q (fun i ↦ hu i.val) (dictionaryCoherence u) d hd hA
    (fun i j ↦ huv i.val j.val) he
  have hBA := one_sided B A q p (fun j ↦ hv j.val) (dictionaryCoherence v) d hd hB
    (fun j i ↦ by rw [norm_inner_symm]; exact huv i.val j.val) he.symm
  have hmul := mul_le_mul hAB hBA (mul_nonneg (le_max_left ..) hq.le) (by positivity)
  dsimp only
  apply le_of_mul_le_mul_right _ (mul_pos hp hq)
  simp only [Fintype.card_coe] at hmul
  rw [Set.ncard_eq_toFinset_card (Function.support x),
    Set.ncard_eq_toFinset_card (Function.support y)]
  convert hmul using 1 <;> ring

/-- **Uncertainty relation for two general dictionaries.**
Suppose two finite dictionaries of unit vectors represent the same nonzero signal. Let $s,t$
count their nonzero coefficients, $a,b$ be the individual coherences, and $d$ be the coherence
of the concatenation over all distinct column labels. Then $d^2st\ge[1-a(s-1)]_+[1-b(t-1)]_+$,
where $[w]_+=\max(0,w)$.

Source: stated in P. Kuppinger, G. Durisi and H. Bölcskei, *Uncertainty relations and sparse
signal recovery for pairs of general signal sets*, IEEE Transactions on Information Theory 58
(2012), 263–277 (https://doi.org/10.1109/TIT.2011.2167215), read in arXiv:1102.0522v1, Lemma 1,
(8), p. 7 (https://arxiv.org/pdf/1102.0522v1#page=7). Equation (2) defines coherence; (23)
counts nonzero coefficients. For the division-free form see (31), p. 18. The source works in
$\mathbb C^M$ with a spanning concatenation, $a\le b$ without loss of generality and $d>0$
(p. 6). Here the families are finite in any complex inner-product space, without those
assumptions. Lemma 1 also treats zero-signal cases not claimed here. -/
theorem two_dictionary_uncertainty [Fintype I] [Fintype J] (u : I → E) (v : J → E)
    (x : I → ℂ) (y : J → ℂ) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1)
    (hs : ∑ i, x i • u i = ∑ j, y j • v j) (hn : ∑ i, x i • u i ≠ 0) :
    let s := ((Function.support x).ncard : ℝ)
    let t := ((Function.support y).ncard : ℝ)
    max 0 (1 - dictionaryCoherence u * (s - 1)) * max 0 (1 - dictionaryCoherence v * (t - 1)) ≤
      dictionaryCoherence (Sum.elim u v) ^ 2 * s * t := by
  apply two_dictionary_uncertainty_of_cross_bound u v x y hu hv (coherence_nonneg _) _ hs hn
  intro i j
  exact le_coherence (Sum.elim u v) (i := Sum.inl i) (j := Sum.inr j) (by simp)

end MathlibExt.Analysis.InnerProductSpace.DictionaryUncertainty
