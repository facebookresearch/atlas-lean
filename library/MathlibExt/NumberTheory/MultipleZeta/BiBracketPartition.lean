/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceCircOneEqSpanBracketOkounkovBz
import MathlibExt.NumberTheory.MultipleZeta.StanleyPartitions
import MathlibExt.RingTheory.MvPowerSeries.ExponentialDerivative

/-!
# Partition relation for bi-brackets

At each fixed power of $q$, the generating function is a finite sum indexed by partitions
in Stanley coordinates. The substitution acts on the exponent of each summand by transposing
the partition. Taking coefficients in $q$ commutes with this substitution because its linear
forms have rational coefficients.
-/

open Finset
open scoped PowerSeries

namespace MetaMathlibExt

/-- **Generating series of bi-brackets.** For $r \in \mathbb{N}$, the generating series of the
bi-brackets of depth $r$ is the formal power series in the variables $X_1, \dots, X_r$,
$Y_1, \dots, Y_r$ with coefficients in $\mathbb{Q}[[q]]$
$$
g(X_1, \dots, X_r; Y_1, \dots, Y_r) =
\sum_{k_1, \dots, k_r \ge 1} \, \sum_{d_1, \dots, d_r \ge 1}
g(k_1, \dots, k_r; d_1 - 1, \dots, d_r - 1) \prod_{j=1}^{r} X_j^{k_j - 1} Y_j^{d_j - 1},
$$
where $g(k_1, \dots, k_r; d_1, \dots, d_r)$ is the bi-bracket. Equivalently, the coefficient of
$\prod_{j=1}^{r} X_j^{a_j} Y_j^{b_j}$ is $g(a_1 + 1, \dots, a_r + 1; b_1, \dots, b_r)$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 11 (definition of the generating series). -/
@[expose] public noncomputable def biBracketGen (r : ℕ) : MvPowerSeries (Fin r ⊕ Fin r) ℚ⟦X⟧ :=
  fun e => biBracket (List.ofFn fun j => (e (Sum.inl j) + 1, e (Sum.inr j)))

namespace BiBracket

noncomputable section

private abbrev Parts (r : ℕ) := (Fin r → ℕ) × (Fin r → ℕ)

-- The upper bound is needed for the recursive call in `biBracketPartial`.
private def below (r N M : ℕ) : Finset (Parts r) :=
  (stanleyPartitions r N).filter fun p => ∀ j, p.1 j < M

private lemma mem_below {r N M : ℕ} {p : Parts r} :
    p ∈ below r N M ↔ StrictAnti p.1 ∧ (∀ j, p.1 j ∈ Ioo 0 M) ∧ (∀ j, 0 < p.2 j) ∧
      ∑ j, p.1 j * p.2 j = N := by
  simp only [below, mem_filter, mem_stanleyPartitions, mem_Ioo, StrictAnti, forall_and]
  tauto

-- Peel off the largest part m and its whole contribution t to the weight. Its
-- multiplicity is t / m, and the remaining partition has parts strictly below m.
private lemma sum_below_succ (r N M : ℕ) (f : Parts (r + 1) → ℚ) :
    ∑ p ∈ below (r + 1) N M, f p =
      ∑ m ∈ Ioo 0 M, ∑ t ∈ antidiagonal N with 0 < t.1 ∧ m ∣ t.1,
        ∑ p ∈ below r t.2 m, f (Fin.cons m p.1, Fin.cons (t.1 / m) p.2) := by
  let splits (m : ℕ) := (antidiagonal N).filter fun t => 0 < t.1 ∧ m ∣ t.1
  let join (m : ℕ) (t : ℕ × ℕ) (p : Parts r) : Parts (r + 1) :=
    (Fin.cons m p.1, Fin.cons (t.1 / m) p.2)
  change _ = ∑ m ∈ Ioo 0 M, ∑ t ∈ splits m, ∑ p ∈ below r t.2 m, f (join m t p)
  simp_rw [sum_sigma' (σ := fun _ : ℕ × ℕ => Parts r)]
  rw [sum_sigma' (σ := fun _ : ℕ => Σ _ : ℕ × ℕ, Parts r)]
  symm
  refine sum_nbij' (fun x => join x.1 x.2.1 x.2.2)
    (fun p => ⟨p.1 0, ⟨(p.1 0 * p.2 0, ∑ j : Fin r, p.1 j.succ * p.2 j.succ),
      (Fin.tail p.1, Fin.tail p.2)⟩⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨m, ⟨⟨t, k⟩, p⟩⟩ hx
    simp only [mem_sigma, splits, mem_filter, mem_antidiagonal, mem_below, mem_Ioo] at hx
    obtain ⟨hm, ⟨htk, ht, hd⟩, hs, hb, hn, hw⟩ := hx
    rw [mem_below]
    simp only [join, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, mem_Ioo,
      Fin.sum_univ_succ, Nat.mul_div_cancel' hd, hw]
    refine ⟨?_, ⟨hm, fun j => ⟨(hb j).1, (hb j).2.trans hm.2⟩⟩,
      ⟨Nat.pos_of_dvd_of_pos ?_ ht, hn⟩, htk⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_lt_succ_iff, Fin.succ_pos,
          not_lt_zero, false_implies, true_implies, lt_self_iff_false]
      · exact (hb _).2
      · exact fun h => hs h
    · exact ⟨m, (by rw [mul_comm, Nat.mul_div_cancel' hd])⟩
  · intro p hp
    obtain ⟨hs, hb, hn, hw⟩ := mem_below.mp hp
    rw [Fin.sum_univ_succ] at hw
    refine mem_sigma.mpr ⟨hb 0, mem_sigma.mpr ⟨mem_filter.mpr
      ⟨mem_antidiagonal.mpr hw, Nat.mul_pos (mem_Ioo.mp (hb 0)).1 (hn 0), dvd_mul_right _ _⟩,
      mem_below.mpr ⟨fun i j h => hs (Fin.succ_lt_succ_iff.mpr h), fun j =>
        mem_Ioo.mpr ⟨(mem_Ioo.mp (hb j.succ)).1, hs (Fin.succ_pos j)⟩, fun j => hn j.succ,
        rfl⟩⟩⟩
  · rintro ⟨m, ⟨⟨t, k⟩, p⟩⟩ hx
    simp only [mem_sigma, splits, mem_filter, mem_below] at hx
    simp [join, Nat.mul_div_cancel' hx.2.1.2.2, hx.2.2.2.2.2]
  · intro p hp
    have hm := (mem_Ioo.mp ((mem_below.mp hp).2.1 0)).1
    simp [join, Nat.mul_div_cancel_left _ hm]

private def weight (x a : ℕ) : ℚ := (x : ℚ) ^ a / a.factorial

private lemma partial_coeff (r : ℕ) (a b : Fin r → ℕ) (N M : ℕ) :
    PowerSeries.coeff N (biBracketPartial (List.ofFn fun i => (a i + 1, b i)) M) =
      ∑ p ∈ below r N M, ∏ i, weight (p.2 i) (a i) * weight (p.1 i) (b i) := by
  induction r generalizing N M with
  | zero =>
    by_cases h : N = 0
    · have he : below 0 N M = {default} := by
        ext p
        simp [mem_below, h, StrictAnti, Subsingleton.elim p (default : Parts 0)]
      rw [he]
      simp [biBracketPartial, h]
    · have he : below 0 N M = ∅ := by
        ext p
        simp [mem_below, Ne.symm h]
      rw [he]
      simp [biBracketPartial, h]
  | succ r ih =>
    rw [List.ofFn_succ, biBracketPartial, map_sum, sum_below_succ]
    refine sum_congr rfl fun m _ => ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul, mul_sum, sum_filter]
    refine sum_congr rfl fun t _ => ?_
    rw [eulerianQSeries, PowerSeries.coeff_mk]
    split_ifs with h
    · rw [ih (fun i => a i.succ) (fun i => b i.succ), mul_sum, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Nat.add_sub_cancel, weight]
      ring
    · simp

open MvPowerSeries

variable {σ : Type}

-- The formal differential equation in each variable determines all the coefficients.
private lemma exp_coeff [Fintype σ] (c : σ → ℕ) (e : σ →₀ ℕ) :
    coeff e (expOfConstantCoeffZero (∑ i, (c i : ℚ) • (X i : MvPowerSeries σ ℚ))
      (by simp)) = ∏ i, weight (c i) (e i) := by
  classical
  have hd (i : σ) : pderiv i (∑ j, (c j : ℚ) • (X j : MvPowerSeries σ ℚ)) =
      C (c i : ℚ) := by
    rw [map_sum, sum_eq_single_of_mem i (mem_univ i)]
    · simp [Algebra.smul_def]
    · intro j _ h
      rw [map_rat_smul, pderiv_X_of_ne h, smul_zero]
  induction e using Finsupp.induction₂ with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, weight]
  | add_single i n d _ hnz ih =>
    clear hnz
    induction n with
    | zero => simpa using ih
    | succ n hn =>
      rw [Finsupp.single_add, ← add_assoc]
      generalize d + Finsupp.single i n = a at hn ⊢
      apply mul_right_cancel₀ (show (a i : ℚ) + 1 ≠ 0 by positivity)
      rw [← coeff_pderiv, pderiv_expOfConstantCoeffZero, hd, coeff_C_mul, hn,
        ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i)]
      have he : (∏ j ∈ univ.erase i, weight (c j) ((a + Finsupp.single i 1 : σ →₀ ℕ) j)) =
          ∏ j ∈ univ.erase i, weight (c j) (a j) := by
        refine prod_congr rfl fun j hj => ?_
        simp [Finsupp.single_eq_of_ne (mem_erase.mp hj).1]
      rw [he, Finsupp.add_apply, Finsupp.single_eq_same, mul_right_comm, ← mul_assoc]
      congr 1
      simp only [weight, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp

private def slice (N : ℕ) (F : MvPowerSeries σ ℚ⟦X⟧) : MvPowerSeries σ ℚ :=
  fun e => PowerSeries.coeff N (coeff e F)

-- Substitution by rational series involves only finite sums and multiplication by
-- constants in ℚ[[q]], so extracting a coefficient in q is legitimate here.
private lemma slice_subst (N : ℕ) (F : MvPowerSeries σ ℚ⟦X⟧)
    {s : σ → MvPowerSeries σ ℚ} (hs : HasSubst s) :
    slice N (subst (fun i => MvPowerSeries.map PowerSeries.C (s i)) F) =
      subst s (slice N F) := by
  ext e
  change PowerSeries.coeff N (coeff e
    (subst (fun i => MvPowerSeries.map PowerSeries.C (s i)) F)) = _
  rw [coeff_subst (hs.map PowerSeries.C), coeff_subst hs]
  have h := AddMonoidHom.map_finsum (PowerSeries.coeff N (R := ℚ)).toAddMonoidHom
    (coeff_subst_finite (hs.map PowerSeries.C) F e)
  refine h.trans (finsum_congr fun d => ?_)
  have hmap := map_finsuppProd (MvPowerSeries.map (PowerSeries.C (R := ℚ))) d
    (fun i n => (s i) ^ n)
  simp only [map_pow] at hmap
  rw [← hmap, coeff_map, smul_eq_mul, smul_eq_mul]
  exact PowerSeries.coeff_mul_C _ _ _

variable {r : ℕ}

private def rate (p : Parts r) : Fin r ⊕ Fin r → ℕ := Sum.elim p.2 p.1

private def exponent (p : Parts r) : MvPowerSeries (Fin r ⊕ Fin r) ℚ :=
  ∑ i, (rate p i : ℚ) • X i

private def term (p : Parts r) : MvPowerSeries (Fin r ⊕ Fin r) ℚ :=
  expOfConstantCoeffZero (exponent p) (by simp [exponent])

private lemma slice_gen (r N : ℕ) :
    slice N (biBracketGen r) = ∑ p ∈ stanleyPartitions r N, term p := by
  have he : below r N (N + 1) = stanleyPartitions r N := by
    apply filter_true_of_mem
    intro p hp j
    exact Nat.lt_succ_of_le (mem_Icc.mp (Fintype.mem_piFinset.mp
      (mem_product.mp (mem_filter.mp hp).1).1 j)).2
  ext e
  change PowerSeries.coeff N (biBracket (List.ofFn fun j : Fin r =>
    (e (Sum.inl j) + 1, e (Sum.inr j)))) = _
  rw [biBracket, PowerSeries.coeff_mk, partial_coeff r (fun i => e (Sum.inl i))
    (fun i => e (Sum.inr i)), he, map_sum]
  refine sum_congr rfl fun p _ => ?_
  unfold term exponent
  rw [exp_coeff, Fintype.prod_sum_type, prod_mul_distrib]
  rfl

private def changeVars (R : Type) [CommRing R] (r : ℕ) :
    Fin r ⊕ Fin r → MvPowerSeries (Fin r ⊕ Fin r) R :=
  Sum.elim (fun i => ∑ j : Fin r with j.val < r - i.val, X (Sum.inr j))
    (fun i => X (Sum.inl i.rev) - ∑ j : Fin r with j.val = r - i.val, X (Sum.inl j))

private lemma admissible (r : ℕ) : HasSubst (changeVars ℚ r) := by
  apply hasSubst_of_constantCoeff_zero
  rintro (i | i) <;> simp [changeVars]

-- The matrix of reversed prefix sums is symmetric. The same holds for reversed
-- differences, with the last missing part treated as zero.
private lemma prefix_sum {A : Type} [AddCommGroup A] [Module ℚ A] (p : Parts r)
    (y : Fin r → A) :
    ∑ i, (p.2 i : ℚ) • (∑ j : Fin r with j.val < r - i.val, y j) =
      ∑ j, ((stanleyTranspose p).1 j : ℚ) • y j := by
  simp_rw [smul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [stanleyTranspose, Nat.cast_sum, sum_smul, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i.val + j.val < r
  · simp [h, show j.val < r - i.val by omega]
  · simp [h, show ¬j.val < r - i.val by omega]

private lemma gap_sum {A : Type} [AddCommGroup A] [Module ℚ A] (p : Parts r)
    (hm : StrictAnti p.1) (x : Fin r → A) :
    ∑ i, (p.1 i : ℚ) • (x i.rev - ∑ j : Fin r with j.val = r - i.val, x j) =
      ∑ j, ((stanleyTranspose p).2 j : ℚ) • x j := by
  simp_rw [smul_sub, smul_sum, sum_filter]
  rw [sum_sub_distrib, sum_comm (f := fun i j : Fin r =>
    if j.val = r - i.val then (p.1 i : ℚ) • x j else 0),
    ← Equiv.sum_comp Fin.revPerm (fun i => (p.1 i : ℚ) • x i.rev), ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [show Fin.revPerm j = j.rev from rfl, Fin.rev_rev, stanleyTranspose]
  by_cases h : j.rev.val + 1 < r
  · let k : Fin r := ⟨j.rev.val + 1, h⟩
    have hk : j.val = r - k.val := by simp only [k, Fin.val_rev]; omega
    have hl : p.1 k < p.1 j.rev := hm (show j.rev < k from Nat.lt_succ_self _)
    rw [dite_eq_left h, sum_eq_single_of_mem k (mem_univ k), ite_eq_left hk,
      Nat.cast_sub hl.le, sub_smul]
    intro i _ hi
    apply ite_eq_right
    exact fun he => hi (Fin.ext (by omega))
  · rw [dite_eq_right h, Nat.sub_zero, sum_eq_zero, sub_zero]
    intro i _
    apply ite_eq_right
    simp only [Fin.val_rev] at h
    omega

private lemma subst_exponent (p : Parts r) (hm : StrictAnti p.1) :
    subst (changeVars ℚ r) (exponent p) = exponent (stanleyTranspose p) := by
  rw [← coe_substAlgHom (admissible r), exponent, map_sum, exponent]
  simp only [map_smul, substAlgHom_X, Fintype.sum_sum_type, rate, Sum.elim_inl,
    Sum.elim_inr, changeVars]
  rw [prefix_sum p (fun j => X (Sum.inr j)), gap_sum p hm (fun j => X (Sum.inl j)), add_comm]

private lemma subst_term (p : Parts r) (hm : StrictAnti p.1) :
    subst (changeVars ℚ r) (term p) = term (stanleyTranspose p) := by
  have ha := hasSubst_of_constantCoeff_zero (a := fun _ : Unit => exponent p)
    (by simp [exponent])
  simp only [term, expOfConstantCoeffZero, substAlgHom_apply]
  rw [subst_comp_subst_apply ha (admissible r)]
  simp_rw [subst_exponent p hm]

private lemma invariant (r N : ℕ) :
    slice N (biBracketGen r) = subst (changeVars ℚ r) (slice N (biBracketGen r)) := by
  rw [slice_gen, ← coe_substAlgHom (admissible r), map_sum]
  ext e
  rw [map_sum, map_sum, sum_stanleyPartitions_comp_stanleyTranspose r N
    (fun p => coeff e (term p))]
  refine sum_congr rfl fun p hp => ?_
  rw [substAlgHom_apply, subst_term p (mem_stanleyPartitions.mp hp).1]

end

end BiBracket

open BiBracket in
/-- **Partition relation for bi-brackets.** For every natural number $r$, the generating series
$g(X_1, \dots, X_r; Y_1, \dots, Y_r)$ of bi-brackets of depth $r$ satisfies
$$g(X_1, \dots, X_r; Y_1, \dots, Y_r) = g(Y_1 + \dots + Y_r, \dots, Y_1 + Y_2, Y_1;
X_r, X_{r-1} - X_r, \dots, X_1 - X_2),$$
where the right side substitutes linear forms into $g$ simultaneously: for $1 \le i \le r$, the
variable $X_i$ is replaced by $Y_1 + \dots + Y_{r+1-i}$ and the variable $Y_i$ by
$X_{r+1-i} - X_{r+2-i}$, with $X_{r+1} := 0$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 12 (partition relation, after Bachmann) (`integers-2024-A6-thm-12`). -/
public theorem biBracketGen_partition_relation (r : ℕ) :
    biBracketGen r = MvPowerSeries.subst
      (Sum.elim
        (fun i : Fin r => ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < r - i.val),
          MvPowerSeries.X (Sum.inr j))
        (fun i : Fin r => MvPowerSeries.X (Sum.inl i.rev) -
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val = r - i.val),
            MvPowerSeries.X (Sum.inl j)))
      (biBracketGen r) := by
  have hs : changeVars ℚ⟦X⟧ r = fun i => MvPowerSeries.map PowerSeries.C (changeVars ℚ r i) := by
    funext i
    cases i <;> simp [changeVars]
  change biBracketGen r = MvPowerSeries.subst (changeVars ℚ⟦X⟧ r) (biBracketGen r)
  rw [hs]
  ext e N
  exact congrArg (MvPowerSeries.coeff e) ((invariant r N).trans
    (slice_subst N (biBracketGen r) (admissible r)).symm)

end MetaMathlibExt
