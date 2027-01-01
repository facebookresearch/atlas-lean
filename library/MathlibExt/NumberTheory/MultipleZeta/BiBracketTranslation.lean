/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.NumberTheory.MultipleZeta.BiBracketPartition
public import MathlibExt.NumberTheory.MultipleZeta.OOZDuality
public import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceCircOneEqSpanBracketOkounkovBz
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.PowerSeries.Log
import MathlibExt.NumberTheory.MultipleZeta.StanleyPartitions
import MathlibExt.RingTheory.MvPowerSeries.Exponential

/-!
# Translation between bi-brackets and Schlesinger–Zudilin qMZVs

At fixed q-degree, split a partition into its largest part and the remaining
partition to compute the bi-bracket coefficients. For the SZ coefficients use
`coeff_szQMZV_szBlockIndex_eq_sum_choose`. After the exponential substitution,
the successive drops in part size telescope against the prefix sums. Substituting
logarithmic differences gives the converse. Brindle states the formulas for
positive depth; the empty products give the depth-zero extension here.

## References

* [Benjamin Brindle, *A Unified Approach to qMZVs*
  (Theorems 4, 11 and 13, pp. 9, 16–17)][brindle2024qmzvs].
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

/-- **Coefficients of the bi-bracket generating series.** For $r \in \mathbb{N}$ and exponents
$a_1, \dots, a_r, b_1, \dots, b_r \ge 0$, the coefficient of $\prod_{j=1}^{r} X_j^{a_j} Y_j^{b_j}$
in the generating series $g(X_1, \dots, X_r; Y_1, \dots, Y_r)$ of bi-brackets of depth $r$ is
the bi-bracket $g(a_1 + 1, \dots, a_r + 1; b_1, \dots, b_r)$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 11. -/
public theorem coeff_biBracketGen (r : ℕ) (e : Fin r ⊕ Fin r →₀ ℕ) :
    MvPowerSeries.coeff e (biBracketGen r) =
      biBracket (List.ofFn fun j => (e (Sum.inl j) + 1, e (Sum.inr j))) :=
  rfl

/-- **Generating series of Schlesinger–Zudilin qMZVs.** For a natural number $r$, the
generating series of SZ-qMZVs of depth $r$ is the formal power series in the $2r$ variables
$X_1, \dots, X_r, Y_1, \dots, Y_r$ with coefficients in $\mathbb{Q}[[q]]$
$$
s(X_1, \dots, X_r; Y_1, \dots, Y_r) = \sum_{k_1, \dots, k_r \ge 1} \sum_{d_1, \dots, d_r \ge 0}
\zeta_q^{\mathrm{SZ}}(k_1, \{0\}^{d_1}, \dots, k_r, \{0\}^{d_r})
\prod_{j=1}^{r} X_j^{k_j - 1} Y_j^{d_j},
$$
where $\{0\}^{d}$ stands for $d$ consecutive zeros.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 4 (definition of the generating series). -/
public noncomputable def szGen (r : ℕ) : MvPowerSeries (Fin r ⊕ Fin r) ℚ⟦X⟧ :=
  fun e => szQMZV (szBlockIndex (List.ofFn fun j => (e (Sum.inl j) + 1, e (Sum.inr j) + 1)))

/-- **Coefficients of the SZ generating series.** For $r \in \mathbb{N}$ and exponents
$a_1, \dots, a_r, b_1, \dots, b_r \ge 0$, the coefficient of $\prod_{j=1}^{r} X_j^{a_j} Y_j^{b_j}$
in the generating series $s(X_1, \dots, X_r; Y_1, \dots, Y_r)$ of Schlesinger–Zudilin
$q$-multiple zeta values of depth $r$ is
$\zeta_q^{\mathrm{SZ}}(a_1 + 1, \{0\}^{b_1}, \dots, a_r + 1, \{0\}^{b_r})$, where $\{0\}^b$
stands for $b$ consecutive zeros.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 4. -/
public theorem coeff_szGen (r : ℕ) (e : Fin r ⊕ Fin r →₀ ℕ) :
    MvPowerSeries.coeff e (szGen r) =
      szQMZV (szBlockIndex (List.ofFn fun j => (e (Sum.inl j) + 1, e (Sum.inr j) + 1))) :=
  rfl

/-- **The logarithm series $\ln(1 + T)$.** The formal power series $\ln(1 + T)$ over
$\mathbb{Q}$ is $\sum_{n \ge 1} (-1)^{n+1} T^n / n$; its constant term is $0$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 13 (ii) (the substitution `Xⱼ ↦ ln(Xⱼ + 1)`). -/
public noncomputable def logOneAddSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (-1) ^ (n + 1) / n

/-- **Low-order coefficients of the logarithm series.** The power series
$\ln(1 + T) = \sum_{n \ge 1} (-1)^{n+1} T^n / n$ over $\mathbb{Q}$ has constant coefficient $0$
and coefficient $1$ at $T$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 13 (ii). -/
public theorem coeff_logOneAddSeries_zero_one :
    coeff 0 logOneAddSeries = 0 ∧ coeff 1 logOneAddSeries = 1 := by
  simp [logOneAddSeries]

end

namespace BiBracketTranslation

open Finset

noncomputable section

-- Split off the largest part m and its contribution a to the weight. This is
-- precisely the convolution of the first Eulerian series with the remaining ones.
private lemma sum_cutoff_succ {r : ℕ} (M N : ℕ) (F : (Fin (r + 1) → ℕ) → (Fin (r + 1) → ℕ) → ℚ) :
    (∑ p ∈ stanleyPartitions (r + 1) N with ∀ j, p.1 j < M, F p.1 p.2) =
      ∑ m ∈ Ioo 0 M, ∑ ab ∈ antidiagonal N with 0 < ab.1 ∧ m ∣ ab.1,
        ∑ p ∈ stanleyPartitions r ab.2 with ∀ j, p.1 j < m,
          F (Fin.cons m p.1) (Fin.cons (ab.1 / m) p.2) := by
  classical
  simp_rw [sum_sigma']
  refine sum_bij'
    (fun p _ => ⟨p.1 0, ⟨(p.1 0 * p.2 0, ∑ j : Fin r, p.1 j.succ * p.2 j.succ),
      (Fin.tail p.1, Fin.tail p.2)⟩⟩)
    (fun ⟨m, ⟨⟨a, _⟩, ⟨u, v⟩⟩⟩ _ => (Fin.cons m u, Fin.cons (a / m) v)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, n⟩ hp
    obtain ⟨hp, hM⟩ := mem_filter.mp hp
    obtain ⟨hs, hm, hn, hw⟩ := mem_stanleyPartitions.mp hp
    rw [Fin.sum_univ_succ] at hw
    exact mem_sigma.mpr ⟨mem_Ioo.mpr ⟨hm 0, hM 0⟩, mem_sigma.mpr
      ⟨mem_filter.mpr ⟨mem_antidiagonal.mpr hw, Nat.mul_pos (hm 0) (hn 0), dvd_mul_right _ _⟩,
        mem_filter.mpr ⟨mem_stanleyPartitions.mpr
          ⟨fun i j h => hs i.succ j.succ (Fin.succ_lt_succ_iff.mpr h),
            fun i => hm i.succ, fun i => hn i.succ, rfl⟩, fun i => hs 0 i.succ i.succ_pos⟩⟩⟩
  · rintro ⟨m, ⟨⟨a, b⟩, ⟨u, v⟩⟩⟩ hx
    simp only [mem_sigma, mem_filter, mem_antidiagonal, mem_Ioo, mem_stanleyPartitions] at hx
    obtain ⟨⟨hm, hmM⟩, ⟨hab, ha, hd⟩, ⟨hs, hu, hv, hw⟩, hl⟩ := hx
    simp only [mem_filter, mem_stanleyPartitions, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.sum_univ_succ, Nat.mul_div_cancel' hd, hw, hab]
    have hpos : 0 < a / m := Nat.div_pos (Nat.le_of_dvd ha hd) hm
    simpa [Fin.succ_pos, hm, hu, hpos, hv, hl, hmM, fun i => (hl i).trans hmM] using hs
  · intro p hp
    have hm := (mem_stanleyPartitions.mp (mem_filter.mp hp).1).2.1 0
    simp [Nat.mul_div_cancel_left _ hm, Fin.cons_self_tail]
  · rintro ⟨m, ⟨⟨a, b⟩, ⟨u, v⟩⟩⟩ hx
    simp only [mem_sigma, mem_filter, mem_stanleyPartitions] at hx
    obtain ⟨-, ⟨-, -, hd⟩, ⟨-, -, -, hw⟩, -⟩ := hx
    simp [Nat.mul_div_cancel' hd, hw]
  · intro p hp
    have hm := (mem_stanleyPartitions.mp (mem_filter.mp hp).1).2.1 0
    simp [Nat.mul_div_cancel_left _ hm, Fin.cons_self_tail]

private lemma coeff_partial {r : ℕ} (k d : Fin r → ℕ) (M N : ℕ) :
    coeff N (biBracketPartial (List.ofFn fun j => (k j + 1, d j)) M) =
      ∑ p ∈ stanleyPartitions r N with ∀ j, p.1 j < M,
        ∏ j, ((p.2 j : ℚ) ^ k j / (k j).factorial) * ((p.1 j : ℚ) ^ d j / (d j).factorial) := by
  classical
  induction r generalizing M N with
  | zero =>
    have h : stanleyPartitions 0 N = if N = 0 then {((fun _ => 0), (fun _ => 0))} else ∅ := by
      ext p
      split <;> simp_all [mem_stanleyPartitions, Subsingleton.elim p ((fun _ => 0), (fun _ => 0)),
        eq_comm]
    rw [h, List.ofFn_zero, biBracketPartial, coeff_one]
    split <;> simp
  | succ r ih =>
    rw [List.ofFn_succ, biBracketPartial, map_sum, sum_cutoff_succ M N (fun m n =>
      ∏ j, ((n j : ℚ) ^ k j / (k j).factorial) * ((m j : ℚ) ^ d j / (d j).factorial))]
    refine sum_congr rfl fun m _ => ?_
    rw [coeff_smul, smul_eq_mul, coeff_mul, mul_sum, sum_filter]
    refine sum_congr rfl fun ab _ => ?_
    rw [eulerianQSeries, coeff_mk, ih (fun i => k i.succ) (fun i => d i.succ)]
    split_ifs with hab
    · rw [mul_sum, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Nat.add_sub_cancel]
      ac_rfl
    · simp

variable {σ : Type} [Fintype σ]

-- In a product of series in separate variables only the diagonal allocation
-- of the exponents contributes to the Cauchy product.
private lemma coeff_separate (f : σ → ℚ⟦X⟧) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (∏ i, subst (MvPowerSeries.X i) (f i)) = ∏ i, coeff (e i) (f i) := by
  classical
  let δ : σ →₀ σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => Finsupp.single i (e i))
  have hδ (i : σ) : δ i = Finsupp.single i (e i) := by simp [δ]
  have hdiag {l : σ →₀ σ →₀ ℕ} (hl : ∑ i, l i = e)
      (h : ∀ i, l i = Finsupp.single i (l i i)) : l = δ := by
    ext i : 1
    rw [hδ, h i]
    congr 1
    calc
      l i i = (∑ j, l j) i := by
        rw [Finsupp.finsetSum_apply, sum_eq_single_of_mem i (mem_univ i)]
        intro j _ hji
        rw [h j, Finsupp.single_eq_of_ne hji.symm]
      _ = e i := by rw [hl]
  rw [MvPowerSeries.coeff_prod, sum_eq_single δ]
  · simp [coeff_subst_single, hδ]
  · intro l hl hne
    obtain ⟨i, hi⟩ := not_forall.mp (mt (hdiag (mem_finsuppAntidiag.mp hl).1) hne)
    exact prod_eq_zero (mem_univ i) (by rw [coeff_subst_single, ite_eq_right hi])
  · intro h
    apply (h (mem_finsuppAntidiag.mpr ⟨?_, subset_univ _⟩)).elim
    ext i
    simp [hδ]

private lemma coeff_binomial (a : σ → ℕ) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (∏ i, (1 + MvPowerSeries.X i : MvPowerSeries σ ℚ) ^ a i) =
      ∏ i, ((a i).choose (e i) : ℚ) := by
  have h := coeff_separate (fun i => ((1 + X : ℚ⟦X⟧) ^ a i)) e
  have h₁ (i : σ) : subst (MvPowerSeries.X i) ((1 + X : ℚ⟦X⟧) ^ a i) =
      (1 + MvPowerSeries.X i : MvPowerSeries σ ℚ) ^ a i := by
    rw [← coe_substAlgHom (HasSubst.X i), map_pow, map_add, map_one, substAlgHom_X]
  have h₂ (i : σ) : coeff (e i) ((1 + X : ℚ⟦X⟧) ^ a i) = ((a i).choose (e i) : ℚ) := by
    simpa using (Polynomial.coeff_coe ((1 + Polynomial.X : Polynomial ℚ) ^ a i) (e i)).trans
      (Polynomial.coeff_one_add_X_pow ℚ _ _)
  simpa only [h₁, h₂] using h

private lemma coeff_exp_powers (a : σ → ℕ) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (∏ i, subst (MvPowerSeries.X i : MvPowerSeries σ ℚ) (exp ℚ) ^ a i) =
      ∏ i, (a i : ℚ) ^ e i / (e i).factorial := by
  have h := coeff_separate (fun i => (exp ℚ) ^ a i) e
  have h₁ (i : σ) : subst (MvPowerSeries.X i) ((exp ℚ) ^ a i) =
      subst (MvPowerSeries.X i : MvPowerSeries σ ℚ) (exp ℚ) ^ a i := by
    rw [← coe_substAlgHom (HasSubst.X i), map_pow]
  have h₂ (i : σ) : coeff (e i) ((exp ℚ) ^ a i) = (a i : ℚ) ^ e i / (e i).factorial := by
    rw [exp_pow_eq_rescale_exp, coeff_rescale, coeff_exp]
    simp [div_eq_mul_inv]
  simpa only [h₁, h₂] using h

-- Extract q^N in each coefficient. This need not preserve multiplication, but
-- it commutes with multiplication and substitution by q-independent series.
private def slice (N : ℕ) (f : MvPowerSeries σ ℚ⟦X⟧) : MvPowerSeries σ ℚ :=
  fun e => coeff N (MvPowerSeries.coeff e f)

omit [Fintype σ] in
private lemma slice_mul (N : ℕ) (f : MvPowerSeries σ ℚ) (g : MvPowerSeries σ ℚ⟦X⟧) :
    slice N (MvPowerSeries.map (C : ℚ →+* ℚ⟦X⟧) f * g) = f * slice N g := by
  classical
  ext e
  change coeff N (MvPowerSeries.coeff e (_ * g)) = _
  rw [MvPowerSeries.coeff_mul, map_sum, MvPowerSeries.coeff_mul]
  exact sum_congr rfl fun ab _ => by rw [MvPowerSeries.coeff_map, coeff_C_mul]; rfl

omit [Fintype σ] in
private lemma slice_subst (N : ℕ) {a : σ → MvPowerSeries σ ℚ} (ha : MvPowerSeries.HasSubst a)
    (g : MvPowerSeries σ ℚ⟦X⟧) :
    slice N (MvPowerSeries.subst (fun i => MvPowerSeries.map (C : ℚ →+* ℚ⟦X⟧) (a i)) g) =
      MvPowerSeries.subst a (slice N g) := by
  ext e
  change (coeff N).toAddMonoidHom (MvPowerSeries.coeff e (MvPowerSeries.subst _ g)) = _
  rw [MvPowerSeries.coeff_subst (ha.map C), AddMonoidHom.map_finsum _
    (MvPowerSeries.coeff_subst_finite (ha.map C) _ _), MvPowerSeries.coeff_subst ha]
  apply finsum_congr
  intro d
  have hmap : (d.prod fun i n => MvPowerSeries.map (C : ℚ →+* ℚ⟦X⟧) (a i) ^ n) =
      MvPowerSeries.map C (d.prod fun i n => a i ^ n) := by simp [Finsupp.prod]
  rw [hmap, MvPowerSeries.coeff_map, smul_eq_mul, smul_eq_mul]
  exact coeff_mul_C _ _ _

variable {r N : ℕ}

private abbrev Vars (r : ℕ) := Fin r ⊕ Fin r

private def forms (r : ℕ) : Vars r → MvPowerSeries (Vars r) ℚ :=
  Sum.elim (fun j => MvPowerSeries.X (.inl j)) fun j =>
    ∑ i ∈ Iic j, MvPowerSeries.X (.inr i)

private def E (r : ℕ) (i : Vars r) := subst (forms r i) (exp ℚ)

private lemma forms_zero (i : Vars r) : (forms r i).constantCoeff = 0 := by
  cases i <;> simp [forms]

private lemma exp_change : MvPowerSeries.HasSubst (fun i => E r i - 1) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  simp [E, constantCoeff_subst_of_constantCoeff_zero (forms_zero i), constantCoeff_exp]

private lemma before_succ (j : Fin r) : Iio j.succ = Iic j.castSucc := by
  ext i
  rw [mem_Iio, mem_Iic, Fin.le_castSucc_iff]

-- When passing from one prefix to the next, the new exponential separates.
private lemma E_succ (j : Fin r) :
    E (r + 1) (.inr j.succ) =
      subst (MvPowerSeries.X (.inr j.succ) : MvPowerSeries (Vars (r + 1)) ℚ) (exp ℚ) *
        E (r + 1) (.inr j.castSucc) := by
  unfold E
  simp only [forms, Sum.elim_inr, Iic_eq_cons_Iio j.succ, sum_cons, before_succ]
  have h := MvPowerSeries.expOfConstantCoeffZero_add
    (MvPowerSeries.constantCoeff_X (R := ℚ) (Sum.inr j.succ : Vars (r + 1)))
    (forms_zero (Sum.inr j.castSucc))
  simp only [MvPowerSeries.expOfConstantCoeffZero_eq_subst] at h
  simpa only [forms, Sum.elim_inr] using h

-- A part of size m contributes its multiplicity to the X-variable and its
-- drop to the next size to the Y-variable. The drops are transpose coordinates.
private def blocks {r : ℕ} (p : (Fin r → ℕ) × (Fin r → ℕ)) : Vars r → ℕ :=
  Sum.elim p.2 fun j => (stanleyTranspose p).2 j.rev

private lemma prod_drops {p : (Fin r → ℕ) × (Fin r → ℕ)} (hp : p ∈ stanleyPartitions r N) :
    (∏ i : Fin r, E r (.inr i) ^ ((blocks p (.inr i) - 1) + 1)) =
      ∏ i : Fin r,
        subst (MvPowerSeries.X (Sum.inr i) : MvPowerSeries (Vars r) ℚ) (exp ℚ) ^ p.1 i := by
  cases r with
  | zero => simp
  | succ r =>
    obtain ⟨hs, hm, -, -⟩ := mem_stanleyPartitions.mp hp
    let A (i : Fin (r + 1)) := E (r + 1) (.inr i)
    let B (i : Fin (r + 1)) :=
      subst (MvPowerSeries.X (Sum.inr i) : MvPowerSeries (Vars (r + 1)) ℚ) (exp ℚ)
    let d (i : Fin (r + 1)) := blocks p (.inr i) - 1 + 1
    have hstep (i : Fin r) : d i.castSucc + p.1 i.succ = p.1 i.castSucc := by
      have hi := hs i.castSucc i.succ Fin.castSucc_lt_succ
      simp only [d, blocks, Sum.elim_inr, stanleyTranspose, Fin.rev_rev, Fin.val_castSucc,
        dite_eq_left (Nat.succ_lt_succ i.isLt)]
      change p.1 i.castSucc - p.1 i.succ - 1 + 1 + p.1 i.succ = _
      omega
    -- Carry the entire power at the last index, not just its drop.
    have telescoping (i : Fin (r + 1)) :
        A i ^ p.1 i * (∏ j ∈ Iio i, A j ^ d j) = ∏ j ∈ Iic i, B j ^ p.1 j := by
      induction i using Fin.induction with
      | zero =>
        have h : Iic (0 : Fin (r + 1)) = {0} := Iic_bot
        have h₀ : Iio (0 : Fin (r + 1)) = ∅ := Iio_bot
        simp [h, h₀, A, B, E, forms]
      | succ i ih =>
        have he : A i.succ = B i.succ * A i.castSucc := E_succ i
        rw [Iic_eq_cons_Iio i.succ, prod_cons, before_succ, ← ih,
          Iic_eq_cons_Iio i.castSucc, prod_cons, he, mul_pow, mul_assoc,
          ← mul_assoc (A i.castSucc ^ _), ← pow_add, add_comm (p.1 i.succ), hstep]
    have hd : d (Fin.last r) = p.1 (Fin.last r) := by
      simp [d, blocks, stanleyTranspose, Nat.sub_add_cancel (hm _)]
    have hall : Iic (Fin.last r) = univ := Iic_top
    change (∏ i, A i ^ d i) = ∏ i, B i ^ p.1 i
    conv_lhs => rw [← hall, Iic_eq_cons_Iio, prod_cons, hd]
    rw [telescoping, hall]

-- For fixed q-degree the SZ generating series is a finite binomial sum.
private lemma slice_sz (r N : ℕ) :
    slice N (szGen r) = ∑ p ∈ stanleyPartitions r N,
      ∏ i : Vars r, (1 + MvPowerSeries.X i) ^ (blocks p i - 1) := by
  classical
  ext e
  change coeff N (MvPowerSeries.coeff e (szGen r)) = _
  rw [coeff_szGen, coeff_szQMZV_szBlockIndex_eq_sum_choose r (fun j => e (.inl j) + 1)
    (fun j => e (.inr j) + 1) (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _), map_sum]
  apply sum_congr
  · ext p
    have hbound (hp : p ∈ stanleyPartitions r N) :
        (∀ i, p.1 i < N + 1) ∧ (∀ i, p.2 i < N + 1) := by
      obtain ⟨hm, hn⟩ := mem_product.mp (mem_filter.mp hp).1
      exact ⟨fun i => Nat.lt_succ_of_le (mem_Icc.mp (Fintype.mem_piFinset.mp hm i)).2,
        fun i => Nat.lt_succ_of_le (mem_Icc.mp (Fintype.mem_piFinset.mp hn i)).2⟩
    simp only [mem_filter, mem_product, Fintype.mem_piFinset, mem_range]
    refine ⟨fun hp => mem_stanleyPartitions.mpr ⟨fun _ _ h => hp.2.1 h, hp.2.2⟩,
      fun hp => ⟨hbound hp, ?_⟩⟩
    obtain ⟨hs, h⟩ := mem_stanleyPartitions.mp hp
    exact ⟨fun {_ _} hij => hs _ _ hij, h⟩
  · intro p _
    rw [coeff_binomial (fun i => blocks p i - 1), Fintype.prod_sum_type, ← prod_mul_distrib]
    simp only [blocks, stanleyTranspose, Sum.elim_inl, Sum.elim_inr, Fin.rev_rev,
      Nat.add_sub_cancel, Nat.cast_mul]

-- The prefactor increments all binomial exponents before changing variables.
private lemma translate_block {p : (Fin r → ℕ) × (Fin r → ℕ)} (hp : p ∈ stanleyPartitions r N)
    (e : Vars r →₀ ℕ) :
    MvPowerSeries.coeff e ((∏ i, E r i) * MvPowerSeries.substAlgHom exp_change
      (∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Vars r) ℚ) ^ (blocks p i - 1))) =
      ∏ j, ((p.2 j : ℚ) ^ e (.inl j) / (e (.inl j)).factorial) *
        ((p.1 j : ℚ) ^ e (.inr j) / (e (.inr j)).factorial) := by
  have hn := (mem_stanleyPartitions.mp hp).2.2.1
  let a : Vars r → ℕ := Sum.elim p.2 p.1
  have h := coeff_exp_powers a e
  simp only [Fintype.prod_sum_type] at h
  rw [map_prod, ← prod_mul_distrib]
  simp only [map_pow, map_add, map_one, MvPowerSeries.substAlgHom_X,
    add_sub_cancel, ← pow_succ']
  rw [Fintype.prod_sum_type, prod_drops hp, prod_mul_distrib]
  simpa only [blocks, a, Sum.elim_inl, Sum.elim_inr, Nat.sub_add_cancel (hn _), E, forms] using h

private lemma slice_forward (r N : ℕ) :
    (∏ i, E r i) * MvPowerSeries.subst (fun i => E r i - 1) (slice N (szGen r)) =
      slice N (biBracketGen r) := by
  rw [slice_sz, ← MvPowerSeries.coe_substAlgHom exp_change, map_sum, mul_sum]
  ext e
  change _ = coeff N (MvPowerSeries.coeff e (biBracketGen r))
  rw [map_sum, coeff_biBracketGen, biBracket, coeff_mk, coeff_partial
    (fun j => e (.inl j)) (fun j => e (.inr j))]
  refine sum_congr (filter_true_of_mem ?_).symm (fun p hp => translate_block (mem_filter.mp hp).1 e)
  intro p hp i
  have hm := (mem_product.mp (mem_filter.mp hp).1).1
  exact Nat.lt_succ_of_le (mem_Icc.mp (Fintype.mem_piFinset.mp hm i)).2

private def L (r : ℕ) (i : Vars r) :=
  subst (MvPowerSeries.X i : MvPowerSeries (Vars r) ℚ) (log ℚ)

private def differences (r : ℕ) : Vars r → MvPowerSeries (Vars r) ℚ :=
  Sum.elim (fun j => L r (.inl j)) fun j =>
    L r (.inr j) - ∑ i : Fin r with i.val + 1 = j.val, L r (.inr i)

private lemma log_change : MvPowerSeries.HasSubst (differences r) := by
  have h (i : Vars r) : (L r i).constantCoeff = 0 :=
    constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _ constantCoeff_log
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  cases i <;> simp [differences, h]

private lemma sum_differences (j : Fin r) :
    (∑ i ∈ Iic j, differences r (.inr i)) = L r (.inr j) := by
  cases r with
  | zero => exact Fin.elim0 j
  | succ r =>
    induction j using Fin.induction with
    | zero =>
      have h : Iic (0 : Fin (r + 1)) = {0} := Iic_bot
      simp [h, differences]
    | succ i ih =>
      have h : (univ.filter fun j : Fin (r + 1) => j.val + 1 = i.succ.val) = {i.castSucc} := by
        ext j
        simp [Fin.ext_iff]
      rw [Iic_eq_cons_Iio, sum_cons, before_succ, ih]
      simp only [differences, Sum.elim_inr, h, sum_singleton, sub_add_cancel]

private lemma inverse_E (i : Vars r) :
    MvPowerSeries.subst (differences r) (E r i) = 1 + MvPowerSeries.X i := by
  have h : MvPowerSeries.subst (differences r) (forms r i) = L r i := by
    rw [← MvPowerSeries.coe_substAlgHom log_change]
    cases i with
    | inl j => exact MvPowerSeries.substAlgHom_X log_change (.inl j)
    | inr j =>
      simp only [forms, Sum.elim_inr, map_sum, MvPowerSeries.substAlgHom_X, sum_differences]
  have he := (HasSubst.of_constantCoeff_zero (forms_zero i)).const
  rw [E, subst_def, MvPowerSeries.subst_comp_subst_apply he log_change, h]
  change subst (subst (MvPowerSeries.X i : MvPowerSeries (Vars r) ℚ) (log ℚ)) (exp ℚ) = _
  rw [← subst_comp_subst_apply HasSubst.log (HasSubst.X i), subst_exp_log,
    ← coe_substAlgHom (HasSubst.X i), map_add, map_one, substAlgHom_X]

private lemma slice_backward (r N : ℕ) :
    (∏ i : Vars r, (1 + MvPowerSeries.X i)) * slice N (szGen r) =
      MvPowerSeries.subst (differences r) (slice N (biBracketGen r)) := by
  have h : (fun i => MvPowerSeries.subst (differences r) (E r i - 1)) = MvPowerSeries.X := by
    funext i
    rw [← MvPowerSeries.coe_substAlgHom log_change, map_sub, map_one,
      MvPowerSeries.substAlgHom_apply, inverse_E, add_sub_cancel_left]
  rw [← slice_forward, MvPowerSeries.subst_mul log_change,
    MvPowerSeries.subst_comp_subst_apply exp_change log_change, h, MvPowerSeries.subst_self,
    ← MvPowerSeries.coe_substAlgHom log_change, map_prod]
  simp only [MvPowerSeries.substAlgHom_apply, inverse_E, id_eq]

-- Constant q-series commute with the substitution of rational power series.
private lemma map_substitution {u : MvPowerSeries (Vars r) ℚ} (hu : u.constantCoeff = 0)
    (f : ℚ⟦X⟧) :
    MvPowerSeries.map (C : ℚ →+* ℚ⟦X⟧) (subst u f) =
      subst (MvPowerSeries.map (C : ℚ →+* ℚ⟦X⟧) u) f := by
  have hc : (C : ℚ →+* ℚ⟦X⟧) = algebraMap ℚ ℚ⟦X⟧ := by ext; simp
  rw [hc, MvPowerSeries.map_algebraMap_eq_subst_X, MvPowerSeries.map_algebraMap_eq_subst_X,
    subst_def, MvPowerSeries.subst_comp_subst_apply
      (HasSubst.of_constantCoeff_zero hu).const MvPowerSeries.HasSubst.X]
  rfl

private lemma forward (r : ℕ) :
    MvPowerSeries.map (C : ℚ →+* ℚ⟦X⟧) (∏ i, E r i) *
      MvPowerSeries.subst (fun i => MvPowerSeries.map C (E r i - 1)) (szGen r) =
        biBracketGen r := by
  ext e N
  exact congrArg (MvPowerSeries.coeff e) (by
    rw [slice_mul, slice_subst N exp_change, slice_forward] :
    slice N (MvPowerSeries.map C (∏ i, E r i) *
      MvPowerSeries.subst (fun i => MvPowerSeries.map C (E r i - 1)) (szGen r)) =
      slice N (biBracketGen r))

private lemma backward (r : ℕ) :
    MvPowerSeries.map (C : ℚ →+* ℚ⟦X⟧) (∏ i : Vars r, (1 + MvPowerSeries.X i)) * szGen r =
      MvPowerSeries.subst (fun i => MvPowerSeries.map C (differences r i)) (biBracketGen r) := by
  ext e N
  exact congrArg (MvPowerSeries.coeff e) (by
    rw [slice_mul, slice_subst N log_change, slice_backward] :
    slice N (MvPowerSeries.map C (∏ i : Vars r, (1 + MvPowerSeries.X i)) * szGen r) =
      slice N (MvPowerSeries.subst (fun i => MvPowerSeries.map C (differences r i))
        (biBracketGen r)))

end

end BiBracketTranslation

open BiBracketTranslation

/-- **Translation between bi-brackets and the Schlesinger–Zudilin model.** Let $r$ be a natural
number, let $g(X_1, \dots, X_r; Y_1, \dots, Y_r)$ be the generating series of bi-brackets of depth
$r$ and $s(X_1, \dots, X_r; Y_1, \dots, Y_r)$ the generating series of Schlesinger–Zudilin qMZVs of
depth $r$, both power series in the $2r$ variables over $\mathbb{Q}[[q]]$. For a power series $Z$
without constant term, write $e^Z$ and $\ln(1 + Z)$ for the substitution of $Z$ into the
exponential series and into $\ln(1 + T) = \sum_{n \ge 1} (-1)^{n+1} T^n / n$, and put
$S_j = Y_1 + \dots + Y_j$. Then:

(i) $\prod_{j=1}^r e^{X_j} e^{S_j} \cdot s(e^{X_1} - 1, \dots, e^{X_r} - 1; e^{S_1} - 1, \dots,
e^{S_r} - 1) = g(X_1, \dots, X_r; Y_1, \dots, Y_r)$;

(ii) $\prod_{j=1}^r (1 + X_j)(1 + Y_j) \cdot s(X_1, \dots, X_r; Y_1, \dots, Y_r)$ equals
$g(\ln(1 + X_1), \dots, \ln(1 + X_r); \ln(1 + Y_1), \ln(1 + Y_2) - \ln(1 + Y_1), \dots,
\ln(1 + Y_r) - \ln(1 + Y_{r-1}))$.

Part (ii) is stated with the unit $\prod_j (1 + X_j)(1 + Y_j)$ multiplied out instead of inverted.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 13 (translation bi-brackets/SZ model) (`integers-2024-A6-thm-13`). -/
public theorem biBracketGen_eq_szGen_subst (r : ℕ) :
    (∏ j : Fin r,
        PowerSeries.subst (MvPowerSeries.X (Sum.inl j) :
            MvPowerSeries (Fin r ⊕ Fin r) ℚ⟦X⟧) (exp ℚ) *
          PowerSeries.subst (∑ i ∈ Finset.Iic j,
            (MvPowerSeries.X (Sum.inr i) : MvPowerSeries (Fin r ⊕ Fin r) ℚ⟦X⟧)) (exp ℚ)) *
        MvPowerSeries.subst
          (Sum.elim
            (fun j : Fin r => PowerSeries.subst (MvPowerSeries.X (Sum.inl j) :
              MvPowerSeries (Fin r ⊕ Fin r) ℚ⟦X⟧) (exp ℚ) - 1)
            (fun j : Fin r => PowerSeries.subst (∑ i ∈ Finset.Iic j,
              (MvPowerSeries.X (Sum.inr i) : MvPowerSeries (Fin r ⊕ Fin r) ℚ⟦X⟧)) (exp ℚ) - 1))
          (szGen r) = biBracketGen r ∧
    (∏ j : Fin r, (1 + MvPowerSeries.X (Sum.inl j)) * (1 + MvPowerSeries.X (Sum.inr j))) *
        szGen r =
      MvPowerSeries.subst
        (Sum.elim
          (fun j : Fin r => PowerSeries.subst (MvPowerSeries.X (Sum.inl j) :
            MvPowerSeries (Fin r ⊕ Fin r) ℚ⟦X⟧) logOneAddSeries)
          (fun j : Fin r => PowerSeries.subst (MvPowerSeries.X (Sum.inr j) :
              MvPowerSeries (Fin r ⊕ Fin r) ℚ⟦X⟧) logOneAddSeries -
            ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val + 1 = j.val),
              PowerSeries.subst (MvPowerSeries.X (Sum.inr i) :
                MvPowerSeries (Fin r ⊕ Fin r) ℚ⟦X⟧) logOneAddSeries))
        (biBracketGen r) := by
  have he (i : Vars r) : MvPowerSeries.map (C : ℚ →+* ℚ⟦X⟧) (E r i) =
      subst (MvPowerSeries.map C (forms r i)) (exp ℚ) := map_substitution (forms_zero i) _
  have hl : logOneAddSeries = log ℚ := by
    ext n
    simp [logOneAddSeries, coeff_log]
  have hL (i : Vars r) : MvPowerSeries.map (C : ℚ →+* ℚ⟦X⟧) (L r i) =
      subst (MvPowerSeries.X i) logOneAddSeries := by
    rw [L, map_substitution (MvPowerSeries.constantCoeff_X i), MvPowerSeries.map_X, hl]
  constructor
  · refine Eq.trans ?_ (forward r)
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [map_prod, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
      simp only [he, forms, Sum.elim_inl, Sum.elim_inr, map_sum, MvPowerSeries.map_X]
    · refine congrArg (fun a : Vars r → MvPowerSeries (Vars r) ℚ⟦X⟧ =>
        MvPowerSeries.subst a (szGen r)) ?_
      funext i
      cases i <;> simp only [map_sub, map_one, he, forms, Sum.elim_inl, Sum.elim_inr, map_sum,
        MvPowerSeries.map_X]
  · refine Eq.trans ?_ ((backward r).trans ?_)
    · rw [map_prod, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
      simp only [map_add, map_one, MvPowerSeries.map_X]
    · refine congrArg (fun a : Vars r → MvPowerSeries (Vars r) ℚ⟦X⟧ =>
        MvPowerSeries.subst a (biBracketGen r)) ?_
      funext i
      cases i <;> simp only [differences, Sum.elim_inl, Sum.elim_inr, map_sub, map_sum, hL]

end MetaMathlibExt
