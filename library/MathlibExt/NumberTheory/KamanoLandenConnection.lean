/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.KamanoLandenPolyBernoulli
import Mathlib.Data.List.ModifyLast

/-!
# The Landen connection formula for multiple polylogarithms

This module proves `multiplePolylog_landen_connection` for the ordinary multiple polylogarithm
`multiplePolylog`, defined by `multiplePolylogCoeffRev`, and its depth-one coefficient formula
`coeff_multiplePolylog_singleton`. The corresponding non-strict formula
`coeff_multiplePolylogStar_singleton` and `hoffmanDual_small_values` are proved in
`MathlibExt.NumberTheory.KamanoLandenPolyBernoulliMultiPolyBernoulliStarDuality`.

The classical change of variable transforms the two integration factors `1` and `P = X/(1-X)`
into `1 + P` and `-P`. In a composition, each old cut is therefore mandatory and contributes
a sign, while each new cut is optional. We track these choices by the proper partial sums.
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

/-- **Coefficient recursion for multiple polylogarithms.** For a finite list $\ell$ of natural
numbers and $m \in \mathbb{N}$, the real number $c_\ell(m)$ is defined by recursion on $\ell$:
for the empty list, $c_{()}(m)$ is $1$ if $m = 0$ and $0$ otherwise; for the list $(a, \ell')$
with first entry $a$ followed by the list $\ell'$,
$c_{(a, \ell')}(m) = \big(\sum_{m' < m} c_{\ell'}(m')\big) / m^a$.

The multiple polylogarithm $\mathrm{Li}_{(k_1, \dots, k_r)}(z)$ is defined as the power series
whose coefficient of $z^m$ is $c_{(k_r, \dots, k_1)}(m)$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 1,
definition of `Li_k(z)`. -/
public noncomputable def multiplePolylogCoeffRev : List ℕ → ℕ → ℝ
  | [], m => if m = 0 then 1 else 0
  | a :: rs, m => (∑ m' ∈ Finset.range m, multiplePolylogCoeffRev rs m') / (m : ℝ) ^ a

/-- **Multiple polylogarithm.** For a finite sequence $k = (k_1, \dots, k_r)$ of natural numbers
with $r \ge 1$, the multiple polylogarithm is the formal power series
$$\mathrm{Li}_k(z) = \sum_{0 < m_1 < \cdots < m_r} \frac{z^{m_r}}{m_1^{k_1} \cdots m_r^{k_r}}$$
in $\mathbb{R}[[z]]$; for the empty sequence it is the constant series $1$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 1. -/
public noncomputable def multiplePolylog (k : List ℕ) : ℝ⟦X⟧ :=
  mk (multiplePolylogCoeffRev k.reverse)

/-- **Depth-one multiple polylogarithm.** For every natural number $a$ and every integer
$m \ge 1$, the coefficient of $z^m$ in the multiple polylogarithm $\mathrm{Li}_{(a)}(z)$ is
$1/m^a$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 1. -/
public theorem coeff_multiplePolylog_singleton (a : ℕ) {m : ℕ} (hm : 0 < m) :
    coeff m (multiplePolylog [a]) = 1 / (m : ℝ) ^ a := by
  simp [multiplePolylog, multiplePolylogCoeffRev, Finset.sum_ite_eq', hm]

namespace multiplePolylog_landen_connection

variable {n : ℕ}

private theorem lastBlock (k : Composition (n + 1)) : ∃ l a, k.blocks = l ++ [a + 1] := by
  rcases List.eq_nil_or_concat k.blocks with h | ⟨l, a, h⟩
  · exact absurd (k.blocks_eq_nil.mp h) (Nat.succ_ne_zero _)
  rw [List.concat_eq_append] at h
  have ha := k.blocks_pos (i := a) (by simp [h])
  exact ⟨l, a - 1, by rwa [Nat.sub_add_cancel ha]⟩

private def raise (k : Composition (n + 1)) : Composition (n + 2) where
  blocks := k.blocks.modifyLast (· + 1)
  blocks_pos := by
    obtain ⟨l, a, h⟩ := lastBlock k
    rw [h, List.modifyLast_concat]
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact k.blocks_pos (by rw [h]; exact List.mem_append_left _ hi)
    · simp only [List.mem_singleton] at hi
      omega
  blocks_sum := by
    obtain ⟨l, a, h⟩ := lastBlock k
    have hs := k.blocks_sum
    rw [h, List.modifyLast_concat]
    rw [h] at hs
    simp only [List.sum_append, List.sum_singleton] at hs ⊢
    omega

private def appendOne (k : Composition (n + 1)) : Composition (n + 2) :=
  k.append (Composition.ones 1)

-- Omit the final endpoint so that extending the last block preserves all cuts.
private def cuts (l : List ℕ) : Set ℕ := {j | ∃ i < l.length, (l.take i).sum = j}

private theorem cuts_append (l : List ℕ) (a : ℕ) :
    cuts (l ++ [a]) = insert l.sum (cuts l) := by
  ext j
  simp only [cuts, Set.mem_ofPred_eq, Set.mem_insert_iff, List.length_append,
    List.length_singleton, Nat.lt_succ_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [List.take_append_of_le_length hi] at h
    rcases hi.eq_or_lt with rfl | hlt
    · exact Or.inl (by simpa using h.symm)
    · exact Or.inr ⟨i, hlt, h⟩
  · rintro (rfl | ⟨i, hi, h⟩)
    · exact ⟨l.length, le_rfl, by rw [List.take_append_of_le_length le_rfl, List.take_length]⟩
    · exact ⟨i, hi.le, by rwa [List.take_append_of_le_length hi.le]⟩

private theorem cut_lt (k : Composition n) {j : ℕ} (h : j ∈ cuts k.blocks) : j < n := by
  obtain ⟨i, hi, rfl⟩ := h
  exact (k.sizeUpTo_strict_mono hi).trans_le (k.sizeUpTo_le _)

private theorem mem_boundary (k : Composition n) (j : Fin (n + 1)) :
    j ∈ k.boundaries ↔ j.val = n ∨ j.val ∈ cuts k.blocks := by
  rw [← k.toCompositionAsSet_boundaries,
    CompositionAsSet.mem_boundaries_iff_exists_blocks_sum_take_eq,
    k.toCompositionAsSet_blocks, k.toCompositionAsSet_boundaries,
    k.card_boundaries_eq_succ_length]
  constructor
  · rintro ⟨i, hi, h⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
    · exact Or.inl (by simpa [Composition.length] using h.symm)
    · exact Or.inr ⟨i, hlt, h⟩
  · rintro (h | ⟨i, hi, h⟩)
    · exact ⟨k.length, Nat.lt_succ_self _, by simp [Composition.length, h]⟩
    · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩

private theorem refines (k l : Composition n) :
    k.boundaries ⊆ l.boundaries ↔ cuts k.blocks ⊆ cuts l.blocks := by
  constructor
  · intro h j hj
    have hj' := cut_lt k hj
    have hm := h ((mem_boundary k ⟨j, Nat.lt_succ_of_lt hj'⟩).mpr (.inr hj))
    exact ((mem_boundary l _).mp hm).resolve_left hj'.ne
  · intro h j hj
    exact (mem_boundary l j).mpr (((mem_boundary k j).mp hj).imp_right fun hx => h hx)

private theorem cuts_raise (k : Composition (n + 1)) : cuts (raise k).blocks = cuts k.blocks := by
  obtain ⟨l, a, h⟩ := lastBlock k
  simp only [raise, h, List.modifyLast_concat, cuts_append]

private theorem cuts_appendOne (k : Composition (n + 1)) :
    cuts (appendOne k).blocks = insert (n + 1) (cuts k.blocks) := by
  change cuts (k.blocks ++ [1]) = _
  rw [cuts_append, k.blocks_sum]

private theorem end_notMem (k : Composition n) : n ∉ cuts k.blocks :=
  fun h => (lt_irrefl n) (cut_lt k h)

private theorem raise_ne_appendOne (k l : Composition (n + 1)) : raise k ≠ appendOne l := by
  intro h
  apply end_notMem k
  rw [← cuts_raise, h, cuts_appendOne]
  exact Set.mem_insert _ _

-- There are twice as many compositions at the next weight, so injectivity suffices.
private noncomputable def lastStep (n : ℕ) :
    Composition (n + 1) ⊕ Composition (n + 1) ≃ Composition (n + 2) :=
  Equiv.ofBijective (Sum.elim raise appendOne) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro (k | k) (l | l) h
      · have undo (c : Composition (n + 1)) : (raise c).blocks.modifyLast (· - 1) = c.blocks := by
          obtain ⟨p, a, hp⟩ := lastBlock c
          simp only [raise, hp, List.modifyLast_concat, Nat.add_sub_cancel]
        change raise k = raise l at h
        exact congrArg Sum.inl (Composition.ext (by rw [← undo k, ← undo l, h]))
      · exact (raise_ne_appendOne k l h).elim
      · exact (raise_ne_appendOne l k h.symm).elim
      · exact congrArg Sum.inr (Composition.ext (List.append_cancel_right
          (show k.blocks ++ [1] = l.blocks ++ [1] from congrArg Composition.blocks h)))
    · simp [Fintype.card_sum, composition_card, pow_succ, mul_two])

private noncomputable def integrate : ℝ⟦X⟧ →ₗ[ℝ] ℝ⟦X⟧ where
  toFun := integralDivX
  map_add' f g := by ext; simp [integralDivX, add_div]
  map_smul' a f := by ext; simp [integralDivX, smul_eq_mul, mul_div_assoc]

private noncomputable abbrev P := landenFormSeries 1 (-1) 1 0

-- Multiplication by `X/(1-X)` takes strict prefix sums of the coefficients.
private theorem coeff_P_mul (f : ℝ⟦X⟧) (m : ℕ) :
    coeff m (P * f) = ∑ i ∈ Finset.range m, coeff i f := by
  have hp : P = X * mk fun _ => (1 : ℝ) := by
    ext i
    cases i <;> norm_num [P, landenFormSeries, linearFractionalPoleSeries, coeff_succ_X_mul]
  rw [hp, mul_assoc]
  cases m with
  | zero => simp
  | succ m =>
    rw [coeff_succ_X_mul, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp

private theorem polylog_nil : multiplePolylog [] = 1 := by
  ext m
  simp [multiplePolylog, multiplePolylogCoeffRev, coeff_one]

private theorem polylog_snoc (l : List ℕ) :
    multiplePolylog (l ++ [1]) = integrate (P * multiplePolylog l) := by
  change _ = integralDivX _
  ext m
  simp [integralDivX, coeff_P_mul, multiplePolylog, multiplePolylogCoeffRev]

private theorem polylog_raise (k : Composition (n + 1)) :
    multiplePolylog (raise k).blocks = integrate (multiplePolylog k.blocks) := by
  obtain ⟨l, a, h⟩ := lastBlock k
  change _ = integralDivX _
  ext m
  simp [raise, h, List.modifyLast_concat, integralDivX, multiplePolylog, multiplePolylogCoeffRev,
    pow_succ, div_div]

private theorem polylog_appendOne (k : Composition (n + 1)) :
    multiplePolylog (appendOne k).blocks = integrate (P * multiplePolylog k.blocks) :=
  polylog_snoc k.blocks

private noncomputable def refSum (k : Composition n) : ℝ⟦X⟧ :=
  ∑ l : Composition n with k.boundaries ⊆ l.boundaries, multiplePolylog l.blocks

private theorem refSum_raise (k : Composition (n + 1)) :
    refSum (raise k) = integrate ((1 + P) * refSum k) := by
  have h₁ (l : Composition (n + 1)) :
      (raise k).boundaries ⊆ (raise l).boundaries ↔ k.boundaries ⊆ l.boundaries := by
    rw [refines, cuts_raise, cuts_raise, refines]
  have h₂ (l : Composition (n + 1)) :
      (raise k).boundaries ⊆ (appendOne l).boundaries ↔ k.boundaries ⊆ l.boundaries := by
    rw [refines, cuts_raise, cuts_appendOne, Set.subset_insert_iff_of_notMem (end_notMem k),
      refines]
  rw [refSum, Finset.sum_filter, ← Equiv.sum_comp (lastStep n), Fintype.sum_sum_type,
    add_mul, one_mul, map_add, refSum, Finset.mul_sum, map_sum, map_sum]
  simp only [lastStep, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, h₁, h₂,
    polylog_raise, polylog_appendOne, Finset.sum_filter]

private theorem refSum_appendOne (k : Composition (n + 1)) :
    refSum (appendOne k) = integrate (P * refSum k) := by
  have h₁ (l : Composition (n + 1)) : ¬ (appendOne k).boundaries ⊆ (raise l).boundaries := by
    rw [refines, cuts_appendOne, cuts_raise, Set.insert_subset_iff]
    exact fun h => end_notMem l h.1
  have h₂ (l : Composition (n + 1)) :
      (appendOne k).boundaries ⊆ (appendOne l).boundaries ↔ k.boundaries ⊆ l.boundaries := by
    rw [refines, cuts_appendOne, cuts_appendOne, Set.insert_subset_iff,
      Set.subset_insert_iff_of_notMem (end_notMem k), refines]
    simp
  rw [refSum, Finset.sum_filter, ← Equiv.sum_comp (lastStep n), Fintype.sum_sum_type,
    refSum, Finset.mul_sum, map_sum]
  simp only [lastStep, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, h₁, h₂, ite_false,
    Finset.sum_const_zero, zero_add, polylog_appendOne, Finset.sum_filter]

private noncomputable abbrev classicalD : LandenData :=
  ⟨2, 1, 0, ![1, 1], ![0, -1], ![0, 1], ![1, 0]⟩

private theorem forms (a b : ℝ) :
    classicalD.formSeries ![a, b] = C a + C b * P := by
  simp [classicalD, LandenData.formSeries, Fin.sum_univ_two, landenFormSeries_identity, P]

private theorem general_raise (β γ : Fin 2 → ℝ) (k : Composition (n + 1)) :
    generalizedMultiplePolylog classicalD β γ (raise k).blocks =
      integrate (classicalD.formSeries β * generalizedMultiplePolylog classicalD β γ k.blocks) := by
  obtain ⟨l, a, h⟩ := lastBlock k
  simp only [raise, h, List.modifyLast_concat]
  exact generalizedMultiplePolylog_up classicalD β γ l a

private theorem general_appendOne (β γ : Fin 2 → ℝ) (k : Composition (n + 1)) :
    generalizedMultiplePolylog classicalD β γ (appendOne k).blocks =
      integrate (classicalD.formSeries γ * generalizedMultiplePolylog classicalD β γ k.blocks) :=
  generalizedMultiplePolylog_right classicalD β γ k.blocks (by simp [Composition.blocks_eq_nil])

private theorem refSum_small (hn : n ≤ 1) (k : Composition n) :
    refSum k = multiplePolylog k.blocks := by
  have : Subsingleton (Composition n) := Fintype.card_le_one_iff_subsingleton.mp (by
    simp [composition_card, Nat.sub_eq_zero_of_le hn])
  unfold refSum
  exact Finset.sum_eq_single_of_mem k (by simp) fun l _ h => (h (Subsingleton.elim _ _)).elim

-- Identify both sides of the generalized connection formula simultaneously. A new cut
-- changes the original depth, while increasing the last entry leaves that depth alone.
private theorem specialize_both (k : Composition (n + 1)) :
    generalizedMultiplePolylog classicalD ![1, 0] ![0, 1] k.blocks = multiplePolylog k.blocks ∧
    generalizedMultiplePolylog classicalD ![1, 1] ![0, -1] k.blocks =
      -((-1 : ℝ) ^ k.length • refSum k) := by
  induction n with
  | zero =>
    have h : k = Composition.ones 1 := by
      apply Composition.eq_ones_iff_length.mpr
      have := k.length_pos_iff.mpr (by decide)
      exact le_antisymm k.length_le this
    have hone : multiplePolylog [1] = integrate P := by
      simpa [polylog_nil] using polylog_snoc []
    rw [refSum_small (by decide), h, Composition.ones_length,
      show (Composition.ones 1).blocks = [1] from rfl, hone,
      generalizedMultiplePolylog_one, generalizedMultiplePolylog_one]
    rw [Nat.zero_add, pow_one, neg_one_smul, neg_neg]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨l | l, rfl⟩ := (lastStep n).surjective k
    · simp only [lastStep, Equiv.ofBijective_apply, Sum.elim_inl]
      have hlen : (raise l).length = l.length := by
        obtain ⟨p, a, hp⟩ := lastBlock l
        simp [Composition.length, raise, hp, List.modifyLast_concat]
      rw [general_raise, general_raise, forms, forms, (ih l).1, (ih l).2, polylog_raise,
        refSum_raise, hlen]
      simp
    · simp only [lastStep, Equiv.ofBijective_apply, Sum.elim_inr]
      have hlen : (appendOne l).length = l.length + 1 := by
        change (l.blocks ++ [1]).length = _
        simp [Composition.length]
      rw [general_appendOne, general_appendOne, forms, forms, (ih l).1, (ih l).2,
        polylog_appendOne, refSum_appendOne, hlen, pow_succ]
      simp

end multiplePolylog_landen_connection

open multiplePolylog_landen_connection in
/-- **Landen connection formula** (Okuda–Ueno). Let $n \ge 0$ and let $k = (k_1, \dots, k_r)$ be
an index of weight $n$, that is, a finite sequence of positive integers with sum $n$. Then the
multiple polylogarithms satisfy the identity
$$\mathrm{Li}_k\left(\frac{z}{z - 1}\right) = (-1)^r \sum_{k'} \mathrm{Li}_{k'}(z)$$
in $\mathbb{R}[[z]]$, where $\mathrm{Li}_k(z) \in \mathbb{R}[[z]]$ is the multiple polylogarithm,
$\frac{z}{z - 1}$ stands for the series $-\sum_{m \ge 1} z^m$ substituted into $\mathrm{Li}_k$, and
the sum runs over all indices $k'$ of weight $n$ from which $k$ is obtained by adding up blocks of
consecutive entries; equivalently, every partial sum $k_1 + \cdots + k_j$ of $k$ is also a partial
sum of $k'$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Theorem 1
(quoting Okuda and Ueno, Prop. 9). -/
public theorem multiplePolylog_landen_connection {n : ℕ} (k : Composition n) :
    subst (-(X * mk fun _ => (1 : ℝ))) (multiplePolylog k.blocks) =
      (-1 : ℝ) ^ k.length •
        ∑ k' : Composition n with k.boundaries ⊆ k'.boundaries, multiplePolylog k'.blocks := by
  cases n with
  | zero =>
    change _ = (-1 : ℝ) ^ k.length • refSum k
    rw [refSum_small (by decide), (k.length_eq_zero.mpr rfl), (k.blocks_eq_nil.mpr rfl),
      polylog_nil, pow_zero, one_smul]
    rw [← map_one (C (R := ℝ)), subst_C, map_one, map_one]
  | succ n =>
    obtain ⟨h₁, h₂⟩ := specialize_both k
    rw [← h₁]
    have h := generalizedMultiplePolylog_landen_connection_classical 1 0 0 1 k
    simp only [sub_zero, zero_sub] at h
    exact h.trans ((congrArg Neg.neg h₂).trans (neg_neg _))

end

end MetaMathlibExt
