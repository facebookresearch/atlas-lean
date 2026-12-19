/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Gumbel
public import MathlibExt.Probability.CouponCollector
public import MathlibExt.Probability.Combinatorics.BallsIntoBins
public import Mathlib.Probability.Distributions.Poisson.Basic
import MathlibExt.Probability.OccupancyAsymptotics
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first repeat and the last missing coupons

Write $A_k$ for an injective prefix of length $k$ and $M_t$ for the number of labels absent
from the same word of length $t$. Conditioning on $A_k$ leaves $n-k$ possible unseen
labels. For $j$ of them to remain unseen, every draw in the suffix must avoid them. This
gives exact binomial moments and, by inversion, the joint finite law.

In the birthday and cover windows $k/\sqrt n\to x$ and $t/n-\log n\to c$, the prefix
survival tends to $e^{-x^2/2}$ and the missing count has a Poisson limit of mean
$\lambda=e^{-c}$. These events factor in the limit, but on the next scale
$$n\bigl(\Pr(M_t=m\mid A_k)-\Pr(M_t=m)\bigr)
  \longrightarrow (x^2/2)(\lambda-m)e^{-\lambda}\lambda^m/m!.$$
The subtracted probability is the marginal on the **same finite word space**. This is not
an estimate of its error from the Poisson limit. The sign changes across the Poisson mean.

The proof conditions on a prescribed set of missing types. On its complement the birthday
survival is the usual falling-factorial product on $n-j$ labels. Comparing that product
with the one on $n$ labels, before summing over $j$, retains the order-$1/n$ difference.
A factorial bound justifies summing the signed corrections. At $m=0$ the cover event uses
`CouponCollector.collectionTime`, and the limit uses the standard Gumbel CDF.

Source: Alan Frieze and Michał Karoński, *Introduction to Random Graphs*, authors' PDF dated
December 14, 2026, [§33.2, printed p. 715](https://www.math.cmu.edu/~af1p/Book.pdf#page=725),
for the independent distinguishable-ball model with equal probabilities. The joint laws and
correction are derived here, not an application of the negative-correlation Theorem 33.3.
-/

open scoped NNReal
open Finset Filter Topology MeasureTheory ProbabilityTheory Function
open MathlibExt.Probability.OccupancyAsymptotics (binomInvCoeff abs_binomInvCoeff_le
  sum_choose_mul_binomInvCoeff_of_le expTerm poissonWeight hasSum_expTerm_mul_binomInvCoeff
  missingMoment missingAtomTerm centeredCoverTime tendsto_missingMoment missingMoment_le_expTerm
  tendsto_div_zero_of_div_sqrt eventually_two_mul_add_lt weierstrass_product_bounds)
namespace MathlibExt.Probability.CouponFirstRepeatLastMissing

/-- **No repeat in the first draws.** For a word $w:\mathrm{Fin}\,t\to\mathrm{Fin}\,n$, `fresh k w`
holds when the letters of $w$ at positions below $k$ are pairwise distinct (all $t$ letters if
$k\ge t$).

Source: defined here, in the independent allocation model of Frieze–Karoński §33.2. -/
@[expose] public def fresh {t n : ℕ} (k : ℕ) (w : Fin t → Fin n) : Prop :=
  ∀ i j, i.val < k → j.val < k → w i = w j → i = j

/-- **Number of missing types.** The number of labels in $\mathrm{Fin}\,n$ that do not occur
anywhere in the word.

Source: defined here, in the uniform case of the model of Frieze–Karoński §33.2. -/
@[expose] public def missing {t n : ℕ} (w : Fin t → Fin n) :=
    ((univ.image w)ᶜ : Finset (Fin n)).card

open scoped Classical in
/-- **Joint atom.** `joint n k t m` is the number of words $w:\mathrm{Fin}\,t\to\mathrm{Fin}\,n$
whose first $k$ letters (all $t$ letters if $k\ge t$) are pairwise distinct and that miss
exactly $m$ of the $n$ labels, divided by $n^t$. This is the uniform probability of that event
when $n\ge1$. When $n=0<t$ there is no word and the value is $0$.

Source: defined here for the distinguishable-ball model of Frieze–Karoński §33.2. -/
@[expose] public noncomputable def joint (n k t m : ℕ) : ℝ :=
  (∑ w : Fin t → Fin n, if fresh k w ∧ missing w = m then 1 else 0) / (n : ℝ) ^ t

/-- **Birthday survival probability.** `survival n k` is
$n^{\underline k}/n^k=n(n-1)\cdots(n-k+1)/n^k$, the probability that $k$ independent uniform
draws from $n$ labels are pairwise distinct. It is $0$ when $k>n$, including when $n=0<k$.

Source: defined here, by counting injections into the label set. -/
@[expose] public noncomputable def survival (n k : ℕ) := (n.descFactorial k : ℝ) / (n : ℝ) ^ k

private abbrev absent {t n} (w : Fin t → Fin n) := ((univ.image w)ᶜ : Finset (Fin n))

/-- **Collection boundary.** For a sequence $X_0,X_1,\ldots$ of labels and any $t$,
`collectionTime X ω ≤ t` holds exactly when no label is missing from $X_0,\ldots,X_{t-1}$.

Source: the hitting-time convention in `ProbabilityTheory.CouponCollector`. -/
public theorem cover_iff {n t : ℕ} {Ω : Type*} (X : ℕ → Ω → Fin n) (ω : Ω) :
    CouponCollector.collectionTime X ω ≤ t ↔ missing (fun i : Fin t ↦ X i ω) = 0 := by
  refine (hittingAfter_le_iff (u := fun j ω ↦ (range j).image (fun i ↦ X i ω)) (s := {univ}) (n :=
      0) (i := t) (ω := ω)).trans ?_
  simp only [Set.mem_Icc, zero_le, true_and, Set.mem_singleton_iff]
  have eq : univ.image (fun i : Fin t ↦ X i ω) = (range t).image (fun i ↦ X i ω) := by
    ext a
    simp only [mem_image, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨i, h⟩
      exact ⟨i, i.isLt, h⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨⟨i, hi⟩, h⟩
  have c (s : Finset (Fin n)) : sᶜ = ∅ ↔ s = univ :=
      ⟨fun h ↦ by simpa using congrArg (fun z : Finset (Fin n) ↦ zᶜ) h, fun h ↦ by simp [h]⟩
  rw [missing, eq, card_eq_zero, c]
  constructor
  · rintro ⟨j, le, hit⟩
    apply eq_univ_of_forall
    intro a
    exact image_subset_image (range_mono le) (hit ▸ mem_univ a)
  · intro h
    exact ⟨t, le_rfl, h⟩

/-- **Transport to an independent uniform stream.** Let $\mu$ be a measure under which
$X_0,\ldots,X_{t-1}$ are independent, a.e.-measurable and uniform on $n$ labels; by
`iIndepFun.isProbabilityMeasure`, $\mu$ is then a probability measure. The probability that the
first $k$ draws (all $t$ draws if $k\ge t$) are pairwise distinct and exactly $m$ labels are
missing is `joint n k t m`.

Source: `BallsIntoBins.map_eq_uniformOn` for independent uniform placements. -/
public theorem iid_joint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n t : ℕ} (X : Fin t → Ω → Fin n) (hX : ∀ i, AEMeasurable (X i) μ) (hi : iIndepFun X μ)
    (hu : ∀ i, μ.map (X i) = uniformOn Set.univ) (k m : ℕ) :
    μ.real {ω | fresh k (fun i ↦ X i ω) ∧ missing (fun i ↦ X i ω) = m} = joint n k t m := by
  classical
  let W := Fin t → Fin n
  let F (ω : Ω) (i : Fin t) := X i ω
  let S : Finset W := univ.filter (fun w ↦ fresh k w ∧ missing w = m)
  have law := Combinatorics.BallsIntoBins.map_eq_uniformOn hX hi hu
  change μ.map F = uniformOn Set.univ at law
  have meas : AEMeasurable F μ := AEMeasurable.of_eval hX
  have event : {ω | fresh k (fun i ↦ X i ω) ∧ missing (fun i ↦ X i ω) = m} = F ⁻¹' (S : Set W) := by
    ext ω
    change _ ↔ F ω ∈ S
    simp only [S, mem_filter, mem_univ, true_and]
    rfl
  rw [event, measureReal_def, ← Measure.map_apply_of_aemeasurable meas S.measurableSet, law,
    uniformOn_univ, Measure.count_apply_finset, ENNReal.toReal_div]
  simp only [Fintype.card_fun, Fintype.card_fin, ENNReal.toReal_natCast,
    Nat.cast_pow]
  unfold joint
  change _ / (n : ℝ) ^ t = _ / _
  congr 1
  rw [show S.card = ∑ w : W, if fresh k w ∧ missing w = m then 1 else 0 from card_filter ..,
    Nat.cast_sum]
  apply sum_congr rfl
  intro w _
  by_cases h : fresh k w ∧ missing w = m
  · simp [h]
  · simp only [h, ite_false, Nat.cast_zero]

private abbrev good {n t : ℕ} (s : Finset (Fin n)) (k : ℕ) (w : Fin t → Fin n) :=
  fresh k w ∧ ∀ i, w i ∉ s

private def encode {n k l : ℕ} (s : Finset (Fin n)) :
    {w : Fin (k + l) → Fin n // good s k w} ≃ (Fin k ↪ (sᶜ : Finset (Fin n))) × (Fin l →
        (sᶜ : Finset (Fin n))) where
  toFun w := (⟨fun i ↦ ⟨w.1 (i.castAdd l), mem_compl.mpr (w.2.2 _)⟩, fun a b e ↦
      Fin.ext (congrArg (fun i : Fin (k + l) ↦
      i.val) (w.2.1 (a.castAdd l) (b.castAdd l) a.isLt b.isLt (congrArg Subtype.val e)))⟩, fun j ↦
      ⟨w.1 (j.natAdd k), mem_compl.mpr (w.2.2 _)⟩)
  invFun z := ⟨fun i ↦ (Fin.append z.1 z.2 i).val, by
    constructor
    · intro i j hi hj eq
      let a : Fin k := ⟨i.val, hi⟩
      let b : Fin k := ⟨j.val, hj⟩
      have ei : i = a.castAdd l := Fin.ext rfl
      have ej : j = b.castAdd l := Fin.ext rfl
      rw [ei, ej] at eq
      simp only [Fin.append_left] at eq
      have h := z.1.injective (Subtype.ext eq)
      exact Fin.ext (congrArg (fun i : Fin k ↦ i.val) h)
    · intro i
      exact mem_compl.mp (Fin.append z.1 z.2 i).property⟩
  left_inv := by
    intro w
    apply Subtype.ext
    funext i
    induction i using Fin.addCases <;> simp [Fin.append]
    rfl
  right_inv := by
    intro z
    apply Prod.ext
    · apply Function.Embedding.ext
      intro i
      apply Subtype.ext
      simp
    · funext i
      apply Subtype.ext
      simp
open scoped Classical in
private lemma good_sum {n k t} (s : Finset (Fin n)) (le : k ≤ t) :
    (∑ w : Fin t → Fin n, if good s k w then (1 : ℝ) else 0) = ((n - s.card).descFactorial k : ℝ) *
        (n - s.card : ℕ) ^ (t - k) := by
  classical
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le le
  have h := Fintype.card_congr (encode (k := k) (l := l) s)
  rw [Fintype.card_subtype] at h
  simp only [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
    card_compl, Fintype.card_fun] at h
  rw [Nat.add_sub_cancel_left]
  exact_mod_cast (show (∑ w : Fin (k + l) → Fin n, if good s k w then (1 : ℕ) else 0) =
      _ by simpa only [card_filter] using h)

noncomputable section

/-! ## Counting injections outside a prescribed set -/

private def moment (n k t j : ℕ) := (n.choose j : ℝ) * ((n - j).descFactorial k : ℝ) *
    ((n - j : ℕ) : ℝ) ^ (t - k) / (n : ℝ) ^ t

open scoped Classical in
private lemma bin_mom {n k t} (le : k ≤ t) (j : ℕ) :
    (∑ w : Fin t → Fin n, if fresh k w then ((missing w).choose j : ℝ) else 0) / (n : ℝ) ^ t =
        moment n k t j := by
  classical
  let T := (univ : Finset (Fin n)).powersetCard j
  have row (w : Fin t → Fin n) : (if fresh k w then ((missing w).choose j : ℝ) else 0) = ∑ s ∈ T,
      if good s k w then 1 else 0 := by
    by_cases h : fresh k w
    · rw [ite_eq_left h]
      have eq (s : Finset (Fin n)) : good s k w ↔ s ⊆ absent w := by
        constructor
        · intro z u hu
          apply mem_compl.mpr
          rintro he
          obtain ⟨i, _, rfl⟩ := mem_image.mp he
          exact z.2 i hu
        · intro z
          refine ⟨h, ?_⟩
          intro i hi
          exact (mem_compl.mp (z hi)) (mem_image_of_mem _ (mem_univ _))
      simp_rw [eq]
      have sub : T.filter (fun s ↦ s ⊆ absent w) = (absent w).powersetCard j := by
        ext s
        simp [T, mem_powersetCard, and_comm]
      have c := congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card sub)
      rw [card_filter, card_powersetCard, Nat.cast_sum] at c
      change ((absent w).card.choose j : ℝ) = _
      rw [← c]
      apply sum_congr rfl
      intro s _
      split_ifs <;> simp
    · simp [good, h]
  simp_rw [row]
  rw [sum_comm]
  simp_rw [good_sum _ le]
  unfold moment
  congr 1
  have same (s : Finset (Fin n)) (hs : s ∈ T) : s.card = j := (mem_powersetCard.mp hs).2
  rw [sum_congr rfl (fun s hs ↦ by rw [same s hs]), sum_const, nsmul_eq_mul]
  simp only [T, card_powersetCard, card_univ, Fintype.card_fin]
  ring

private lemma marg_zero (n t j) : moment n 0 t j = missingMoment n t j := by
  simp [moment, missingMoment, div_pow, mul_div_assoc]

private lemma joint_factor {n k t j} (le : k ≤ t) :
    moment n k t j = missingMoment n t j * survival (n - j) k := by
  unfold moment missingMoment survival
  rw [div_pow]
  by_cases z : n - j = 0
  · rw [z]
    cases k with
    | zero =>
      simp
      ring
    | succ k =>
      simp
  · have pow : ((n - j : ℕ) : ℝ) ^ t = ((n - j : ℕ) : ℝ) ^ k * ((n - j : ℕ) : ℝ) ^ (t - k) := by
      rw [← pow_add, Nat.add_sub_of_le le]
    rw [pow]
    field_simp

private lemma disjoint_choices (n k j : ℕ) :
    n.choose j * (n - j).descFactorial k = n.descFactorial k * (n - k).choose j := by
  induction k generalizing n with
  | zero =>
    simp
  | succ k ih =>
    cases n with
    | zero =>
      cases j <;> simp
    | succ n =>
      by_cases fit : j ≤ n
      · rw [Nat.succ_sub fit, Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ,
            Nat.succ_sub_succ]
        have h := Nat.choose_mul_succ_eq n j
        have H := congrArg (fun a ↦ a * (n - j).descFactorial k) h
        rw [mul_assoc (n + 1), ← ih n]
        rw [Nat.succ_sub fit] at H
        dsimp at H
        linear_combination - H
      · have z : n + 1 - j = 0 := by
          omega
        rw [z]
        simp only [Nat.zero_descFactorial_succ, mul_zero]
        rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 - (k + 1) < j), mul_zero]
open scoped Classical in
-- After $k$ distinct draws, the remaining $t-k$ draws must avoid each prescribed set of $j$
-- unseen labels.
/-- **Coupled binomial moments.** For $k\le t$ and every $j$,
$$n^{-t}\sum_{w\ \mathrm{fresh}}\binom{M(w)}{j}
  =\mathrm{survival}(n,k)\binom{n-k}{j}\Bigl(\frac{n-j}{n}\Bigr)^{t-k},$$
where the sum runs over the words $w:\mathrm{Fin}\,t\to\mathrm{Fin}\,n$ whose first $k$ letters are
pairwise distinct and $M(w)$ is the number of labels missing from $w$. Division by $n=0$ is read
as $0$, so the identity also holds for $n=0$.

Source: derived here by counting injections and unrestricted suffix words. -/
public theorem joint_moment {n k t : ℕ} (le : k ≤ t) (j : ℕ) :
    (∑ w : Fin t → Fin n, if fresh k w then ((missing w).choose j : ℝ) else 0) / (n : ℝ) ^ t =
    survival n k * ((n - k).choose j : ℝ) * (((n - j : ℕ) : ℝ) / n) ^ (t - k) := by
  rw [bin_mom le, moment, ← Nat.cast_mul, disjoint_choices, Nat.cast_mul, survival, div_pow,
    show (n : ℝ) ^ t = (n : ℝ) ^ k * (n : ℝ) ^ (t - k) by rw [← pow_add, Nat.add_sub_of_le le]]
  ring
/-! ## Inverting the missing-count moments -/

private lemma atom_sum {n k t : ℕ} (le : k ≤ t) (m : ℕ) :
    joint n k t m = ∑ j ∈ range (n + 1), moment n k t j * binomInvCoeff m j := by
  classical
  have row (w : Fin t → Fin n) : (if fresh k w ∧ missing w = m then (1 : ℝ) else 0) =
      ∑ j ∈ range (n + 1),
        (if fresh k w then ((missing w).choose j : ℝ) else 0) * binomInvCoeff m j := by
    have bd : missing w ≤ n := by
      simpa [missing] using card_le_univ (absent w)
    by_cases h : fresh k w
    · simp only [h, true_and, ite_true, sum_choose_mul_binomInvCoeff_of_le m (missing w) n bd]
    · simp [h]
  unfold joint
  simp_rw [row]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro j _
  rw [← bin_mom le, ← sum_mul]
  ring

/-- **Exact atom after a collision-free prefix.** For $k\le t$ and every $m$,
$$\mathrm{joint}(n,k,t,m)=\mathrm{survival}(n,k)\sum_{j=0}^{n}\binom{n-k}{j}
  \Bigl(\frac{n-j}{n}\Bigr)^{t-k}\binom jm(-1)^{j-m}.$$
Division by $n=0$ is read as $0$, so the identity also holds for $n=0$.

Source: derived here by finite binomial inversion in the §33.2 allocation model. -/
public theorem joint_atom {n k t : ℕ} (le : k ≤ t) (m : ℕ) : joint n k t m = survival n k *
    ∑ j ∈ range (n + 1), ((n - k).choose j : ℝ) * (((n - j : ℕ) : ℝ) / n) ^ (t - k) *
        ((j.choose m : ℝ) * (-1 : ℝ) ^ (j - m)) := by
  classical
  rw [atom_sum le, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← bin_mom le, joint_moment le]
  unfold binomInvCoeff
  ring

private def corrTerm (n k t m j : ℕ) :=
    missingAtomTerm n t m j * ((n : ℝ) * (survival (n - j) k - survival n k))

private lemma ordinary (n t m) : joint n 0 t m = ∑' j, missingAtomTerm n t m j := by
  rw [atom_sum (Nat.zero_le _)]
  simp_rw [marg_zero]
  symm
  apply tsum_eq_sum
  intro j hj
  have gt : n < j := by
    rw [mem_range] at hj
    omega
  simp [missingAtomTerm, missingMoment, Nat.choose_eq_zero_of_lt gt]

private lemma correction {n k t : ℕ} (le : k ≤ t) (m : ℕ) :
    (n : ℝ) * (joint n k t m - survival n k * joint n 0 t m) = ∑' j, corrTerm n k t m j := by
  rw [atom_sum le, atom_sum (Nat.zero_le _)]
  simp_rw [joint_factor le, marg_zero]
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  symm
  calc
    _ = ∑ j ∈ range (n + 1), corrTerm n k t m j := by
      apply tsum_eq_sum
      intro j hj
      have gt : n < j := by
        rw [mem_range] at hj
        omega
      simp [corrTerm, missingAtomTerm, missingMoment, Nat.choose_eq_zero_of_lt gt]
    _ = _ := by
      apply sum_congr rfl
      intro j _
      unfold corrTerm missingAtomTerm
      ring

/-! ## The birthday factor under exclusion of types -/

private def tri (k : ℕ) := (k : ℝ) * ((k : ℝ) - 1) / 2

private lemma tri_s (k) : tri (k + 1) = tri k + k := by
  unfold tri
  push_cast
  ring

private lemma sum_triangle (k : ℕ) : (∑ i ∈ range k, (i : ℝ)) = tri k := by
  induction k with
  | zero =>
    simp [tri]
  | succ k ih =>
    rw [sum_range_succ, ih, tri_s]

private lemma tri_pos (k) : 0 ≤ tri k := by
  rw [← sum_triangle]
  positivity

private lemma tri_lim {k : ℕ → ℕ} {a : ℝ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ tri (k n) / n) atTop (𝓝 (a ^ 2 / 2)) := by
  have h := (hk.mul (hk.sub (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))).div_const 2
  rw [sub_zero, ← sq] at h
  apply h.congr
  intro n
  unfold tri
  conv_rhs => rw [← Real.sq_sqrt (Nat.cast_nonneg n)]
  dsimp only [Function.comp_apply]
  ring

private def factor (n i : ℕ) : ℝ := ((n : ℝ) - i) / n

private lemma mass_prod {n k : ℕ} (fit : k ≤ n) : survival n k = ∏ i ∈ range k, factor n i := by
  unfold survival factor
  have hd : (n.descFactorial k : ℝ) = ∏ i ∈ range k, ((n : ℝ) - i) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact prod_congr rfl fun i hi ↦ Nat.cast_sub (by have := mem_range.mp hi; omega)
  rw [prod_div_distrib, prod_const, card_range, hd]

private lemma factor_pos {n i : ℕ} (lt : i < n) : 0 < factor n i :=
    div_pos (sub_pos.mpr (Nat.cast_lt.mpr lt)) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt lt))

private lemma mass_bounds {n k : ℕ} (h : k < n) :
    Real.exp (-tri k / (n - k : ℝ)) ≤ survival n k ∧ survival n k ≤ Real.exp (-tri k / n) := by
  have nk : (k : ℝ) < n := Nat.cast_lt.mpr h
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [mass_prod h.le]
  have pos := prod_pos (s := range k) (fun i hi ↦ factor_pos ((mem_range.mp hi).trans h))
  rw [← Real.le_log_iff_exp_le pos, ← Real.log_le_iff_le_exp pos, Real.log_prod (fun i hi ↦
    (factor_pos ((mem_range.mp hi).trans h)).ne'), ← sum_triangle, ← sum_neg_distrib, sum_div,
    sum_div]
  constructor <;> apply sum_le_sum <;> intro i hi <;> have ik : (i : ℝ) < k :=
      Nat.cast_lt.mpr (mem_range.mp hi)
  · apply le_trans _ (Real.one_sub_inv_le_log_of_pos (factor_pos ((mem_range.mp hi).trans h)))
    unfold factor
    rw [inv_div]
    have ix : 0 < (n : ℝ) - i := by
      linarith
    rw [show 1 - (n : ℝ) / (n - i) = -(i : ℝ) / (n - i) by field_simp; ring, neg_div, neg_div,
      neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith)
    linarith
  · apply (Real.log_le_sub_one_of_pos (factor_pos ((mem_range.mp hi).trans h))).trans
    unfold factor
    apply le_of_eq
    field_simp
    ring

private lemma mass_lim {k : ℕ → ℕ} {a : ℝ}
    (h : Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ survival n (k n)) atTop (𝓝 (Real.exp (-a ^ 2 / 2))) := by
  have t := (tri_lim h).neg
  have low := t.div ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_div_zero_of_div_sqrt h))
    (by norm_num)
  rw [sub_zero, div_one] at low
  rw [neg_div]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (Real.continuous_exp.continuousAt.tendsto.comp low)
      (Real.continuous_exp.continuousAt.tendsto.comp t) _ _ <;>
      filter_upwards [eventually_two_mul_add_lt (tendsto_div_zero_of_div_sqrt h)
        (tendsto_div_zero_of_div_sqrt h)] with n fit
  · apply le_trans _ (mass_bounds (by omega : k n < n)).1
    apply le_of_eq
    apply congrArg Real.exp
    change - (tri (k n) / n) / (1 - (k n : ℝ) / n) = _
    have p : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show 1 - (k n : ℝ) / n = (n - k n : ℝ) / n by field_simp]
    field_simp
  · exact (mass_bounds (by omega : k n < n)).2.trans_eq (by simp [neg_div])
-- Excluding j labels changes each birthday factor by the following relative loss.

private def d (n j i : ℕ) : ℝ := j * (i : ℝ) / (((n : ℝ) - j) * ((n : ℝ) - i))

private def total (n k j : ℕ) := ∑ i ∈ range k, d n j i

private def loss (n k j : ℕ) := 1 - ∏ i ∈ range k, (1 - d n j i)

private lemma ratio_row {n k j i : ℕ} (fit : k + j < n) (lt : i < k) :
    factor (n - j) i = factor n i * (1 - d n j i) := by
  have a : (k : ℝ) + j < n := by
    exact_mod_cast fit
  have b : (i : ℝ) < k := Nat.cast_lt.mpr lt
  have den : 0 < (n : ℝ) - j := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have den' : 0 < (n : ℝ) - i := by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold factor d
  rw [Nat.cast_sub (by omega : j ≤ n)]
  field_simp
  ring

private lemma delta_ok {n k j i : ℕ} (fit : k + j < n) (lt : i < k) :
    0 ≤ d n j i ∧ d n j i ≤ 1 := by
  have a : (k : ℝ) + j < n := by
    exact_mod_cast fit
  have b : (i : ℝ) < k := Nat.cast_lt.mpr lt
  constructor
  · unfold d
    apply div_nonneg (by positivity)
    exact mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith [Nat.cast_nonneg (α := ℝ) j])
  · have p := factor_pos (by omega : i < n - j)
    rw [ratio_row fit lt] at p
    have l := factor_pos (by omega : i < n)
    by_contra! no
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos l.le (by linarith : 1 - d n j i ≤ 0), p]

private lemma mass_change {n k j : ℕ} (fit : k + j < n) :
    survival (n - j) k - survival n k = -(survival n k) * loss n k j := by
  unfold loss
  rw [mass_prod (by omega : k ≤ n - j), mass_prod (by omega : k ≤ n), prod_congr rfl (fun i hi ↦
    ratio_row fit (mem_range.mp hi)), prod_mul_distrib]
  ring

private lemma total_bounds {n k j : ℕ} (fit : k + j < n) :
    (j : ℝ) * tri k / n ^ 2 ≤ total n k j ∧ total n k j ≤ j * tri k / (n - k - j : ℝ) ^ 2 := by
  have a : (k : ℝ) + j < n := by
    exact_mod_cast fit
  have pos : 0 < (n : ℝ) - k - j := by
    linarith
  unfold total
  rw [← sum_triangle, mul_sum, sum_div, sum_div]
  constructor <;> apply sum_le_sum <;> intro i hi <;> have b : (i : ℝ) ≤ k :=
      Nat.cast_le.mpr (mem_range.mp hi).le
  all_goals have v : 0 < (n : ℝ) - j := by linarith [Nat.cast_nonneg (α := ℝ) k]
  all_goals have w : 0 < (n : ℝ) - i := by linarith [Nat.cast_nonneg (α := ℝ) j]
  · apply div_le_div_of_nonneg_left (by positivity) (mul_pos v w)
    rw [sq]
    exact mul_le_mul (sub_le_self _ (Nat.cast_nonneg _)) (sub_le_self _ (Nat.cast_nonneg _)) w.le
        (Nat.cast_nonneg _)
  · apply div_le_div_of_nonneg_left (by positivity) (pow_pos pos _)
    rw [sq]
    apply mul_le_mul _ _ pos.le v.le <;>
      linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]

private lemma total_lim {k : ℕ → ℕ} {a : ℝ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a))
    (j : ℕ) : Tendsto (fun n : ℕ ↦ (n : ℝ) * total n (k n) j) atTop (𝓝 (j * (a ^ 2 / 2))) := by
  have v : Tendsto (fun n : ℕ ↦ (j : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have sm := tendsto_div_zero_of_div_sqrt hk
  have lo := (tri_lim hk).const_mul (j : ℝ)
  have den := ((tendsto_const_nhds (x := (1 : ℝ))).sub sm).sub v
  have hi := lo.div (den.pow 2) (by norm_num)
  norm_num only [sub_zero, one_pow, div_one] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi _ _ <;>
      filter_upwards [eventually_two_mul_add_lt sm v] with n hn <;>
      have p : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (total_bounds (by omega : k n + j < n)).1 p.le)
    apply le_of_eq
    field_simp
  · apply (mul_le_mul_of_nonneg_left (total_bounds (by omega : k n + j < n)).2 p.le).trans
    apply le_of_eq
    change _ = (_ * (_ / _)) / (1 - (k n : ℝ) / n - (j : ℝ) / n) ^ 2
    rw [show 1 - (k n : ℝ) / n - (j : ℝ) / n = (n - k n - j : ℝ) / n by field_simp]
    field_simp

private lemma loss_sieve {n k j : ℕ} (fit : k + j < n) :
    0 ≤ loss n k j ∧ loss n k j ≤ total n k j ∧ total n k j - loss n k j ≤ (total n k j) ^ 2 :=
    weierstrass_product_bounds (range k) (d n j) (fun _ hi ↦ delta_ok fit (mem_range.mp hi))

private lemma change_lim {k : ℕ → ℕ} {a : ℝ} (hk : Tendsto (fun n ↦ (k n : ℝ) /
    Real.sqrt n) atTop (𝓝 a)) (j : ℕ) : Tendsto (fun n : ℕ ↦ (n :
    ℝ) * (survival (n - j) (k n) - survival n (k n))) atTop (𝓝 (-(Real.exp (-a ^ 2 / 2)) * (j *
    (a ^ 2 / 2)))) := by
  have fit := eventually_two_mul_add_lt (tendsto_div_zero_of_div_sqrt hk)
    (tendsto_const_nhds.div_atTop (a := (j : ℝ)) tendsto_natCast_atTop_atTop)
  have v := total_lim hk j
  have e := (v.pow 2).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have lo := v.sub e
  rw [sub_zero] at lo
  have l : Tendsto (fun n : ℕ ↦ (n : ℝ) * loss n (k n) j) atTop (𝓝 (j * (a ^ 2 / 2))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo v _ _ <;> filter_upwards [fit] with n hn <;>
        have p : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    · obtain ⟨_, _, b⟩ := loss_sieve (by omega : k n + j < n)
      change _ - ((n : ℝ) * total n (k n) j) ^ 2 / n ≤ _
      rw [mul_pow, pow_two (n : ℝ), mul_assoc, mul_div_cancel_left₀ _ p.ne']
      nlinarith only [mul_le_mul_of_nonneg_left b p.le]
    · exact mul_le_mul_of_nonneg_left (loss_sieve (by omega : k n + j < n)).2.1 p.le
  apply ((mass_lim hk).neg.mul l).congr'
  filter_upwards [fit] with n hn
  rw [mass_change (by omega : k n + j < n)]
  ring

private lemma change_bd {n k j : ℕ} (hn : 2 * (k + j) < n) :
    ‖(n : ℝ) * (survival (n - j) k - survival n k)‖ ≤ 4 * j * (tri k / n) := by
  have fit : k + j < n := by
    omega
  have p : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have small : 2 * ((k : ℝ) + j) < n := by
    exact_mod_cast hn
  have mpos : 0 ≤ survival n k := by
    unfold survival
    positivity
  have ml : survival n k ≤ 1 := (mass_bounds (by omega : k < n)).2.trans
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (tri_pos k)) p.le))
  have ⟨lp, lt, _⟩ := loss_sieve fit
  rw [mass_change fit, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg p.le,
    abs_of_nonneg mpos, abs_of_nonneg lp]
  apply (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left lp ml).trans (lt.trans
      (total_bounds fit).2)) p.le).trans
  have ds : (n : ℝ) / 2 ≤ (n : ℝ) - k - j := by
    linarith
  have z := div_le_div_of_nonneg_left (show 0 ≤ (j : ℝ) * tri k from
      mul_nonneg (Nat.cast_nonneg _) (tri_pos k)) (show 0 < ((n : ℝ) /
      2) ^ 2 by positivity) (pow_le_pow_left₀ (by positivity) ds 2)
  apply (mul_le_mul_of_nonneg_left z p.le).trans_eq
  field_simp
  ring

/-! ## Missing-type coefficients at the cover window -/

private lemma eventually_fits {k t : ℕ → ℕ} {x c : ℝ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 x))
    (ht : Tendsto (fun n ↦ centeredCoverTime n (t n)) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, k n ≤ t n := by
  have h := ht.add_atTop (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [h.eventually_ge_atTop 1,
      (tendsto_div_zero_of_div_sqrt hk).eventually_lt_const zero_lt_one,
      eventually_gt_atTop 0] with n H K N
  change centeredCoverTime n (t n) + Real.log n ≥ 1 at H
  unfold centeredCoverTime at H
  rw [sub_add_cancel] at H
  have p : 0 < (n : ℝ) := Nat.cast_pos.mpr N
  rw [div_lt_one p] at K
  rw [ge_iff_le, one_le_div p] at H
  exact_mod_cast K.le.trans H

private lemma survival_unit (n k : ℕ) : 0 ≤ survival n k ∧ survival n k ≤ 1 := by
  unfold survival
  constructor
  · positivity
  · by_cases z : n = 0
    · subst n
      cases k <;> simp
    · apply (div_le_one (by positivity)).mpr
      exact_mod_cast Nat.descFactorial_le_pow n k

/-! ## Summing the first-order corrections -/

private lemma marked_series (x : ℝ) : HasSum (fun j : ℕ ↦ j * expTerm x j) (x * Real.exp x) := by
  let f (j : ℕ) := (j : ℝ) * expTerm x j
  have h : HasSum (fun j ↦ f (j + 1)) (x * Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    apply ((NormedSpace.expSeries_div_hasSum_exp x).mul_left x).congr_fun
    intro j
    unfold f expTerm
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
  simpa [f] using (hasSum_nat_add_iff 1).mp h

private lemma marked_inv (x : ℝ) (m : ℕ) :
    HasSum (fun j : ℕ ↦ (j : ℝ) * (expTerm x j * binomInvCoeff m j))
      (((m : ℝ) - x) * poissonWeight x m) := by
  have h := ((hasSum_expTerm_mul_binomInvCoeff x m).mul_left (m : ℝ)).sub
    ((hasSum_expTerm_mul_binomInvCoeff x (m + 1)).mul_left (m + 1 : ℝ))
  rw [show (m : ℝ) * poissonWeight x m - (m + 1) * poissonWeight x (m + 1) = (m - x) *
    poissonWeight x m by
      unfold poissonWeight expTerm; rw [pow_succ, Nat.factorial_succ]; push_cast; field_simp] at h
  apply h.congr_fun
  intro j
  rcases lt_trichotomy m j with lt | eq | lt
  · have ch := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq j m)
    simp only [Nat.cast_mul, Nat.cast_succ, Nat.cast_sub lt.le] at ch
    unfold binomInvCoeff
    rw [show j - m = (j - (m + 1)) + 1 by omega, pow_succ]
    linear_combination expTerm x j * (-1 : ℝ) ^ (j - (m + 1)) * ch
  · subst j
    simp [binomInvCoeff]
  · simp [binomInvCoeff, Nat.choose_eq_zero_of_lt lt,
      Nat.choose_eq_zero_of_lt (show j < m + 1 by omega)]
-- Uniform summable majorant, valid also when j is large relative to n.

private lemma uniform_bd {t : ℕ → ℕ} {c : ℝ}
    (h : Tendsto (fun n ↦ centeredCoverTime n (t n)) atTop (𝓝 c))
    (m : ℕ) :
    ∀ᶠ n in atTop, ∀ j, ‖missingAtomTerm n (t n) m j‖ ≤ expTerm (2 * Real.exp (1 - c)) j := by
  filter_upwards [h.eventually_const_lt (show c - 1 < c by linarith),
      eventually_gt_atTop 0] with n hn np
  intro j
  unfold missingAtomTerm
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by unfold missingMoment; positivity),
    Real.norm_eq_abs]
  apply (mul_le_mul (missingMoment_le_expTerm np) (abs_binomInvCoeff_le ..) (abs_nonneg _)
    (by unfold expTerm; positivity)).trans
  unfold expTerm
  rw [mul_pow, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  apply Real.exp_monotone
  linarith

private lemma ordinary_lim {t : ℕ → ℕ} {c : ℝ}
    (ht : Tendsto (fun n ↦ centeredCoverTime n (t n)) atTop (𝓝 c))
    (m : ℕ) : Tendsto (fun n ↦ joint n 0 (t n) m) atTop (𝓝 (poissonWeight (Real.exp (-c)) m)) := by
  simp_rw [ordinary]
  rw [←(hasSum_expTerm_mul_binomInvCoeff (Real.exp (-c)) m).tsum_eq]
  apply tendsto_tsum_of_dominated_convergence
    (show Summable (expTerm (2 * Real.exp (1 - c))) from Real.summable_pow_div_factorial _) _
    (uniform_bd ht m)
  intro j
  exact (tendsto_missingMoment ht j).mul_const _

private lemma corr_lim {k t : ℕ → ℕ} {x c : ℝ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 x))
    (ht : Tendsto (fun n ↦ centeredCoverTime n (t n)) atTop (𝓝 c)) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (joint n (k n) (t n) m - survival n (k n) *
        joint n 0 (t n) m)) atTop
      (𝓝 (Real.exp (-x ^ 2 / 2) * (x ^ 2 / 2) * ((Real.exp (-c)) - (m : ℝ)) *
          poissonWeight (Real.exp (-c)) m)) := by
  let A := x ^ 2 / 2
  let u := Real.exp (-c)
  let B := 2 * Real.exp (1 - c)
  let H := 4 * (A + 1)
  let g (j : ℕ) := (-Real.exp (-A) * A) * ((j : ℝ) * (expTerm u j * binomInvCoeff m j))
  have point (j : ℕ) : Tendsto (fun n ↦ corrTerm n (k n) (t n) m j) atTop (𝓝 (g j)) := by
    have v := ((tendsto_missingMoment ht j).mul_const (binomInvCoeff m j)).mul (change_lim hk j)
    change Tendsto (fun n : ℕ ↦ missingMoment n (t n) j * binomInvCoeff m j * ((n : ℝ) *
        (survival (n - j) (k n) - survival n (k n)))) _ _
    convert v using 2
    unfold g A u
    rw [neg_div]
    ring
  have bound : ∀ᶠ n in atTop, ∀ j, ‖corrTerm n (k n) (t n) m j‖ ≤ H * ((j : ℝ) * expTerm B j) := by
    filter_upwards [uniform_bd ht m, (tri_lim hk).eventually_lt_const (show x ^ 2 / 2 < A +
        1 by dsimp [A]; linarith),
        (tendsto_div_zero_of_div_sqrt hk).eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num),
        eventually_gt_atTop 0] with n C T K np
    intro j
    have p : 0 < (n : ℝ) := Nat.cast_pos.mpr np
    rw [div_lt_iff₀ p] at K
    have delta : ‖(n : ℝ) * (survival (n - j) (k n) - survival n (k n))‖ ≤ H * j := by
      by_cases fit : 2 * (k n + j) < n
      · apply (change_bd fit).trans
        unfold H
        nlinarith only [mul_le_mul_of_nonneg_left T.le (Nat.cast_nonneg (α := ℝ) j)]
      · have big : (n : ℝ) ≤ 2 * ((k n : ℝ) + j) := by
          exact_mod_cast (Nat.le_of_not_gt fit)
        have z := survival_unit (n - j) (k n)
        have w := survival_unit n (k n)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg p.le]
        have one : |survival (n - j) (k n) - survival n (k n)| ≤ 1 :=
            abs_le.mpr ⟨by linarith [z.1, w.2], by linarith [z.2, w.1]⟩
        apply (mul_le_of_le_one_right p.le one).trans
        dsimp [H, A]
        nlinarith only [K, big, mul_nonneg (sq_nonneg x) (Nat.cast_nonneg (α := ℝ) j)]
    unfold corrTerm
    rw [norm_mul]
    apply (mul_le_mul (C j) delta (norm_nonneg _) (by unfold expTerm; positivity)).trans_eq
    ring
  have lim := tendsto_tsum_of_dominated_convergence ((marked_series B).summable.mul_left H) point
      bound
  have val := (marked_inv u m).mul_left (-Real.exp (-A) * A)
  change HasSum g _ at val
  rw [val.tsum_eq] at lim
  convert lim.congr' (Eventually.mono (eventually_fits hk ht) (fun n hn ↦
      (correction hn m).symm)) using 2
  unfold A u
  rw [neg_div]
  ring

open scoped Classical in
/-- **Probability of a collision-free prefix.** For $n\ge1$ and $k\le t$, the number of words
$w:\mathrm{Fin}\,t\to\mathrm{Fin}\,n$ whose first $k$ letters are pairwise distinct, divided by
$n^t$, equals `survival n k`.

Source: derived here, in the independent allocation model of Frieze–Karoński §33.2. -/
public theorem prefix_survival {n k t : ℕ} (hn : 0 < n) (le : k ≤ t) :
    (∑ w : Fin t → Fin n, if fresh k w then (1 : ℝ) else 0) / (n : ℝ) ^ t = survival n k := by
  have h := joint_moment (n := n) le 0
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
    div_self (show (n : ℝ) ≠ 0 by positivity), one_pow] at h
  exact h

/-- **Same-stream cover event.** Let $X_0,X_1,\ldots$ be labels and $\mu$ a measure under which
the first $t$ draws $X_0,\ldots,X_{t-1}$ are independent, a.e.-measurable and uniform on $n$
labels; by `iIndepFun.isProbabilityMeasure`, $\mu$ is then a probability measure. The
probability that the first $\min(k,t)$ draws are pairwise distinct and `collectionTime X ≤ t` is
`joint n k t 0`.

Source: derived here from `CouponCollector.collectionTime` and the uniform word law. -/
public theorem iid_cover {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n t : ℕ} (X : ℕ → Ω → Fin n) (hx : ∀ i : Fin t, AEMeasurable (X i) μ)
    (hi : iIndepFun (fun i : Fin t ↦ X i) μ) (hu : ∀ i : Fin t, μ.map (X i) =
        uniformOn Set.univ) (k : ℕ) :
    μ.real {ω | fresh k (fun i : Fin t ↦ X i ω) ∧ CouponCollector.collectionTime X ω ≤ t} =
        joint n k t 0 := by
  simp_rw [cover_iff]
  exact iid_joint (fun i : Fin t ↦ X i) hx hi hu k 0

private lemma pm (u : ℝ≥0) (m : ℕ) : poissonWeight u m = (poissonMeasure u).real {m} := by
  rw [poissonMeasure_real_singleton]
  unfold poissonWeight expTerm
  ring

/-- **Two-scale joint law.** Suppose $k_n/\sqrt n\to x$ and $t_n/n-\log n\to c$, and let
$\pi_m$ be the Poisson probability of $m$ with mean $e^{-c}$. Then
$\mathrm{survival}(n,k_n)\to e^{-x^2/2}$, $\mathrm{joint}(n,0,t_n,m)\to\pi_m$ and
$\mathrm{joint}(n,k_n,t_n,m)\to e^{-x^2/2}\pi_m$.

Source: derived here from the finite-word joint law. -/
public theorem window_law {k t : ℕ → ℕ} {x c : ℝ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 x))
    (ht : Tendsto (fun n : ℕ ↦ (t n : ℝ) / n - Real.log n) atTop (𝓝 c)) (m : ℕ) :
    let π := (poissonMeasure ⟨Real.exp (-c), (Real.exp_pos _).le⟩).real {m}
    Tendsto (fun n ↦ survival n (k n)) atTop (𝓝 (Real.exp (-(x ^ 2 / 2)))) ∧
    Tendsto (fun n ↦ joint n 0 (t n) m) atTop (𝓝 π) ∧
    Tendsto (fun n ↦ joint n (k n) (t n) m) atTop (𝓝 (Real.exp (-(x ^ 2 / 2)) * π)) := by
  dsimp only
  erw [← pm]
  have o := ordinary_lim ht m
  refine ⟨?_, o, ?_⟩
  · simpa only [neg_div] using mass_lim hk
  · have d := (corr_lim hk ht m).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have v := d.add ((mass_lim hk).mul o)
    rw [zero_add, neg_div] at v
    apply v.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
    ring

/-- **First correction to independence.** Suppose $k_n/\sqrt n\to x$ and
$t_n/n-\log n\to c$, let $\lambda=e^{-c}$ and let $\pi_m=e^{-\lambda}\lambda^m/m!$. Then
$n\bigl(\mathrm{joint}(n,k_n,t_n,m)/\mathrm{survival}(n,k_n)-\mathrm{joint}(n,0,t_n,m)\bigr)
\to(x^2/2)(\lambda-m)\pi_m$ and
$n\bigl(\mathrm{joint}(n,k_n,t_n,m)-\mathrm{survival}(n,k_n)\,\mathrm{joint}(n,0,t_n,m)\bigr)
\to e^{-x^2/2}(x^2/2)(\lambda-m)\pi_m$.

Source: derived here by the first-order comparison of birthday products under exclusions. -/
public theorem dependence_limit {k t : ℕ → ℕ} {x c : ℝ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 x))
    (ht : Tendsto (fun n : ℕ ↦ (t n : ℝ) / n - Real.log n) atTop (𝓝 c)) (m : ℕ) :
    let u := Real.exp (-c)
    let π := (poissonMeasure ⟨u, (Real.exp_pos _).le⟩).real {m}
    let v := (x ^ 2 / 2) * (u - m) * π
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (joint n (k n) (t n) m /
        survival n (k n) - joint n 0 (t n) m)) atTop (𝓝 v) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (joint n (k n) (t n) m - survival n (k n) *
        joint n 0 (t n) m)) atTop (𝓝 (Real.exp (-(x ^ 2 / 2)) * v)) := by
  dsimp only
  erw [← pm]
  let G := Real.exp (-(x ^ 2 / 2))
  let v := (x ^ 2 / 2) * (Real.exp (-c) - m) * poissonWeight (Real.exp (-c)) m
  have mass : Tendsto (fun n ↦ survival n (k n)) atTop (𝓝 G) := by
    simpa only [G, neg_div] using mass_lim hk
  have corr := corr_lim hk ht m
  rw [show Real.exp (-x ^ 2 / 2) * (x ^ 2 / 2) * (Real.exp (-c) - m) *
    poissonWeight (Real.exp (-c)) m = G * v by unfold G v; rw [neg_div]; ring] at corr
  refine ⟨?_, corr⟩
  have pos : 0 < G := Real.exp_pos _
  have d := corr.div mass pos.ne'
  rw [mul_div_cancel_left₀ _ pos.ne'] at d
  apply d.congr'
  filter_upwards [mass.eventually_const_lt pos] with n hn
  change ((n : ℝ) * (_ - _ * _)) / survival n (k n) = _
  field_simp

/-- **First repeat and completion.** Suppose $k_n/\sqrt n\to x$ and $t_n/n-\log n\to c$.
Then $\mathrm{joint}(n,k_n,t_n,0)\to e^{-x^2/2}\,G(c)$, where $G$ is the standard Gumbel CDF
(`gumbelCDF 0 1`).

Source: derived here as the case $m=0$; the Gumbel CDF is the existing library function. -/
public theorem cover_window {k t : ℕ → ℕ} {x c : ℝ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 x))
    (ht : Tendsto (fun n : ℕ ↦ (t n : ℝ) / n - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n ↦ joint n (k n) (t n) 0) atTop (𝓝 (Real.exp (-(x ^ 2 / 2)) *
        gumbelCDF 0 1 c)) := by
  have h := (window_law hk ht 0).2.2
  erw [poissonMeasure_real_singleton] at h
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at h
  unfold gumbelCDF
  simp only [sub_zero, div_one]
  exact_mod_cast h

end

end MathlibExt.Probability.CouponFirstRepeatLastMissing
