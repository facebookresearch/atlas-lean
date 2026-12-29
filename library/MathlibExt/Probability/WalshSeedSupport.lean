/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-!
# Higher-order support bounds from binary Walsh characters

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5(2)–(3), p. 75. The exercise asks for cardinality bounds under pairwise
independence. The weighted higher-order binary inequalities and equality conditions are proved
here; they are not assertions stated by the exercise.
-/

open Finset Fintype

namespace MathlibExt.Probability.WalshSeedSupport

variable {I Ω : Type*} [DecidableEq I] [Fintype Ω]

/-- **Uniform binary marginals on weighted seeds.** For each set of at most $k$ coordinates,
every prescribed bit pattern has mass $2^{-|S|}$. Seed weights are nonnegative reals;
the empty pattern has mass one. Distinct seeds need not give distinct rows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5(2), p. 75, asks about pairwise independent families. Here independence of all
restrictions through a specified order uses weighted probabilities. -/
@[expose] public noncomputable def Wise (k : ℕ) (p : Ω → ℝ) (x : Ω → I → Bool) : Prop :=
  (∀ s, 0 ≤ p s) ∧
  ∀ (S : Finset I), S.card ≤ k → ∀ a : S → Bool,
    ∑ s ∈ univ.filter (fun s ↦ (fun i : S ↦ x s i) = a), p s = 1 / 2 ^ S.card

-- The Walsh sign of a row on `S`: one sign per selected bit, `-1` for true and `+1` for false.
-- It is the same product as `StatMech.Probability.khc_walshChar` in CSLibExt; it stays private
-- here so that this file adds no second public Walsh character (and no second page).
private noncomputable def walsh (S : Finset I) (r : I → Bool) : ℝ :=
  ∏ i ∈ S, if r i then -1 else 1

omit [DecidableEq I] in
private theorem factor {k : ℕ} {p : Ω → ℝ} {x : Ω → I → Bool} (h : Wise k p x)
    (S : Finset I) (hs : S.card ≤ k) (f : I → Bool → ℝ) :
    (∑ s, p s * ∏ i ∈ S, f i (x s i)) = ∏ i ∈ S, ((f i true + f i false) / 2) := by
  classical
  let r (s : Ω) (i : S) := x s i
  rw [← sum_fiberwise univ r]
  calc _ = ∑ a : S → Bool, (1 / 2 ^ S.card) * ∏ i : S, f i (a i) := by
             apply Finset.sum_congr rfl; intro a _; rw [← h.2 S hs a, sum_mul]
             apply Finset.sum_congr rfl; intro s hs; congr 1
             rw [← (mem_filter.mp hs).2]; exact (prod_attach S _).symm
       _ = _ := by
         rw [← mul_sum, ← Fintype.prod_sum, prod_div_distrib]
         simp [div_eq_mul_inv, mul_comm, prod_attach S (fun i ↦ f i true + f i false)]

omit [DecidableEq I] in
private theorem self_mul (S : Finset I) (r : I → Bool) : walsh S r * walsh S r = 1 := by
  rw [walsh, ← prod_mul_distrib]; apply Finset.prod_eq_one; intro i _; cases r i <;> norm_num

/-- **Orthogonality through the union size.** Let the seed weights $p$ and rows $x$ satisfy
`Wise` $k$, and let $S,T$ be finite coordinate sets with $|S∪T|≤k$. Write
$\chi_S(r)=\prod_{i\in S}\epsilon(r_i)$ for the Walsh character of a row $r$, where
$\epsilon(\mathrm{true})=-1$ and $\epsilon(\mathrm{false})=1$. Then
$\sum_s p(s)\,\chi_S(x_s)\chi_T(x_s)$ is $1$ if $S=T$ and $0$ otherwise.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5(2), p. 75, suggests orthogonality for individual bits. The product-character
calculation here applies also to higher-order independence. -/
public theorem orthogonal {k : ℕ} {p : Ω → ℝ} {x : Ω → I → Bool} (h : Wise k p x)
    (S T : Finset I) (hu : (S ∪ T).card ≤ k) :
    (∑ s, p s * ((∏ i ∈ S, if x s i then (-1 : ℝ) else 1) *
      (∏ i ∈ T, if x s i then (-1 : ℝ) else 1))) = if S = T then 1 else 0 := by
  classical
  change (∑ s, p s * (walsh S (x s) * walsh T (x s))) = _
  let v (U : Finset I) (i : I) (b : Bool) : ℝ := if i ∈ U then (if b then -1 else 1) else 1
  have eqn (s) : (∏ i ∈ S ∪ T, v S i (x s i) * v T i (x s i)) = walsh S (x s) * walsh T (x s) := by
    rw [prod_mul_distrib]; simp only [v, Finset.prod_ite_mem, walsh]; simp
  simp_rw [← eqn]; rw [factor h _ hu (fun i b ↦ v S i b * v T i b)]
  by_cases he : S = T
  · subst T; simp only [ite_true, union_idempotent]
    apply Finset.prod_eq_one; intro i hi; simp [v, hi]
  · rw [ite_eq_right he]
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by simpa [Finset.ext_iff] using he
    by_cases hs : i ∈ S
    · have ht : i ∉ T := fun ht ↦ hi (iff_of_true hs ht)
      exact prod_eq_zero (mem_union_left _ hs) (by simp [v, hs, ht])
    · have ht : i ∈ T := by by_contra hn; exact hi (iff_of_false hs hn)
      exact prod_eq_zero (mem_union_right _ ht) (by simp [v, hs, ht])

/-- **Projection kernel.** For a finite family $C$ of finite coordinate sets and two rows
$a,b$, the kernel is $\sum_{S\in C}\chi_S(a)\chi_S(b)$, where
$\chi_S(r)=\prod_{i\in S}\epsilon(r_i)$ with $\epsilon(\mathrm{true})=-1$ and
$\epsilon(\mathrm{false})=1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5(2), p. 75, hints at pairwise sign vectors. Here this sum evaluates the
orthogonal projection test for a whole family of characters. -/
@[expose] public noncomputable def kernel (C : Finset (Finset I)) (a b : I → Bool) : ℝ :=
  ∑ S ∈ C, (∏ i ∈ S, if a i then (-1 : ℝ) else 1) * (∏ i ∈ S, if b i then (-1 : ℝ) else 1)

omit [DecidableEq I] in
private theorem kernel_eq (C : Finset (Finset I)) (a b : I → Bool) :
    kernel C a b = ∑ S ∈ C, walsh S a * walsh S b := rfl

/-- **Exact kernel energy, local atom and rigidity.** Let $p,x$ satisfy `Wise` $k$, let
$C$ be a nonempty family of finite coordinate sets with $|S∪T|≤k$ for all $S,T\in C$, and let
$a$ be a seed. Then the weighted second moment $\sum_s p(s)\,K(x_a,x_s)^2$ of the kernel of
$C$ based at the row of $a$ equals $|C|$; the weight of the single seed $a$ satisfies
$p(a)|C|≤1$; and if $p(a)|C|=1$, then $K(x_a,x_b)=0$ for every seed $b≠a$ with $p(b)>0$,
including a seed $b$ whose row equals that of $a$. The bounds concern individual seed weights,
not the total weight of seeds sharing a row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5(2)–(3), p. 75, asks only for pairwise family size bounds. The exact energy,
local bound and equality equations are proved here. -/
public theorem projection {k : ℕ} {p : Ω → ℝ} {x : Ω → I → Bool} (h : Wise k p x)
    (C : Finset (Finset I)) (hc : C.Nonempty) (hu : ∀ S ∈ C, ∀ T ∈ C, (S ∪ T).card ≤ k) (a : Ω) :
    let K := kernel C (x a)
    (∑ s, p s * K (x s) ^ 2) = (C.card : ℝ) ∧ p a * C.card ≤ 1 ∧
      (p a * C.card = 1 → ∀ b, b ≠ a → 0 < p b → K (x b) = 0) := by
  classical
  intro K
  have pair (S T : Finset I) (hs : S ∈ C) (ht : T ∈ C) :
      (∑ s, p s * ((walsh S (x a) * walsh S (x s)) * (walsh T (x a) * walsh T (x s)))) =
        if S = T then 1 else 0 := by
    calc _ = (walsh S (x a) * walsh T (x a)) * ∑ s, p s * (walsh S (x s) * walsh T (x s)) := by
              rw [mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
         _ = _ := by rw [show (∑ s, p s * (walsh S (x s) * walsh T (x s))) = _ from
                orthogonal h S T (hu S hs T ht)]; split_ifs with he <;> simp_all [self_mul]
  have energy : (∑ s, p s * K (x s) ^ 2) = (C.card : ℝ) := by
    simp only [K, kernel_eq, sq, Finset.sum_mul_sum]; simp only [mul_sum]
    rw [sum_comm]; simp_rw [sum_comm (s := univ) (t := C)]
    calc _ = ∑ S ∈ C, ∑ T ∈ C, if S = T then (1 : ℝ) else 0 := by
               apply Finset.sum_congr rfl; intro S hs; apply Finset.sum_congr rfl; intro T ht
               exact pair S T hs ht
         _ = _ := by simp
  let V (s : Ω) := p s * K (x s) ^ 2
  have vn (s) : 0 ≤ V s := mul_nonneg (h.1 s) (sq_nonneg _)
  have diag : K (x a) = (C.card : ℝ) := by simp [K, kernel_eq, self_mul]
  have va : V a = p a * C.card ^ 2 := by simp [V, diag]
  have tot : (∑ s, V s) = C.card := energy
  have pos : 0 < (C.card : ℝ) := by exact_mod_cast card_pos.mpr hc
  have le := single_le_sum (fun s _ ↦ vn s) (mem_univ a); rw [va, tot] at le
  have hl : (p a * C.card) * C.card ≤ 1 * C.card := by nlinarith
  refine ⟨energy, (mul_le_mul_iff_left₀ pos).mp hl, ?_⟩
  intro ha b hba hb
  have sum0 := sum_erase_add univ V (mem_univ a); rw [tot, va] at sum0
  have zero : ∑ s ∈ univ.erase a, V s = 0 := by nlinarith [congrArg (· * (C.card : ℝ)) ha]
  have := (sum_eq_zero_iff_of_nonneg (fun s _ ↦ vn s)).mp zero b (mem_erase.mpr ⟨hba, mem_univ b⟩)
  exact (sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left hb.ne'))

private def ball (U : Finset I) (t : ℕ) := U.powerset.filter fun S ↦ S.card ≤ t

omit [DecidableEq I] in
private theorem ball_card (U : Finset I) (t : ℕ) :
    (ball U t).card = ∑ j ∈ range (t + 1), U.card.choose j := by
  have h := sum_card_fiberwise_eq_card_filter U.powerset (range (t + 1)) Finset.card
  simpa only [ball, mem_range, Nat.lt_succ_iff, ← powersetCard_eq_filter,
    card_powersetCard] using h.symm

omit [DecidableEq I] in
private theorem support {k : ℕ} {p : Ω → ℝ} {x : Ω → I → Bool} (h : Wise k p x) (D : ℕ)
    (hb : ∀ a, p a * D ≤ 1) : D ≤ (univ.filter fun a ↦ 0 < p a).card := by
  classical
  have hm : ∑ s, p s = 1 := by simpa [funext_iff] using h.2 ∅ (by simp) (fun _ ↦ false)
  let P := univ.filter fun a ↦ 0 < p a
  have hn : ∑ s ∈ P, p s = 1 := by
    rw [← hm]; apply Finset.sum_subset (filter_subset ..); intro s _ hn
    exact le_antisymm (le_of_not_gt (fun he ↦ hn (mem_filter.mpr ⟨mem_univ _, he⟩))) (h.1 s)
  have hh := sum_le_sum (s := P) (fun s _ ↦ hb s)
  rw [← sum_mul, hn, one_mul] at hh; simpa [P] using hh

omit [DecidableEq I] in
/-- **Even binary Rao bound.** Let $U$ be a finite set of $n$ coordinates, $t$ a natural
number, and let $p,x$ satisfy `Wise` $2t$. With $D=\sum_{j=0}^t\binom nj$, every single seed
$a$ has weight with $p(a)D≤1$, and the number of seeds of positive weight is at least $D$.
Seeds are counted individually: two seeds may have the same row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5(2), p. 75, asks for $n+1$ at pairwise order. Here the binomial sum and the
nonuniform point-mass inequality hold for every $t$. -/
public theorem even_bound {p : Ω → ℝ} {x : Ω → I → Bool} (U : Finset I) (t : ℕ)
    (h : Wise (2 * t) p x) : let D := ∑ j ∈ range (t + 1), U.card.choose j
    (∀ a, p a * D ≤ 1) ∧ D ≤ (univ.filter fun a ↦ 0 < p a).card := by
  classical
  intro D
  have ne : (ball U t).Nonempty := ⟨∅, by simp [ball]⟩
  have bound : ∀ a, p a * D ≤ 1 := by
    intro a; rw [show D = (ball U t).card from (ball_card ..).symm]
    apply (projection h _ ne _ a).2.1
    intro S hS T hT; have := (mem_filter.mp hS).2; have := (mem_filter.mp hT).2
    exact (card_union_le ..).trans (by omega)
  exact ⟨bound, support h D bound⟩

omit [DecidableEq I] in
/-- **Odd binary Rao bound.** Let $U$ be a finite set of $m$ coordinates, $z$ a coordinate
not in $U$, $t$ a natural number, and let $p,x$ satisfy `Wise` $(2t+1)$. With
$D=2\sum_{j=0}^t\binom mj$, every single seed $a$ has weight with $p(a)D≤1$, and the number
of seeds of positive weight is at least $D$. Seeds are counted individually: two seeds may have
the same row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5(2)–(3), p. 75, asks only pairwise lower bounds. This distinguished-coordinate
refinement is proved here for nonuniform binary laws. -/
public theorem odd_bound {p : Ω → ℝ} {x : Ω → I → Bool} (U : Finset I) {z : I} (hz : z ∉ U)
    (t : ℕ) (h : Wise (2 * t + 1) p x) : let D := 2 * ∑ j ∈ range (t + 1), U.card.choose j
    (∀ a, p a * D ≤ 1) ∧ D ≤ (univ.filter fun a ↦ 0 < p a).card := by
  classical
  intro D; let B := ball U t; let C := B ∪ B.image (insert z)
  have absent (S) (hS : S ∈ B) : z ∉ S := fun he ↦ hz (mem_powerset.mp (mem_filter.mp hS).1 he)
  have dis : Disjoint B (B.image (insert z)) := by
    rw [disjoint_left]; intro S hS hi; obtain ⟨T, _, rfl⟩ := mem_image.mp hi
    exact absent _ hS (mem_insert_self ..)
  have inj : Set.InjOn (insert z) (B : Set (Finset I)) := by
    intro S hs T ht he
    simpa [absent S hs, absent T ht] using congrArg (fun K : Finset I ↦ K.erase z) he
  have count : C.card = D := by
    simp [C, card_union_of_disjoint dis, card_image_of_injOn inj, B, ball_card, D, two_mul]
  have ne : C.Nonempty := ⟨∅, mem_union_left _ (by simp [B, ball])⟩
  have desc (S) (hS : S ∈ C) : ∃ T ∈ B, S ⊆ insert z T := by
    rcases mem_union.mp hS with hS | hS
    · exact ⟨S, hS, subset_insert ..⟩
    · obtain ⟨T, ht, rfl⟩ := mem_image.mp hS; exact ⟨T, ht, Subset.rfl⟩
  have bound (a) : p a * D ≤ 1 := by
    rw [← count]; apply (projection h _ ne _ a).2.1
    intro S hs T ht; obtain ⟨A, ha, hs⟩ := desc S hs; obtain ⟨B', hb, ht⟩ := desc T ht
    have sub : S ∪ T ⊆ insert z (A ∪ B') := by grind
    have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2
    have hh := card_union_le A B'
    exact (card_le_card sub).trans ((card_insert_le ..).trans (by omega))
  exact ⟨bound, support h D bound⟩

omit [DecidableEq I] in
private theorem distance_kernel (U : Finset I) (t : ℕ) (r s : I → Bool) :
    let d := (U.filter fun i ↦ r i ≠ s i).card
    kernel (ball U t) r s = ∑ j ∈ range (t + 1),
      (((1 - Polynomial.X : Polynomial ℝ) ^ d * (1 + Polynomial.X) ^ (U.card - d)).coeff j) := by
  classical
  intro d
  let v (i : I) : ℝ := (if r i then -1 else 1) * (if s i then -1 else 1)
  have split (i) : 1 + Polynomial.C (v i) * Polynomial.X =
      if r i ≠ s i then 1 - Polynomial.X else 1 + Polynomial.X := by
    cases hr : r i <;> cases hs : s i <;> simp [v, hr, hs, sub_eq_add_neg]
  have gen : (1 - Polynomial.X : Polynomial ℝ) ^ d * (1 + Polynomial.X) ^ (U.card - d) =
      ∑ S ∈ U.powerset, Polynomial.C (walsh S r * walsh S s) * Polynomial.X ^ S.card := by
    have hd := card_filter_add_card_filter_not (s := U) (fun i ↦ r i ≠ s i)
    have count : (U.filter fun i ↦ ¬r i ≠ s i).card = U.card - d := by
      exact Nat.eq_sub_of_add_eq (by simpa [d, add_comm] using hd)
    calc _ = ∏ i ∈ U, (1 + Polynomial.C (v i) * Polynomial.X) := by
               simp_rw [split]; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, count]
         _ = _ := by
               rw [prod_one_add]; apply Finset.sum_congr rfl; intro S _
               simp only [prod_mul_distrib, Finset.prod_const, ← map_prod, v, walsh]
  rw [gen]; simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [sum_comm]; simp [kernel_eq, ball, sum_filter]

omit [DecidableEq I] in
/-- **Distance equation at a maximal even-order atom.** On $n=|U|$ binary coordinates
assume $2t$-wise uniformity and $p(a)\sum_{j≤t}\binom nj=1$. Every other positive seed $b$
has distance $d$ from $a$ on $U$ satisfying a polynomial equation: the sum of the first
$t+1$ coefficients of $(1-X)^d(1+X)^{n-d}$ is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5(2), p. 75, asks for a pairwise size bound. This higher-order equality condition
uses the generating polynomial of the Walsh kernel. -/
public theorem rigid {p : Ω → ℝ} {x : Ω → I → Bool} (U : Finset I) (t : ℕ)
    (h : Wise (2 * t) p x) (a b : Ω) (ha : p a * (∑ j ∈ range (t + 1), U.card.choose j : ℕ) = 1)
    (hne : b ≠ a) (hb : 0 < p b) : let d := (U.filter fun i ↦ x a i ≠ x b i).card
    (∑ j ∈ range (t + 1), (((1 - Polynomial.X : Polynomial ℝ) ^ d *
        (1 + Polynomial.X) ^ (U.card - d)).coeff j)) = 0 := by
  classical
  dsimp only; rw [← distance_kernel U t (x a) (x b)]
  apply (projection h (ball U t) ⟨∅, by simp [ball]⟩ _ a).2.2 _ b hne hb
  · intro S hs T ht; have := (mem_filter.mp hs).2; have := (mem_filter.mp ht).2
    exact (card_union_le ..).trans (by omega)
  · simpa only [ball_card] using ha

omit [DecidableEq I] in
/-- **Saturation forces equal masses on the positive support.** Let $p,x$ satisfy `Wise` $k$
and let $D$ be a natural number with $p(s)D≤1$ for every seed $s$. If exactly $D$ seeds have
positive weight, then $p(a)D=1$ for every seed $a$ with $p(a)>0$. Seeds are counted
individually, not rows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5(2), p. 75, asks for a family size lower bound. This saturation statement for
nonuniform weights follows by summing the nonnegative deficits. -/
public theorem saturated {k D : ℕ} {p : Ω → ℝ} {x : Ω → I → Bool} (h : Wise k p x)
    (hb : ∀ s, p s * D ≤ 1) (hc : (univ.filter fun s ↦ 0 < p s).card = D) (a : Ω) (ha : 0 < p a) :
    p a * D = 1 := by
  classical
  let P := univ.filter fun s ↦ 0 < p s
  have hm : ∑ s, p s = 1 := by simpa [funext_iff] using h.2 ∅ (by simp) (fun _ ↦ false)
  have hn : ∑ s ∈ P, p s = 1 := by
    rw [← hm]; apply Finset.sum_subset (filter_subset ..); intro s _ hn
    exact le_antisymm (le_of_not_gt (fun he ↦ hn (mem_filter.mpr ⟨mem_univ _, he⟩))) (h.1 s)
  have zero : ∑ s ∈ P, (1 - p s * D) = 0 := by
    rw [sum_sub_distrib, ← sum_mul, hn, sum_const, one_mul, nsmul_eq_mul, mul_one, hc]; simp
  have := (sum_eq_zero_iff_of_nonneg (fun s _ ↦ sub_nonneg.mpr (hb s))).mp zero a
    (mem_filter.mpr ⟨mem_univ _, ha⟩)
  linarith

end MathlibExt.Probability.WalshSeedSupport
