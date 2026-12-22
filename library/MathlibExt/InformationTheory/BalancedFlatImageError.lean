/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovMixing
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random balanced tables on one fixed flat source

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Proposition 6.12, p. 175. The source chooses an unrestricted random function and gives a
high-probability bound. The balanced permutation model, its exact mean and its finite-population
corrections are derived here and are not attributed to the proposition.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.BalancedFlatImageError

open Finset MathlibExt.Probability.MarkovMixing

variable {X Y : Type*} [Fintype X] [DecidableEq X]

/-- **Mean over all population permutations.** Include every bijection with the same weight;
there is at least the identity permutation even for an empty population.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.12, p. 175, chooses independent function labels. The uniform permutation used here
is a different probability space. -/
noncomputable def avg (f : Equiv.Perm X → ℝ) : ℝ := (∑ π, f π) / Fintype.card (Equiv.Perm X)

omit [Fintype X] [DecidableEq X] in
private lemma transporter [Finite X] (U V : Finset X) (h : U.card = V.card) :
    ∃ e : Equiv.Perm X, U.map e.toEmbedding = V := by
  classical
  let _ := Fintype.ofFinite X
  let a : U ≃ V := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨a.extendSubtype, eq_of_subset_of_card_le ?_ (by simp [h])⟩
  intro z hz; obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
  exact (a.extendSubtype_apply_of_mem x hx) ▸ (a ⟨x,hx⟩).2

/-- **Permuting a fixed subset gives the uniform slice.** A statistic of the image of a fixed
$K$-subset under the random permutation averages to its ordinary mean over all $K$-subsets.
No transitivity or sampling-without-replacement assumption is supplied as a hypothesis.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.12, p. 175, restricts a random function to one support. Here uniformity on the
subset slice is derived for a random permutation instead. -/
theorem slice (U : Finset X) (f : Finset X → ℝ) :
    avg (fun π ↦ f (U.map π.toEmbedding)) =
      (∑ V ∈ univ.powersetCard U.card, f V) / (Fintype.card X).choose U.card := by
  classical
  let A := (univ : Finset X).powersetCard U.card
  let orbit (V : Finset X) := ∑ π : Equiv.Perm X, f (V.map π.toEmbedding)
  have constant V (hV : V ∈ A) : orbit V = orbit U := by
    obtain ⟨e,he⟩ := transporter U V (mem_powersetCard.mp hV).2.symm
    rw [← he]; dsimp only [orbit]; simp_rw [map_map]
    exact Equiv.sum_comp (Equiv.mulRight e) (fun π : Equiv.Perm X ↦ f (U.map π.toEmbedding))
  have perm (π : Equiv.Perm X) : (∑ V ∈ A, f (V.map π.toEmbedding)) = ∑ V ∈ A, f V := by
    have he : A.map (mapEmbedding π.toEmbedding).toEmbedding = A := by
      rw [show A = _ from rfl, ← powersetCard_map, univ_map_equiv_to_embedding]
    simpa only [sum_map, mapEmbedding_apply, RelEmbedding.coe_toEmbedding] using
      congrArg (fun T : Finset (Finset X) ↦ ∑ V ∈ T, f V) he
  have H : (A.card : ℝ) * orbit U = Fintype.card (Equiv.Perm X) * ∑ V ∈ A, f V := by
    calc
      _ = ∑ V ∈ A, orbit V := by rw [sum_congr rfl constant]; simp
      _ = _ := by dsimp only [orbit]; rw [sum_comm]; simp [perm]
  have hc : A.card = (Fintype.card X).choose U.card := by simp [A]
  have ha : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨U,mem_powersetCard.mpr
    ⟨subset_univ _,rfl⟩⟩)
  have hP : (0 : ℝ) < Fintype.card (Equiv.Perm X) := Nat.cast_pos.mpr Fintype.card_pos
  change orbit U / _ = (∑ V ∈ A, f V) / _; rw [← hc, div_eq_div_iff hP.ne' ha.ne']; linarith

private lemma ways (B : Finset X) {K j : ℕ} (hj : j ≤ K) :
    #((univ.powersetCard K).filter fun V ↦ (V ∩ B).card = j) =
      B.card.choose j * (Fintype.card X - B.card).choose (K-j) := by
  classical
  let P := B.powersetCard j ×ˢ Bᶜ.powersetCard (K-j)
  have splitU (a b : Finset X) (ha : a ⊆ B) (hb : b ⊆ Bᶜ) :
      (a ∪ b) ∩ B = a ∧ (a ∪ b) \ B = b := by
    constructor <;> ext x <;> simp only [mem_inter, mem_union, mem_sdiff] <;> grind [mem_compl]
  have hc := card_nbij' (s := (univ.powersetCard K).filter fun V ↦ (V ∩ B).card = j) (t := P)
    (fun V ↦ (V ∩ B, V \ B)) (fun p ↦ p.1 ∪ p.2) (by
      intro V hv; obtain ⟨hV,hc⟩ := mem_filter.mp hv
      have hn := (mem_powersetCard.mp hV).2
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,hc⟩,
        mem_powersetCard.mpr ⟨fun x hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2, by
          change (V \ B).card = K-j; have := card_sdiff_add_card_inter V B; omega⟩⟩) (by
      rintro ⟨a,b⟩ h; obtain ⟨ha,hb⟩ := mem_product.mp h
      obtain ⟨ha,na⟩ := mem_powersetCard.mp ha; obtain ⟨hb,nb⟩ := mem_powersetCard.mp hb
      have hd : Disjoint a b := disjoint_left.mpr fun x hx hx' ↦ (mem_compl.mp (hb hx')) (ha hx)
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
      · rw [card_union_of_disjoint hd,na,nb]; omega
      · exact (congrArg card (splitU a b ha hb).1).trans na) (by
      intro V _; ext x; simp) (by
      rintro ⟨a,b⟩ h; obtain ⟨ha,hb⟩ := mem_product.mp h
      exact Prod.ext (splitU a b (mem_powersetCard.mp ha).1 (mem_powersetCard.mp hb).1).1
        (splitU a b (mem_powersetCard.mp ha).1 (mem_powersetCard.mp hb).1).2)
  simpa [P, card_compl] using hc

/-- **Hypergeometric probability mass.** Sampling $K\le N$ distinct points from $N$ of which
$D$ are marked gives this mass at $0\le j\le K$. Impossible counts contribute zero because
the corresponding binomial coefficient vanishes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.12, p. 175, uses independent labels. The two binomial coefficients here count
sampling without replacement and are not from the proposition. -/
noncomputable def hyper (N D K j : ℕ) : ℝ := D.choose j * (N-D).choose (K-j) / (N.choose K : ℝ)

/-- **Actual shuffled bucket law.** For any fixed source subset and any fixed marked bucket,
the average of an arbitrary real score of the number of shuffled source points in that bucket
is its hypergeometric mean. This applies to a general finite population, even for empty subsets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.12, p. 175, fixes the source but not the output bucket sizes. The exact
fixed-bucket law of the permutation model is proved here. -/
theorem bucket_law (U B : Finset X) (g : ℕ → ℝ) :
    avg (fun π ↦ g ((U.map π.toEmbedding) ∩ B).card) =
      ∑ j ∈ range (U.card+1), hyper (Fintype.card X) B.card U.card j * g j := by
  classical
  rw [slice U (fun T ↦ g (T ∩ B).card)]
  have h := sum_fiberwise_of_maps_to' (s := univ.powersetCard U.card) (t := range (U.card+1))
    (g := fun V ↦ (V ∩ B).card) (fun V hv ↦ mem_range.mpr (by
      have := card_le_card (inter_subset_left (s₁ := V) (s₂ := B))
      have := (mem_powersetCard.mp hv).2
      omega)) g
  rw [← h, sum_div]; apply sum_congr rfl; intro j hj
  simp only [sum_const, nsmul_eq_mul, ways B (Nat.le_of_lt_succ (mem_range.mp hj)), hyper,
    Nat.cast_mul]; ring

/-- **Output law of a shuffled coloring on a flat source.** For a finite set $U$ of population
points, a permutation $\pi$ and a coloring, the mass of a color $y$ is the number of points of
$\pi(U)$ with color $y$, divided by $|U|$; it is identically zero when $U$ is empty. For
nonempty $U$ this is the law of the color of $\pi(x)$ for $x$ uniform on $U$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.12, p. 175, chooses a random function instead. The flat-input output law here is
for a uniformly shuffled fixed coloring. -/
noncomputable def mass [DecidableEq Y] (color : X → Y) (U : Finset X) (π : Equiv.Perm X)
    (y : Y) : ℝ :=
  ((U.map π.toEmbedding ∩ univ.filter (color · = y)).card : ℝ) / U.card

private lemma count_sum [Fintype Y] [DecidableEq Y] (color : X → Y) (T : Finset X) :
    (∑ y, (T ∩ univ.filter (color · = y)).card) = T.card := by
  have eqs y : T ∩ univ.filter (color · = y) = T.filter (color · = y) := by ext; simp
  simp_rw [eqs]; rw [sum_card_fiberwise_eq_card_filter]; simp

private lemma avg_sum {A : Type*} [Fintype A] (f : A → Equiv.Perm X → ℝ) :
    avg (fun π ↦ ∑ a, f a π) = ∑ a, avg (f a) := by simp only [avg, ← sum_div]; rw [sum_comm]

private lemma avg_div (f : Equiv.Perm X → ℝ) (v : ℝ) : avg (fun π ↦ f π / v) = avg f / v := by
  simp only [avg, ← sum_div]; ring

/-- **Exact expected total variation.** For a nonempty fixed support of size $K$ and a
coloring of the population with $M$ output symbols, each with exactly $D$ population points,
the expected total variation distance from uniform over a uniform random permutation is
$M/(2K)$ times the mean absolute deviation of one hypergeometric count about $K/M$. The finite
sum includes its zero and impossible counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.12, p. 175, gives an iid-table high-probability bound. This formula is the mean
distance of a without-replacement table, not the book's ensemble. -/
theorem expected_tv [Fintype Y] [DecidableEq Y] (color : X → Y) (U : Finset X)
    (hu : U.Nonempty) (D : ℕ) (bal : ∀ y, #{x | color x = y} = D) :
    let M : ℝ := Fintype.card Y
    let K := U.card
    avg (fun π ↦ tvDist (mass color U π) (fun _ ↦ M⁻¹)) =
      M / (2*K) * ∑ j ∈ range (K+1), hyper (Fintype.card X) D K j * |j-K/M| := by
  intro M K; have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hu.card_pos
  let B y := univ.filter (color · = y)
  let g (j : ℕ) := |(j : ℝ)-K/M|
  have hd π : tvDist (mass color U π) (fun _ ↦ M⁻¹) =
      (∑ y, g ((U.map π.toEmbedding) ∩ B y).card) / (2*K) := by
    have h y : |mass color U π y - M⁻¹| = g ((U.map π.toEmbedding) ∩ B y).card / K := by
      unfold mass; change |(((U.map π.toEmbedding ∩ B y).card : ℝ) / K) - M⁻¹| = _
      rw [div_sub' hk.ne', abs_div, abs_of_pos hk]; simp [g, div_eq_mul_inv]
    rw [tvDist_eq_sum_abs_sub_div_two]; simp_rw [h]; rw [← sum_div]; ring
  simp_rw [hd]; rw [avg_div, avg_sum]; simp_rw [bucket_law, show ∀ y, (B y).card = D from bal]
  simp [M,g]; ring

private lemma factorMoment (U B : Finset X) {a : ℕ} (ha : a ≤ U.card) :
    (∑ T ∈ univ.powersetCard U.card, ((T ∩ B).card.choose a)) =
      B.card.choose a * (Fintype.card X-a).choose (U.card-a) := by
  classical
  have he (T : Finset X) : (T ∩ B).card.choose a =
      ∑ W ∈ B.powersetCard a, (if W ⊆ T then 1 else 0) := by
    rw [← card_powersetCard, sum_boole]; congr 1; ext W
    simp [mem_powersetCard, subset_inter_iff]; tauto
  simp_rw [he]; rw [sum_comm]
  have H (W : Finset X) (hw : W ∈ B.powersetCard a) := card_filter_powersetCard_subset W univ
    U.card (subset_univ _) (by rw [(mem_powersetCard.mp hw).2]; exact ha)
  simp only [sum_boole, Nat.cast_id]; rw [sum_congr rfl fun W hw ↦ (H W hw).trans (by rw [card_univ,
    (mem_powersetCard.mp hw).2])]; simp

private lemma moment (U B : Finset X) {a : ℕ} (ha : a ≤ Fintype.card X) :
    avg (fun π ↦ (((U.map π.toEmbedding ∩ B).card.choose a : ℕ) : ℝ)) =
      B.card.choose a * U.card.choose a / ((Fintype.card X).choose a : ℝ) := by
  rw [slice U (fun T ↦ ((T ∩ B).card.choose a : ℝ)), ← Nat.cast_sum]
  have hN := Nat.choose_pos (card_le_univ U); have hA := Nat.choose_pos ha
  by_cases h : a ≤ U.card
  · rw [factorMoment U B h,
      div_eq_div_iff (Nat.cast_ne_zero.mpr hN.ne') (Nat.cast_ne_zero.mpr hA.ne')]
    exact_mod_cast (show _ = B.card.choose a * U.card.choose a * (Fintype.card X).choose U.card by
      have H := Nat.choose_mul (n := Fintype.card X) h
      nlinarith only [congrArg (fun z ↦ B.card.choose a * z) H])
  · have he T (ht : T ∈ univ.powersetCard U.card) : (T ∩ B).card.choose a = 0 := by
      apply Nat.choose_eq_zero_of_lt; have := card_le_card (inter_subset_left (s₁ := T) (s₂ := B))
      rw [(mem_powersetCard.mp ht).2] at this; omega
    simp [sum_eq_zero he, Nat.choose_eq_zero_of_lt (by omega : U.card < a)]

private lemma two (n : ℕ) : 2*(n.choose 2 : ℝ) = (n : ℝ)*(n-1) := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1; simp only [Nat.choose_one_right] at h
    have H : (n+1 : ℕ)*(n : ℝ) = ((n+1).choose 2 : ℝ)*2 := by exact_mod_cast h
    push_cast at H ⊢; linarith

/-- **Finite-population correction.** For $N>1$ points with $D$ copies of each of $M>0$
outputs, a shuffled nonempty $K$-point flat source has expected squared deviation from uniform
$(1-1/M)(N-K)/(K(N-1))$, summed over all outputs. In particular the entire-population flat
source has zero quadratic error.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.12, p. 175, treats random functions. Here counting marked singletons and distinct
pairs gives the correction for a shuffled balanced population. -/
theorem squared [Fintype Y] [Nonempty Y] [DecidableEq Y] (color : X → Y) (U : Finset X)
    (hu : U.Nonempty) (D : ℕ) (bal : ∀ y, #{x | color x = y} = D) (hn : 1 < Fintype.card X) :
    let N : ℝ := Fintype.card X
    let M : ℝ := Fintype.card Y
    let K : ℝ := U.card
    avg (fun π ↦ ∑ y, (mass color U π y - M⁻¹)^2) = (1-M⁻¹)/K * ((N-K)/(N-1)) := by
  intro N M K; have hk : 0 < K := Nat.cast_pos.mpr hu.card_pos
  have hm : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hN : 1 < N := by dsimp [N]; exact_mod_cast hn
  have hbal : Fintype.card Y * D = Fintype.card X := by
    simpa [bal] using count_sum color univ
  have hrel : M*(D : ℝ) = N := by dsimp [M,N]; exact_mod_cast hbal
  have hP : (0 : ℝ) < Fintype.card (Equiv.Perm X) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg_sum]
  have each y : avg (fun π ↦ (mass color U π y - M⁻¹)^2) =
      M⁻¹*(1-M⁻¹)/K*((N-K)/(N-1)) := by
    let B := univ.filter (color · = y); let a (π : Equiv.Perm X) := (U.map π.toEmbedding ∩ B).card
    have H := moment U B (a := 1) (by omega)
    simp only [Nat.choose_one_right, B, bal] at H
    change avg (fun π ↦ (a π : ℝ)) = D*K/N at H
    have J := moment U B (a := 2) hn; simp only [B, bal] at J
    change avg (fun π ↦ ((a π).choose 2 : ℝ)) = _ at J
    have H2 z : (z.choose 2 : ℝ) = (z : ℕ)*(z-1 : ℝ)/2 := by linarith [two z]
    rw [H2 D, H2 U.card, H2 (Fintype.card X)] at J
    let P : ℝ := Fintype.card (Equiv.Perm X)
    have he π : (mass color U π y - M⁻¹)^2 =
        (2*((a π).choose 2 : ℝ) + a π)/K^2 - (2*M⁻¹/K)*(a π) + (M⁻¹)^2 := by
      change ((a π : ℝ)/K - M⁻¹)^2 = _; rw [H2]; field_simp; ring
    dsimp only [avg] at H J ⊢; change (∑ π, _) / P = _
    have H' : (∑ π, (a π : ℝ)) = D*K/N*P := (div_eq_iff hP.ne').mp H
    change _ / P = ((D : ℝ)*(D-1)/2)*(K*(K-1)/2)/(N*(N-1)/2) at J
    have J' := (div_eq_iff hP.ne').mp J
    simp_rw [he]; rw [sum_add_distrib, sum_sub_distrib, ← sum_div, sum_add_distrib, ← mul_sum,
      ← mul_sum, H', J']; simp only [sum_const, card_univ, nsmul_eq_mul]
    have hd : (D : ℝ) = N/M := (eq_div_iff hm.ne').mpr (by linarith [mul_comm M (D : ℝ)])
    dsimp only [P]; rw [hd]; field_simp [(sub_pos.mpr hN).ne']; ring
  simp_rw [each]; simp only [sum_const, card_univ, nsmul_eq_mul]
  change M * _ = _; field_simp

/-- **Sparse supports: the mean missing fraction.** Let every one of the $M$ colors have
exactly $D$ of the $N$ population points, and let the source have size $K$ with $1\le K\le M$.
The expected TV over a uniform permutation is exactly the probability a specified color is never
sampled, $\binom{N-D}{K}/\binom NK$, with zero numerator when avoidance is impossible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.12, p. 175, concerns independent labels; this empty-bin identity is for sampling
without replacement, not the iid empty-bin probability. -/
theorem sparse [Fintype Y] [Nonempty Y] [DecidableEq Y] (color : X → Y) (U : Finset X)
    (hu : U.Nonempty) (D : ℕ) (bal : ∀ y, #{x | color x = y} = D)
    (small : U.card ≤ Fintype.card Y) :
    avg (fun π ↦ tvDist (mass color U π) (fun _ ↦ (Fintype.card Y : ℝ)⁻¹)) =
      ((Fintype.card X-D).choose U.card : ℝ) / (Fintype.card X).choose U.card := by
  let B y := univ.filter (color · = y)
  let u := (Fintype.card Y : ℝ)⁻¹
  have hk : 0 < (U.card : ℝ) := Nat.cast_pos.mpr hu.card_pos
  have hm : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  let miss (a : ℕ) := if a = 0 then u else 0
  have H π : tvDist (mass color U π) (fun _ ↦ u) = ∑ y, miss (U.map π.toEmbedding ∩ B y).card := by
    have he y : |mass color U π y - u| = mass color U π y - u +
        2 * miss (U.map π.toEmbedding ∩ B y).card := by
      by_cases hz : (U.map π.toEmbedding ∩ B y).card = 0
      · have he0 : mass color U π y = 0 := by
          change ((U.map π.toEmbedding ∩ B y).card : ℝ) / U.card = 0; simp [hz]
        rw [he0, zero_sub, abs_neg, abs_of_nonneg (inv_nonneg.mpr hm.le)]; simp [miss, hz]; ring
      · have h : u ≤ mass color U π y := (inv_anti₀ hk (Nat.cast_le.mpr small)).trans (by
          have h1 : (1 : ℝ) ≤ (U.map π.toEmbedding ∩ B y).card :=
            Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hz)
          simpa [mass, B] using div_le_div_of_nonneg_right h1 hk.le)
        simp [miss, hz, abs_of_nonneg (sub_nonneg.mpr h)]
    have mass1 : (∑ y, mass color U π y) = 1 := by
      simp only [mass, ← sum_div, ← Nat.cast_sum, count_sum, card_map, div_self hk.ne']
    rw [tvDist_eq_sum_abs_sub_div_two]; simp_rw [he]
    simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      u, mul_inv_cancel₀ hm.ne', mass1]; ring
  change avg (fun π ↦ tvDist (mass color U π) (fun _ ↦ u)) = _
  simp_rw [H]; rw [avg_sum]; simp_rw [bucket_law, show ∀ y, (B y).card = D from bal]
  simp [miss, mul_ite, hyper, u, div_eq_mul_inv, hm.ne', mul_left_comm, mul_comm]

end MathlibExt.InformationTheory.BalancedFlatImageError
