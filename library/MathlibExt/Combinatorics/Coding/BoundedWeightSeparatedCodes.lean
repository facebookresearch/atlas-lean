/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Probability.Concentration.BoundedDifferences
import Mathlib.Tactic

/-!
# Positive-rate separated codes inside a Hamming ball

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.9(1)–(3), pp. 153–154.
-/

public section

namespace MathlibExt.Combinatorics.Coding.BoundedWeightSeparatedCodes

open Finset Real

private def mass {A : Type*} {m : ℕ} (w : A → ℝ) (x : Fin m → A) := ∏ i, w (x i)

private theorem factored {A : Type*} [Fintype A] {m : ℕ} (w : A → ℝ) (g : Fin m → A → ℝ) :
    (∑ x, mass w x * ∏ j, g j (x j)) = ∏ j, ∑ a, w a * g j a := by
  simpa only [mass, prod_mul_distrib] using (Fintype.prod_sum (fun j a ↦ w a * g j a)).symm

private theorem total {A : Type*} [Fintype A] (w : A → ℝ) (hw : ∑ a, w a = 1) (m : ℕ) :
    ∑ x : Fin m → A, mass w x = 1 := by
  simpa [hw] using (factored w fun (_ : Fin m) _ ↦ 1)

private theorem one {A : Type*} [Fintype A] {m : ℕ} (w : A → ℝ) (hw : ∑ a, w a = 1)
    (i : Fin m) (g : A → ℝ) : (∑ x, mass w x * g (x i)) = ∑ a, w a * g a := by
  let G (j : Fin m) (a : A) := if j = i then g a else 1
  have hj (j : Fin m) : (∑ a, w a * G j a) = if j = i then ∑ a, w a * g a else 1 := by
    by_cases h : j = i <;> simp [G, h, hw]
  have he := factored w G
  simp_rw [hj] at he
  simpa [G] using he

private theorem two {A : Type*} [Fintype A] {m : ℕ} (w : A → ℝ) (hw : ∑ a, w a = 1)
    (i j : Fin m) (hij : i ≠ j) (g f : A → ℝ) :
    (∑ x, mass w x * (g (x i) * f (x j))) = (∑ a, w a * g a) * ∑ a, w a * f a := by
  let G (k : Fin m) (a : A) := (if k = i then g a else 1) * (if k = j then f a else 1)
  have hk (k : Fin m) : (∑ a, w a * G k a) = (if k = i then ∑ a, w a * g a else 1) *
      (if k = j then ∑ a, w a * f a else 1) := by
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [G]
  have he := factored w G
  simp_rw [hk, G, prod_mul_distrib] at he
  simpa using he

private theorem agree {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ} (w : A → ℝ)
    (hw : ∑ a, w a = 1) (i j : Fin m) (hij : i ≠ j) :
    (∑ x, mass w x * (if x i = x j then 1 else 0)) = ∑ a, w a ^ 2 := by
  let pin (a b : A) : ℝ := if b = a then 1 else 0
  have hpin (a b : A) : (if a = b then (1 : ℝ) else 0) = ∑ t, pin t a * pin t b := by
    simp [pin, eq_comm]
  have he (a : A) : (∑ x : Fin m → A, mass w x * (pin a (x i) * pin a (x j))) = w a ^ 2 := by
    rw [two w hw i j hij]; simp [pin, mul_ite, sq]
  simp_rw [hpin, mul_sum]
  rw [sum_comm, sum_congr rfl fun a _ ↦ he a]

-- Hoeffding on iid columns, applied to a count of columns satisfying a predicate.
private theorem count_tail {A : Type*} [Fintype A] [Nonempty A] {n : ℕ} (hn : 0 < n)
    (w : A → ℝ) (h₀ : ∀ a, 0 ≤ w a) (h₁ : ∑ a, w a = 1) (P : A → Prop) [DecidablePred P]
    {p t : ℝ} (hp : (∑ a, w a * (if P a then 1 else 0)) = p) (ht : 0 < t) :
    (∑ x : Fin n → A with (p + t) * n ≤ (univ.filter fun i ↦ P (x i)).card, mass w x) ≤
      exp (-2 * t ^ 2 * n) := by
  let g (a : A) : ℝ := if P a then 1 else 0
  let f (x : Fin n → A) := ∑ i, g (x i)
  have hf (x : Fin n → A) : f x = (univ.filter fun i ↦ P (x i)).card := sum_boole ..
  have hm : (∑ x, mass w x * f x) = n * p := by
    simp only [f, mul_sum]; rw [sum_comm]
    simp_rw [one w h₁ _ g]; simp only [g, hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have lip (i : Fin n) (x y : Fin n → A) (h : ∀ j, j ≠ i → x j = y j) : |f x - f y| ≤ 1 := by
    have he : (∑ j ∈ univ.erase i, g (x j)) = ∑ j ∈ univ.erase i, g (y j) :=
      sum_congr rfl fun j hj ↦ congrArg g (h j (ne_of_mem_erase hj))
    simp only [f, ← sum_erase_add _ _ (mem_univ i), he, add_sub_add_left_eq_sub]
    dsimp [g]; split_ifs <;> norm_num
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb := mcdiarmid_product (n := n) (fun _ ↦ w) (fun _ ↦ h₀) (fun _ ↦ h₁) f
    (fun _ ↦ 1) (by simp) (by simpa using hn') (t * n) (mul_pos ht hn') lip
  have he : (fun x : Fin n → A ↦ t * n ≤ f x - ∑ y, mass w y * f y) =
      (fun x ↦ (p + t) * n ≤ (univ.filter fun i ↦ P (x i)).card) := by
    funext x; rw [hm, hf]; apply propext; constructor <;> intro h <;> linarith
  change (∑ x ∈ univ.filter (fun x ↦ t * n ≤ f x - ∑ y, mass w y * f y), mass w x) ≤ _ at hb
  have hfilter := filter_congr (s := univ) (fun x _ ↦ Iff.of_eq (congrFun he x))
  rw [hfilter] at hb
  exact hb.trans_eq (by congr 1; simp; field_simp)

private noncomputable def symWeight {A : Type*} [Fintype A] [Zero A] [DecidableEq A]
    (u : ℝ) (a : A) : ℝ :=
  if a = 0 then 1 - u else u / (Fintype.card A - 1)

/-- **Disagreement for two independent symmetric symbols.** For an alphabet of size $q\ge2$
with one marked zero, each draw has mass $1-u$ on zero and $u/(q-1)$ on each other symbol,
where $0\le u\le1$. The disagreement probability is $2u-qu^2/(q-1)$. The expression uses real
subtraction; it describes this sampling law, not an adversarial distance bound.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.9(2), p. 153, asks for codes at distance near
$2\rho-q\rho^2/(q-1)$. The exact disagreement probability for the chosen symmetric sampling law
at parameter $u$ is derived here. -/
noncomputable def disagreement (q : ℕ) (u : ℝ) : ℝ := 2 * u - q * u ^ 2 / (q - 1)

private theorem sym_calc (A : Type*) [Fintype A] [Zero A] [DecidableEq A]
    (hq : 2 ≤ Fintype.card A) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    (∀ a : A, 0 ≤ symWeight u a) ∧ (∑ a : A, symWeight u a) = 1 ∧
    (∑ a : A, symWeight u a * (if a ≠ 0 then 1 else 0)) = u ∧
    (∑ a : A, symWeight u a ^ 2) = 1 - disagreement (Fintype.card A) u := by
  have hd : (0 : ℝ) < Fintype.card A - 1 := by
    have : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast hq
    linarith
  have sum0 (f : A → ℝ) (a : ℝ) (h : ∀ i ≠ (0 : A), f i = a) :
      ∑ i, f i = (Fintype.card A - 1 : ℝ) * a + f 0 := by
    rw [← sum_erase_add _ _ (mem_univ (0 : A)), sum_congr rfl fun i hi ↦ h i (ne_of_mem_erase hi)]
    simp [card_erase_of_mem, Nat.cast_sub (show 1 ≤ Fintype.card A by omega)]
  have cancel : (Fintype.card A - 1 : ℝ) * (u / (Fintype.card A - 1)) = u := by field_simp
  refine ⟨fun a ↦ ite_nonneg (sub_nonneg.mpr hu.2) (div_nonneg hu.1 hd.le), ?_, ?_, ?_⟩
  · rw [sum0 (symWeight u) _ (fun i hi ↦ ite_eq_right hi), cancel]; simp [symWeight]
  · rw [sum0 _ (u / (Fintype.card A - 1)) (by intro i hi; simp [symWeight, hi]), cancel]
    simp
  · rw [sum0 _ ((u / (Fintype.card A - 1)) ^ 2) (by intro i hi; simp [symWeight, hi])]
    simp only [symWeight, ↓reduceIte, disagreement]
    field_simp; ring

/-- **Separated codewords in a single bounded-weight ball.**
Let $A$ be a finite alphabet of size $q\ge2$ with decidable equality and a distinguished zero.
Fix positive length $n$, natural $M$, and real $0\le u<\rho\le1$. Set $\theta=2u-qu^2/(q-1)$
and choose $0<\eta<\theta$. If $M\exp(-2n(\rho-u)^2)+M^2\exp(-2n\eta^2)<1$, there is a code
with exactly $M$ distinct words, all of weight at most $\rho n$, in which different words have
Hamming distance at least $(\theta-\eta)n$. Weight counts nonzero positions.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.9(1)–(2), p. 153, asks for bounded-weight codes of
asymptotically positive rate near the displayed distance threshold. The finite sufficient
inequality with two exponential tails and an exact requested cardinality $M$ is proved here. -/
theorem exists_bounded_code (A : Type*) [Fintype A] [DecidableEq A] [Zero A]
    (hq : 2 ≤ Fintype.card A) {n M : ℕ} (hn : 0 < n) {u ρ η : ℝ} (hu : 0 ≤ u) (hur : u < ρ)
    (hρ : ρ ≤ 1) (hη : 0 < η) (hd : η < disagreement (Fintype.card A) u)
    (hs : M * exp (-2 * (ρ - u) ^ 2 * n) + (M : ℝ) ^ 2 * exp (-2 * η ^ 2 * n) < 1) :
    ∃ C : Finset (Fin n → A), C.card = M ∧ (∀ x ∈ C, (hammingNorm x : ℝ) ≤ ρ * n) ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (disagreement (Fintype.card A) u - η) * n ≤ hammingDist x y := by
  classical
  let w : A → ℝ := symWeight u
  let p := @mass A M w
  let W := @mass (Fin M → A) n p
  let θ := disagreement (Fintype.card A) u
  obtain ⟨hw₀, hw₁, hwNZ, hwEq⟩ := sym_calc A hq (u := u) ⟨hu, hur.le.trans hρ⟩
  have hp₀ (a : Fin M → A) : 0 ≤ p a := prod_nonneg fun _ _ ↦ hw₀ _
  have hp₁ : ∑ x, p x = 1 := total w hw₁ M
  have hW₀ (x) : 0 ≤ W x := prod_nonneg fun _ _ ↦ hp₀ _
  have hW₁ : ∑ x, W x = 1 := total p hp₁ n
  let U (i : Fin M) := univ.filter fun x : Fin n → Fin M → A ↦
    (u + (ρ - u)) * n ≤ (univ.filter fun j ↦ x j i ≠ 0).card
  let D (ij : Fin M × Fin M) := univ.filter fun x : Fin n → Fin M → A ↦ ij.1 ≠ ij.2 ∧
    (1 - θ + η) * n ≤ (univ.filter fun j ↦ x j ij.1 = x j ij.2).card
  have hU (i : Fin M) : ∑ x ∈ U i, W x ≤ exp (-2 * (ρ - u) ^ 2 * n) := by
    apply count_tail hn p hp₀ hp₁ (fun a ↦ a i ≠ 0) _ (sub_pos.mpr hur)
    exact (one w hw₁ i (fun a ↦ if a ≠ 0 then 1 else 0)).trans hwNZ
  have hD (ij : Fin M × Fin M) : ∑ x ∈ D ij, W x ≤ exp (-2 * η ^ 2 * n) := by
    by_cases hij : ij.1 = ij.2
    · simp [D, hij, exp_nonneg]
    · have tail := count_tail hn p hp₀ hp₁ (fun a ↦ a ij.1 = a ij.2)
        ((agree w hw₁ ij.1 ij.2 hij).trans hwEq) hη
      exact (sum_le_sum_of_subset_of_nonneg
        (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2⟩)
        (fun i _ _ ↦ hW₀ i)).trans tail
  let bad := univ.biUnion U ∪ univ.biUnion D
  have addBound (B C : Finset (Fin n → Fin M → A)) :
      ∑ x ∈ B ∪ C, W x ≤ ∑ x ∈ B, W x + ∑ x ∈ C, W x := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun x _ ↦ hW₀ x)
  have unionBound {I : Type} [Fintype I] (E : I → Finset (Fin n → Fin M → A)) (s : Finset I) :
      ∑ x ∈ s.biUnion E, W x ≤ ∑ i ∈ s, ∑ x ∈ E i, W x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [biUnion_insert, sum_insert hi]; exact (addBound ..).trans (add_le_add le_rfl ih)
  have hb : ∑ x ∈ bad, W x < 1 := by
    have h₁ := (unionBound U univ).trans (sum_le_sum fun i _ ↦ hU i)
    have h₂ := (unionBound D univ).trans (sum_le_sum fun ij _ ↦ hD ij)
    apply ((addBound _ _).trans (add_le_add h₁ h₂)).trans_lt
    simpa [sq, mul_assoc] using hs
  have hne : bad ≠ univ := by intro h; rw [h, hW₁] at hb; exact hb.false
  obtain ⟨x,hx⟩ := not_forall.mp (hne ∘ eq_univ_iff_forall.mpr)
  let c (i : Fin M) (j : Fin n) := x j i
  have weight (i : Fin M) : (hammingNorm (c i) : ℝ) ≤ ρ * n := by
    by_contra! hw
    apply hx
    exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr
      ⟨mem_univ _, by simpa [hammingNorm, c] using hw.le⟩⟩)
  have sep (i j : Fin M) (hij : i ≠ j) : (θ - η) * n ≤ hammingDist (c i) (c j) := by
    by_contra! small
    apply hx
    have hsum := card_filter_add_card_filter_not (s := univ) (fun k ↦ x k i = x k j)
    simp only [card_univ, Fintype.card_fin] at hsum
    have hreal := congrArg (fun k : ℕ ↦ (k : ℝ)) hsum
    refine mem_union_right _ (mem_biUnion.mpr ⟨(i,j), mem_univ _, mem_filter.mpr
      ⟨mem_univ _, hij, ?_⟩⟩)
    change (θ - η) * n > ((univ.filter fun k ↦ x k i ≠ x k j).card : ℝ) at small
    push_cast at hreal; linarith
  have inj : Function.Injective c := by
    intro i j he; by_contra h
    have hsep := sep i j h
    rw [he, hammingDist_self, Nat.cast_zero] at hsep
    exact (mul_pos (sub_pos.mpr hd) (Nat.cast_pos.mpr hn)).not_ge hsep
  refine ⟨univ.image c, by simp [card_image_of_injective _ inj], ?_, ?_⟩
  · simpa using weight
  · simpa [inj.ne_iff] using sep

/-- **An exponential list at the zero center with separated codewords.** Let a finite alphabet
have size $q\ge2$ and a zero symbol. Fix $0<\rho\le1$ and $0<\varepsilon<\min(4\rho,\theta)$,
where $\theta=2\rho-q\rho^2/(q-1)$. At every sufficiently large length $n$ there is a code of
size at least $\exp(\varepsilon^2 n/16)$, all of weight at most $\rho n$, with pairwise distance
at least $(\theta-\varepsilon)n$. Hence the list at zero is the entire code and the normalized
base-$q$ rate is at least $\varepsilon^2/(16\ln q)$. No equality case at the limiting distance,
linear structure or decoding algorithm is asserted.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.9(1)–(3), pp. 153–154, asks for an asymptotic rate
and its Johnson-radius interpretation. Here a strict distance gap gives an explicit base-$q$
rate $\varepsilon^2/(16\ln q)$ with all words in one ball, including the stated $\rho=1$
endpoint; the conclusion is not parametrized by the inverse Johnson bound. -/
theorem eventually_exponential_code (A : Type*) [Fintype A] [DecidableEq A] [Zero A]
    (hq : 2 ≤ Fintype.card A) {ρ ε : ℝ} (hρ₁ : ρ ≤ 1) (hε : 0 < ε)
    (hερ : ε < 4 * ρ) (hεθ : ε < disagreement (Fintype.card A) ρ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ C : Finset (Fin n → A), exp (ε ^ 2 / 16 * n) ≤ C.card ∧
      (∀ x ∈ C, (hammingNorm x : ℝ) ≤ ρ * n) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        (disagreement (Fintype.card A) ρ - ε) * n ≤ hammingDist x y := by
  let q := Fintype.card A
  let u := ρ - ε / 4
  let c := ε ^ 2 / 16
  have hc : 0 < c := by dsimp [c]; positivity
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hur : u < ρ := by dsimp [u]; linarith
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hgap : disagreement q ρ - ε ≤ disagreement q u - ε / 2 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hur.le 2)
      (show 0 ≤ (q : ℝ) / (q - 1) by positivity)
    calc _ = (2 * u - ε / 2) - (q : ℝ) / (q - 1) * ρ ^ 2 := by dsimp [u, disagreement]; ring
         _ ≤ (2 * u - ε / 2) - (q : ℝ) / (q - 1) * u ^ 2 := sub_le_sub_left hh _
         _ = _ := by dsimp [disagreement]; ring
  obtain ⟨N, hN⟩ := exists_nat_gt (log 6 / c)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn' : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hn)
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hlen := (div_lt_iff₀ hc).mp (hN.trans_le (Nat.cast_le.mpr (le_of_max_le_left hn)))
  have hbig : 6 < exp (c * n) := by rw [mul_comm, ← log_lt_iff_lt_exp (by norm_num)]; exact hlen
  let M := ⌈exp (c * n)⌉₊
  have hm : (M : ℝ) ≤ 2 * exp (c * n) := by
    dsimp [M]; linarith [Nat.ceil_lt_add_one (exp_nonneg (c * n))]
  have hw : M * exp (-2 * (ρ - u) ^ 2 * n) ≤ 2 * exp (-(c * n)) := by
    apply (mul_le_mul_of_nonneg_right hm (exp_nonneg _)).trans
    rw [mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    dsimp [c, u]; nlinarith
  have hd : (M : ℝ) ^ 2 * exp (-2 * (ε / 2) ^ 2 * n) ≤ 4 * exp (-(c * n)) := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2)
      (exp_nonneg _)).trans
    rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]; norm_num
    dsimp [c]; nlinarith [mul_nonneg (sq_nonneg ε) hnR]
  have hs := add_le_add hw hd
  have hs' : 2 * exp (-(c * n)) + 4 * exp (-(c * n)) < 1 := by
    rw [← add_mul, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]; linarith
  obtain ⟨C, hC, hwt, hsep⟩ := exists_bounded_code A hq hn' hu hur hρ₁ (half_pos hε)
    (show ε / 2 < disagreement q u by linarith) (hs.trans_lt hs')
  refine ⟨C, hC ▸ Nat.le_ceil _, hwt, fun x hx y hy hxy ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right hgap hnR).trans (hsep x hx y hy hxy)

end MathlibExt.Combinatorics.Coding.BoundedWeightSeparatedCodes
