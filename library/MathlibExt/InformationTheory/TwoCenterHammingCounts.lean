/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-!
# Counting words at two prescribed Hamming distances

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2 and Proposition 5.5(1)–(2), pp. 133–134.
The book characterizes unique decoding and list size using open balls. The two-center enumerator,
unequal-radius counts and resulting finite tests are derived here rather than attributed to the
criterion.

`shell` gives the size of the intersection of two Hamming spheres as a coefficient of `profile`,
not as an explicit binomial sum. It is therefore narrower than the planned graph article
*Intersection of Hamming spheres*, which asks for the explicit sum; that article is not linked
to this module and stays planned. -/

public section

namespace InformationTheory.TwoCenter

open Finset Polynomial
variable {A : Type*} [DecidableEq A] {n : ℕ}
private abbrev Word (A : Type*) (n : ℕ) := Fin n → A

private lemma local_factor [Fintype A] {R : Type*} [CommSemiring R] (x y : R) (a b : A) :
    let q := Fintype.card A
    (∑ z : A, (if a = z then 1 else x) * (if b = z then 1 else y)) =
      if a = b then 1 + ((q - 1 : ℕ) : R) * x * y else x + y + ((q - 2 : ℕ) : R) * x * y := by
  intro q; let f (z : A) := (if a = z then 1 else x) * (if b = z then 1 else y)
  change (∑ z, f z) = _; rw [← add_sum_erase univ f (mem_univ a)]
  split_ifs with h
  · subst b
    rw [sum_eq_card_nsmul (b := x * y) (fun z hz ↦ by simp [f, ((mem_erase.mp hz).1).symm])]
    simp [f, q, card_erase_of_mem, nsmul_eq_mul, mul_assoc]
  · have hb : b ∈ univ.erase a := by simp [Ne.symm h]
    rw [← add_sum_erase _ f hb, sum_eq_card_nsmul (b := x * y) (fun z hz ↦ by
      obtain ⟨zb, za⟩ := mem_erase.mp hz; simp [f, zb.symm, ((mem_erase.mp za).1).symm])]
    simp [f, q, h, Ne.symm h, card_erase_of_mem hb, nsmul_eq_mul, Nat.sub_sub]; ring

/-- **Joint distance generating polynomial.**
For two length-$n$ centers at distance $d$ over $q$ symbols, sum $X^iY^j$ over received
words with their two distances $i,j$. This factors into $n-d$ agreement factors and $d$
disagreement factors. The identity holds at arbitrary elements of any commutative semiring.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133; the source defines Hamming distance. The two-center factorization is proved here, not stated in the definition. -/
theorem enumerator [Fintype A] {R : Type*} [CommSemiring R] (X Y : R) (a b : Fin n → A) :
    let q := Fintype.card A; let D := hammingDist a b
    (∑ z : Fin n → A, X ^ hammingDist a z * Y ^ hammingDist b z) =
      (1 + ((q - 1 : ℕ) : R) * X * Y) ^ (n - D) * (X + Y + ((q - 2 : ℕ) : R) * X * Y) ^ D := by
  intro q D
  have powdist (U : R) (u v : Word A n) : U ^ hammingDist u v =
      ∏ i, if u i = v i then 1 else U := by
    rw [prod_ite]; simp [hammingDist]
  simp_rw [powdist, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (z : A) ↦
     (if a i = z then 1 else X) * (if b i = z then 1 else Y))]
  simp_rw [local_factor]; rw [prod_ite]; simp only [prod_const]
  have H := card_filter_add_card_filter_not (s := univ) (fun i ↦ a i = b i)
  rw [card_univ, Fintype.card_fin] at H
  change _ * _ = _ * _; congr 2; dsimp [D, hammingDist]; omega

/-- **Bivariate profile with natural coefficients.**
For naturals $q, n, d$, with $U$ the inner variable (`C X`) and $V$ the outer one (`X`),
`profile q n d` $= (1 + (q-1)UV)^{n-d}\,(U + V + (q-2)UV)^d$ in `ℕ[X][X]`, where $q-1$, $q-2$
and $n-d$ are truncated natural subtractions. The definition is total in $q, n, d$; only for
two actual centers over $q$ symbols at distance $d$ (so $d \le n$) do its coefficients count
words by their distances to the two centers (`shell`), $U$ marking the first and $V$ the
second.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.5, p. 134; this polynomial is a local refinement of the overlap question used in the proposition's proof. -/
@[expose] noncomputable def profile (q n d : ℕ) : ℕ[X][X] :=
  let U : ℕ[X][X] := C X; let V : ℕ[X][X] := X
  (1 + (q - 1 : ℕ) * U * V) ^ (n - d) * (U + V + (q - 2 : ℕ) * U * V) ^ d

/-- **Cardinality of an exact joint shell.**
For finite alphabets and any nonnegative radii $i,j$, extracting the outer coefficient $j$
and inner coefficient $i$ counts precisely the received words at the two specified distances.
No transitivity assumption about the alphabet or ordering of its symbols is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133 and Proposition 5.5, p. 134; the exact joint coefficient count is derived here. -/
theorem shell [Fintype A] (a b : Fin n → A) (i j : ℕ) :
    (((profile (Fintype.card A) n (hammingDist a b)).coeff j).coeff i) =
      (univ.filter fun z ↦ hammingDist a z = i ∧ hammingDist b z = j).card := by
  rw [profile, ← enumerator (C X : ℕ[X][X]) X a b, finsetSum_coeff, finsetSum_coeff, card_filter]
  apply sum_congr rfl; intro z _; rw [← map_pow, coeff_C_mul, coeff_X_pow]
  by_cases h : j = hammingDist b z <;> by_cases g : i = hammingDist a z <;>
    simp [h, g, coeff_X_pow, eq_comm (a := hammingDist b z), eq_comm (a := hammingDist a z)]

/-- **Antipodal binary shell count.**
If binary centers disagree everywhere, every coordinate matches exactly one center. The
joint coefficient is zero off $i+j=n$ and equals the binomial coefficient on that line.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133; the antipodal count is a specialization of the local polynomial, not part of the definition. -/
theorem antipodal (n i j : ℕ) : ((profile 2 n n).coeff j).coeff i =
    if i + j = n then n.choose j else 0 := by
  simp only [profile, Nat.sub_self, pow_zero, Nat.cast_zero, zero_mul, add_zero, one_mul]
  rw [add_comm, coeff_X_add_C_pow, mul_comm, coeff_natCast_mul, coeff_X_pow]
  by_cases h : j ≤ n
  · have eq : i = n - j ↔ i + j = n := by omega
    simp [eq]
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < j)]

/-- **Exact overlap of balls with independent closed radii.**
Sum the joint coefficients in the rectangle $0\le i\le R$, $0\le j\le S$ to count all
words in both balls. Oversized radii do not truncate the actual alphabet or word space.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2 and Proposition 5.5, pp. 133–134; the book uses open relative balls. This is the exact intersection size for closed integer radii. -/
theorem overlap [Fintype A] (a b : Fin n → A) (R S : ℕ) :
    (univ.filter fun z ↦ hammingDist a z ≤ R ∧ hammingDist b z ≤ S).card =
      ∑ i ∈ range (R + 1), ∑ j ∈ range (S + 1),
        ((profile (Fintype.card A) n (hammingDist a b)).coeff j).coeff i := by
  simp_rw [shell, card_filter]; simp_rw [sum_comm (s := range (S + 1)) (t := univ)]
  rw [sum_comm (s := range (R + 1)) (t := univ)]
  apply sum_congr rfl; intro z _
  simp only [and_comm (a := hammingDist a z = _), ite_and, sum_ite_eq, mem_range, Nat.lt_succ_iff]
  split_ifs <;> simp_all

/-- **Arithmetic support for a joint shell.**
`admissible q n d i j` holds when $i, j \le n$, $i, j, d$ satisfy the three triangle
inequalities, and, if $q = 2$, also $i+j+d\le 2n$ and $i+j \equiv d \pmod 2$. No parity or
perimeter condition is imposed for $q \ne 2$. Its equivalence with a nonempty joint shell
(`feasible`) requires $q\ge2$: `admissible 1 1 0 1 1` holds, but a unary alphabet has no word at
distance one from anything.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133; these full joint-shell support conditions are established here, not given in the definition. -/
@[expose] def admissible (q n d i j : ℕ) := i ≤ n ∧ j ≤ n ∧ d ≤ i + j ∧ i ≤ d + j ∧ j ≤ d + i ∧
  (q = 2 → i + j + d ≤ 2 * n ∧ (i + j) % 2 = d % 2)

private abbrev cost (a z : A) := if a = z then 0 else 1
private lemma head_split (a z : Word A (n + 1)) :
    hammingDist a z = cost (a 0) (z 0) + hammingDist (Fin.tail a) (Fin.tail z) := by
  have hd {k : ℕ} (x y : Word A k) : hammingDist x y = ∑ i, cost (x i) (y i) := by
    rw [hammingDist, card_filter]; simp only [ne_eq, ite_not, cost]
  rw [hd, hd, Fin.sum_univ_succ]; rfl


omit [DecidableEq A] in
private lemma choose_other [Fintype A] {s : Finset A} (h : s.card < Fintype.card A) :
    ∃ c, c ∉ s := by
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card (t := univ) (by simpa using h)
  exact ⟨c, hc⟩

/-- **Exact feasibility of two Hamming distances.**
For an alphabet of size $q\ge2$ and actual centers of distance $d$, the arithmetic conditions
in `admissible` are both necessary and sufficient. This includes binary antipodal centers,
identical centers, and length zero. A third symbol is used only in the nonbinary case.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2 and Proposition 5.5, pp. 133–134;
the exact shell support, including parity and its disappearance over larger alphabets, is a
refinement proved here. -/
theorem feasible [Fintype A] (hq : 2 ≤ Fintype.card A) (a b : Fin n → A) (i j : ℕ) :
    (∃ z, hammingDist a z = i ∧ hammingDist b z = j) ↔
      admissible (Fintype.card A) n (hammingDist a b) i j := by
  induction n generalizing i j with
  | zero =>
    have zero (x y : Word A 0) : hammingDist x y = 0 := by simp [hammingDist]
    simp only [zero, admissible]; constructor
    · rintro ⟨z, rfl, rfl⟩; simp
    · rintro ⟨hi, hj, _⟩; exact ⟨a, by omega, by omega⟩
  | succ n ih =>
    let D := hammingDist (Fin.tail a) (Fin.tail b); let q := Fintype.card A
    let E (e f : ℕ) := e ≤ i ∧ f ≤ j ∧ admissible q n D (i - e) (j - f)
    have hd : D ≤ n := (hammingDist_le_card_fintype ..).trans_eq (Fintype.card_fin _)
    have reduce : (∃ z, hammingDist a z = i ∧ hammingDist b z = j) ↔
        ∃ c, E (cost (a 0) c) (cost (b 0) c) := by
      constructor
      · rintro ⟨z, hi, hj⟩; rw [head_split] at hi hj
        refine ⟨z 0, by omega, by omega, (ih _ _ _ _).mp ⟨Fin.tail z, by omega, by omega⟩⟩
      · rintro ⟨c, he, hf, h⟩; obtain ⟨z, hi, hj⟩ := (ih _ _ _ _).mpr h
        refine ⟨Fin.cons c z, ?_, ?_⟩ <;> rw [head_split]
          <;> simp only [Fin.cons_zero, Fin.tail_cons] <;> omega
    rw [reduce, head_split a b]; change 2 ≤ q at hq
    by_cases hab : a 0 = b 0
    · have options : (∃ c, E (cost (a 0) c) (cost (b 0) c)) ↔ E 0 0 ∨ E 1 1 := by
        constructor
        · rintro ⟨c, h⟩; by_cases hc : a 0 = c <;> simp [cost,← hab, hc] at h <;> tauto
        · rintro (h|h)
          · exact ⟨a 0, by simpa [cost,← hab] using h⟩
          · obtain ⟨c, hc⟩ := choose_other (s := {a 0}) (by simpa using (by omega : 1 < q))
            simp only [Finset.mem_singleton] at hc
            exact ⟨c, by simpa [cost,← hab, Ne.symm hc] using h⟩
      rw [options]; simp only [cost, hab, ite_true, zero_add]; change _ ↔ admissible q (n + 1) D i j
      dsimp only [E, admissible]; by_cases h : q = 2 <;> simp [h] <;> omega
    · have options : (∃ c, E (cost (a 0) c) (cost (b 0) c)) ↔ E 0 1 ∨ E 1 0 ∨ (2 < q ∧ E 1 1) := by
        constructor
        · rintro ⟨c, h⟩; by_cases ha : a 0 = c
          · left; subst c; simpa [cost, Ne.symm hab] using h
          · by_cases hb : b 0 = c
            · right; left; subst c; simpa [cost, hab] using h
            · exact Or.inr (Or.inr ⟨Fintype.two_lt_card_iff.mpr ⟨_, _, c, hab, ha, hb⟩,
                by simpa [cost, ha, hb] using h⟩)
        · rintro (h|h|⟨h3, h⟩)
          · exact ⟨a 0, by simpa [cost, Ne.symm hab] using h⟩
          · exact ⟨b 0, by simpa [cost, hab] using h⟩
          · obtain ⟨c, hc⟩ := choose_other (s := {a 0, b 0}) (card_le_two.trans_lt h3)
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
            exact ⟨c, by simpa [cost, Ne.symm hc.1, Ne.symm hc.2] using h⟩
      rw [options]; simp only [cost, ite_eq_right hab]; change _ ↔ admissible q (n + 1) (1 + D) i j
      dsimp only [E, admissible]; by_cases h : q = 2 <;> simp [h] <;> omega

/-- **Exact support of a coefficient.**
For $q\ge2$, a shell coefficient is positive exactly under the triangle, length and (when
binary) parity and perimeter restrictions. An actual pair of centers specifies $n,d$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133; this positivity test for the joint profile is derived here. -/
theorem positive [Fintype A] (hq : 2 ≤ Fintype.card A) (a b : Fin n → A) (i j : ℕ) :
    0 < ((profile (Fintype.card A) n (hammingDist a b)).coeff j).coeff i ↔
      admissible (Fintype.card A) n (hammingDist a b) i j := by
  rw [shell, card_pos, ← feasible hq]; simp [Finset.Nonempty]

/-- **Closed asymmetric balls meet exactly at the triangle threshold.**
For any alphabet and any two actual centers, the two closed integer balls intersect iff
the sum of their radii reaches the distance. A witness changes only disagreement positions,
using symbols from the two centers; no third symbol is needed at the boundary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.5(1), p. 134; its proof splits disagreements for equal open radii. This formulation gives the unequal closed-radius threshold. -/
theorem meet_iff (a b : Fin n → A) (R S : ℕ) :
    (∃ z, hammingDist a z ≤ R ∧ hammingDist b z ≤ S) ↔ hammingDist a b ≤ R + S := by
  constructor
  · rintro ⟨z, ha, hb⟩; exact (hammingDist_triangle_right a b z).trans (Nat.add_le_add ha hb)
  · intro h; let D := univ.filter (fun i ↦ a i ≠ b i)
    obtain ⟨T, sub, hT⟩ := exists_subset_card_eq (s := D) (min_le_right R D.card)
    let z i := if i ∈ T then b i else a i
    have hx : (univ.filter fun i ↦ a i ≠ z i) = T := by
      ext i; by_cases hi : i ∈ T
      · simp [z, hi, (mem_filter.mp (sub hi)).2]
      · simp [z, hi]
    have hy : (univ.filter fun i ↦ b i ≠ z i) = D \ T := by
      ext i; by_cases hi : i ∈ T <;> simp [hi, z, D, eq_comm]
    refine ⟨z, ?_, ?_⟩
    · rw [hammingDist, hx, hT]; exact min_le_left ..
    · rw [hammingDist, hy, card_sdiff_of_subset sub, hT]; change D.card ≤ R + S at h; omega

/-- **Strict radii and the empty-ball exception.**
An open ball with threshold zero is empty, even at its own center. For positive integer
thresholds $R,S$, simultaneous strict decoding is possible exactly when $d+2\le R+S$.
This convention differs by one at each endpoint from the closed count.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2 and Proposition 5.5(1), pp. 133–134; this gives the asymmetric strict integer version, including threshold zero. -/
theorem strict_meet (a b : Fin n → A) (R S : ℕ) :
    (∃ z, hammingDist a z < R ∧ hammingDist b z < S) ↔
      0 < R ∧ 0 < S ∧ hammingDist a b + 2 ≤ R + S := by
  cases R with
  | zero => simp
  | succ R => cases S with
    | zero => simp
    | succ S => simp only [Nat.lt_succ_iff, meet_iff, Nat.zero_le, true_and]; omega

/-- **Open rectangular coefficient sum.**
With strict integer thresholds, sum only indices $i<R$ and $j<S$. The empty sum at either
zero threshold gives zero without confusing an open radius zero with a singleton.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133; the book uses open balls. Their exact two-center cardinality formula is proved here. -/
theorem strict_count [Fintype A] (a b : Fin n → A) (R S : ℕ) :
    (univ.filter fun z ↦ hammingDist a z < R ∧ hammingDist b z < S).card =
      ∑ i ∈ range R, ∑ j ∈ range S,
        ((profile (Fintype.card A) n (hammingDist a b)).coeff j).coeff i := by
  cases R with
  | zero => simp
  | succ R => cases S with
    | zero => simp
    | succ S => simpa only [Nat.lt_succ_iff] using overlap a b R S

/-- **Unique decoding of message labels.**
For a nonempty message type and a strict integer threshold $R$, a total decoder exists
iff every pair of distinct labels has center distance at least $2R-1$ (natural subtraction).
Repeated encoded words are allowed as data; for $R>0$ they prevent uniqueness. At $R=0$
there is no correctness obligation, so any total decoder works.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.5(1), p. 134
and the multiplicity convention on pp. 132, 134; this is the strict integer criterion with labels
retained and the vacuous radius handled explicitly. -/
theorem unique_iff {I : Type*} [Nonempty I] (enc : I → Fin n → A) (R : ℕ) :
    (∃ dec : (Fin n → A) → I, ∀ i z, hammingDist (enc i) z < R → dec z = i) ↔
      ∀ i j, i ≠ j → 2 * R - 1 ≤ hammingDist (enc i) (enc j) := by
  classical
  constructor
  · rintro ⟨dec, hd⟩ i j hij; by_contra! h
    obtain ⟨z, hi, hj⟩ := (strict_meet (enc i) (enc j) R R).mpr (by omega)
    exact hij ((hd i z hi).symm.trans (hd j z hj))
  · intro h; let P z i := hammingDist (enc i) z < R
    refine ⟨fun z ↦ if H : ∃ i, P z i then H.choose else Classical.arbitrary I, ?_⟩
    intro i z hi; have H : ∃ i, P z i := ⟨i, hi⟩; simp only [dite_eq_left H]
    by_contra hn; have hg := h _ _ hn
    have hz := (strict_meet _ _ R R).mp ⟨z, H.choose_spec, hi⟩; omega

/-- **Relative-distance form at an integral threshold.**
For a nonempty label type, positive length $n$ and $\delta n=R$ integral, strict relative
distance below $\delta$ admits a total decoder recovering the unique matching label whenever
one exists iff all distinct labels have relative distance at least $2\delta-1/n$. This pairwise
formulation avoids a minimum over an empty family of pairs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133 and Proposition 5.5(1), p. 134; this recovers its normalized threshold for positive block length. -/
theorem relative {I : Type*} [Nonempty I] (enc : I → Fin n → A) (hn : 0 < n)
    {δ : ℝ} {R : ℕ} (hr : δ * n = R) :
    (∃ dec : (Fin n → A) → I, ∀ i z, (hammingDist (enc i) z : ℝ) / n < δ → dec z = i) ↔
      ∀ i j, i ≠ j → 2 * δ - 1 / n ≤ (hammingDist (enc i) (enc j) : ℝ) / n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have ok (D : ℕ) : (D : ℝ) / n < δ ↔ D < R := by rw [div_lt_iff₀ hp, hr]; exact_mod_cast Iff.rfl
  have sep (D : ℕ) : 2 * δ - 1 / n ≤ (D : ℝ) / n ↔ 2 * R - 1 ≤ D := by
    rw [le_div_iff₀ hp, sub_mul, mul_assoc, hr, one_div_mul_cancel hp.ne', sub_le_iff_le_add,
      Nat.sub_le_iff_le_add]; exact_mod_cast Iff.rfl
  simp only [ok, sep]; exact unique_iff enc R

/-- **Strict relative thresholds need a ceiling, not a floor.**
For a positive word length, any relative radius translates to a strict integer threshold,
including nonintegral products and radius zero. This applies on either side of the overlap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133; this rounding bridge specializes its strict relative comparison to integral mismatch counts. -/
theorem cutoff (D n : ℕ) (hn : 0 < n) (δ : ℝ) : (D : ℝ) / n < δ ↔ D < ⌈δ * n⌉₊ := by
  rw [Nat.lt_ceil, div_lt_iff₀ (Nat.cast_pos.mpr hn)]

/-- **List decoding counts labels, not distinct images.**
On a finite label set, there is a decoder returning at most $L$ labels and covering every
strict-radius match iff
the number of matching labels at each received word is at most $L$. The canonical list is
the filtered set of all labels. Equal encoded words are counted with their multiplicity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.5(2), p. 134; this states its local list-size criterion using integer mismatch thresholds and explicit message labels. -/
theorem list_iff {I : Type*} [Fintype I] (enc : I → Fin n → A) (R L : ℕ) :
    (∃ dec : (Fin n → A) → Finset I, (∀ z, (dec z).card ≤ L) ∧
      ∀ i z, hammingDist (enc i) z < R → i ∈ dec z) ↔
      ∀ z, (univ.filter fun i ↦ hammingDist (enc i) z < R).card ≤ L := by
  constructor
  · rintro ⟨dec, hlen, hcover⟩ z
    exact (card_le_card (fun i hi ↦ hcover i z (mem_filter.mp hi).2)).trans (hlen z)
  · intro h; exact ⟨_, h, fun i z hi ↦ mem_filter.mpr ⟨mem_univ i, hi⟩⟩

/-- **Mixed second moment of local list sizes.**
At each received word multiply the number of matching labels at threshold $R$ by that at
threshold $S$. Summing gives the sum of the open overlap profiles over ordered pairs of
labels, including equal labels and coincident codewords. For $R=S$ the left counts squared
list sizes, not merely the volume of individual decoding balls.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.5(2), p. 134;
the source bounds a list at each received word. This aggregate identity follows here by counting
labeled neighbors twice and applying the exact overlap formula. -/
theorem list_product [Fintype A] {I : Type*} [Fintype I] (enc : I → Fin n → A) (R S : ℕ) :
    (∑ z : Fin n → A, (univ.filter fun a ↦ hammingDist (enc a) z < R).card *
      (univ.filter fun b ↦ hammingDist (enc b) z < S).card) =
    ∑ a : I, ∑ b : I, ∑ i ∈ range R, ∑ j ∈ range S,
      ((profile (Fintype.card A) n (hammingDist (enc a) (enc b))).coeff j).coeff i := by
  simp_rw [← strict_count, card_filter, sum_mul_sum]
  have pair (z : Word A n) (a b : I) :
      (if hammingDist (enc a) z < R then 1 else 0) * (if hammingDist (enc b) z < S then 1 else 0) =
      if hammingDist (enc a) z < R ∧ hammingDist (enc b) z < S then 1 else 0 := by
    split_ifs <;> simp_all
  simp_rw [pair]; rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_comm]

end InformationTheory.TwoCenter
