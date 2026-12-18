/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Large-alphabet random codes of high relative distance

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.16, p. 232. The exercise asks for an asymptotic
large-alphabet rate and distance tradeoff. Here a uniform generator ensemble gives finite
sufficient parameters and an explicit failure exponent.
-/

@[expose] public section
namespace Cslib.CodingTheory.LargeAlphabetDistance

open Finset Matrix Module
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}

local notation "Gen" F:arg n:arg k:arg => Matrix (Fin n) (Fin k) F

private lemma row_count (x : Fin k → F) (hx : x ≠ 0) :
    (univ.filter fun v : Fin k → F ↦ v ⬝ᵥ x = 0).card * Fintype.card F = Fintype.card F ^ k := by
  classical
  let f : (Fin k → F) →+ F := { toFun := fun v ↦ v ⬝ᵥ x, map_zero' := zero_dotProduct _,
                                map_add' := fun _ _ ↦ add_dotProduct .. }
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hxi : x i ≠ 0 := hi
  have onto : Function.Surjective f := fun a ↦ ⟨Pi.single i (a / x i), by
    change Pi.single i _ ⬝ᵥ x = _; rw [single_dotProduct, div_mul_cancel₀ _ hxi]⟩
  have hcount (b : F) : (univ.filter fun v ↦ f v = b).card = Fintype.card f.ker := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (AddMonoidHom.fiberEquivKerOfSurjective onto b)
  change (univ.filter fun v ↦ f v = 0).card * _ = _
  rw [hcount, Nat.mul_comm]
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin k → F)) (univ : Finset F) f
  simpa [hcount] using h

private def event (x : Fin k → F) (S : Finset (Fin n)) : Finset (Gen F n k) :=
  Fintype.piFinset fun i ↦ if i ∈ S then univ.filter (fun v ↦ v ⬝ᵥ x = 0) else univ

private lemma event_count (x : Fin k → F) (hx : x ≠ 0) (S : Finset (Fin n)) :
    (event x S).card * Fintype.card F ^ S.card = Fintype.card (Gen F n k) := by
  classical
  let q := Fintype.card F
  have h : ∏ i : Fin n, (if i ∈ S then q else 1) = q ^ S.card := by simp [prod_ite_mem]
  let rows (i : Fin n) := if i ∈ S then univ.filter (fun v : Fin k → F ↦ v ⬝ᵥ x = 0) else univ
  change (Fintype.piFinset rows).card * q ^ S.card = _
  rw [Fintype.card_piFinset, ← h, ← prod_mul_distrib]
  calc _ = ∏ _i : Fin n, q ^ k := by
             apply prod_congr rfl; intro i _; by_cases hS : i ∈ S
             · simpa [rows, hS, q] using row_count x hx
             · simp [rows, hS, q]
       _ = _ := by
         rw [prod_const, card_univ, Fintype.card_fin]
         change (Fintype.card F ^ k) ^ n = Fintype.card (Fin n → Fin k → F)
         convert (Fintype.card_fun (α := Fin n) (β := Fin k → F)).symm using 1; simp

/-- **Failure of separation at a prescribed agreement count.** Over a finite field with decidable
equality, a generator with $k$ input positions and $n$ output positions fails at threshold $s$
when a nonzero message encodes to a word with at least $s$ zero entries. Equivalently some two
different input messages agree on at least $s$ encoded coordinates.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.16, p. 232. The exercise asks about random
linear code distance. Here failure is defined by a nonzero message with at least s zero output
coordinates, including collapse to zero. -/
def bad (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n k s : ℕ) : Finset (Gen F n k) :=
  univ.filter fun G ↦ ∃ x : Fin k → F, x ≠ 0 ∧ s ≤ (univ.filter fun i ↦ (G *ᵥ x) i = 0).card

/-- **Agreement-tail bound for a random linear encoder.** Sample a uniform $n$-by-$k$ matrix
over a finite field with $q$ elements and decidable equality. For any natural threshold $s$,
the fraction of matrices for which a nonzero message gives at least $s$ zeros is at most
$\binom ns q^k/q^s$. No full-rank conditioning is used; zero output for a nonzero input counts
as failure whenever $s\le n$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.16, p. 232. The exercise gives the asymptotic
target, not a matrix probability formula. Here a uniform, not rank-conditioned, matrix fails
the agreement test on at most a binom(n,s)q^(k−s) fraction of draws. -/
theorem bad_fraction (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n k s : ℕ) :
    ((bad F n k s).card : ℝ) / Fintype.card (Gen F n k) ≤
      (n.choose s * Fintype.card F ^ k : ℕ) / (Fintype.card F : ℝ) ^ s := by
  classical
  let M := (univ : Finset (Fin k → F)).erase 0
  let U := (univ : Finset (Fin n)).powersetCard s
  have sub : bad F n k s ⊆ U.biUnion (fun S ↦ M.biUnion (fun x ↦ event x S)) := by
    intro G hG
    obtain ⟨x, hx, he⟩ := (mem_filter.mp hG).2
    obtain ⟨S, hS, hs⟩ := exists_subset_card_eq he
    exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hs⟩, mem_biUnion.mpr
      ⟨x, mem_erase.mpr ⟨hx, mem_univ _⟩, Fintype.mem_piFinset.mpr fun i ↦ by
        by_cases hi : i ∈ S
        · rw [ite_eq_left hi]
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hS hi)).2⟩
        · simp [hi]⟩⟩
  let Q := Fintype.card F ^ s
  have localBound (S) (hs : S ∈ U) : (M.biUnion (fun x ↦ event x S)).card * Q ≤
      Fintype.card F ^ k * Fintype.card (Gen F n k) := by
    calc _ ≤ (∑ x ∈ M, (event x S).card) * Q := Nat.mul_le_mul_right _ card_biUnion_le
         _ = M.card * Fintype.card (Gen F n k) := by
           rw [sum_mul, sum_congr rfl (fun x hx ↦ (mem_powersetCard.mp hs).2 ▸
             event_count x (mem_erase.mp hx).1 S), sum_const, nsmul_eq_mul, Nat.cast_id]
         _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card (erase_subset ..)).trans_eq (by simp))
  have H : (bad F n k s).card * Q ≤ n.choose s * Fintype.card F ^ k * Fintype.card (Gen F n k) := by
    calc _ ≤ (∑ S ∈ U, (M.biUnion (fun x ↦ event x S)).card) * Q :=
           Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
         _ ≤ ∑ _S ∈ U, Fintype.card F ^ k * Fintype.card (Gen F n k) := by
           rw [sum_mul]; exact sum_le_sum localBound
         _ = _ := by simp [U, Nat.mul_assoc]
  apply (div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := Gen F n k))
    (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)).mpr
  exact_mod_cast H

/-- **Rank and distance on the good event.** Over a finite field with decidable equality,
let an $n$-by-$k$ matrix avoid the event that some nonzero input has at least $s$ zero outputs,
where $s\le n$. Its encoder is injective, its image code has dimension $k$, and different
messages give words at distance strictly greater than $\max\{n-s,0\}$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.16, p. 232. The exercise asks for simultaneous
rate and distance. Here excluding an explicit agreement event at s≤n implies injectivity, image
dimension k and distance strictly above n−s. -/
theorem good_parameters (G : Matrix (Fin n) (Fin k) F) {s : ℕ} (hs : s ≤ n)
    (hg : G ∉ bad F n k s) : Function.Injective G.mulVec ∧ finrank F G.mulVecLin.range = k ∧
      ∀ x y, x ≠ y → n - s < hammingDist (G *ᵥ x) (G *ᵥ y) := by
  have sep (x y : Fin k → F) (hne : x ≠ y) : n - s < hammingDist (G *ᵥ x) (G *ᵥ y) := by
    have hlt : (univ.filter (fun i ↦ (G *ᵥ (x - y)) i = 0)).card < s := by
      by_contra! hn
      exact hg (mem_filter.mpr ⟨mem_univ _, x - y, sub_ne_zero.mpr hne, hn⟩)
    simp only [mulVec_sub, Pi.sub_apply, sub_eq_zero] at hlt
    have hh := univ.card_filter_add_card_filter_not (fun i ↦ (G *ᵥ x) i = (G *ᵥ y) i)
    rw [card_univ, Fintype.card_fin] at hh
    change _ + hammingDist (G *ᵥ x) (G *ᵥ y) = n at hh
    omega
  have inj : Function.Injective G.mulVec := by
    intro x y e
    by_contra hn
    have h := sep x y hn
    rw [e, hammingDist_self] at h
    omega
  exact ⟨inj, (LinearMap.finrank_range_of_inj (f := G.mulVecLin) inj).trans (by simp), sep⟩

/-- **High relative distance with an explicitly bounded alphabet.** For positive integers $m,b$,
use a field of $q$ elements with decidable equality where $q\ge2^{4m}$. At length $n=2mb$,
choose a uniform generator on $b$ message symbols. Except on a fraction at most $2^{-n}$,
the generated code has rate $1/(2m)$ and its distinct codewords are separated in more than
$\max\{n-2b,0\}$ positions, giving relative distance greater than $1-1/m$.
The failure fraction counts
matrices for which a nonzero message has at least $2b$ zero entries. Choosing $q=2^{4m}$
is possible for every $m$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.16, p. 232. The exercise asks for distance 1−ε
at rate Ω(ε) over a 2^{O(1/ε)} alphabet. Here n=2mb and q≥2^(4m) give rate 1/(2m), relative
distance greater than 1−1/m and failure at most 2^(−n). -/
theorem reciprocal_gap (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m b : ℕ)
    (hm : 0 < m) (hb : 0 < b) (hq : 2 ^ (4 * m) ≤ Fintype.card F) :
    let n := 2 * m * b
    ((bad F n b (2 * b)).card : ℝ) / Fintype.card (Matrix (Fin n) (Fin b) F) ≤ 1 / (2 : ℝ) ^ n ∧
      1 / (2 : ℝ) ^ n < 1 ∧ ∀ G : Matrix (Fin n) (Fin b) F, G ∉ bad F n b (2 * b) →
        finrank F G.mulVecLin.range = b ∧
          ∀ x y, x ≠ y → n - 2 * b < hammingDist (G *ᵥ x) (G *ᵥ y) := by
  intro n
  have hpos : 0 < n := by dsimp [n]; positivity
  have hqn : 2 ^ n * 2 ^ n ≤ Fintype.card F ^ b := by
    rw [← pow_add]
    have eq : n + n = 4 * m * b := by dsimp [n]; ring
    rw [eq, pow_mul]; exact Nat.pow_le_pow_left hq b
  refine ⟨(bad_fraction F n b (2 * b)).trans ?_,
    (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) hpos.ne'), fun G hG ↦
    (good_parameters G (show 2 * b ≤ n by dsimp [n]; nlinarith) hG).2⟩
  have hQ : 0 < Fintype.card F := Fintype.card_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have H : n.choose (2 * b) * Fintype.card F ^ b * 2 ^ n ≤ Fintype.card F ^ (2 * b) := by
    conv_rhs => rw [show 2 * b = b + b by omega, pow_add]
    calc _ = (n.choose (2 * b) * 2 ^ n) * Fintype.card F ^ b := by ring
         _ ≤ _ := Nat.mul_le_mul_right _
           ((Nat.mul_le_mul_right _ (Nat.choose_le_two_pow ..)).trans hqn)
  exact_mod_cast H

/-- **Choosing the alphabet exponent for an arbitrary distance gap.** Fix $0<\varepsilon\le1$
 and put $m=\lceil1/\varepsilon\rceil$. Then $m>0$, $1/m\le\varepsilon$ and
 $1/(2m)\ge\varepsilon/4$. The field size $2^{4m}$ is at most $2^{8/\varepsilon}$. Thus the
 reciprocal-gap parameters allow relative distance greater than $1-\varepsilon$ while using a
 message rate of at least $\varepsilon/4$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.16, p. 232. The exercise specifies asymptotic
orders. Here the choice m=⌈1/ε⌉ for 0<ε≤1 gives the finite constants ε/4 for the rate lower
bound and 2^(8/ε) for the sufficient alphabet-size upper bound. -/
theorem gap_parameters {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let m := ⌈1 / ε⌉₊
    0 < m ∧ 1 / (m : ℝ) ≤ ε ∧ ε / 4 ≤ 1 / (2 * (m : ℝ)) ∧
      (2 : ℝ) ^ (4 * m) ≤ (2 : ℝ) ^ (8 / ε) := by
  intro m
  have he := Nat.le_ceil (1 / ε)
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ 1 / ε by positivity)
  have hm : (0 : ℝ) < m := (one_div_pos.mpr hε).trans_le he
  have hlo : 1 ≤ ε * m := by linarith [(div_le_iff₀ hε).mp he]
  have hup : (m : ℝ) * ε ≤ 2 := by
    have ht : (m : ℝ) - 1 ≤ 1 / ε := by dsimp [m]; linarith
    linarith [(le_div_iff₀ hε).mp ht]
  refine ⟨by exact_mod_cast hm, (div_le_iff₀ hm).mpr hlo, (le_div_iff₀ (by positivity)).mpr ?_, ?_⟩
  · linarith
  · rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    exact (le_div_iff₀ hε).mpr (by linarith)

end Cslib.CodingTheory.LargeAlphabetDistance
