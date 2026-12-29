/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.MaxSAT.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Searching a finite generator for a good weighted SAT assignment

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§24.2, Lemmas 24.2.8 and 24.2.18 and Corollaries 24.2.19 and 24.2.22, pp. 462, 466–467. The book
considers unweighted Max-t-SAT and gives a deterministic approximation with a runtime bound. The
finite formalization distinguishes the relevant marginal approximation and score loss, and does
not infer machine-time efficiency from a seed scan.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace Cslib.Algorithms.SAT.MaxSAT.MarginalDerandomization

open Finset

variable {X J Ω : Type*} [DecidableEq X]

/-- **Truth of a signed disjunction.** Each literal specifies a variable and the Boolean value
that satisfies it. The empty list is false; repetitions are allowed in this representation.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§24.2.1, p. 459; the book uses distinct literals. -/
def sat (C : List (X × Bool)) (x : X → Bool) := C.any fun l ↦ x l.1 == l.2

/-- **Agreement with the MAX-SAT clause semantics.** Over the variables `Fin n`, a literal list
is satisfied by an assignment exactly when the assignment satisfies the finset of its literals
in the sense of `Cslib.Algorithms.SAT.MaxSAT.clauseSat`. -/
theorem sat_eq_true_iff_clauseSat {n : ℕ} (C : List (Lit n)) (x : Fin n → Bool) :
    sat C x = true ↔ clauseSat x C.toFinset := by
  simp [sat, clauseSat]

/-- **Variables of a clause.** Count each underlying variable once, regardless of the number
and signs of its occurrences. This width, not raw list length, governs the falsification mass.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§24.2, Lemma 24.2.4, pp. 460–461; repeated input literals are handled here. -/
def vars (C : List (X × Bool)) := (C.map Prod.fst).toFinset

/-- **Complementary literals.** A clause contains both signs when the same variable occurs
with both satisfying values. No assignment can falsify such a clause.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§24.2, Lemma 24.2.4, pp. 460–461; the proof separates tautological clauses. -/
def Opposite (C : List (X × Bool)) : Prop := ∃ i, (i,false) ∈ C ∧ (i,true) ∈ C

private lemma var_mem {C : List (X × Bool)} {i : X} {b : Bool} (h : (i, b) ∈ C) : i ∈ vars C := by
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i,b),h,rfl⟩)

/-- **The unique falsifying restriction.**
An assignment falsifies a clause precisely when there are no complementary literals and, on each
used variable, its value is true exactly when the false-valued literal occurs. Variables absent
from the clause remain unrestricted.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.2, Lemmas 24.2.4 and 24.2.8, pp. 460–462, whose proofs use the unique falsifying assignment of a non-tautological clause; this characterization for literal lists, with repetitions, is proved here. -/
theorem falsified (C : List (X × Bool)) (x : X → Bool) :
    sat C x = false ↔ ¬Opposite C ∧ ∀ i ∈ vars C, x i = decide ((i,false) ∈ C) := by
  have H : sat C x = false ↔ ∀ i b, (i,b) ∈ C → x i ≠ b := by simp [sat, Prod.forall]
  rw [H]; constructor
  · intro h
    refine ⟨fun ⟨i,hf,ht⟩ ↦ ?_, ?_⟩
    · cases he : x i <;> first | exact h i false hf he | exact h i true ht he
    · intro i hi
      obtain ⟨⟨j,b⟩,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      by_cases hf : (j,false) ∈ C
      · have H := h j false hf; cases he : x j <;> simp_all
      · cases b <;> cases he : x j <;> simp_all
  · rintro ⟨hn,h⟩ i b hb
    rw [h i (var_mem hb)]; cases b
    · simp [hb]
    · simpa using (show (i,false) ∉ C from fun hf ↦ hn ⟨i,hf,hb⟩)

/-- **Finite acceptance probability.** Use a uniformly chosen input of the finite type and
count accepted inputs, not distinct generator images. The statistical results assume nonempty
seed spaces. Rational probabilities and weights allow exact comparisons in the search.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§24.2, Definition 24.2.1, p. 459; uniform finite seeds are counted here. -/
def prob {A : Type*} [Fintype A] (f : A → Bool) : ℚ :=
  (#{a | f a = true} : ℕ) / (Fintype.card A : ℚ)

private lemma pattern [Fintype X] (S : Finset X) (u : X → Bool) :
    (#{x : X → Bool | ∀ i ∈ S, x i = u i} : ℚ) / Fintype.card (X → Bool) = (1/2 : ℚ)^S.card := by
  let A (i : X) : Finset Bool := if i ∈ S then {u i} else univ
  have H : (univ.filter fun x : X → Bool ↦ ∀ i ∈ S, x i = u i) = Fintype.piFinset A := by
    ext x; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i; by_cases hi : i ∈ S <;> simp [A, *]
    · intro h i hi; simpa [A,hi] using h i
  rw [H, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_bool]
  have he i : (A i).card = if i ∈ S then 1 else 2 := by by_cases h : i ∈ S <;> simp [A,h]
  have hp : (∏ i, (A i).card) = 2 ^ (Fintype.card X - S.card) := by
    have hc : (univ.filter fun x ↦ x ∉ S) = Sᶜ := by ext; simp
    have hc' : Sᶜ.card = Fintype.card X - S.card := (card_sdiff_of_subset (subset_univ S)).trans
      (by rw [card_univ])
    simp_rw [he]; rw [prod_ite]; simp [hc, hc']
  rw [hp, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hh : (2:ℚ) ^ Fintype.card X = 2^(Fintype.card X-S.card) * 2^S.card := by
    rw [← pow_add, Nat.sub_add_cancel S.card_le_univ]
  rw [hh, div_pow, one_pow]; field_simp

open scoped Classical in
/-- **Uniform assignment baseline.**
For any signed clause, a complementary pair yields probability one; otherwise a uniform
assignment satisfies it with probability $1-2^{-r}$, where $r$ is the number of distinct
variables. This includes duplicate or empty clauses. The variable set is finite.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§24.2, Lemma 24.2.4, pp. 460–461; the printed $2^{-t}$ uses distinct literals. -/
theorem baseline [Fintype X] (C : List (X × Bool)) :
    prob (sat C) = if Opposite C then 1 else 1 - (1/2 : ℚ)^(vars C).card := by
  classical
  let h := (Fintype.card (X → Bool) : ℚ)
  have hh : h ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have H := univ.card_filter_add_card_filter_not (fun x : X → Bool ↦ sat C x = true)
  have hc : (#{x | sat C x = true} : ℚ) + (#{x | sat C x = false} : ℚ) = h := by
    dsimp [h]; simp only [Bool.not_eq_true, card_univ] at H; exact_mod_cast H
  change (#{x | sat C x = true} : ℚ)/h = _
  by_cases ht : Opposite C
  · rw [ite_eq_left ht]
    have hz : (univ.filter fun x ↦ sat C x = false) = ∅ := filter_eq_empty_iff.mpr
      fun x _ hx ↦ (falsified C x).mp hx |>.1 <| ht
    rw [hz, card_empty, Nat.cast_zero, add_zero] at hc; rw [hc, div_self hh]
  · rw [ite_eq_right ht]
    have hz : (univ.filter fun x ↦ sat C x = false) =
        (univ.filter fun x : X → Bool ↦ ∀ i ∈ vars C, x i = decide ((i,false) ∈ C)) := by
      ext x; simp [falsified, ht]
    have he := pattern (vars C) (fun i ↦ decide ((i,false) ∈ C))
    rw [← hz] at he; change _ / h = _ at he
    rw [← he]; field_simp; linarith

/-- **Marginal TV certificate on exactly $t$ coordinates.** For a finite seed generator,
on each $t$-variable set every Boolean event in its projected assignment has probability
within $\delta$ of the corresponding event for a uniform full assignment. This is the event
form of finite TV; at zero error this is exact $t$-wise independence.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§24.2, Definitions 24.2.5 and 24.2.16, pp. 461, 465; here events use counts. -/
def Marginals [Fintype X] [Fintype Ω] (G : Ω → X → Bool) (t : ℕ) (δ : ℚ) : Prop :=
  ∀ S : Finset X, S.card = t → ∀ E : (S → Bool) → Bool,
    |prob (fun z ↦ E (fun i ↦ G z i)) - prob (fun x : X → Bool ↦ E (fun i ↦ x i))| ≤ δ

private lemma local_gap [Fintype X] [Fintype Ω] (G : Ω → X → Bool) {t : ℕ} {δ : ℚ}
    (hG : Marginals G t δ) (ht : t ≤ Fintype.card X) (C : List (X × Bool))
    (hC : (vars C).card ≤ t) :
    |prob (sat C ∘ G) - prob (sat C)| ≤ δ := by
  obtain ⟨S,hS,_,hc⟩ := exists_subsuperset_card_eq (subset_univ _) hC (by simpa using ht)
  let E (y : S → Bool) := sat C (fun i ↦ if h : i ∈ S then y ⟨i,h⟩ else false)
  have he (x : X → Bool) : E (fun i ↦ x i) = sat C x := by
    apply Bool.eq_iff_iff.mpr
    simp only [E, sat, List.any_eq_true, beq_iff_eq]
    constructor <;> rintro ⟨⟨i,b⟩,hb,he⟩ <;> exact ⟨(i,b),hb,by simpa [hS (var_mem hb)] using he⟩
  simpa only [he, Function.comp_def] using hG S hc E

/-- **Weighted satisfaction score.**
Each indexed clause contributes its weight if satisfied and zero otherwise. Different indices can
carry the same clause. We use rational weights so all comparisons made by the deterministic
search are executable. The clause index set is finite.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§24.2, Lemma 24.2.4, pp. 460–461; the book averages unweighted indicators. -/
def score [Fintype J] (C : J → List (X × Bool)) (w : J → ℚ) (x : X → Bool) : ℚ :=
  ∑ j, if sat (C j) x then w j else 0

private def mean {A : Type*} [Fintype A] (f : A → ℚ) := (∑ x, f x) / Fintype.card A

omit [DecidableEq X] in
private lemma score_mean [Fintype J] [Fintype Ω] (G : Ω → X → Bool) (C : J → List (X × Bool))
    (w : J → ℚ) : mean (score C w ∘ G) = ∑ j, w j * prob (sat (C j) ∘ G) := by
  unfold mean; simp only [Function.comp_apply, score]; rw [sum_comm, sum_div]
  apply sum_congr rfl; intro j _
  simp [prob, ← sum_filter, div_eq_mul_inv, mul_left_comm, mul_comm]

/-- **Weighted marginal weak fooling.**
For nonnegative weights, $t$ at most the number of variables, and projected TV at most
$\delta\ge0$ on every $t$ variables, the mean score gap from a uniform assignment is at most
$\delta\sum w_j$. Non-tautological clauses may involve any number of distinct variables up to
$t$. Taking $\delta=0$ gives exact weak fooling. Variables and clause indices range over finite
sets, and seeds over a finite nonempty set.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§24.2, Lemmas 24.2.8 and 24.2.18, pp. 462, 466; the printed losses are zero and $2\delta$ for
unweighted clauses. Testing the clause event directly gives $\delta$ here. -/
theorem weak [Fintype X] [Fintype Ω] [Nonempty Ω] [Fintype J] (G : Ω → X → Bool)
    {t : ℕ} {δ : ℚ} (hδ : 0 ≤ δ) (hG : Marginals G t δ) (ht : t ≤ Fintype.card X)
    (C : J → List (X × Bool)) (w : J → ℚ) (hw : ∀ j, 0 ≤ w j)
    (hC : ∀ j, Opposite (C j) ∨ (vars (C j)).card ≤ t) :
    |(∑ z, score C w (G z)) / Fintype.card Ω - (∑ x, score C w x) / Fintype.card (X → Bool)| ≤
      δ * ∑ j, w j := by
  have he (j : J) : |prob (sat (C j) ∘ G) - prob (sat (C j))| ≤ δ := by
    rcases hC j with h | h
    · have H x : sat (C j) x = true := by
        cases ho : sat (C j) x
        · exact ((falsified _ _).mp ho |>.1 h).elim
        · rfl
      simpa [prob, Function.comp_def, H, Fintype.card_ne_zero] using hδ
    · exact local_gap G hG ht _ h
  change |mean (score C w ∘ G) - mean (score C w ∘ id)| ≤ _
  rw [score_mean, score_mean, ← sum_sub_distrib, mul_sum]
  apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro j _
  rw [Function.comp_id, ← mul_sub, abs_mul, abs_of_nonneg (hw j), mul_comm δ]
  exact mul_le_mul_of_nonneg_left (he j) (hw j)

/-- **Scan a finite seed table.** Given scores on seeds $0,\ldots,N$, compare the last score
to the cached best of the preceding prefix. Return the winning seed, its score, and a tally that
starts at $1$ on seed $0$ and is incremented once per further table entry, choosing the earlier
seed at ties. This algorithm needs no real-number oracle.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§24.2, Algorithm 24.2.2, p. 463; here the search returns the seed as well. -/
def search : (N : ℕ) → (Fin (N + 1) → ℚ) → Fin (N + 1) × ℚ × ℕ
  | 0, f => (0, f 0, 1)
  | N+1, f =>
    let r := search N (fun i ↦ f i.castSucc)
    let v := f (Fin.last (N+1))
    if r.2.1 < v then (Fin.last (N+1), v, r.2.2+1) else (r.1.castSucc, r.2.1, r.2.2+1)

/-- **Maximum and table tally.** Scanning $N+1$ rational scores, the returned score is the
score of the returned seed and is at least every score in the table; the third component, a
tally that `search` increments once per table entry, equals $N+1$. When the table indexes $2^s$
binary seeds this tally is $2^s$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§24.2, Algorithm 24.2.2 and Corollaries 24.2.19, 24.2.22, pp. 463, 466–467; the book bounds
runtime for particular generators; here only table entries are tallied. -/
theorem search_spec (N : ℕ) (f : Fin (N + 1) → ℚ) : let r := search N f
    r.2.1 = f r.1 ∧ r.2.2 = N+1 ∧ ∀ j, f j ≤ r.2.1 := by
  induction N with
  | zero => exact ⟨rfl,rfl,fun j ↦ (congrArg f (show j = 0 by apply Fin.ext; omega)).le⟩
  | succ N ih =>
    let g := fun i : Fin (N + 1) ↦ f i.castSucc
    obtain ⟨h₁,h₂,hmax⟩ := ih g
    simp only [search]
    split <;> rename_i h
    · exact ⟨rfl, congrArg Nat.succ h₂, Fin.lastCases le_rfl fun i ↦ (hmax i).trans h.le⟩
    · exact ⟨h₁, congrArg Nat.succ h₂, Fin.lastCases (le_of_not_gt h) hmax⟩

/-- **The returned assignment meets the Max-$t$-SAT bound.**
Given an enumerated generator with $\delta$-close $t$-coordinate marginals and nonnegative
weights, assume each clause is tautological or has exactly $t$ distinct underlying variables.
With $t$ at most the number of variables, the selected seed satisfies weight at least
$(1-2^{-t}-\delta)\sum w_j$. It also achieves that fraction of the optimal satisfied weight,
since it does so against every assignment. Variables and clause indices range over finite sets.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§24.2, Lemmas 24.2.8, 24.2.18 and Corollaries 24.2.19, 24.2.22, pp. 462, 466–467; here the event
bound loses $\delta$ and the supplied generator is enumerated. -/
theorem guarantee [Fintype X] [Fintype J] (N : ℕ) (G : Fin (N + 1) → X → Bool)
    {t : ℕ} {δ : ℚ} (hδ : 0 ≤ δ) (hG : Marginals G t δ) (ht : t ≤ Fintype.card X)
    (C : J → List (X × Bool)) (w : J → ℚ) (hw : ∀ j, 0 ≤ w j)
    (hC : ∀ j, Opposite (C j) ∨ (vars (C j)).card = t) :
    let a := G (search N (score C w ∘ G)).1
    let r := 1 - (1/2 : ℚ)^t - δ
    r * (∑ j, w j) ≤ score C w a ∧ ∀ x, r * score C w x ≤ score C w a := by
  intro a r
  have H := weak G hδ hG ht C w hw (fun j ↦ (hC j).imp_right Eq.le)
  have hb j : 1 - (1/2 : ℚ)^t ≤ prob (sat (C j)) := by
    rw [baseline]; split <;> rename_i h
    · linarith [show 0 ≤ (1/2 : ℚ)^t by positivity]
    · rw [(hC j).resolve_left h]
  have hu : (1 - (1/2 : ℚ)^t) * ∑ j, w j ≤ mean (score C w ∘ id) := by
    rw [score_mean, mul_sum]; exact sum_le_sum fun j _ ↦ by
      rw [Function.comp_id, mul_comm]; exact mul_le_mul_of_nonneg_left (hb j) (hw j)
  have hr := search_spec N (score C w ∘ G)
  have hmax : (∑ z, score C w (G z)) / Fintype.card (Fin (N + 1)) ≤ score C w a := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    have hm := sum_le_sum (s := univ) (fun z _ ↦ hr.2.2 z)
    simpa only [sum_const, card_univ, nsmul_eq_mul, hr.1, mul_comm, Function.comp_apply] using hm
  change _ ≤ (∑ x, score C w x) / Fintype.card (X → Bool) at hu
  have hgoal : r * (∑ j, w j) ≤ score C w a := by
    dsimp [r]; rw [sub_mul]; linarith [(abs_le.mp H).1]
  refine ⟨hgoal, fun x ↦ ?_⟩
  have Hs y : 0 ≤ score C w y ∧ score C w y ≤ ∑ j, w j := by
    constructor
    · exact sum_nonneg fun j _ ↦ by split <;> first | exact hw j | rfl
    · exact sum_le_sum fun j _ ↦ by split <;> first | exact hw j | rfl
  rcases le_total 0 r with h | h
  · exact (mul_le_mul_of_nonneg_left (Hs x).2 h).trans hgoal
  · exact (mul_nonpos_of_nonpos_of_nonneg h (Hs x).1).trans (Hs a).1

/-- **Recovering the unweighted guarantee by integrality.** With $m$ unit-weight clauses,
let $z$ be the integer number satisfied by the selected assignment. If its loss from
$(1-2^{-t})m$ is at most $m\delta$ and $2^t m\delta<1$, then there is no loss at all. The
strict threshold uses the denominator of the target; arbitrary rational weights need not have
this unit-clause spacing.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§24.2, Corollary 24.2.19, p. 466; the book chooses a smaller error for its $2\delta$ loss; here
the rounding condition uses the single-event $\delta$ bound. -/
theorem round_count (m z t : ℕ) {δ : ℚ} (hsmall : (2 : ℚ) ^ t * m * δ < 1)
    (hz : (1 - (1 / 2 : ℚ) ^ t - δ) * m ≤ z) : (1 - (1 / 2 : ℚ) ^ t) * m ≤ z := by
  let q : ℚ := 2^t
  have hq : 0 < q := by dsimp [q]; positivity
  have hi : (1/2 : ℚ)^t = 1/q := by simp [q]
  rw [hi] at hz ⊢; change q * m * δ < 1 at hsmall
  have he := (mul_le_mul_of_nonneg_left hz hq.le)
  have hmul : q*((1-1/q-δ)*m) = q*m-m-q*m*δ := by field_simp
  rw [hmul] at he
  have hj : q*m < q*z + m + 1 := by linarith
  have hnat : 2^t*m < 2^t*z + m + 1 := by dsimp [q] at hj; exact_mod_cast hj
  have hh : q*m ≤ q*z+m := by dsimp [q]; exact_mod_cast Nat.le_of_lt_succ hnat
  apply (mul_le_mul_iff_right₀ hq).mp
  calc q*((1-1/q)*m) = q*m-m := by field_simp
       _ ≤ _ := by linarith

end Cslib.Algorithms.SAT.MaxSAT.MarginalDerandomization
