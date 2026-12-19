/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Threshold-set duality for a finite stationary walk

Sources: the threshold-set chain is the evolving-set process of B. Morris and Y. Peres,
*Evolving sets, mixing and heat kernel bounds*, Probab. Theory Related Fields 133 (2005),
245–266 (pages of arXiv:math/0305349v2), and of D. A. Levin, Y. Peres and E. L. Wilmer,
*Markov Chains and Mixing Times*, 2nd ed. (2017), Chapter 17; each declaration names its
locators. Background: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, pp. 35–37; §4.1, Definition 4.13, p. 88. Vadhan describes Markov matrix evolution and
relates edge expansion of a regular graph to one-step escape from a set.
-/

public section

namespace MathlibExt.Probability.ThresholdSetWalk

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (π : V → ℝ)

private noncomputable abbrev top (s : Finset ℝ) := (insert 0 s).max' (insert_nonempty ..)
private noncomputable abbrev gap (s : Finset ℝ) (u : ℝ) := u - top (s.filter (· < u))
private lemma greatest (s : Finset ℝ) {r : ℝ} (hr : r ∈ s) (h : ∀ u ∈ s, u ≤ r) (z : 0 ≤ r) :
    top s = r := by
  apply le_antisymm
  · apply max'_le; intro u hu; rcases mem_insert.mp hu with rfl | hs
    · exact z
    · exact h _ hs
  · exact le_max' _ _ (mem_insert_of_mem hr)

private lemma telescope (s : Finset ℝ) (h : ∀ u ∈ s, 0 ≤ u) : ∑ u ∈ s, gap s u = top s := by
  induction s using Finset.induction_on_max with
  | empty => simp [top]
  | insert a s ha ih =>
    have no : a ∉ s := fun e ↦ (ha a e).false
    have eq (u) (hu : u ∈ s) : gap (insert a s) u = gap s u := by
      simp [gap, filter_insert, not_lt_of_gt (ha _ hu)]
    have pred : (insert a s).filter (· < a) = s := by ext; simp; grind
    have za := h a (mem_insert_self ..)
    have high : ∀ u ∈ insert a s, u ≤ a := by intro u hu; grind
    rw [sum_insert no, sum_congr rfl eq, ih (fun _ e ↦ h _ (mem_insert_of_mem e)),
      greatest _ (mem_insert_self ..) high za]
    simp [gap, pred]

private lemma cdf (s : Finset ℝ) (h : ∀ u ∈ s, 0 ≤ u) (r : ℝ) (hr : r ∈ s) :
    (∑ u ∈ s with u ≤ r, gap s u) = r := by
  let t := s.filter (· ≤ r)
  have eq (u) (hu : u ∈ t) : gap s u = gap t u := by
    have same : s.filter (· < u) = t.filter (· < u) := by
      ext v; simp only [t, mem_filter]; have := (mem_filter.mp hu).2; grind
    exact congrArg (fun l ↦ u - top l) same
  change t.sum _ = r; rw [sum_congr rfl eq, telescope _ (fun _ e ↦ h _ (mem_filter.mp e).1)]
  exact greatest t (mem_filter.mpr ⟨hr, le_rfl⟩) (fun _ e ↦ (mem_filter.mp e).2) (h _ hr)

/-- **Incoming stationary-flow ratio.** On a finite vertex type with decidable equality, for
real row kernel $P$ and masses $π$ (intended to be positive and stationary), the score at $y$
is the total flow from $S$ into $y$ divided by $π(y)$. It uses incoming, not outgoing, transitions.

Sources: B. Morris and Y. Peres, *Evolving sets, mixing and heat kernel bounds*, Probab. Theory
Related Fields 133 (2005), 245–266 (pages of arXiv:math/0305349v2), "Definition: Evolving sets",
p. 3; D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017),
(17.13), p. 250. Background: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1 p. 88 discusses stationary cut flow for regular graphs. -/
@[expose] noncomputable def score (S : Finset V) (y : V) := (∑ x ∈ S, π x * P x y) / π y

/-- **Finite common-threshold transition.** For a finite type with decidable equality and real
scores in $[0,1]$, collect every distinct score and the endpoint $1$. Give each level $u$ the
length from its predecessor (or zero) to $u$; send that mass to $\\{y:r_y≥u\\}$. All scores are
compared with one common level, not with independent inclusion trials; equal scores are tied.

Sources: the uniform-threshold rule is in Morris and Peres, *Evolving sets, mixing and heat
kernel bounds* (2005), "Definition: Evolving sets", p. 3, and in Levin, Peres and Wilmer,
*Markov Chains and Mixing Times*, 2nd ed., (17.13), p. 250. The level-spacing formula is derived
here. Background: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–37 gives finite row-walk context. -/
@[expose] noncomputable def draw (r : V → ℝ) (T : Finset V) : ℝ :=
  let L := insert 1 (univ.image r)
  ∑ u ∈ L, if univ.filter (fun y ↦ u ≤ r y) = T then
    u - (insert 0 (L.filter (· < u))).max' (insert_nonempty ..) else 0

private noncomputable abbrev K := fun (S T : Finset V) ↦ draw (score P π S) T
private noncomputable abbrev levels (r : V → ℝ) := insert 1 (univ.image r)
private noncomputable abbrev cut (r : V → ℝ) (u : ℝ) := univ.filter (fun y ↦ u ≤ r y)
private lemma push (r : V → ℝ) (f : Finset V → ℝ) :
    ∑ T, draw r T * f T = ∑ u ∈ levels r, gap (levels r) u * f (cut r u) := by
  simp only [draw, sum_mul, ite_mul, zero_mul]; rw [sum_comm]; simp [levels, gap, cut]

omit [DecidableEq V] in
private lemma interval (r : V → ℝ) (h : ∀ y, r y ∈ Set.Icc 0 1) (u : ℝ) (hu : u ∈ levels r) :
    u ∈ Set.Icc 0 1 := by
  rcases mem_insert.mp hu with rfl | hy
  · exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨y, _, rfl⟩ := mem_image.mp hy; exact h y

/-- **Normalization and threshold marginals.** For finite vertices with decidable equality
and scores in $[0,1]$, the finite masses on sets are nonnegative, sum to one, and give
inclusion probability exactly $r_y$ at each vertex, including scores zero and one.

Sources: the marginals are Morris and Peres, *Evolving sets, mixing and heat kernel bounds*
(2005), (12), p. 4, and Levin, Peres and Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
(17.14), p. 250. Background: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1 p. 88 gives the regular cut interpretation. -/
theorem threshold_law (r : V → ℝ) (h : ∀ y, r y ∈ Set.Icc 0 1) :
    (∀ T, 0 ≤ draw r T) ∧ ∑ T, draw r T = 1 ∧ ∀ y, (∑ T with y ∈ T, draw r T) = r y := by
  have nn u hu := (interval r h u hu).1
  refine ⟨fun T ↦ sum_nonneg (fun u hu ↦ ?_), ?_, fun y ↦ ?_⟩
  · split_ifs
    · apply sub_nonneg.mpr; apply max'_le; intro v hv
      rcases mem_insert.mp hv with rfl | e
      · exact nn _ hu
      · exact (mem_filter.mp e).2.le
    · exact le_rfl
  · have eq := push r (fun _ ↦ 1); simp only [mul_one] at eq; rw [eq, telescope _ nn]
    exact greatest _ (mem_insert_self ..) (fun u hu ↦ (interval r h u hu).2) zero_le_one
  · have eq := push r (fun T ↦ if y ∈ T then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, cut, mem_filter, mem_univ, true_and, ← sum_filter] at eq
    exact eq.trans (cdf _ nn _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ y))))

/-- **Joint inclusion under a single threshold.** On a finite set with decidable equality and
real scores in $[0,1]$, two vertices are retained together with probability the smaller score,
not in general the product of the scores. Equal levels and repeated vertices are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1 p. 88 concerns stationary escape in regular graphs. The joint inclusion identity for the
finite common-threshold law is derived here. -/
theorem joint (r : V → ℝ) (h : ∀ y, r y ∈ Set.Icc 0 1) (x y : V) :
    (∑ T with x ∈ T ∧ y ∈ T, draw r T) = min (r x) (r y) := by
  have eq := push r (fun T ↦ if x ∈ T ∧ y ∈ T then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, cut, mem_filter, mem_univ, true_and, ← le_min_iff,
    ← sum_filter] at eq
  apply eq.trans; apply cdf _ (fun u hu ↦ (interval r h u hu).1)
  rcases le_total (r x) (r y) with e | e
  · rw [min_eq_left e]; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ x))
  · rw [min_eq_right e]; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ y))

private noncomputable abbrev M : Matrix (Finset V) (Finset V) ℝ := K P π
private noncomputable abbrev D : Matrix (Finset V) V ℝ := fun S y ↦ if y ∈ S then π y else 0
private abbrev vol (S : Finset V) := ∑ y ∈ S, π y
private lemma score_ok (hp : P ∈ rowStochastic ℝ V) (hπ : ∀ y, 0 < π y) (hs : π ᵥ* P = π)
    (S : Finset V) (y : V) : score P π S y ∈ Set.Icc 0 1 := by
  have nn i := mul_nonneg (hπ i).le (nonneg_of_mem_rowStochastic hp (i := i) (j := y))
  refine ⟨div_nonneg (sum_nonneg fun i _ ↦ nn i) (hπ y).le,(div_le_one (hπ y)).mpr ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ nn i)).trans_eq (congrFun hs y)

private lemma intertwine (hp : P ∈ rowStochastic ℝ V) (hπ : ∀ y, 0 < π y) (hs : π ᵥ* P = π) :
    M P π * D π = D π * P := by
  ext S y
  simp only [Matrix.mul_apply, D, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_mem, univ_inter]
  change (∑ T, if y ∈ T then K P π S T * π y else 0) = _
  rw [← sum_filter, ← sum_mul,(threshold_law _ (score_ok P π hp hπ hs S)).2.2 y]
  exact div_mul_cancel₀ _ (hπ y).ne'

private lemma liftPow {U T : Type*} [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]
    (A : Matrix U U ℝ) (B : Matrix U T ℝ) (C : Matrix T T ℝ) (h : A * B = B * C) (n : ℕ) :
    A ^ n * B = B * C ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc, ← pow_succ']

/-- **Evolving-set stochasticity and volume martingale.** On a finite vertex set with
decidable equality, a stochastic real row kernel $P$ and positive stationary weights $π$
define the set kernel by applying `draw` to its incoming-flow scores. It is stochastic and
preserves the stationary volume of the current set in conditional expectation, at every lag.
Normalization of $π$ is not required for this statement.

Sources: Morris and Peres, *Evolving sets, mixing and heat kernel bounds* (2005), Lemma 6,
p. 8; Levin, Peres and Wilmer, *Markov Chains and Mixing Times*, 2nd ed., Lemma 17.13,
pp. 250–251. Background: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1 Definition 4.13 and discussion p. 88 give stationary escape for regular walks. -/
theorem martingale (hp : P ∈ rowStochastic ℝ V) (hπ : ∀ y, 0 < π y) (hs : π ᵥ* P = π) :
    let k : Matrix (Finset V) (Finset V) ℝ := fun S T ↦ draw (score P π S) T
    k ∈ rowStochastic ℝ _ ∧ ∀ n S, ∑ T, (k ^ n) S T * (∑ y ∈ T, π y) = ∑ y ∈ S, π y := by
  intro k
  refine ⟨mem_rowStochastic_iff_sum.mpr ⟨fun S ↦ (threshold_law _ (score_ok P π hp hπ hs S)).1,
    fun S ↦ (threshold_law _ (score_ok P π hp hπ hs S)).2.1⟩, ?_⟩
  intro n S; have e := congrArg (fun A : Matrix (Finset V) V ℝ ↦ A *ᵥ 1)
    (liftPow _ _ _ (intertwine P π hp hπ hs) n)
  have dv : D π *ᵥ 1 = vol π := by funext T; simp [D, vol, mulVec, dotProduct, sum_ite_mem]
  have one : P ^ n *ᵥ 1 = 1 := by
    funext x; simpa [mulVec, dotProduct] using
      sum_row_of_mem_rowStochastic ((rowStochastic ℝ V).pow_mem hp n) x
  rw [← mulVec_mulVec, ← mulVec_mulVec, dv, one, dv] at e
  exact congrFun e S

/-- **Exact finite-time singleton duality.** On a finite vertex set with decidable equality,
positive stationary weights $π$ and real stochastic row kernel $P$, start the threshold chain
at the singleton $\\{x\\}$. Then $(P^n)_{xy}$ is $π(y)/π(x)$ times the probability that $y$ belongs
to the set after $n$ steps. No detailed balance, irreducibility or aperiodicity is needed.

Sources: Morris and Peres, *Evolving sets, mixing and heat kernel bounds* (2005),
Proposition 7, p. 8; Levin, Peres and Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
Lemma 17.12, p. 250. Background: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–37 gives row matrix evolution. -/
theorem duality (hp : P ∈ rowStochastic ℝ V) (hπ : ∀ y, 0 < π y) (hs : π ᵥ* P = π)
    (n : ℕ) (x y : V) : let k : Matrix (Finset V) (Finset V) ℝ := fun S T ↦ draw (score P π S) T
    (P ^ n) x y = π y / π x * ∑ T with y ∈ T, (k ^ n) {x} T := by
  intro k; have e := congrFun (congrFun (liftPow _ _ _ (intertwine P π hp hπ hs) n) {x}) y
  simp only [Matrix.mul_apply, D, mul_ite, ite_mul, mul_zero, zero_mul, ← sum_filter,
    mem_singleton] at e
  rw [← sum_mul] at e
  have one : (∑ a with a = x, π a * (P ^ n) a y) = π x * (P ^ n) x y := by rw [sum_filter]; simp
  rw [one] at e
  change (∑ T with y ∈ T, (k ^ n) {x} T) * π y = π x * (P ^ n) x y at e
  rw [div_mul_eq_mul_div, eq_div_iff (hπ x).ne']; linarith only [e]

/-- **Volume-biased set transition.** For finite vertices with decidable equality, positive
stationary weights and a stochastic real row kernel, multiply each ordinary threshold-set
transition by the new volume divided by the old. Empty sets have zero biased mass from a
nonempty set; define their otherwise unused row to stay empty. Volume means total $π$ mass.

Sources: Morris and Peres, *Evolving sets, mixing and heat kernel bounds* (2005), (28), p. 11;
Levin, Peres and Wilmer, *Markov Chains and Mixing Times*, 2nd ed., (17.36), p. 256. The row of
the empty set is a convention of this file. Background: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1 p. 88 interprets escape conditional on the starting set in a regular graph. -/
@[expose] noncomputable def biased : Matrix (Finset V) (Finset V) ℝ := fun S T ↦
  if S = ∅ then (if T = ∅ then 1 else 0) else
    draw (score P π S) T * (∑ y ∈ T, π y) / ∑ x ∈ S, π x

/-- **Stationary sampling link.** For finite vertices with decidable equality and weights $π$
(intended to be a strictly positive probability law), sample $y$ from $π$ conditioned to the
current nonempty set.
Use $π$ itself on the auxiliary empty state of the biased chain.

Sources: Levin, Peres and Wilmer, *Markov Chains and Mixing Times*, 2nd ed., Theorem 17.23,
p. 257, uses this link (π conditioned on the set) for the volume-biased evolving-set chain. The
value on the empty state is a convention of this file. Background: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1 p. 88 uses a stationary starting point conditioned on a set. -/
@[expose] noncomputable def link : Matrix (Finset V) V ℝ := fun S y ↦
  if S = ∅ then π y else (if y ∈ S then π y else 0) / ∑ x ∈ S, π x

omit [Fintype V] [DecidableEq V] in
private lemma pos (hπ : ∀ y, 0 < π y) {S : Finset V} (h : S ≠ ∅) : 0 < vol π S :=
  sum_pos (fun i _ ↦ hπ i) (nonempty_iff_ne_empty.mpr h)

/-- **Size bias and intertwining at every time.** For a finite stochastic row matrix with
positive stationary probability law and decidable state equality, the volume-biased kernel
is stochastic, as is the link from sets to vertices. Evolving the biased set $n$ steps and
sampling by the link equals sampling by the link and taking $n$ steps of the original walk.

Sources: Morris and Peres, *Evolving sets, mixing and heat kernel bounds* (2005), p. 11 (rows
of the biased kernel sum to one; Fill's identification of it with a strong stationary dual);
Levin, Peres and Wilmer, *Markov Chains and Mixing Times*, 2nd ed., Theorem 17.23, p. 257, which
gives the intertwining in coupling form and credits it to Diaconis and Fill (1990).
Background: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 36 gives row evolution. -/
theorem linked (hp : P ∈ rowStochastic ℝ V) (hπ : ∀ y, 0 < π y) (hs : π ᵥ* P = π)
    (h1 : ∑ y, π y = 1) : biased P π ∈ rowStochastic ℝ _ ∧
    ((∀ S y, 0 ≤ link π S y) ∧ ∀ S, ∑ y, link π S y = 1) ∧
    ∀ n, biased P π ^ n * link π = link π * P ^ n := by
  have nn (S T : Finset V) := (threshold_law _ (score_ok P π hp hπ hs S)).1 T
  have nz (S : Finset V) : 0 ≤ vol π S := sum_nonneg fun i _ ↦ (hπ i).le
  refine ⟨mem_rowStochastic_iff_sum.mpr ⟨fun S T ↦ ?_, fun S ↦ ?_⟩,⟨fun S y ↦ ?_, fun S ↦ ?_⟩, ?_⟩
  · unfold biased; split_ifs <;> first
      | exact div_nonneg (mul_nonneg (nn S T) (nz T)) (nz S) | norm_num
  · by_cases e : S = ∅
    · simp [biased, e]
    simp only [biased, ite_eq_right e, ← sum_div]
    have h := (martingale P π hp hπ hs).2 1 S
    change (∑ T, (M P π ^ 1) S T * vol π T) = vol π S at h
    rw [pow_one (M P π)] at h
    change (∑ T, M P π S T * vol π T) / vol π S = 1; rw [h, div_self (pos π hπ e).ne']
  · unfold link; split_ifs <;> first | exact (hπ _).le | exact div_nonneg (hπ _).le (nz _) | simp
  · by_cases e : S = ∅
    · simp [link, e, h1]
    simp [link, e, ← sum_div, sum_ite_mem,(pos π hπ e).ne']
  · apply liftPow; ext S y; by_cases h : S = ∅
    · subst S
      simpa +contextual [Matrix.mul_apply, Matrix.vecMul, dotProduct, biased, link] using
        (congrFun hs y).symm
    have entry (T : Finset V) : biased P π S T * link π T y =
        M P π S T * D π T y / vol π S := by
      by_cases e : T = ∅
      · simp [e, h, biased, link, D]
      simp only [biased, h, ite_false, link, ite_eq_right e, D, vol]
      field_simp [(pos π hπ e).ne']
    have eq := congrFun (congrFun (intertwine P π hp hπ hs) S) y
    simp only [Matrix.mul_apply]; simp_rw [entry]
    simp only [← sum_div, link, ite_eq_right h, div_mul_eq_mul_div]
    apply congrArg (· / vol π S); exact eq

/-- **Finite-time volume bias.** On finite vertices with decidable equality, given a
stochastic row matrix and positive stationary weights, multiplying the biased $n$-step mass
by the initial volume gives the ordinary $n$-step mass times the terminal volume. No division
by zero is needed, even for empty endpoint sets; the weights need not sum to one.

Sources: Morris and Peres, *Evolving sets, mixing and heat kernel bounds* (2005), p. 11.
Background: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 36 gives row matrix evolution. -/
theorem bias_powers (hp : P ∈ rowStochastic ℝ V) (hπ : ∀ y, 0 < π y) (hs : π ᵥ* P = π)
    (n : ℕ) (S T : Finset V) :
    let k : Matrix (Finset V) (Finset V) ℝ := fun U W ↦ draw (score P π U) W
    (∑ y ∈ S, π y) * (biased P π ^ n) S T = (k ^ n) S T * ∑ y ∈ T, π y := by
  intro k; let v := diagonal (vol π)
  have e : k * v = v * biased P π := by
    ext U W; rw [mul_diagonal, diagonal_mul]; by_cases h : U = ∅
    · subst U; have m := (martingale P π hp hπ hs).2 1 ∅
      change (∑ X, (k ^ 1) ∅ X * vol π X) = 0 at m; rw [pow_one] at m
      have nn X := ((threshold_law _ (score_ok P π hp hπ hs ∅)).1 X)
      simpa [vol] using (sum_eq_zero_iff_of_nonneg (fun X _ ↦ mul_nonneg (nn X)
        (sum_nonneg (fun y _ ↦ (hπ y).le)))).mp m W (mem_univ W)
    · simp only [biased, ite_eq_right h]; field_simp [(pos π hπ h).ne']; exact mul_comm ..
  have eq := congrFun (congrFun (liftPow _ _ _ e n) S) T
  simpa only [v, mul_diagonal, diagonal_mul] using eq.symm

/-- **Absorption and the separation bound.** On a finite nonempty state space with decidable
equality, a stochastic row kernel and a strictly positive stationary probability $π$, the
full set is absorbing for the biased chain. From a singleton, its probability of not being
full by time $n$ bounds $1-P^n(x,y)/π(y)$ for every endpoint $y$.
No assertion of eventual absorption is required.

Sources: absorption at the full set is in Morris and Peres, *Evolving sets, mixing and heat
kernel bounds* (2005), p. 4. The bound is Levin, Peres and Wilmer, *Markov Chains and Mixing
Times*, 2nd ed., Corollary 17.24, p. 258, with Lemma 6.12, p. 79. Background: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–37 treats row-matrix mixing. -/
theorem separation (hp : P ∈ rowStochastic ℝ V) (hπ : ∀ y, 0 < π y) (hs : π ᵥ* P = π)
    (h1 : ∑ y, π y = 1) (n : ℕ) (x y : V) :
    (∀ T, biased P π univ T = if T = univ then 1 else 0) ∧
    1 - (P ^ n) x y / π y ≤ 1 - (biased P π ^ n) {x} univ := by
  let _ : Nonempty V := ⟨x⟩
  have full z : score P π univ z = 1 := by
    change (π ᵥ* P) z / π z = 1; rw [hs, div_self (hπ z).ne']
  have drawFull (T : Finset V) : draw (score P π univ) T = if T = univ then 1 else 0 := by
    rw [show score P π univ = (fun _ ↦ 1) from funext full]
    simp [draw, image_const univ_nonempty, filter_singleton, eq_comm]
  refine ⟨fun T ↦ ?_, ?_⟩
  · simp only [biased, ite_eq_right univ_nonempty.ne_empty, drawFull, h1, div_one]
    split_ifs with e
    · subst T; simpa using h1
    · simp
  · obtain ⟨sto,⟨nn, _⟩, pw⟩ := linked P π hp hπ hs h1
    have eq := congrFun (congrFun (pw n) {x}) y
    have ls z : link π {x} z = if z = x then 1 else 0 := by
      by_cases e : z = x <;> simp [link, e,(hπ x).ne']
    simp only [Matrix.mul_apply, ls, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
      ite_true] at eq
    have less := single_le_sum (s := univ) (fun T _ ↦ mul_nonneg
      (nonneg_of_mem_rowStochastic ((rowStochastic ℝ _).pow_mem sto n) (i := {x}) (j := T))
      (nn T y))
      (mem_univ (univ : Finset V))
    rw [eq] at less
    simp only [link, ite_eq_right univ_nonempty.ne_empty, mem_univ, ite_true, h1, div_one] at less
    exact sub_le_sub_left ((le_div_iff₀ (hπ y)).mpr less) 1

end MathlibExt.Probability.ThresholdSetWalk
