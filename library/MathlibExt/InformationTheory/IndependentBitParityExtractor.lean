/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProductDistance
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parity blocks extract from independent biased bits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170; the book gives asymptotic error m·2^{−Ω(n/m)} for independent
bounded-bias bits; the finite product law and constants are derived here. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.IndependentBitParityExtractor

open Finset MathlibExt.Probability.FiniteStatisticalDistance
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)

/-- **Binary coordinate mass.** For a one-probability $p$ in $[0,1]$, assign mass $p$ to true
and $1-p$ to false. The parameter is a probability, not the signed bias $1-2p$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, pp. 168–170, Proposition 6.5; the source allows different one-probabilities in [δ,1−δ];
here a single bit is represented by its two atom masses. -/
noncomputable def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

private lemma sum_coin (p : ℝ) : ∑ b, coin p b = 1 := by rw [Fintype.sum_bool]; simp [coin]

/-- **Parity fold and XOR count.** For a word of $k$ bits, return its parity and the number of
binary XORs used by this recursion, including the XOR against the initial false bit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170; the construction takes each block’s parity; the recursive fold
and its XOR counter are defined here. -/
def block : {k : ℕ} → (Fin k → Bool) → Bool × ℕ
  | 0, _ => (false, 0)
  | _+1, x => let r := block (Fin.tail x); (x 0 ^^ r.1, r.2 + 1)

private def sgn (b : Bool) : ℝ := if b then -1 else 1

private lemma block_sign {k : ℕ} (x : Fin k → Bool) :
    sgn (block x).1 = ∏ j, sgn (x j) := by
  induction k with
  | zero => simp [block, sgn]
  | succ k ih =>
    have he (a b : Bool) : sgn (a ^^ b) = sgn a * sgn b := by cases a <;> cases b <;> norm_num [sgn]
    rw [Fin.prod_univ_succ]; exact (he _ _).trans (congrArg _ (ih (Fin.tail x)))

private lemma block_count {k : ℕ} (x : Fin k → Bool) : (block x).2 = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih (Fin.tail x))

/-- **Exact signed bias of a block.** Let the $k$ inputs be independent bits with respective
one-probabilities $p_j$. Under their normalized product law the probability of odd parity is
$(1-B)/2$ and that of even parity is $(1+B)/2$, where $B=\prod_j(1-2p_j)$. An empty block is
even with probability one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, pp. 168, 170, Proposition 6.5; the text gives exponential decay of parity bias; here
even/odd masses are (1±∏(1−2pⱼ))/2, also for empty blocks. -/
theorem block_law {k : ℕ} (p : Fin k → ℝ) (b : Bool) :
    (∑ x : Fin k → Bool, if (block x).1 = b then productMass (coin ∘ p) x else 0) =
      coin ((1 - ∏ j, (1-2*p j))/2) b := by
  let P := productMass (coin ∘ p)
  have hs : ∑ x, P x = 1 := sum_productMass_eq_one (fun j ↦ sum_coin (p j))
  have hB : ∑ x, P x * sgn (block x).1 = ∏ j, (1-2*p j) := by
    simp only [P, productMass, Function.comp_apply, block_sign, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j b ↦ coin (p j) b * sgn b)]
    apply prod_congr rfl; intro j _; rw [Fintype.sum_bool]; simp [coin, sgn]; ring
  have he x : (if (block x).1 = b then P x else 0) =
      (P x + sgn b * (P x * sgn (block x).1))/2 := by
    cases b <;> cases (block x).1 <;> simp [sgn]
  change (∑ x, if (block x).1 = b then P x else 0) = _
  simp_rw [he, ← sum_div, sum_add_distrib, ← mul_sum, hs, hB]; cases b <;> simp [coin, sgn] <;> ring

/-- **Layout of the full input.** Given $n$ input bits and $m$ output blocks, the used block
positions together with the ignored suffix form a bijective indexing of all $n$ coordinates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170; the proof uses m blocks of length ⌊n/m⌋; here a bijection
accounts for every block position and the unused suffix. -/
def layout (n m : ℕ) : (Fin m × Fin (n / m)) ⊕ Fin (n%m) ≃ Fin n :=
  ((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (Nat.div_add_mod n m))

/-- **Coordinate in a parity block.** For length $n$ and $m$ requested bits, block $i$ uses
coordinate $i\lfloor n / m\rfloor+j$ for $0\le j<\lfloor n / m\rfloor$. The final $n\bmod m$ bits
are not used. At $m=0$ there are no output labels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170; the book specifies block lengths; here block i reads i⌊n/m⌋+j
and no output index exists when m=0. -/
def index (n m : ℕ) (i : Fin m) (j : Fin (n / m)) : Fin n := layout n m (.inl (i,j))

/-- **Parity-block extractor.** From a length-$n$ binary word, output all $m$ block parities.
Blocks have length $\lfloor n / m\rfloor$; when $n<m$ every output is false. No seed is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170; the proof outputs m block parities; here this is a
deterministic map, including false outputs for empty blocks. -/
def extract (n m : ℕ) (x : Fin n → Bool) (i : Fin m) := (block (x ∘ index n m i)).1

/-- **XOR budget.** The implemented parity folds use exactly $m\lfloor n / m\rfloor\le n$ XORs
altogether, for any word of length $n$ and any requested length $m$. This counts XORs only.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170; the book states polynomial time; here the fold starting at
false costs exactly m⌊n/m⌋ XORs, not a full runtime bound. -/
theorem xor_count (n m : ℕ) (x : Fin n → Bool) :
    (∑ i, (block (x ∘ index n m i)).2) = m * (n / m) ∧ m * (n / m) ≤ n := by
  simp [block_count, Nat.mul_div_le]

/-- **Output mass on a prescribed word.** Sum the mass from the independent bits with
one-probabilities $p_j$ over precisely those length-$n$ words mapped to the chosen $m$ bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170; the book bounds the distance of the parity output from uniform;
here each output atom is defined by summing the input law over its fiber. -/
noncomputable def output (n m : ℕ) (p : Fin n → ℝ) (y : Fin m → Bool) : ℝ :=
  ∑ x, if extract n m x = y then productMass (coin ∘ p) x else 0

private def splitWord (n m : ℕ) : (Fin n → Bool) ≃
    (Fin m → Fin (n / m) → Bool) × (Fin (n%m) → Bool) :=
  (((layout n m).symm.arrowCongr (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans ((Equiv.curry _ _ _).prodCongr (Equiv.refl _))

/-- **Joint factorization of the actual output law.**
Give the $n$ input bits independent one-probabilities $p_j$, put $k=\lfloor n/m\rfloor$ and
$B_i=\prod_{j<k}(1-2p_{ik+j})$ for each block $i<m$. Then the mass of each output word $y$ is
$\prod_i q_i(y_i)$, where $q_i(\mathrm{true})=(1-B_i)/2$ and $q_i(\mathrm{false})=(1+B_i)/2$;
in particular the output bits are independent. The last $n \bmod m$ input bits are discarded.
By `block_law`, $q_i$ is the parity law of block $i$ taken on its own.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170; the proof uses disjoint block parities; here joint
probabilities are proved to factor exactly after the discarded suffix is summed out. -/
theorem joint (n m : ℕ) (p : Fin n → ℝ) :
    output n m p = productMass (fun i ↦ coin ((1 - ∏ j, (1 - 2*p (index n m i j)))/2)) := by
  funext y
  let q i := p ∘ index n m i
  let t := fun j ↦ p (layout n m (.inr j))
  let w i := productMass (coin ∘ q i)
  let tail := productMass (coin ∘ t)
  let G (z : (Fin m → Fin (n / m) → Bool) × (Fin (n%m) → Bool)) :=
    (∏ i, if (block (z.1 i)).1 = y i then w i (z.1 i) else 0) * tail z.2
  have hsplit x : productMass (coin ∘ p) x =
      (∏ i, w i ((splitWord n m x).1 i)) * tail (splitWord n m x).2 := by
    change (∏ j, coin (p j) (x j)) = _
    rw [← (layout n m).prod_comp (fun j ↦ coin (p j) (x j)), Fintype.prod_sum_type,
      Fintype.prod_prod_type]
    rfl
  calc
    _ = ∑ x, G (splitWord n m x) := by
      apply sum_congr rfl; intro x _
      dsimp only [G]; rw [Fintype.prod_ite_zero]
      have H : (∀ i, (block ((splitWord n m x).1 i)).1 = y i) ↔ extract n m x = y :=
        funext_iff.symm
      by_cases hh : extract n m x = y
      · simp only [ite_eq_left hh, ite_eq_left (H.mpr hh), hsplit]
      · simp only [ite_eq_right hh, ite_eq_right (mt H.mp hh), zero_mul]
    _ = ∑ z, G z := (splitWord n m).sum_comp G
    _ = ∏ i, ∑ z, if (block z).1 = y i then w i z else 0 := by
      rw [Fintype.sum_prod_type, Fintype.prod_sum]
      apply sum_congr rfl; intro a _
      dsimp only [G]
      have ht : ∑ z, tail z = 1 := sum_productMass_eq_one (fun j ↦ sum_coin (t j))
      simpa only [ht, mul_one] using (mul_sum univ tail
        (∏ i, if (block (a i)).1 = y i then w i (a i) else 0)).symm
    _ = _ := prod_congr rfl fun i _ ↦ block_law (q i) (y i)

/-- **Marginal law of any output coordinate.**
For independent bits with one-probabilities $p_j$, and $q_i$, $B_i$ as in `joint`, summing
the output law over the words with value $b$ at coordinate $i$ gives $q_i(b)$. So its
zero-mass minus its one-mass is $B_i$, the product of $1-2p_j$ over the inputs of block $i$.
By `block_law`, $q_i$ is the parity law of block $i$ taken on its own.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170; the book uses one parity per block; here projection of the
joint law recovers the exact signed bias product for each block. -/
theorem marginal (n m : ℕ) (p : Fin n → ℝ) (i : Fin m) (b : Bool) :
    (∑ y, if y i = b then output n m p y else 0) =
      coin ((1 - ∏ j, (1 - 2*p (index n m i j)))/2) b := by
  let Q k := coin ((1 - ∏ j, (1 - 2*p (index n m k j)))/2)
  let A k (c : Bool) := if k = i → c = b then Q k c else 0
  calc
    _ = ∑ y : Fin m → Bool, ∏ k, A k (y k) := by
      refine sum_congr rfl fun y _ ↦ ?_
      simp [A, Fintype.prod_ite_zero, joint, productMass, Q]
    _ = ∏ k, ∑ c, A k c := (Fintype.prod_sum A).symm
    _ = _ := by
      rw [prod_eq_single i]
      · cases b <;> simp [A, Q]
      · intro j _ hj; simpa [A, hj] using sum_coin ((1 - ∏ l, (1 - 2*p (index n m j l)))/2)
      · simp

private lemma coin_distance (B : ℝ) : tvDist (coin ((1-B)/2)) (fun _ : Bool ↦ 1/2) = |B|/2 := by
  rw [tvDist_eq_sum_abs_sub_div_two, Fintype.sum_bool]
  simp only [coin, Bool.false_eq_true, ite_false, ite_true]
  rw [show (1-B)/2 - 1/2 = -B/2 by ring, show 1-(1-B)/2-1/2 = B/2 by ring]
  rw [abs_div, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring

/-- **Statistical distance to the uniform output.**
Suppose all input bits are independent, with individual one-probabilities in
$[\delta,1-\delta]$, where $0<\delta\le1/2$. Put $k=\lfloor n/m\rfloor$ and let $B_i$ be the
signed bias product of block $i$. The output is a probability law. Its total variation from
uniform on $m$ bits is at most $1-\prod_i(1-|B_i|/2)$ and at most $(m/2)(1-2\delta)^k$.
No divisibility condition or assumption of equal input probabilities is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Lemma 6.3 and Proposition 6.5, pp. 169–170; the book gives error m·2^{−Ω(n/m)} for fixed
δ. The overlap bound and (m/2)(1−2δ)^⌊n/m⌋ are derived here. -/
theorem extractor_bound (n m : ℕ) (p : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1 / 2)
    (hp : ∀ j, δ ≤ p j ∧ p j ≤ 1 - δ) :
    let B := fun i ↦ ∏ j, (1 - 2*p (index n m i j))
    let d := tvDist (output n m p) (fun _ ↦ (1/2 : ℝ)^m)
    ((∀ y, 0 ≤ output n m p y) ∧ ∑ y, output n m p y = 1) ∧
      d ≤ 1 - ∏ i, (1 - |B i|/2) ∧ d ≤ m/2 * (1-2*δ)^(n / m) := by
  intro B d
  let Q i := coin ((1-B i)/2)
  let U (_ : Fin m) (_ : Bool) := (1/2 : ℝ)
  have hQ : output n m p = productMass Q := joint ..
  have hU : productMass U = fun _ ↦ (1/2 : ℝ)^m := by ext; simp [productMass, U]
  have h₀ : 0 ≤ 1-2*δ := by linarith
  have h₁ : (1-2*δ)^(n / m) ≤ 1 := pow_le_one₀ h₀ (by linarith)
  have hb i : |B i| ≤ (1-2*δ)^(n / m) := by
    dsimp [B]; rw [abs_prod]
    calc
      _ ≤ ∏ _j : Fin (n / m), (1-2*δ) := prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
        have H := hp (index n m i j); exact abs_le.mpr ⟨by linarith [H.2], by linarith [H.1]⟩
      _ = _ := by simp
  have hpos i b : 0 ≤ Q i b := by
    obtain ⟨hl, hu⟩ := abs_le.mp ((hb i).trans h₁)
    cases b <;> simp [Q, coin] <;> linarith
  have hsum i : ∑ b, Q i b = 1 := sum_coin _
  have hfair i : ∑ b, U i b = 1 := by norm_num [U, Fintype.sum_bool]
  have he i : tvDist (Q i) (U i) = |B i|/2 := coin_distance _
  refine ⟨⟨hQ ▸ productMass_nonneg hpos, hQ ▸ sum_productMass_eq_one hsum⟩, ?_, ?_⟩
  · change tvDist (output n m p) _ ≤ _
    rw [hQ, ← hU, ← prod_congr rfl (fun i _ ↦ congrArg (1-·) (he i))]
    exact tvDist_productMass_le_one_sub_prod Q U hpos hsum (by intros; norm_num [U]) hfair
  · change tvDist (output n m p) _ ≤ _; rw [hQ, ← hU]
    calc
      _ ≤ ∑ i, tvDist (Q i) (U i) := tvDist_productMass_le_sum Q U hpos hsum
        (by intros; norm_num [U]) hfair
      _ ≤ ∑ _i : Fin m, (1-2*δ)^(n / m)/2 := sum_le_sum fun i _ ↦ by rw [he]; linarith [hb i]
      _ = _ := by simp; ring

end MathlibExt.InformationTheory.IndependentBitParityExtractor
