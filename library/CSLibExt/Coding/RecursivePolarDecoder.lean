/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.PolarTransform

/-!
# Instrumented recursive polar source decoding

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Algorithm 16.4.2, pp. 322–323, gives the recursive decoder;
Lemma 16.4.6(3) and Corollary 16.4.7, p. 324, give an entropy-conditioned error bound. Here
only deterministic consistency, error-event transfer and charged scalar-call counts are proved.
-/

public section

namespace Cslib.CodingTheory.RecursivePolar

open InformationTheory.PolarTransform

/-- **Dyadic word in ordinary half-block order.**
At depth $t$, a word over $A$ contains $2^t$ leaves. At depth zero it is a single value;
at a successor depth its two components are contiguous first and second halves.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Algorithm 16.4.2, pp. 322–323 (word representation). -/
@[reducible, expose] def Word (A : Type*) : ℕ → Type _
  | 0 => A
  | t + 1 => Word A t × Word A t

/-- **Read a leaf by flat index.**
For a depth-$t$ word over $A$, read zero-based index $i<2^t$. At each internal node, addresses
below the half length go left, and the remaining addresses go right without interleaving. The
natural subtraction of the half length is exact in that right branch.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Algorithm 16.4.2, p. 323 (coordinate order). -/
@[expose] def atIndex {A : Type*} : (t : ℕ) → Word A t → Fin (2 ^ t) → A
  | 0, w, _ => w
  | t + 1, w, i => if h : i.val < 2 ^ t then atIndex t w.1 ⟨i.val, h⟩
    else atIndex t w.2 ⟨i.val - 2 ^ t, by have h₁ : i.val < 2 ^ t * 2 := i.isLt; omega⟩

/-- **Instrumented value.**
A computation returning a value in $A$ also records its number of charged scalar operations.
Only the explicitly charged calls count, not tree pairing, projections, or machine instructions.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Corollary 16.4.7, p. 324, and §16.8, Exercise 16.11, p. 342,
give an asymptotic runtime and ask for its proof. The explicit value-and-counter type and
exclusions from its scalar cost model are local definitions. -/
structure Run (A : Type*) where
  val : A
  cost : ℕ

/-- **Charged pointwise scalar calls.**
On three equally deep words, call $f$ once per triple of aligned leaves. Return their output
word and the sum of the charges actually incurred by the calls. A binary operation can ignore
the third argument without charging another traversal.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4, Algorithm 16.4.2, pp. 322–323, loops over corresponding
coordinates of two halves. The three-input traversal that sums charged calls is defined here. -/
@[expose] def sweep {A B C D : Type*} (f : A → B → C → D) :
    (t : ℕ) → Word A t → Word B t → Word C t → Run (Word D t)
  | 0, x, y, z => ⟨f x y z, 1⟩
  | t + 1, x, y, z =>
    let l := sweep f t x.1 y.1 z.1
    let r := sweep f t x.2 y.2 z.2
    ⟨(l.val, r.val), l.cost + r.cost⟩

private theorem sweep_cost {A B C D : Type*} (f : A → B → C → D) (t : ℕ)
    (x : Word A t) (y : Word B t) (z : Word C t) : (sweep f t x y z).cost = 2 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [sweep, ih, pow_succ, Nat.mul_two]

/-- **Bias of the XOR bit.**
For independent Bernoulli inputs of biases $p,q$ in the unit interval of an ordered field,
the disjoint unequal-input cases have weights $p(1-q)$ and $(1-p)q$. Add those weights.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Algorithm 16.4.2, pp. 322–323 (first scalar update). -/
@[expose] def xorBias {K : Type*} [Field K] (p q : K) : K := p * (1 - q) + (1 - p) * q

/-- **Update of the retained-bit bias.**
Given independent source biases $p,q$ in the unit interval, weight the event that the second
bit is one and the XOR is $a$, then divide by the total mass at $a$. If that mass vanishes,
the returned zero is only a totalization, not a conditional law at a null event.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Algorithm 16.4.2, pp. 322–323, uses the bias of the second
bit conditioned on the observed XOR. The formula is interpreted probabilistically only at
positive mass; returning zero at a null observation is a local convention. -/
@[expose] def retainedBias {K : Type*} [Field K] (p q : K) (a : Bool) : K :=
  if a then (1 - p) * q / xorBias p q else p * q / (p * q + (1 - p) * (1 - q))

/-- **Scalar updates stay inside the unit interval.**
Over a linearly ordered field $K$, if $p,q$ are valid Bernoulli biases, both the XOR update
and either totalized retained-bit update lie between zero and one. At a zero denominator the
retained update equals zero by the field division convention, not by conditioning.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4, Algorithm 16.4.2, pp. 322–323, uses valid Bernoulli biases.
The range proof here extends to ordered-field arithmetic including the chosen null-event value. -/
theorem update_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p q : K}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (a : Bool) :
    xorBias p q ∈ Set.Icc 0 1 ∧ retainedBias p q a ∈ Set.Icc 0 1 := by
  have h₀ := mul_nonneg hp.1 (sub_nonneg.mpr hq.2)
  have h₁ := mul_nonneg (sub_nonneg.mpr hp.2) hq.1
  have h₂ := mul_nonneg hp.1 hq.1
  have h₃ := mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)
  have ratio (x y : K) (hx : 0 ≤ x) (hy : 0 ≤ y) : x / (x + y) ∈ Set.Icc 0 1 := by
    by_cases hz : x + y = 0
    · simp [hz]
    · exact ⟨div_nonneg hx (add_nonneg hx hy),
        (div_le_one (lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hz))).mpr (by linarith)⟩
  refine ⟨⟨add_nonneg h₀ h₁, ?_⟩, ?_⟩
  · unfold xorBias; nlinarith only [h₂, h₃]
  · cases a
    · exact ratio _ _ h₂ h₃
    · simpa only [retainedBias, ite_true, xorBias, add_comm] using ratio _ _ h₁ h₀

private def mix (t : ℕ) (x y : Word Bool t) : Word Bool t :=
  (sweep (fun u v (_ : Bool) ↦ (polarBits (u, v)).1) t x y y).val

private lemma mix_cancel (t : ℕ) (x y : Word Bool t) : mix t (mix t x y) y = x := by
  induction t with
  | zero => cases x <;> cases y <;> rfl
  | succ t ih => exact Prod.ext (ih x.1 y.1) (ih x.2 y.2)

/-- **Forward polar word used to check reconstruction.**
For a binary source of depth $t$, act as the identity on a leaf. Otherwise form the XOR of
the source halves and recursively transform it on the left; transform the second half on the
right. The scalar change of variables uses the existing `polarBits` equivalence.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Algorithm 16.4.2, pp. 322–323, and equation (16.10), p. 324 (forward specification). -/
def forward : (t : ℕ) → Word Bool t → Word Bool t
  | 0, z => z
  | t + 1, z => (forward t (mix t z.1 z.2), forward t z.2)

private theorem forward_inj (t : ℕ) : Function.Injective (forward t) := by
  induction t with
  | zero => exact Function.injective_id
  | succ t ih =>
    rintro ⟨u, v⟩ ⟨u', v'⟩ h
    obtain rfl := ih (congrArg Prod.snd h)
    have h₁ := ih (congrArg Prod.fst h)
    exact Prod.ext (by simpa only [mix_cancel] using congrArg (fun x ↦ mix t x v) h₁) rfl

/-- **Recursive decoder output.**
For probabilities in $K$ and depth $t$, return three words: the reconstructed source bits,
the completed transform bits, and the scalar bias reaching each leaf. The latter values are
defined even for impossible supplied observations by the totalized update.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Algorithm 16.4.2, pp. 322–323, returns the reconstructed
word, completed transform and leaf biases. The formal output also exists on impossible
observations via a local totalization, without a conditional-law claim. -/
structure Answer (K : Type*) (t : ℕ) where
  source : Word Bool t
  completed : Word Bool t
  biases : Word K t

/-- **Recursive polar source decoder with operation counter.**
For probability arithmetic in an ordered field $K$, supply depth $t$, a word of source one-bit
biases and a masked transform word. At a leaf, keep a supplied bit or choose one exactly when
the bias is at least one half. At a split, run the left decoder on XOR biases, use its source
word to update the right biases, and reconstruct both original halves. Each scalar bias update,
reconstruction XOR and leaf decision costs one. No charge is made for grouping words into pairs.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Algorithm 16.4.2, pp. 322–323, specifies the recursive
decoder, with constant-time bias updates in the runtime analysis. The separate unit charges for
two updates, reconstruction XORs and leaf decisions are the model used here. -/
@[expose] def decode {K : Type*} [Field K] [LinearOrder K] :
    (t : ℕ) → Word K t → Word (Option Bool) t → Run (Answer K t)
  | 0, p, w =>
    let p₀ : K := p
    let b := (show Option Bool from w).getD (decide ((1 / 2 : K) ≤ p₀))
    ⟨⟨b, b, p⟩, 1⟩
  | t + 1, p, w =>
    let q := sweep (fun u v (_ : K) ↦ xorBias u v) t p.1 p.2 p.2
    let l := decode t q.val w.1
    let r := sweep retainedBias t p.1 p.2 l.val.source
    let h := decode t r.val w.2
    let a := sweep (fun u v (_ : Bool) ↦ (polarBits (u, v)).1) t
      l.val.source h.val.source h.val.source
    ⟨⟨(a.val, h.val.source), (l.val.completed, h.val.completed), (l.val.biases, h.val.biases)⟩,
      q.cost + l.cost + r.cost + h.cost + a.cost⟩

/-- **The reconstructed source encodes to the completed word.**
For any depth $t$, any source bias inputs in an ordered field, and any mask of supplied bits,
the forward polar transform of the reconstructed source is exactly the decoder's completed
word. This deterministic identity does not require a reachable mask or independent source law.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Lemma 16.4.6(3), equation (16.10), and Corollary 16.4.7, p. 324 (word identity only). -/
theorem forward_source {K : Type*} [Field K] [LinearOrder K] (t : ℕ) (p : Word K t)
    (w : Word (Option Bool) t) :
    forward t (decode t p w).val.source = (decode t p w).val.completed := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let q := (sweep (fun u v (_ : K) ↦ xorBias u v) t p.1 p.2 p.2).val
    let l := (decode t q w.1).val
    let r := (sweep retainedBias t p.1 p.2 l.source).val
    let h := (decode t r w.2).val
    change (forward t (mix t (mix t l.source h.source) h.source), forward t h.source) = _
    rw [mix_cancel, ih q w.1, ih r w.2]; rfl

/-- **Every supplied transform bit is preserved.**
For a depth-$t$ masked word, arbitrary source biases in an ordered field, and an index
$i<2^t$, if the supplied entry at $i$ is `some b`, the completed output has value $b$ there.
This includes inconsistent-with-the-prior observations and mixed erasure patterns.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Algorithm 16.4.2 and Corollary 16.4.7, pp. 322–324 (agreement with transmitted positions). -/
theorem agrees {K : Type*} [Field K] [LinearOrder K] (t : ℕ) (p : Word K t)
    (w : Word (Option Bool) t) (i : Fin (2 ^ t)) (b : Bool) (hw : atIndex t w i = some b) :
    atIndex t (decode t p w).val.completed i = b := by
  induction t with
  | zero => change w.getD _ = _; change w = some b at hw; simp [hw]
  | succ t ih =>
    simp only [atIndex] at hw ⊢
    by_cases h : i.val < 2 ^ t
    · simp only [h, dite_true] at hw ⊢; exact ih _ _ _ hw
    · simp only [h, dite_false] at hw ⊢; exact ih _ _ _ hw

/-- **Validity of a word of Bernoulli biases.**
For a depth-$t$ word over an ordered field, every leaf must lie in the closed unit interval.
On a nontrivial word this means validity in both contiguous halves.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Algorithm 16.4.2, p. 323 (bias domain). -/
@[expose] def Valid {K : Type*} [Field K] [LinearOrder K] : (t : ℕ) → Word K t → Prop
  | 0, p => (show K from p) ∈ Set.Icc 0 1
  | t + 1, p => Valid t p.1 ∧ Valid t p.2

private theorem sweep_valid {K C : Type*} [Field K] [LinearOrder K] (f : K → K → C → K)
    (hf : ∀ p q c, p ∈ Set.Icc 0 1 → q ∈ Set.Icc 0 1 → f p q c ∈ Set.Icc 0 1)
    (t : ℕ) (p q : Word K t) (c : Word C t) (hp : Valid t p) (hq : Valid t q) :
    Valid t (sweep f t p q c).val := by
  induction t with
  | zero => exact hf p q c hp hq
  | succ t ih => exact ⟨ih _ _ _ hp.1 hq.1, ih _ _ _ hp.2 hq.2⟩

/-- **Leaf biases of a decode stay valid.**
For any depth, valid source biases over a linearly ordered field, and any masked transform
word, all leaf biases reported by the recursive decoder belong to the unit interval. This
range assertion does not identify a conditional law at any impossible history.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4, Algorithm 16.4.2, pp. 322–323, describes probabilities in
the unit interval. The formal range invariant for every mask, including null histories under
totalized division, is proved here. -/
theorem reported_valid {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (t : ℕ) (p : Word K t) (w : Word (Option Bool) t) (hp : Valid t p) :
    Valid t (decode t p w).val.biases := by
  induction t with
  | zero => exact hp
  | succ t ih =>
    constructor
    · exact ih _ _ (sweep_valid _ (fun _ _ _ h₁ h₂ ↦ (update_bounds h₁ h₂ false).1) _ _ _ _
        hp.1 hp.2)
    · exact ih _ _ (sweep_valid _ (fun _ _ a h₁ h₂ ↦ (update_bounds h₁ h₂ a).2) _ _ _ _ hp.1 hp.2)

/-- **Source error is exactly completion error.**
Fix any source distribution $P$ on $2^t$ bits, any masking rule on true transform words, and
any decoder biases in an ordered field. Comparing the decoded source to the truth gives the
same error mass as comparing the completed transform to the true transform. Thus a proved
completion-error bound transfers unchanged; no entropy-based estimate is assumed or derived.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Lemma 16.4.6(3) and Corollary 16.4.7, p. 324 (error-event transfer only). -/
theorem error_mass_eq {K : Type*} [Field K] [LinearOrder K] (t : ℕ) (p : Word K t)
    (P : PMF (Word Bool t)) (mask : Word Bool t → Word (Option Bool) t) :
    P.toOuterMeasure {z | (decode t p (mask (forward t z))).val.source ≠ z} =
      P.toOuterMeasure {z | (decode t p (mask (forward t z))).val.completed ≠ forward t z} := by
  congr 1
  ext z
  change _ ≠ z ↔ _ ≠ forward t z
  rw [← forward_source]
  exact not_congr (forward_inj t).eq_iff.symm

/-- **Exact charge for one full decode.**
For any depth $t$, input biases in an ordered field and masked word of length $n=2^t$, twice
the number of charged calls equals $(3t+2)n$. There is one decision per leaf and three scalar
operations per paired coordinate at every internal split. This is an operation count, not a
bit-complexity estimate for arithmetic on the chosen field.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Corollary 16.4.7, p. 324, and §16.8, Exercise 16.11, p. 342,
give or ask for an $O(n\log n)$ runtime under constant-time scalar updates. The exact
$(3t+2)n/2$ count is for the local charge model, not bit complexity. -/
theorem twice_cost {K : Type*} [Field K] [LinearOrder K] (t : ℕ) (p : Word K t)
    (w : Word (Option Bool) t) : 2 * (decode t p w).cost = (3 * t + 2) * 2 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [decode, sweep_cost]
    simp only [Nat.mul_add]
    rw [ih, ih, pow_succ]; ring

/-- **Unit-cost decoder bound at positive depth.**
For an ordered field of biases, a masked word at depth $t>0$, and any input biases, the
charged decoder uses at most $3nt$ calls where $n=2^t$. Thus in this scalar-operation model
the bound is $O(n\log_2 n)$; the depth-zero decoder separately costs one call.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Corollary 16.4.7, p. 324, and §16.8, Exercise 16.11, p. 342,
state the asymptotic runtime and ask for its proof. The positive-depth upper bound $3nt$ and
one-call leaf count are local scalar-operation estimates. -/
theorem cost_le {K : Type*} [Field K] [LinearOrder K] (t : ℕ) (ht : 0 < t) (p : Word K t)
    (w : Word (Option Bool) t) : (decode t p w).cost ≤ 3 * t * 2 ^ t := by
  have h := twice_cost t p w
  have hb := Nat.mul_le_mul_right (2 ^ t) (by omega : 3 * t + 2 ≤ 2 * (3 * t))
  rw [Nat.mul_assoc 2 (3 * t)] at hb
  omega

/-- **Constant input bias word.**
At depth $t$ duplicate the scalar bias $p$ through both halves to supply the same one-bit
prior at each of the $2^t$ coordinates.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Algorithm 16.4.2, p. 323 (common-prior input). -/
@[expose] def constantBias {K : Type*} (p : K) : (t : ℕ) → Word K t
  | 0 => p
  | t + 1 => let q := constantBias p t; (q, q)

/-- **Basic decoder with a common prior.**
Given a common bias $p$ in an ordered field and a depth-$t$ masked transform word, return the
reconstructed source from the recursive decoder, retaining its scalar-call count. Building the
constant input word is not a charged scalar update.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Algorithm 16.4.2, pp. 322–323, wraps the recursion with a
common Bernoulli prior $0\le p<1/2$. The formal wrapper admits an ordered-field scalar and
counts no cost for building the constant prior word. -/
@[expose] def basicDecode {K : Type*} [Field K] [LinearOrder K] (p : K) (t : ℕ)
    (w : Word (Option Bool) t) : Run (Word Bool t) :=
  let r := decode t (constantBias p t) w
  ⟨r.val.source, r.cost⟩

/-- **Basic decoder consistency and charge.**
For any common prior in an ordered field and any supplied-bit pattern at depth $t$, the
forward image of the returned source matches every supplied bit. Twice the scalar-call cost
is $(3t+2)2^t$, regardless of the mask; this does not bound error against a random source.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4, Corollary 16.4.7, p. 324, and §16.8, Exercise 16.11, p. 342,
give or ask for consistency, asymptotic runtime and a conditional error bound. Here the mask
consistency and exact common-prior scalar charge are proved, not the entropy-dependent
probability estimate. -/
theorem basic_spec {K : Type*} [Field K] [LinearOrder K] (p : K) (t : ℕ)
    (w : Word (Option Bool) t) :
    (∀ i b, atIndex t w i = some b → atIndex t (forward t (basicDecode p t w).val) i = b) ∧
      2 * (basicDecode p t w).cost = (3 * t + 2) * 2 ^ t := by
  refine ⟨fun i b h ↦ ?_, twice_cost t (constantBias p t) w⟩
  change atIndex t (forward t (decode t (constantBias p t) w).val.source) i = b
  rw [forward_source]
  exact agrees _ _ _ _ _ h

end Cslib.CodingTheory.RecursivePolar
