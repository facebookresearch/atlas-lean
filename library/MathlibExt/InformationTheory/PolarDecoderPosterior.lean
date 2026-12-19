/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.PolarResidueBlocks
public import MathlibExt.InformationTheory.PolarTransform
import Mathlib.Algebra.BigOperators.Pi

/-!
# Source likelihoods at a polar decoding split

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4.3, Lemma 16.4.6(1) and Algorithm 16.4.2, pp. 322–324. The
book identifies likelihoods returned by the recursive polar decoder. Here the laws at one split
and their positive-history updates are proved on general finite index sets.
-/

public section

namespace InformationTheory.PolarTransform

open Finset
open scoped ENNReal

private lemma sum_mass {α : Type*} [Fintype α] (q : PMF α) : ∑ x, q x = 1 := by
  simpa only [tsum_fintype] using q.tsum_coe

private lemma fst_mass {α β : Type*} [Fintype β] (J : PMF (α × β)) (a : α) :
    (J.map Prod.fst) a = ∑ v, J (a, v) := by
  classical
  rw [PMF.map_apply, tsum_prod', tsum_comm, tsum_fintype]
  simp only [tsum_ite_eq']

private lemma map_equiv_mass {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) :
    (p.map e) b = p (e.symm b) := by
  classical
  obtain ⟨a, rfl⟩ := e.surjective b
  simp [PMF.map_apply, e.injective.eq_iff]

/-- **Independent input bits.** For a finite index type $I$, choose a Boolean PMF $p_i$ at
each index. The word law is `InformationTheory.PolarResidue.productLaw p`, the finite product
law at value type `Bool`: it gives $w$ mass $\prod_i p_i(w_i)$, including the empty-product case.
A bit's bias throughout this file is its probability of `true`.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4.3, Lemma 16.4.6(1), pp. 322–324 (independent source words).
-/
noncomputable abbrev bitWordLaw {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → PMF Bool) : PMF (I → Bool) :=
  PolarResidue.productLaw p

/-- **Second-coordinate posterior.** For a joint law $J$ on $A\times B$ with finite $B$, fix
$a\in A$ of positive marginal mass. On $B$ the posterior assigns $J(a,b)/\Pr[A=a]$ to $b$.
A null observation does not define a posterior here.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4.3, Algorithm 16.4.2, pp. 322–323, conditions a bit on an
observed XOR. Here the normalized second-coordinate PMF is defined for a general joint law and
a first-coordinate value of positive mass.
-/
@[expose] noncomputable def secondGiven {A B : Type*} [Fintype B] (J : PMF (A × B))
    (a : A) (ha : (J.map Prod.fst) a ≠ 0) : PMF B :=
  PMF.ofFintype (fun b ↦ J (a, b) / (J.map Prod.fst) a) (by
    simp only [div_eq_mul_inv, ← sum_mul, ← fst_mass,
      ENNReal.mul_inv_cancel ha ((J.map Prod.fst).apply_ne_top a)])

/-- **Conditioning agrees with filtering.** For finite types $A,B$ and a joint law $J$, a
positive-mass first-coordinate value $a$ determines a nonempty support event. Filtering on
that event and retaining the second coordinate gives `secondGiven J a ha`.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4.3, Lemma 16.4.6(1), pp. 322–324, concerns the decoder’s
prefix likelihoods. Here a helper theorem identifies a general finite positive-mass posterior
with filtering and projection. -/
theorem secondGiven_eq_filter_map {A B : Type*} [Finite A] [Fintype B] (J : PMF (A × B))
    (a : A) (ha : (J.map Prod.fst) a ≠ 0) :
    let E := {z : A × B | z.1 = a}
    ∃ hE : ∃ z ∈ E, z ∈ J.support, secondGiven J a ha = (J.filter E hE).map Prod.snd := by
  classical
  let _ := Fintype.ofFinite A
  intro E
  have hm := ((J.map Prod.fst).mem_support_iff a).mpr ha
  rw [PMF.support_map] at hm
  obtain ⟨z, hz, he⟩ := hm
  let hE : ∃ z ∈ E, z ∈ J.support := ⟨z, he, hz⟩
  refine ⟨hE, PMF.ext fun b ↦ ?_⟩
  have den : (∑' z, E.indicator (⇑J) z) = (J.map Prod.fst) a := by
    rw [PMF.map_apply]
    exact tsum_congr fun z ↦ by simp [E, Set.indicator_apply, eq_comm]
  rw [PMF.map_apply Prod.snd, tsum_fintype, Fintype.sum_prod_type]
  simp only [sum_ite_eq, mem_univ, ite_true, PMF.filter_apply, den]
  simp [E, Set.indicator_apply, ite_mul, secondGiven, div_eq_mul_inv]

private noncomputable abbrev pairLaw (p q : PMF Bool) := (prodJoint p q).map polarBits

private lemma pair_mass (p q : PMF Bool) (a b : Bool) :
    pairLaw p q (a, b) = p (a ^^ b) * q b := by
  rw [map_equiv_mass]; exact prodJoint_apply _ _ _ _

/-- **Two Bernoulli updates.** For independent input bits with laws $p, q$, write $P=p(1)$,
$Q=q(1)$. The XOR has bias $P(1-Q)+(1-P)Q$. For a possible XOR value $a$, the posterior bias
of the second bit is $P Q/\Pr[a]$ at $a=0$ and $(1-P)Q/\Pr[a]$ at $a=1$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4.3, Algorithm 16.4.2, pp. 322–324 (scalar likelihood
updates). -/
theorem polarBits_bias_updates (p q : PMF Bool) :
    let J := (prodJoint p q).map polarBits
    let u := J.map Prod.fst
    u true = p true * (1 - q true) + (1 - p true) * q true ∧
      u false = p true * q true + (1 - p true) * (1 - q true) ∧
      ∀ (a : Bool) (h : u a ≠ 0), secondGiven J a h true =
        (if a then (1 - p true) * q true else p true * q true) / u a := by
  have hf (s : PMF Bool) : s false = 1 - s true := by
    have h := sum_mass s
    rw [Fintype.sum_bool, add_comm] at h
    exact ENNReal.eq_sub_of_add_eq (s.apply_ne_top _) h
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [fst_mass, Fintype.sum_bool, pair_mass, pair_mass]; simp [hf, add_comm]
  · rw [fst_mass, Fintype.sum_bool, pair_mass, pair_mass]; simp [hf]
  · intro a h
    change pairLaw p q (a, true) / _ = _
    rw [pair_mass]; cases a <;> simp [hf]

/-- **Pairwise polar source transform.** On an index type $I$, transform a pair of bit arrays
$(u, v)$ by applying `polarBits` at each index, returning $(u\mathbin{\mathrm{xor}}v, v)$.
The same transformation reconstructs the input arrays.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4.3, Algorithm 16.4.2, pp. 322–324 (one recursion layer). -/
@[expose] def wordPolarBits (I : Type*) :
    ((I → Bool) × (I → Bool)) ≃ ((I → Bool) × (I → Bool)) where
  toFun z := (fun i ↦ (polarBits (z.1 i, z.2 i)).1, z.2)
  invFun z := (fun i ↦ (polarBits.symm (z.1 i, z.2 i)).1, z.2)
  left_inv := by
    rintro ⟨u, v⟩
    refine Prod.ext ?_ rfl
    exact funext fun i ↦ congrArg Prod.fst (polarBits.symm_apply_apply (u i, v i))
  right_inv := by
    rintro ⟨u, v⟩
    refine Prod.ext ?_ rfl
    exact funext fun i ↦ congrArg Prod.fst (polarBits.apply_symm_apply (u i, v i))

/-- **Joint law at a decoding split.** For finite $I$ and Boolean input laws $p_i, q_i$, draw
the two words independently, each with its own product distribution, before applying the
coordinatewise polar transform. The two resulting words need not be independent of one another.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4.3, Lemma 16.4.6(1), pp. 322–324 (independent input pairs).
-/
@[expose] noncomputable def splitSource {I : Type*} [Fintype I] [DecidableEq I]
    (p q : I → PMF Bool) :=
  (prodJoint (bitWordLaw p) (bitWordLaw q)).map (wordPolarBits I)

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma split_mass (p q : I → PMF Bool) (a b : I → Bool) :
    splitSource p q (a, b) = ∏ i, pairLaw (p i) (q i) (a i, b i) := by
  rw [splitSource, map_equiv_mass]
  change prodJoint (bitWordLaw p) (bitWordLaw q) (_, b) = _
  rw [prodJoint_apply]
  simp only [bitWordLaw, PolarResidue.productLaw, PMF.ofFintype_apply, pair_mass,
    prod_mul_distrib]; rfl

/-- **First recursive input law.** For a finite array of independent pairs with respective
Bernoulli laws $p_i, q_i$ independent within each pair, the XOR word itself has independent
coordinates. Its coordinate laws are the first marginals of the scalar polar transforms.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4.3, Lemma 16.4.6(1), pp. 322–324 (first recursive call). -/
theorem splitSource_fst (p q : I → PMF Bool) :
    (splitSource p q).map Prod.fst =
      bitWordLaw (fun i ↦ ((prodJoint (p i) (q i)).map polarBits).map Prod.fst) := by
  apply PMF.ext; intro a
  rw [fst_mass]
  simp only [split_mass, bitWordLaw, PolarResidue.productLaw, PMF.ofFintype_apply, fst_mass,
    Fintype.prod_sum]

/-- **Second recursive input law.** On a finite index set $I$, draw independent Boolean words
from respective product laws with factors $p_i$ and $q_i$. Condition on their coordinatewise
XOR equaling $a$, an event of positive mass `ha`. Each scalar observation
then has positive mass, and the posterior of the whole second word is exactly the product of
the scalar posteriors. No restriction to equal biases or to a power-of-two pair count is needed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4.3, Lemma 16.4.6(1) and Algorithm 16.4.2, pp. 322–324, use
scalar posterior updates in a power-of-two recursion. Here conditioning on a possible XOR word
gives a product of posteriors for any finite array of independent input pairs. -/
theorem splitSource_secondGiven (p q : I → PMF Bool) (a : I → Bool)
    (ha : ((splitSource p q).map Prod.fst) a ≠ 0) :
    let J := fun i ↦ (prodJoint (p i) (q i)).map polarBits
    ∃ h : ∀ i, ((J i).map Prod.fst) (a i) ≠ 0,
      secondGiven (splitSource p q) a ha = bitWordLaw (fun i ↦ secondGiven (J i) (a i) (h i)) := by
  dsimp only
  have den := congrArg (fun s : PMF (I → Bool) ↦ s a) (splitSource_fst p q)
  change ((splitSource p q).map Prod.fst) a = ∏ i, ((pairLaw (p i) (q i)).map Prod.fst) (a i) at den
  have h (i : I) : ((pairLaw (p i) (q i)).map Prod.fst) (a i) ≠ 0 := fun hz ↦
    ha (den.trans (prod_eq_zero (mem_univ i) hz))
  refine ⟨h, PMF.ext fun b ↦ ?_⟩
  change splitSource p q (a, b) / _ = ∏ i, pairLaw (p i) (q i) (a i, b i) / _
  rw [split_mass, den, ENNReal.prod_div_distrib (fun i _ j _ _ ↦ Or.inl (h i))]

/-- **First-branch observations.** Draw the two Boolean words independently, with independent
coordinates having respective laws $p_i,q_i$ on finite $I$. For any observation function `g`
of the XOR word, its law is the pushforward by `g` of the product of scalar XOR marginals.
In particular `g` can return a prefix and next bit of a deterministic half-block transform.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4.3, Algorithm 16.4.2 and Lemma 16.4.6(1), pp. 322–324, concern
the first recursive polar branch. Here any function of the XOR word is allowed, and its law is
the pushforward of the product of XOR marginals. -/
theorem first_branch_observation {H : Type*} (p q : I → PMF Bool) (g : (I → Bool) → H) :
    (splitSource p q).map (fun z ↦ g z.1) =
      (bitWordLaw (fun i ↦ ((prodJoint (p i) (q i)).map polarBits).map Prod.fst)).map g := by
  rw [← splitSource_fst, PMF.map_comp]
  rfl

private theorem mapped_slice {A B C D : Type*} [Finite A] [Fintype B]
    (J : PMF (A × B)) (a : A) (ha : (J.map Prod.fst) a ≠ 0) (e : A ↪ D) (f : B → C) (c : C) :
    (J.map (Prod.map e f)) (e a, c) = (J.map Prod.fst) a * ((secondGiven J a ha).map f) c := by
  classical
  let _ := Fintype.ofFinite A
  have scale (b : B) : (J.map Prod.fst) a * secondGiven J a ha b = J (a, b) :=
    ENNReal.mul_div_cancel ha ((J.map Prod.fst).apply_ne_top a)
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [Prod.map_apply, Prod.mk.injEq, e.injective.eq_iff]
  rw [sum_eq_single a]
  · rw [PMF.map_apply f (secondGiven J a ha) c, tsum_fintype, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases h : c = f b
    · simpa only [h, and_self, ite_true] using (scale b).symm
    · simp only [and_false, h, ite_false, mul_zero]
  · intro a' _ h; simp [Ne.symm h]
  · simp

/-- **Likelihood after a further prefix in the second branch.** For finite $I$, draw all $2|I|$
bits independently with coordinate laws $p_i, q_i$. Write $J$ for the joint law of the XOR word
and the second input word, and let $a$ be an XOR word of positive mass. The injection `e`
may relabel the completed first branch.
On the second word, `hist` reads any history in $H$, and `bit` reads the next bit. If the
combined history $(e(a), h)$ has positive probability, its next-bit likelihood is exactly the
one obtained from the updated product $K$; the latter prefix probability is also positive.
The two quotients below are joint mass divided by history mass.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4.3, Lemma 16.4.6(1) and Algorithm 16.4.2, pp. 322–324,
identify the likelihoods in the recursive decoder. Here an arbitrary further observation of the
second word and an injective relabelling of the first branch preserve the stated posterior
ratio on positive histories. -/
theorem second_branch_likelihood {D H : Type*} (p q : I → PMF Bool) (a : I → Bool)
    (ha : ((splitSource p q).map Prod.fst) a ≠ 0) (e : (I → Bool) ↪ D)
    (hist : (I → Bool) → H) (h : H) (bit : (I → Bool) → Bool)
    (hfull : ((splitSource p q).map (Prod.map e hist)) (e a, h) ≠ 0) :
    let J := splitSource p q
    let R := fun i ↦ (prodJoint (p i) (q i)).map polarBits
    ∃ hi : ∀ i, ((R i).map Prod.fst) (a i) ≠ 0,
      let K := bitWordLaw (fun i ↦ secondGiven (R i) (a i) (hi i))
      (K.map hist) h ≠ 0 ∧
      (J.map (Prod.map e (fun b ↦ (hist b, bit b)))) (e a,(h, true)) /
        (J.map (Prod.map e hist)) (e a, h) =
        (K.map (fun b ↦ (hist b, bit b))) (h, true) / (K.map hist) h := by
  dsimp only
  obtain ⟨hi, hK⟩ := splitSource_secondGiven p q a ha
  refine ⟨hi, ?_⟩
  have hd := mapped_slice (splitSource p q) a ha e hist h
  have hn := mapped_slice (splitSource p q) a ha e (fun b ↦ (hist b, bit b)) (h, true)
  rw [hK] at hd hn
  constructor
  · intro hz
    exact hfull (hd.trans (by rw [hz, mul_zero]))
  · rw [hd, hn, ENNReal.mul_div_mul_left _ _ ha (((splitSource p q).map Prod.fst).apply_ne_top _)]

end InformationTheory.PolarTransform
