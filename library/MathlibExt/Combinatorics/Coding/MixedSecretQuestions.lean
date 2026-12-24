/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

/-!
# Binary questions answered by two hidden messages

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7(1), pp. 162–163. The exercise asks for efficient two-secret search given
agreement and list-decoding hypotheses, and observes that size-two lists are possible.
N. Alon, V. Guruswami, T. Kaufman and M. Sudan, *Guessing secrets efficiently via list decoding*,
ACM Trans. Algorithms 3(4), 2007 (journal version); extended abstract, §4.1, proof of Lemma 4.1
(not read; unverified), for the radius bound with no reply contradicting both words and its use
in list decoding. F. Chung, R. Graham and T. Leighton, *Guessing secrets*, SODA 2001, extended
abstract, §2 (not read; unverified), for the three-secret majority argument and the
pairwise-intersection criterion. Formalized here: that the radius is attained, the allowance for
up to $e$ replies contradicting both words, the tree model and the pair-membership question
family. The pair-membership construction makes quadratically many queries in the size of the
message alphabet.
-/

@[expose] public section
namespace Coding.MixedSecretQuestions
open Finset
variable {I X : Type*} [Fintype I]

/-- **Unexplained answers from two binary words.** Among the finitely many question slots,
count where the recorded bit matches neither hidden word. These are exactly the questions
requiring a lie, since the responder can choose a different hidden word in every slot.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163, asks about answering according to either secret. Allowing and
counting exceptions is a convention defined here. -/
def lies (a b r : I → Bool) : ℕ := (univ.filter fun i ↦ r i ≠ a i ∧ r i ≠ b i).card

private def discr (a b : I → Bool) := univ.filter fun i ↦ a i ≠ b i

private lemma count_parts (a b r : I → Bool) :
    let D := discr a b
    let A := D.filter fun i ↦ r i ≠ a i
    hammingDist r a = lies a b r + A.card ∧
    hammingDist r b = lies a b r + (D.card - A.card) := by
  classical
  intro D A
  let F := univ.filter fun i ↦ r i ≠ a i ∧ r i ≠ b i
  have eq₁ : (univ.filter fun i ↦ r i ≠ a i) = F ∪ A := by
    ext i; simp only [F,A,D,discr,mem_union,mem_filter,mem_univ,true_and]
    cases a i <;> cases b i <;> cases r i <;> decide
  have eq₂ : (univ.filter fun i ↦ r i ≠ b i) = F ∪ (D \ A) := by
    ext i; simp only [F,A,D,discr,mem_union,mem_sdiff,mem_filter,mem_univ,true_and]
    cases a i <;> cases b i <;> cases r i <;> decide
  have hd : Disjoint F D := by
    apply disjoint_left.mpr; intro i hf hd
    simp only [F,D,discr,mem_filter,mem_univ,true_and] at hf hd
    revert hf hd; cases a i <;> cases b i <;> cases r i <;> decide
  have sub : A ⊆ D := filter_subset ..
  exact ⟨by rw [hammingDist,eq₁,card_union_of_disjoint (hd.mono_right sub)]; rfl,
    by rw [hammingDist,eq₂,card_union_of_disjoint (hd.mono_right sdiff_subset),
      card_sdiff_of_subset sub]; rfl⟩

/-- **Exact worst-case radius for a fixed pair.** For two binary words on $n$ finite slots at
Hamming distance $d$, allow a reply to contradict both words at up to $e$ positions. Every
such reply is within $\lfloor d/2\rfloor+\min(e,n-d)$ of one word, and a reply attains this
radius. The natural subtraction $n-d$ counts positions on which the two words agree.

Sources: N. Alon, V. Guruswami, T. Kaufman and M. Sudan, *Guessing secrets efficiently via list
decoding*, ACM Trans. Algorithms 3(4), 2007 (journal version); extended abstract, §4.1, proof of
Lemma 4.1 (not read; unverified), for the bound when no reply contradicts both words ($e=0$).
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7(1), pp. 162–163, asks for a list that hits the two secrets with no
contradictory replies. That the radius is attained, and the allowance for up to $e$ replies
contradicting both words, are proved here. -/
theorem sharp_radius (a b : I → Bool) (e : ℕ) :
    let d := hammingDist a b
    let R := d / 2 + min e (Fintype.card I - d)
    (∀ r, lies a b r ≤ e → min (hammingDist r a) (hammingDist r b) ≤ R) ∧
      ∃ r, lies a b r ≤ e ∧ min (hammingDist r a) (hammingDist r b) = R := by
  classical
  intro d R
  let D := discr a b
  have hD : D.card = d := rfl
  have hc : Dᶜ.card = Fintype.card I - d := by rw [card_compl,hD]
  constructor
  · intro r hr; obtain ⟨h₁,h₂⟩ := count_parts a b r
    change hammingDist r a = lies a b r + (D.filter _).card at h₁
    change hammingDist r b = lies a b r + (D.card - (D.filter _).card) at h₂
    have hF : (univ.filter fun i ↦ r i ≠ a i ∧ r i ≠ b i) ⊆ Dᶜ := by
      intro i hi; simp only [D,discr,mem_compl,mem_filter,mem_univ,true_and,not_not]
      have h := (mem_filter.mp hi).2; revert h
      cases a i <;> cases b i <;> cases r i <;> decide
    have HF : lies a b r ≤ Fintype.card I - d := (card_le_card hF).trans_eq hc
    have ha : (D.filter fun i ↦ r i ≠ a i).card ≤ D.card := card_le_card (filter_subset ..)
    dsimp only [R]; omega
  · obtain ⟨A,hA,hAc⟩ := exists_subset_card_eq (s := D) (n := d/2) (by omega)
    obtain ⟨F,hF,hFc⟩ := exists_subset_card_eq (s := Dᶜ) (n := min e (Fintype.card I-d)) (by omega)
    let r i := if i ∈ F then !(a i) else if i ∈ A then b i else a i
    have flags (i : I) : (r i ≠ a i ∧ r i ≠ b i ↔ i ∈ F) ∧
        ((a i ≠ b i ∧ r i ≠ a i) ↔ i ∈ A) := by
      by_cases hf : i ∈ F
      · have eq : a i = b i := by simpa [D,discr] using hF hf
        have ha : i ∉ A := fun ha ↦ (mem_compl.mp (hF hf)) (hA ha)
        simp [r,hf,ha,← eq]
      · by_cases ha : i ∈ A
        · have ne : a i ≠ b i := (mem_filter.mp (hA ha)).2
          simp [r,hf,ha,ne,Ne.symm ne]
        · simp [r,hf,ha]
    have LF : (univ.filter fun i ↦ r i ≠ a i ∧ r i ≠ b i) = F := by
      ext i; simpa only [mem_filter,mem_univ,true_and] using (flags i).1
    have LA : (D.filter fun i ↦ r i ≠ a i) = A := by
      ext i; simpa only [D,discr,mem_filter,mem_univ,true_and] using (flags i).2
    have leq : lies a b r = min e (Fintype.card I-d) := by rw [lies,LF,hFc]
    obtain ⟨x,y⟩ := count_parts a b r
    change hammingDist r a = lies a b r + (D.filter _).card at x
    change hammingDist r b = lies a b r + (D.card - (D.filter _).card) at y
    rw [LA] at x y; refine ⟨r,by omega,?_⟩; dsimp [R]; omega

/-- **List decoding finds one of the hidden messages.** For a code on a finite set of binary
question slots, ask the bit from each slot once. If the list procedure includes every message
within radius $L$ of its transcript, then it returns at least one parent whenever $L$ covers
the exact pair radius for the number of allowed contradictory answers. The messages need not
be distinct.

Sources: N. Alon, V. Guruswami, T. Kaufman and M. Sudan, *Guessing secrets efficiently via list
decoding*, ACM Trans. Algorithms 3(4), 2007 (journal version); extended abstract, §4.1, proof of
Lemma 4.1 (not read; unverified), for list decoding to this radius when no reply contradicts both
words ($e=0$).
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7(1), pp. 162–163, asks for a two-secret search using a code and its list
decoder. The allowance for up to $e$ replies contradicting both words is proved here. -/
theorem list_search (E : X → I → Bool) (dec : (I → Bool) → Finset X) (r : I → Bool)
    (a b : X) (e L : ℕ) (good : lies (E a) (E b) r ≤ e)
    (cover : ∀ x, hammingDist r (E x) ≤ L → x ∈ dec r)
    (rad : hammingDist (E a) (E b) / 2 + min e (Fintype.card I - hammingDist (E a) (E b)) ≤ L) :
    a ∈ dec r ∨ b ∈ dec r := by
  have h := ((sharp_radius (E a) (E b) e).1 r good).trans rad
  rcases min_le_iff.mp h with h | h
  · exact Or.inl (cover _ h)
  · exact Or.inr (cover _ h)

/-- **An adaptive binary question tree.** Its next Boolean question about the secret may
depend on every preceding answer. At a leaf it outputs a finite list of message candidates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163, motivates this adaptive tree. This representation of lists as
finite sets is defined here. -/
inductive Tree (X : Type*) where
  | done (out : Finset X)
  | ask (query : X → Bool) (next : Bool → Tree X)

/-- **Possible outputs for a fixed secret pair.** On each round either secret may supply the
answer, independently of the responder’s previous choices. A list is possible if some such
path ends at a leaf labeled by that list. No lies are allowed here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163, motivates the game; the exact possible outputs of an adaptive
tree are defined here. -/
def Possible (a b : X) : Tree X → Finset X → Prop
  | .done z, out => out = z
  | .ask q t, out => Possible a b (t (q a)) out ∨ Possible a b (t (q b)) out

/-- **Three pairwise indistinguishable runs of an adaptive tree.** For any three messages,
there is one leaf list that is possible for every two of the three. At each branch, the
majority answer of the three messages agrees with at least one member of any pair.

Sources: F. Chung, R. Graham and T. Leighton, *Guessing secrets*, SODA 2001, extended abstract,
§2 (not read; unverified), for the three-secret majority argument.
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163, for the two-secret game. The tree model is formalized here. -/
theorem triangle (a b c : X) (t : Tree X) : ∃ out, Possible a b t out ∧
    Possible b c t out ∧ Possible a c t out := by
  induction t with
  | done out => exact ⟨out,rfl,rfl,rfl⟩
  | ask q _ ih =>
    let bit := if q a = q b then q a else q c
    obtain ⟨out,x,y,z⟩ := ih bit
    refine ⟨out,?_,?_,?_⟩ <;> simp only [Possible]
    all_goals cases ha : q a <;> cases hb : q b <;> cases hc : q c <;> simp_all [bit]

/-- **A successful adaptive strategy sometimes outputs two candidates.** If the message type
contains three distinct values, no strategy whose every possible list hits the secret pair
can guarantee lists of size at most one. The two secrets here are distinct, and the lower
bound holds even if questions depend on preceding answers.

Sources: F. Chung, R. Graham and T. Leighton, *Guessing secrets*, SODA 2001, extended abstract,
§2 (not read; unverified), for the three-secret majority argument against adaptive questioners.
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163, observes that pinning down one secret cannot always be done. The
tree model is formalized here. -/
theorem two_needed (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (t : Tree X)
    (hits : ∀ u v, u ≠ v → ∀ L, Possible u v t L → u ∈ L ∨ v ∈ L) :
    ∃ L, Possible a b t L ∧ 2 ≤ L.card := by
  classical
  obtain ⟨L,x,y,z⟩ := triangle a b c t
  have pair {u v : X} (hu : u ∈ L) (hv : v ∈ L) (hne : u ≠ v) : 2 ≤ L.card := by
    have sub : {u,v} ⊆ L := by
      intro w hw; simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    simpa [hne] using card_le_card sub
  refine ⟨L,x,?_⟩
  rcases hits a b hab L x with ha | hb
  · rcases hits b c hbc L y with hb | hc
    · exact pair ha hb hab
    · exact pair ha hc hac
  · rcases hits a c hac L z with ha | hc
    · exact pair ha hb hab
    · exact pair hb hc hbc


/-- **Pair-membership question family.** With decidable equality of messages, index one
question by each ordered pair of names. A message answers yes exactly when it equals one
of those names. Repeated names are permitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163, discusses lists of size two. This nonadaptive family uses the
square of the message count, not polynomially many bit queries. -/
def membership [DecidableEq X] (x : X) (q : X × X) : Bool := decide (x = q.1 ∨ x = q.2)

/-- **Two candidates suffice with a finite message alphabet.** With decidable equality, ask
all ordered-pair membership questions. For every assignment $r$ of answers to these questions
there is a list $L$ of at most two messages such that every pair $(a,b)$ explaining $r$ with no
lies (each answer is that of $a$ or that of $b$) has $a\in L$ or $b\in L$.

Sources: F. Chung, R. Graham and T. Leighton, *Guessing secrets*, SODA 2001, extended abstract,
§2 (not read; unverified), for the observation that the questioner is done once the surviving
secret pairs pairwise intersect.
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163, notes that list size two is possible. The pair-membership
question family and its guarantee are formalized here. -/
theorem two_suffice [Fintype X] [DecidableEq X] (r : X × X → Bool) : ∃ L : Finset X,
    L.card ≤ 2 ∧ ∀ a b, lies (membership a) (membership b) r = 0 → a ∈ L ∨ b ∈ L := by
  classical
  by_cases ex : ∃ u v, lies (membership u) (membership v) r = 0
  · obtain ⟨u,v,h⟩ := ex
    have expl {a b : X} (h : lies (membership a) (membership b) r = 0) (q : X × X) :
        r q = membership a q ∨ r q = membership b q := by
      by_contra! bad
      have m : q ∈ (univ.filter fun i ↦ r i ≠ membership a i ∧ r i ≠ membership b i) :=
        mem_filter.mpr ⟨mem_univ _,bad⟩
      have H := card_pos.mpr ⟨q,m⟩; change 0 < lies (membership a) (membership b) r at H; omega
    refine ⟨{u,v},by by_cases h : u = v <;> simp [h],fun a b hab ↦ ?_⟩
    have forced : r (u,v) = true := by simpa [membership] using expl h (u,v)
    have ans := expl hab (u,v)
    simpa [forced,membership,or_assoc] using ans
  · exact ⟨∅,by simp,fun a b h ↦ (ex ⟨a,b,h⟩).elim⟩

end Coding.MixedSecretQuestions
