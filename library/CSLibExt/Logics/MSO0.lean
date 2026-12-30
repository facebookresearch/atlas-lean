/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.MSOOverWords
public import Cslib.Computability.Languages.OmegaLanguage
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat

/-!
# MSO₀ on finite and infinite words

`Formula A n` has only set variables. Each free variable uses one Boolean track of a word,
and a set quantifier binds the **last** track, as in the projection of Büchi automata.
`Formula.realize` works on both `Fin w.length` and `ℕ`, with no inhabitance assumption.

`translate` eliminates the position variables of `MonadicOrder.Formula`. Its correctness
uses that intervals of word positions are finite, not that the word or alphabet is finite.
Thomas takes a finite alphabet; the definitions here do not require a bound on the letters.

## References

* [W. Thomas, *Languages, Automata, and Logic* (§§2.1–2.3, pp. 3–8)][thomas1996languages]
-/

@[expose] public section

namespace Cslib.Logic.MSO0

universe u

/-- MSO₀ syntax over an alphabet `A`, with `n` sets of positions in scope. Its four atoms
are inclusion, singletonhood, succession of two singletons and inclusion in a letter predicate.
Falsity and implication generate the Boolean connectives; the universal set binder adds a
variable at index `n` in its body. The Boolean basis follows `MonadicOrder.Formula`.

Source: [W. Thomas, *Languages, Automata, and Logic* (§2.3, p. 7)][thomas1996languages]. -/
inductive Formula (A : Type u) : ℕ → Type u where
  | subset {n : ℕ} (x y : Fin n) : Formula A n
  | sing {n : ℕ} (x : Fin n) : Formula A n
  | suc {n : ℕ} (x y : Fin n) : Formula A n
  | letter {n : ℕ} (x : Fin n) (a : A) : Formula A n
  | bot {n : ℕ} : Formula A n
  | imp {n : ℕ} (φ ψ : Formula A n) : Formula A n
  | allSet {n : ℕ} (φ : Formula A (n + 1)) : Formula A n

variable {A : Type u} {n m k : ℕ} {D : Type*}

namespace Formula

/-- Truth with letter predicates `Q` and an assignment of sets of positions. `suc x y`
requires the two sets to be singletons whose elements are adjacent in increasing order
(`⋖`), so the last position of a finite word has no successor. Quantifiers range over all
subsets, including infinite ones. On the empty word there is just one subset.

Source: [W. Thomas, *Languages, Automata, and Logic*
(§§2.1–2.3, pp. 3, 5–7)][thomas1996languages]. -/
def realize [lt : LT D] (Q : A → Set D) : {n : ℕ} → Formula A n → (Fin n → Set D) → Prop
  | _, .subset x y, ρ => ρ x ⊆ ρ y
  | _, .sing x, ρ => ∃ i, ρ x = {i}
  | _, .suc x y, ρ => ∃ i j, ρ x = {i} ∧ ρ y = {j} ∧ i ⋖ j
  | _, .letter x a, ρ => ρ x ⊆ Q a
  | _, .bot, _ => False
  | _, .imp φ ψ, ρ => φ.realize Q ρ → ψ.realize Q ρ
  | _, .allSet φ, ρ => ∀ s, φ.realize Q (Fin.snoc ρ s)

/-- Existentially bind the last track by negating a universal quantifier, as in
`MonadicOrder.Formula.exSet`, here with just one variable scope.

Source: [W. Thomas, *Languages, Automata, and Logic* (§3.1, p. 9)][thomas1996languages]. -/
def exSet (φ : Formula A (n + 1)) : Formula A n := .imp (.allSet (.imp φ .bot)) .bot

/-- An existential set quantifier holds exactly when extending the assignment by some set
of positions makes its body true. The witness need not be finite.

Source: [W. Thomas, *Languages, Automata, and Logic* (§2.3, pp. 6–7)][thomas1996languages]. -/
theorem realize_exSet [lt : LT D] (Q : A → Set D) (φ : Formula A (n + 1)) (ρ : Fin n → Set D) :
    φ.exSet.realize Q ρ ↔ ∃ s, φ.realize Q (Fin.snoc ρ s) := by
  simp only [exSet, realize, imp_false, not_forall, not_not]

/-- An expanded word satisfies `φ` when its first coordinates give the letters and the
positions with bit `true` in track `j` give the set assigned to variable `j`. The relation
`<` on the position type `D` determines succession via the covering relation.

Source: [W. Thomas, *Languages, Automata, and Logic* (§2.3, pp. 7–8)][thomas1996languages]. -/
def SatisfiedBy [lt : LT D] (φ : Formula A n) (w : D → A × (Fin n → Bool)) : Prop :=
  φ.realize (fun a => {i | (w i).1 = a}) (fun j => {i | (w i).2 j = true})

/-- The finite words over `A × (Fin n → Bool)` satisfying `φ` on their letter and set
tracks, with positions `Fin w.length` even for the empty word.

Source: [W. Thomas, *Languages, Automata, and Logic*
(§2.3, pp. 7–8; §3.1, p. 9)][thomas1996languages]. -/
def language (φ : Formula A n) : Language (A × (Fin n → Bool)) :=
  {w | φ.SatisfiedBy w.get}

/-- The infinite words over `A × (Fin n → Bool)` satisfying `φ` on their letter and set
tracks, with positions numbered by the natural numbers starting at zero.

Source: [W. Thomas, *Languages, Automata, and Logic*
(§§2.1, 2.3, pp. 3, 7–8)][thomas1996languages]. -/
def omegaLanguage (φ : Formula A n) : ωLanguage (A × (Fin n → Bool)) :=
  .ofSet {w | φ.SatisfiedBy w.get}

/-- On word positions, express that the element of singleton `x` precedes that of singleton
`y`. We negate reachability from `y` to `x`: some successor-closed set contains `y` but not
`x`. This reversed form of the order test is derived here from the successor-closure
characterization.

Source: [W. Thomas, *Languages, Automata, and Logic* (§2.3, p. 7)][thomas1996languages]. -/
def before (x y : Fin n) : Formula A n :=
  let s := Fin.last n
  let u := (Fin.last (n + 1)).castSucc
  let v := Fin.last (n + 2)
  let closed : Formula A (n + 1) := .allSet (.allSet
    (.imp (.suc u v) (.imp (.subset u s.castSucc.castSucc) (.subset v s.castSucc.castSucc))))
  .imp (.allSet (.imp (.subset y.castSucc s) (.imp closed (.subset x.castSucc s)))) .bot

private theorem realize_before [ord : LinearOrder D] [loc : LocallyFiniteOrder D]
    (Q : A → Set D) (ρ : Fin n → Set D) (x y : Fin n) {a b : D}
    (hx : ρ x = {a}) (hy : ρ y = {b}) :
    (before x y).realize Q ρ ↔ a < b := by
  simp only [before, realize, Fin.snoc_last, Fin.snoc_castSucc, hx, hy,
    Set.singleton_subset_iff, imp_false]
  rw [← not_le]
  apply not_congr
  constructor
  · intro h
    apply h (Set.Ici b) le_rfl
    rintro _ _ ⟨i, j, rfl, rfl, hij⟩ hi
    exact Set.singleton_subset_iff.mpr (le_trans (Set.singleton_subset_iff.mp hi) hij.le)
  · intro h s hb closed
    clear hx
    rw [le_iff_reflTransGen_covBy] at h
    induction h with
    | refl => exact hb
    | tail _ hij ih =>
      exact Set.singleton_subset_iff.mp
        (closed _ _ ⟨_, _, rfl, rfl, hij⟩ (Set.singleton_subset_iff.mpr ih))

end Formula

/-- Translate an MSO formula with given track numbers for its position and set variables.
A position binder restricts its new track to singletons. Both source binders introduce
variable zero in their respective scopes; the target always appends the new track.

Source: [W. Thomas, *Languages, Automata, and Logic* (§2.3, p. 7)][thomas1996languages]. -/
def translateWith : {n m k : ℕ} → MonadicOrder.Formula A n m →
    (Fin n → Fin k) → (Fin m → Fin k) → Formula A k
  | _, _, _, .bot, _, _ => .bot
  | _, _, _, .eq x y, e, _ => .subset (e x) (e y)
  | _, _, _, .lt x y, e, _ => .before (e x) (e y)
  | _, _, _, .pred a x, e, _ => .letter (e x) a
  | _, _, _, .mem x s, e, t => .subset (e x) (t s)
  | _, _, _, .imp φ ψ, e, t => .imp (translateWith φ e t) (translateWith ψ e t)
  | _, _, k, .all φ, e, t => .allSet (.imp (.sing (Fin.last k))
      (translateWith φ (Fin.cons (Fin.last k) (Fin.castSucc ∘ e)) (Fin.castSucc ∘ t)))
  | _, _, k, .allSet φ, e, t => .allSet
      (translateWith φ (Fin.castSucc ∘ e) (Fin.cons (Fin.last k) (Fin.castSucc ∘ t)))

/-- Eliminate position variables by structural recursion. Keep the `m` free set variables
in their original order and append one singleton track for each of the `n` free positions.
In particular, `x ∈ X` becomes `{x} ⊆ X`.

Source: [W. Thomas, *Languages, Automata, and Logic* (§2.3, p. 7)][thomas1996languages]. -/
def translate (φ : MonadicOrder.Formula A n m) : Formula A (m + n) :=
  translateWith φ (Fin.natAdd m) (Fin.castAdd n)

section Nonempty

variable [ord : LinearOrder D] [loc : LocallyFiniteOrder D] [ne : Nonempty D]

private theorem realize_translateWith (Q : A → Set D) (φ : MonadicOrder.Formula A n m)
    (elem : Fin n → D) (sets : Fin m → Set D) (e : Fin n → Fin k) (t : Fin m → Fin k)
    (ρ : Fin k → Set D) (he : ∀ i, ρ (e i) = {elem i}) (ht : ∀ j, ρ (t j) = sets j) :
    (translateWith φ e t).realize Q ρ ↔ φ.realize ⟨D, ord, ne, Q⟩ .full elem sets := by
  induction φ generalizing k with
  | bot => rfl
  | eq x y => simp only [translateWith, Formula.realize, he, Set.singleton_subset_singleton,
      MonadicOrder.Formula.realize]
  | lt x y => exact Formula.realize_before Q ρ (e x) (e y) (he x) (he y)
  | pred a x => simp only [translateWith, Formula.realize, he, Set.singleton_subset_iff,
      MonadicOrder.Formula.realize]
  | mem x s => simp only [translateWith, Formula.realize, he, ht, Set.singleton_subset_iff,
      MonadicOrder.Formula.realize]
  | imp φ ψ ihφ ihψ =>
    exact imp_congr (ihφ elem sets e t ρ he ht) (ihψ elem sets e t ρ he ht)
  | all φ ih =>
    simp only [translateWith, Formula.realize, Fin.snoc_last, MonadicOrder.Formula.realize]
    have step (a : D) := ih (Fin.cons a elem) sets (Fin.cons (Fin.last k) (Fin.castSucc ∘ e))
      (Fin.castSucc ∘ t) (Fin.snoc ρ {a})
      (by intro i; cases i using Fin.cases <;> simp [he]) (by simp [ht])
    constructor
    · exact fun h a => (step a).mp (h {a} ⟨a, rfl⟩)
    · rintro h _ ⟨a, rfl⟩
      exact (step a).mpr (h a)
  | allSet φ ih =>
    simp only [translateWith, Formula.realize, MonadicOrder.Formula.realize,
      MonadicOrder.SetQuantification.allows, true_implies]
    apply forall_congr'
    intro s
    apply ih
    · simp [he]
    · intro j
      cases j using Fin.cases <;> simp [ht]

/-- On a nonempty linearly ordered domain with finite intervals, with any unary letter
predicates `Q`, the translation has exactly the truth value of the full MSO formula when
the position tracks encode the assigned singletons. This includes nonempty finite words
and ω-words; the extension to arbitrary such orders and predicates is derived here.

Source: [W. Thomas, *Languages, Automata, and Logic* (§2.3, p. 7)][thomas1996languages]. -/
theorem realize_translate (Q : A → Set D) (φ : MonadicOrder.Formula A n m)
    (elem : Fin n → D) (sets : Fin m → Set D) :
    (translate φ).realize Q (Fin.append sets fun i => {elem i}) ↔
      φ.realize ⟨D, ord, ne, Q⟩ .full elem sets :=
  realize_translateWith Q φ elem sets _ _ _ (fun i => Fin.append_right _ _ i)
    (fun j => Fin.append_left _ _ j)

end Nonempty

open MSOOverWordsWanted

/-- On the empty word the translation agrees with full MSO under any assignments. The two
position types `Fin 0` and `Empty` have no elements and each has just the empty subset.

Source: [W. Thomas, *Languages, Automata, and Logic* (§§2.2–2.3, pp. 5–7)][thomas1996languages]. -/
theorem realize_translate_empty (φ : MonadicOrder.Formula A 0 m) (Q : A → Set (Fin 0))
    (ρ : Fin m → Set (Fin 0)) (sets : Fin m → Set Empty) :
    (translate φ).realize Q ρ ↔ realizeEmpty .full φ Fin.elim0 sets := by
  suffices aux : ∀ {n m k : ℕ} (ψ : MonadicOrder.Formula A n m) (elem : Fin n → Empty)
      (sets : Fin m → Set Empty) (e : Fin n → Fin k) (t : Fin m → Fin k)
      (ρ : Fin k → Set (Fin 0)),
      (translateWith ψ e t).realize Q ρ ↔ realizeEmpty .full ψ elem sets from
    aux φ Fin.elim0 sets _ _ ρ
  intro n m k ψ elem sets e t ρ
  induction ψ generalizing k with
  | bot => rfl
  | eq x _ | lt x _ | pred _ x | mem x _ => exact (elem x).elim
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ elem sets e t ρ) (ihψ elem sets e t ρ)
  | all φ _ =>
    simp only [translateWith, Formula.realize, Fin.snoc_last, realizeEmpty]
    exact ⟨fun _ i => i.elim, fun _ _ ⟨i, _⟩ => i.elim0⟩
  | allSet φ ih =>
    simp only [translateWith, Formula.realize, realizeEmpty, MonadicOrder.SetQuantification.allows,
      true_implies]
    constructor
    · intro h s
      exact (ih elem (Fin.cons s sets) _ _ (Fin.snoc ρ ∅)).mp (h ∅)
    · intro h s
      exact (ih elem (Fin.cons ∅ sets) _ _ (Fin.snoc ρ s)).mpr (h ∅)

/-- For every finite word, including the empty word, the translation of an MSO sentence
agrees with full MSO satisfaction in its word model.

Source: [W. Thomas, *Languages, Automata, and Logic* (§§2.2–2.3, pp. 5–7)][thomas1996languages]. -/
theorem realize_translate_word (φ : MonadicOrder.Sentence A) (w : List A) :
    (translate φ).realize (fun a => {i | w.get i = a}) Fin.elim0 ↔ wordHolds φ w .full := by
  cases w with
  | nil => exact realize_translate_empty φ _ _ Fin.elim0
  | cons a w =>
    exact realize_translateWith (fun b => {i | (a :: w).get i = b}) φ Fin.elim0 Fin.elim0
      _ _ Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)

end Cslib.Logic.MSO0
