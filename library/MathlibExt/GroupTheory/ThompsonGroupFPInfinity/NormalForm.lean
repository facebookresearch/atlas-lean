/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Algebra.Group.Action.End

/-!
# Normal words in the positive Thompson monoid

To prepend a generator to a normal word, move it past every smaller index,
increasing the moving index at each interchange.
-/

@[expose] public section

namespace ThompsonPositive

/-- The positive Thompson relations, before quotienting the free monoid. -/
inductive Rel : FreeMonoid ℕ → FreeMonoid ℕ → Prop
  | slide {i j : ℕ} (h : i < j) :
      Rel (.of j * .of i) (.of i * .of (j + 1))

/-- The monoid on the elementary splits, modulo the interchange of distinct splits. -/
abbrev PositiveMonoid := PresentedMonoid Rel

/-- The elementary split at position `i`. -/
abbrev gen (i : ℕ) : PositiveMonoid := PresentedMonoid.of Rel i

/-- A split to the right slides past a split to the left, gaining one in its index. -/
theorem slide {i j : ℕ} (h : i < j) : gen j * gen i = gen i * gen (j + 1) :=
  PresentedMonoid.mk_eq_mk_of_rel (.slide h)

/-- Prepend the index `i`, sliding it rightward until the word is again nondecreasing. -/
def prepend (i : ℕ) : List ℕ → List ℕ
  | [] => [i]
  | k :: l => if i ≤ k then i :: k :: l else k :: prepend (i + 1) l

private theorem prepend_slide {i j : ℕ} (h : i < j) (l : List ℕ) :
    prepend j (prepend i l) = prepend i (prepend (j + 1) l) := by
  induction l generalizing i j with
  | nil => simp [prepend, Nat.not_le_of_lt h, show i ≤ j + 1 by omega]
  | cons k l ih =>
    by_cases hik : i ≤ k
    · by_cases hjk : j + 1 ≤ k
      · simp [prepend, hik, hjk, Nat.not_le_of_lt h, show i ≤ j + 1 by omega]
      · simp [prepend, hik, hjk, Nat.not_le_of_lt h]
    · have hjk : ¬j + 1 ≤ k := by omega
      have hjk' : ¬j ≤ k := by omega
      simp [prepend, hik, hjk, hjk', ih (i := i + 1) (j := j + 1) (by omega)]

/-- Left multiplication on normal words, extended to all lists of indices. -/
def action : PositiveMonoid →* Function.End (List ℕ) :=
  PresentedMonoid.lift (M := Function.End (List ℕ)) prepend (by
    rintro _ _ ⟨h⟩
    simp only [map_mul]
    exact funext (prepend_slide h))

/-- The normal form of a positive word, read from left to right. -/
def normalForm (u : PositiveMonoid) : List ℕ := action u []

/-- Evaluation of a list of elementary splits in the presented monoid. -/
def word (l : List ℕ) : PositiveMonoid := (l.map gen).prod

/-- The empty word evaluates to the identity. -/
@[simp] theorem word_nil : word [] = 1 := rfl

/-- The value of a nonempty word is the leading generator times the value of its tail. -/
@[simp] theorem word_cons (i : ℕ) (l : List ℕ) : word (i :: l) = gen i * word l := rfl

/-- The normal form of the identity contains no splits. -/
@[simp] theorem normalForm_one : normalForm 1 = [] := rfl

/-- Left multiplication by a generator prepends it to the normal form by sliding it into place. -/
theorem normalForm_gen_mul (i : ℕ) (u : PositiveMonoid) :
    normalForm (gen i * u) = prepend i (normalForm u) := by
  simp only [normalForm, map_mul, Function.End.mul_def]
  rfl

private theorem word_prepend (i : ℕ) (l : List ℕ) : word (prepend i l) = gen i * word l := by
  induction l generalizing i with
  | nil => simp [prepend]
  | cons j l ih =>
    by_cases hij : i ≤ j
    · simp [prepend, hij]
    · simp only [prepend, hij, ite_false, word_cons, ih, ← mul_assoc, slide (lt_of_not_ge hij)]

/-- Prepending a generator preserves a common lower bound on all indices. -/
theorem lower_prepend {b i : ℕ} {l : List ℕ} (hi : b ≤ i) (hl : ∀ j ∈ l, b ≤ j) :
    ∀ j ∈ prepend i l, b ≤ j := by
  induction l generalizing i with
  | nil => simpa [prepend] using hi
  | cons k l ih =>
    obtain ⟨hk, ht⟩ := List.forall_mem_cons.mp hl
    by_cases hik : i ≤ k
    · simpa [prepend, hik] using And.intro hi (And.intro hk ht)
    · simpa [prepend, hik] using And.intro hk (ih (by omega : b ≤ i + 1) ht)

private theorem pairwise_prepend (i : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (prepend i l).Pairwise (· ≤ ·) := by
  induction l generalizing i with
  | nil => simp [prepend]
  | cons k l ih =>
    obtain ⟨hk, ht⟩ := List.pairwise_cons.mp hl
    by_cases hik : i ≤ k
    · simpa only [prepend, ite_eq_left hik, List.pairwise_cons, List.forall_mem_cons] using
        And.intro (And.intro hik (fun j hj ↦ hik.trans (hk j hj))) (And.intro hk ht)
    · simp only [prepend, ite_eq_right hik, List.pairwise_cons]
      exact ⟨lower_prepend (by omega) hk, ih _ ht⟩

@[elab_as_elim] private theorem positive_induction {p : PositiveMonoid → Prop} (u : PositiveMonoid)
    (one : p 1) (step : ∀ i v, p v → p (gen i * v)) : p u := by
  obtain ⟨a, rfl⟩ := PresentedMonoid.surjective_mk u
  induction a using FreeMonoid.inductionOn' with
  | one => exact one
  | of_mul i a ih => exact step i _ ih

/-- Normalization preserves the element of the monoid. -/
@[simp] theorem word_normalForm (u : PositiveMonoid) : word (normalForm u) = u := by
  induction u using positive_induction with
  | one => rfl
  | step i v ih => rw [normalForm_gen_mul, word_prepend, ih]

/-- Normalization produces a nondecreasing list of generator indices. -/
theorem pairwise_normalForm (u : PositiveMonoid) : (normalForm u).Pairwise (· ≤ ·) := by
  induction u using positive_induction with
  | one => simp
  | step i v ih => rw [normalForm_gen_mul]; exact pairwise_prepend i ih

/-- A word already in nondecreasing order is its own normal representative. -/
theorem normalForm_word {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) : normalForm (word l) = l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [word_cons, normalForm_gen_mul, ih (List.pairwise_cons.mp hl).2]
    cases l with
    | nil => rfl
    | cons j l => simp [prepend, (List.pairwise_cons.mp hl).1 j (by simp)]

/-- Every element of the positive monoid has a unique nondecreasing representative. -/
theorem existsUnique_normal_word (u : PositiveMonoid) :
    ∃! l : List ℕ, l.Pairwise (· ≤ ·) ∧ word l = u := by
  refine ⟨normalForm u, ⟨pairwise_normalForm u, word_normalForm u⟩, ?_⟩
  rintro l ⟨hl, rfl⟩
  exact (normalForm_word hl).symm

private theorem slide_word {i : ℕ} {l : List ℕ} (h : ∀ j ∈ l, i < j) :
    word l * gen i = gen i * word (l.map Nat.succ) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj, ht⟩ := List.forall_mem_cons.mp h
    simp only [word_cons, List.map_cons]
    rw [mul_assoc, ih ht, ← mul_assoc, slide hj, mul_assoc]

/-- Append one generator on the right of a normal word. It passes the final block
of larger indices, increasing every index in that block. -/
def appendIndex (i : ℕ) : List ℕ → List ℕ
  | [] => [i]
  | j :: l => if j ≤ i then j :: appendIndex i l else i :: (j :: l).map Nat.succ

private theorem word_appendIndex (i : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    word (appendIndex i l) = word l * gen i := by
  induction l with
  | nil => simp [appendIndex]
  | cons j l ih =>
    by_cases hj : j ≤ i
    · simp [appendIndex, hj, ih (List.pairwise_cons.mp hl).2, mul_assoc]
    · rw [appendIndex, ite_eq_right hj, word_cons]
      apply (slide_word _).symm
      exact fun k hk ↦ (lt_of_not_ge hj).trans_le ((List.forall_mem_cons.mpr
        ⟨le_rfl, (List.pairwise_cons.mp hl).1⟩) k hk)

private theorem lower_appendIndex {b i : ℕ} {l : List ℕ} (hi : b ≤ i) (hl : ∀ k ∈ l, b ≤ k) :
    ∀ k ∈ appendIndex i l, b ≤ k := by
  induction l with
  | nil => simpa [appendIndex] using hi
  | cons j l ih =>
    obtain ⟨hj, ht⟩ := List.forall_mem_cons.mp hl
    by_cases hji : j ≤ i
    · simpa [appendIndex, hji] using And.intro hj (ih ht)
    · rw [appendIndex, ite_eq_right hji, List.forall_mem_cons]
      refine ⟨hi, ?_⟩
      intro k hk
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
      exact (hl m hm).trans (Nat.le_succ _)

private theorem pairwise_appendIndex (i : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (appendIndex i l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [appendIndex]
  | cons j l ih =>
    obtain ⟨hj, ht⟩ := List.pairwise_cons.mp hl
    by_cases hji : j ≤ i
    · simpa only [appendIndex, ite_eq_left hji, List.pairwise_cons] using
        And.intro (lower_appendIndex hji hj) (ih ht)
    · rw [appendIndex, ite_eq_right hji, List.pairwise_cons]
      refine ⟨?_, hl.map _ (fun _ _ h ↦ Nat.succ_le_succ h)⟩
      intro k hk
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
      have hjm := List.forall_mem_cons.mpr ⟨le_refl j, hj⟩ m hm
      omega

/-- Right multiplication by a single generator in normal coordinates. -/
theorem normalForm_mul_gen (u : PositiveMonoid) (i : ℕ) :
    normalForm (u * gen i) = appendIndex i (normalForm u) := by
  have hs := pairwise_normalForm u
  conv_lhs => rw [← word_normalForm u, ← word_appendIndex i hs]
  exact normalForm_word (pairwise_appendIndex i hs)

private theorem mem_appendIndex (i : ℕ) (l : List ℕ) : i ∈ appendIndex i l := by
  induction l with
  | nil => simp [appendIndex]
  | cons j l ih => by_cases h : j ≤ i <;> simp [appendIndex, h, ih]

private theorem succ_notMem_appendIndex (i : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    i + 1 ∉ appendIndex i l := by
  induction l with
  | nil => simp [appendIndex]
  | cons j l ih =>
    by_cases hji : j ≤ i
    · simp [appendIndex, hji, show i + 1 ≠ j by omega, ih (List.pairwise_cons.mp hl).2]
    · rw [appendIndex, ite_eq_right hji]
      intro h
      rcases List.mem_cons.mp h with e | h
      · omega
      obtain ⟨m, hm, he⟩ := List.mem_map.mp h
      have hjm := List.forall_mem_cons.mpr ⟨le_refl j, (List.pairwise_cons.mp hl).1⟩ m hm
      omega

/-- Consecutive generators have no common left multiple, even though each pair
of generators has a common right multiple. -/
theorem mul_gen_ne_mul_gen_succ (u v : PositiveMonoid) (i : ℕ) :
    u * gen i ≠ v * gen (i + 1) := by
  intro he
  have hn := congrArg normalForm he
  simp only [normalForm_mul_gen] at hn
  have hm := mem_appendIndex (i + 1) (normalForm v)
  rw [← hn] at hm
  exact succ_notMem_appendIndex i (pairwise_normalForm u) hm

/-- For any embedding of the positive monoid in a group, the right fraction
`x₀ x₁⁻¹` does not have a positive denominator on the left. -/
theorem not_leftFraction {G : Type*} [Group G] (f : PositiveMonoid →* G)
    (hf : Function.Injective f) : ¬ ∃ u v, f (gen 0) * (f (gen 1))⁻¹ = (f u)⁻¹ * f v := by
  rintro ⟨u, v, h⟩
  have he := congrArg (fun g ↦ f u * g * f (gen 1)) h
  apply mul_gen_ne_mul_gen_succ u v 0
  apply hf
  simpa [mul_assoc] using he

private theorem generator_common_right (i : ℕ) (v : PositiveMonoid) :
    ∃ a b, gen i * a = v * b := by
  induction v using positive_induction generalizing i with
  | one => exact ⟨1, gen i, by simp⟩
  | step j v ih =>
    rcases lt_trichotomy i j with h | rfl | h
    · obtain ⟨a, b, e⟩ := ih i
      exact ⟨gen (j + 1) * a, b, by rw [← mul_assoc, ← slide h, mul_assoc, e, mul_assoc]⟩
    · exact ⟨v, 1, by simp⟩
    · obtain ⟨a, b, e⟩ := ih (i + 1)
      exact ⟨gen j * a, b, by rw [← mul_assoc, slide h, mul_assoc, e, mul_assoc]⟩

/-- Two positive words have a common right multiple. -/
theorem exists_common_right (u v : PositiveMonoid) : ∃ a b, u * a = v * b := by
  induction u using positive_induction generalizing v with
  | one => exact ⟨v, 1, by simp⟩
  | step i u ih =>
    obtain ⟨a, b, h⟩ := generator_common_right i v
    obtain ⟨c, d, e⟩ := ih a
    exact ⟨c, b * d, by rw [mul_assoc, e, ← mul_assoc, h, mul_assoc]⟩

end ThompsonPositive
