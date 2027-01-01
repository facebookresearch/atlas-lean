/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.BrandtBasis
public import MathlibExt.Algebra.SemigroupIdentities.Internal.CentralSquares
public import MathlibExt.Algebra.SemigroupIdentities.Internal.RegularBand
public import MathlibExt.Algebra.SemigroupIdentities.Internal.Tables

/-!
# Semigroups given by explicit multiplication tables

Each of the semigroups in this file has at most five elements and is given by the rows of its
multiplication table. All of them have a basis of identities in few letters.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

/-! ### Decidable quantifiers -/

-- The numbers below `n`, as elements that are multiplied by the table with the code `c`.
def Elt (n _c : ℕ) : Type := Fin n

section

variable {n c : ℕ}

-- Equality of elements is decidable.
instance instDecidableEqElt : DecidableEq (Elt n c) := inferInstanceAs (DecidableEq (Fin n))

-- There are finitely many elements.
instance instFiniteElt : Finite (Elt n c) := inferInstanceAs (Finite (Fin n))

-- The numeral `k` denotes the number `k` modulo `n + 1` in `Elt (n + 1) c`.
instance instOfNatElt (k : ℕ) : OfNat (Elt (n + 1) c) k := ⟨Fin.ofNat (n + 1) k⟩

-- It is decidable whether a decidable property holds for all elements.
instance instDecidableForallElt (p : Elt n c → Prop) [inst : DecidablePred p] :
    Decidable (∀ a, p a) :=
  @Nat.decidableForallFin n p inst

private instance instDecidableExistsElt (p : Elt n c → Prop) [DecidablePred p] :
    Decidable (∃ a, p a) :=
  decidable_of_iff (¬ ∀ a, ¬ p a) (by simp)

private instance instDecidableForallWithOneElt (p : WithOne (Elt n c) → Prop) [DecidablePred p] :
    Decidable (∀ a, p a) :=
  decidable_of_iff (p 1 ∧ ∀ s : Elt n c, p s)
    ⟨fun h a => WithOne.cases_on a h.1 h.2, fun h => ⟨h 1, fun s => h s⟩⟩

private instance instDecidableEqWithOneElt : DecidableEq (WithOne (Elt n c)) :=
  inferInstanceAs (DecidableEq (Option (Elt n c)))

private theorem Elt.pos (a : Elt n c) : 0 < n := (Nat.zero_le _).trans_lt a.isLt

-- The product of `a` and `b` is the entry of the table `c` in row `a + 1` and column `b + 1`,
-- decreased by `1` and reduced modulo `n`.
instance instMulElt : Mul (Elt n c) := ⟨fun a b =>
  ⟨(look c (a.val + 1) (b.val + 1) - 1) % n, Nat.mod_lt _ a.pos⟩⟩

private theorem Elt.val_mul (a b : Elt n c) :
    (a * b).val = (look c (a.val + 1) (b.val + 1) - 1) % n := rfl

-- If the multiplication given by the table is associative, then the elements form a semigroup.
instance instSemigroupElt [h : Std.Associative (α := Elt n c) (· * ·)] : Semigroup (Elt n c) where
  mul_assoc := h.assoc

end

/-! ### Tables -/

-- All semigroups that have the multiplication table `c`, for some numbering of their elements by
-- `1, …, n`, have a basis of identities in few letters.
def TableGood (n c : ℕ) : Prop :=
  ∀ (S : Type) [Semigroup S] (e : ℕ → S), Tab (look c) n e → FewLetterBased S

private theorem tableGood_of_elt {n c : ℕ} [Std.Associative (α := Elt n c) (· * ·)]
    (hc : FewLetterBased (Elt n c)) : TableGood n c := by
  intro S _ e he
  have h1 : ∀ i j : Elt n c, look c (i.val + 1) (j.val + 1) = (i * j).val + 1 := by
    intro i j
    have h2 := he.pos (i.val + 1) (j.val + 1) (by omega) i.isLt (by omega) j.isLt
    have h3 := he.le (i.val + 1) (j.val + 1) (by omega) i.isLt (by omega) j.isLt
    rw [Elt.val_mul, Nat.mod_eq_of_lt (by omega)]
    omega
  have hbij : Function.Bijective fun i : Elt n c => e (i.val + 1) := by
    constructor
    · intro i j hij
      have := he.inj _ _ (by omega) i.isLt (by omega) j.isLt hij
      exact Fin.ext (by omega)
    · intro s
      obtain ⟨i, h2, h3, h4⟩ := he.surj s
      refine ⟨⟨i - 1, by omega⟩, ?_⟩
      have h5 : i - 1 + 1 = i := by omega
      simp only [h5, h4]
  let φ : Elt n c →ₙ* S := ⟨fun i => e (i.val + 1), fun i j => by
    rw [he.mul _ _ (by omega) i.isLt (by omega) j.isLt, h1]⟩
  exact FewLetterBased.of_mulEquiv (MulEquiv.ofBijective φ hbij) hc

-- The sum of `(x + 1) * 8 ^ (8 * i + j)` over all entries `x` of the given rows, where `x` is the
-- entry number `j` of the row number `i`, both counted from `1`. If every row has at most seven
-- entries and all entries are at most `6`, this is the code of the multiplication table with these
-- rows, for elements numbered from `0`.
def tableCode (rows : List (List ℕ)) : ℕ :=
  rows.foldr (fun row r => 8 ^ 8 * (8 * row.foldr (fun x s => x + 1 + 8 * s) 0 + r)) 0

/-! ### Two letters -/

-- All words in two letters with at most `k` letters.
private def boolWords : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => [] :: (boolWords k).flatMap fun w => [false :: w, true :: w]

private theorem mem_boolWords {k : ℕ} : ∀ {w : List Bool}, w.length ≤ k → w ∈ boolWords k := by
  induction k with
  | zero =>
    intro w hw
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)]
    simp [boolWords]
  | succ k ih =>
    intro w hw
    cases w with
    | nil => simp [boolWords]
    | cons b w =>
      refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨w, ih (by simpa using hw), ?_⟩)
      cases b <;> simp

-- The words in two letters that contain each letter at most twice.
private def shortWords : List (List Bool) :=
  (boolWords 4).filter fun w => decide (w.count false ≤ 2 ∧ w.count true ≤ 2)

private theorem mem_shortWords {w : List Bool} (h : ∀ c, w.count c ≤ 2) : w ∈ shortWords := by
  have h1 : w.length = w.count false + w.count true := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      have h2 := ih fun c => ((List.sublist_cons_self b w).count_le c).trans (h c)
      cases b <;> simp [h2] <;> omega
  have h2 := h false
  have h3 := h true
  exact List.mem_filter.2 ⟨mem_boolWords (by omega), by simpa using ⟨h2, h3⟩⟩

-- The kinds of contexts in which the letters `false`, `true` of `r₂` have to commute because `true`
-- comes earlier in `r₁`.
private def contexts (r₁ r₂ : List Bool) : List (Bool × Bool × Bool × Bool) :=
  (List.range 4).flatMap fun i => (List.range 4).filterMap fun k =>
    if r₁[i]? = some true ∧ r₂[k]? = some false ∧ r₂[k + 1]? = some true ∧
        (r₁.take i).count true = (r₂.take k).count true ∧
          (r₁.take i).count false ≤ (r₂.take k).count false then
      some (decide (false ∈ r₂.take k), decide (true ∈ r₂.take k), decide (false ∈ r₂.drop (k + 2)),
        decide (true ∈ r₂.drop (k + 2)))
    else none

-- Let `LawF` hold for all flags in the list `F`. If `F` contains `contexts r₁ r₂` for all `r₁`,
-- `r₂` in `shortWords` with the same value at every assignment, then the last condition of
-- `TwoLetterLaws` holds.
private theorem swaps_of_check {S : Type} [Semigroup S] (o : S)
    (F : List (Bool × Bool × Bool × Bool)) (hF : ∀ t ∈ F, LawF S t.1 t.2.1 t.2.2.1 t.2.2.2)
    (h : ∀ r₁ ∈ shortWords, ∀ r₂ ∈ shortWords, (∀ a b : S,
      value o (fun i => bif i then b else a) r₁ = value o (fun i => bif i then b else a) r₂) →
      ∀ t ∈ contexts r₁ r₂, t ∈ F) :
    ∀ π₁ ρ₁ π ρ : List Bool, (∀ c, (π₁ ++ true :: ρ₁).count c ≤ 2) →
      (∀ c, (π ++ false :: true :: ρ).count c ≤ 2) → π₁.count true = π.count true →
      π₁.count false ≤ π.count false →
      (∀ z : Bool → S, value o z (π₁ ++ true :: ρ₁) = value o z (π ++ false :: true :: ρ)) →
      LawF S (false ∈ π) (true ∈ π) (false ∈ ρ) (true ∈ ρ) := by
  intro π₁ ρ₁ π ρ h1 h2 h3 h4 h5
  have hlen : ∀ {w : List Bool}, (∀ c, w.count c ≤ 2) → w.length ≤ 4 := by
    intro w hw
    have h6 := mem_shortWords hw
    have h7 : ∀ w ∈ shortWords, w.length ≤ 4 := by decide
    exact h7 w h6
  have h6 := hlen h1
  have h7 := hlen h2
  simp only [List.length_append, List.length_cons] at h6 h7
  have e1 : (π₁ ++ true :: ρ₁).take π₁.length = π₁ := by simp
  have e2 : (π ++ false :: true :: ρ).take π.length = π := by simp
  have e3 : (π ++ false :: true :: ρ).drop (π.length + 2) = ρ := by
    rw [← List.drop_drop]
    simp
  refine hF (decide (false ∈ π), decide (true ∈ π), decide (false ∈ ρ), decide (true ∈ ρ))
    (h _ (mem_shortWords h1) _ (mem_shortWords h2) (fun _ _ => h5 _) _ (List.mem_flatMap.2
      ⟨π₁.length, List.mem_range.2 (by omega), List.mem_filterMap.2
        ⟨π.length, List.mem_range.2 (by omega), ?_⟩⟩))
  rw [e1, e2, e3, ite_eq_left ⟨by simp, by simp, by simp, h3, h4⟩]

-- If `S` satisfies `DetectsFirst` with products on the left in place of the right, then the
-- opposite of `S` satisfies `DetectsFirst`.
private theorem detectsFirst_op {S : Type} [Semigroup S]
    (h : ∃ (p q : S) (P Q : Set S), p ∈ P ∧ q ∈ Q ∧ (∀ a ∈ P, a ∉ Q) ∧
      (∀ a ∈ P, p * a ∈ P ∧ q * a ∈ P) ∧ ∀ a ∈ Q, p * a ∈ Q ∧ q * a ∈ Q) :
    DetectsFirst Sᵐᵒᵖ := by
  obtain ⟨p, q, P, Q, h1, h2, h3, h4, h5⟩ := h
  exact ⟨.op p, .op q, {a | a.unop ∈ P}, {a | a.unop ∈ Q}, h1, h2, fun a ha => h3 a.unop ha,
    fun a ha => h4 a.unop ha, fun a ha => h5 a.unop ha⟩

/-! ### The tables -/

-- The codes of the multiplication tables of order five that are treated one by one.
def knownTables : List ℕ := [
    -- The identities are decided by pairs of letters.
    tableCode [[0, 0, 0, 0, 0], [0, 0, 1, 0, 3], [0, 1, 2, 3, 4], [3, 3, 3, 3, 3], [4, 4, 4, 4, 4]],
    tableCode [[0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 1, 2, 2, 4], [0, 1, 2, 3, 4], [4, 4, 4, 4, 4]],
    tableCode [[0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 1, 2, 2, 0], [0, 1, 2, 3, 4], [4, 4, 4, 4, 4]],
    tableCode [[0, 0, 0, 0, 0], [0, 0, 0, 1, 1], [0, 1, 2, 1, 2], [0, 0, 0, 3, 3], [0, 1, 2, 3, 4]],
    tableCode [[0, 0, 0, 0, 0], [0, 0, 0, 1, 1], [0, 1, 2, 0, 2], [0, 0, 0, 3, 3], [0, 1, 2, 3, 4]],
    tableCode [[0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 1, 2, 2, 2], [0, 1, 3, 3, 3], [0, 1, 2, 3, 4]],
    tableCode [[0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 2, 2], [0, 1, 0, 3, 3], [0, 1, 2, 3, 4]],
    -- Idempotent monoids that detect the first and the last letter.
    tableCode [[0, 0, 0, 3, 3], [0, 1, 2, 3, 4], [2, 2, 2, 4, 4], [0, 3, 0, 3, 3], [2, 4, 2, 4, 4]],
    tableCode [[0, 0, 0, 0, 4], [0, 1, 1, 1, 4], [0, 1, 2, 3, 4], [0, 3, 3, 3, 4], [0, 4, 4, 4, 4]],
    tableCode [[0, 0, 0, 0, 4], [0, 1, 1, 1, 4], [0, 1, 2, 3, 4], [0, 3, 3, 3, 4], [0, 0, 4, 0, 4]],
    -- Semigroups that detect parities.
    tableCode [[0, 0, 0, 0, 0], [0, 1, 2, 3, 3], [2, 2, 2, 2, 2], [2, 3, 0, 1, 1], [2, 3, 0, 1, 1]],
    tableCode [[0, 0, 0, 0, 0], [0, 1, 0, 3, 4], [2, 2, 2, 2, 2], [3, 3, 3, 3, 3], [3, 4, 3, 0, 1]],
    tableCode [[0, 0, 0, 0, 0], [0, 1, 2, 3, 4], [0, 2, 1, 4, 3], [3, 3, 3, 3, 3], [4, 4, 4, 4, 4]],
    tableCode [[0, 0, 0, 0, 0], [0, 1, 1, 3, 4], [0, 1, 2, 3, 4], [3, 3, 3, 3, 3], [3, 4, 4, 0, 1]],
    tableCode [[0, 0, 0, 0, 0], [0, 1, 1, 1, 1], [0, 1, 2, 3, 4], [0, 3, 3, 3, 3], [0, 3, 4, 1, 2]],
    tableCode [[0, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 2, 3, 4], [3, 3, 3, 3, 3], [3, 3, 4, 0, 2]],
    tableCode [[0, 0, 2, 3, 4], [0, 0, 2, 3, 4], [2, 2, 0, 4, 3], [3, 3, 3, 3, 3], [4, 4, 4, 4, 4]],
    tableCode [[0, 0, 0, 0, 0], [0, 0, 1, 0, 1], [0, 0, 2, 3, 4], [3, 3, 3, 3, 3], [3, 3, 4, 0, 2]],
    tableCode [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 2, 3, 4], [3, 3, 3, 3, 3], [3, 3, 4, 0, 2]],
    -- Only the emptiness of blocks of old letters matters.
    tableCode [[0, 0, 0, 0, 0], [0, 0, 0, 0, 3], [0, 1, 2, 3, 3], [3, 3, 3, 3, 3], [4, 4, 4, 4, 4]],
    tableCode [[0, 0, 0, 0, 0], [0, 0, 0, 0, 3], [0, 1, 2, 3, 0], [3, 3, 3, 3, 3], [4, 4, 4, 4, 4]],
    -- Only the last letter of a block of old letters matters.
    tableCode [[0, 0, 0, 0, 0], [0, 1, 2, 0, 4], [0, 1, 2, 4, 4], [3, 3, 3, 3, 3], [4, 4, 4, 4, 4]],
    -- Only the return of the first letter matters.
    tableCode [[0, 0, 0, 0, 0], [0, 0, 0, 1, 2], [2, 2, 2, 2, 2], [2, 2, 2, 3, 4], [4, 4, 4, 4, 4]],
    tableCode [[0, 0, 0, 0, 0], [0, 0, 1, 0, 3], [0, 0, 2, 0, 4], [3, 3, 3, 3, 3], [4, 4, 4, 4, 4]],
    -- The value of a word is determined by its first and last letters and its set of factors of
    -- length two.
    tableCode [[0, 0, 0, 0, 0], [0, 0, 0, 1, 2], [0, 1, 2, 1, 2], [0, 0, 0, 3, 4], [0, 3, 4, 3, 4]],
    -- The Brandt semigroup of order five.
    tableCode [[0, 0, 0, 0, 0], [0, 0, 0, 1, 2], [0, 1, 2, 0, 0], [0, 0, 0, 3, 4], [0, 3, 4, 0, 0]],
    -- The letters after linear letters are detected.
    tableCode [[0, 0, 0, 0, 0], [0, 0, 0, 0, 2], [0, 0, 0, 2, 2], [0, 1, 2, 3, 3], [0, 1, 2, 4, 4]],
    -- Adjacent linear letters are detected.
    tableCode [[0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 0, 2], [0, 0, 1, 0, 1], [0, 1, 1, 3, 4]],
    tableCode [[0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 0, 2], [0, 0, 1, 0, 1], [0, 1, 0, 3, 4]],
    tableCode [[0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 0, 2], [0, 0, 1, 0, 0], [0, 1, 0, 3, 4]],
    -- Squares are central.
    tableCode [[0, 0, 0, 0, 0], [0, 0, 0, 1, 1], [0, 0, 0, 2, 2], [0, 1, 2, 3, 4], [0, 2, 1, 4, 3]]]

-- The code of the multiplication table of order four that is treated by itself.
def knownTable₄ : ℕ :=
  tableCode [[0, 0, 0, 0], [0, 1, 2, 3], [2, 2, 2, 2], [2, 3, 0, 1]]

-- The entry `i` of the list of tables.
private abbrev table (i : ℕ) : ℕ := knownTables.getD i 0

private instance instAssocTable0 : Std.Associative (α := Elt 5 (table 0)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood0 : TableGood 5 (table 0) := tableGood_of_elt <|
  TwoLetterLaws.fewLetterBased (o := 2) ⟨by decide +kernel,
    Or.inr (by unfold DropsLast; decide +kernel), ⟨1, by decide +kernel⟩,
    swaps_of_check 2 [(true, true, false, false)]
      (by unfold LawF; decide +kernel) (by decide +kernel)⟩

private instance instAssocTable1 : Std.Associative (α := Elt 5 (table 1)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood1 : TableGood 5 (table 1) := tableGood_of_elt <|
  TwoLetterLaws.fewLetterBased (o := 3) ⟨by decide +kernel,
    Or.inl (by unfold DropsMiddle; decide +kernel), ⟨1, by decide +kernel⟩,
    swaps_of_check 3
      [(false, true, true, false), (true, false, false, true), (true, true, false, false)]
      (by unfold LawF; decide +kernel) (by decide +kernel)⟩

private instance instAssocTable2 : Std.Associative (α := Elt 5 (table 2)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood2 : TableGood 5 (table 2) := tableGood_of_elt <|
  TwoLetterLaws.fewLetterBased (o := 3) ⟨by decide +kernel,
    Or.inl (by unfold DropsMiddle; decide +kernel), ⟨1, by decide +kernel⟩,
    swaps_of_check 3
      [(false, true, true, false), (true, false, false, true), (true, true, false, false)]
      (by unfold LawF; decide +kernel) (by decide +kernel)⟩

private instance instAssocTable3 : Std.Associative (α := Elt 5 (table 3)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood3 : TableGood 5 (table 3) := tableGood_of_elt <|
  TwoLetterLaws.fewLetterBased (o := 4) ⟨by decide +kernel,
    Or.inl (by unfold DropsMiddle; decide +kernel), ⟨1, by decide +kernel⟩,
    swaps_of_check 4 [(false, false, true, true), (true, true, false, false)]
      (by unfold LawF; decide +kernel) (by decide +kernel)⟩

private instance instAssocTable4 : Std.Associative (α := Elt 5 (table 4)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood4 : TableGood 5 (table 4) := tableGood_of_elt <|
  TwoLetterLaws.fewLetterBased (o := 4) ⟨by decide +kernel,
    Or.inl (by unfold DropsMiddle; decide +kernel), ⟨1, by decide +kernel⟩,
    swaps_of_check 4
      [(false, false, true, true), (false, true, true, false), (true, false, false, true),
        (true, true, false, false)]
      (by unfold LawF; decide +kernel) (by decide +kernel)⟩

private instance instAssocTable5 : Std.Associative (α := Elt 5 (table 5)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood5 : TableGood 5 (table 5) := tableGood_of_elt <|
  TwoLetterLaws.fewLetterBased (o := 4) ⟨by decide +kernel,
    Or.inl (by unfold DropsMiddle; decide +kernel), ⟨1, by decide +kernel⟩,
    swaps_of_check 4
      [(false, true, true, false), (true, false, false, true), (true, true, false, false)]
      (by unfold LawF; decide +kernel) (by decide +kernel)⟩

private instance instAssocTable6 : Std.Associative (α := Elt 5 (table 6)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood6 : TableGood 5 (table 6) := tableGood_of_elt <|
  TwoLetterLaws.fewLetterBased (o := 4) ⟨by decide +kernel,
    Or.inl (by unfold DropsMiddle; decide +kernel), ⟨1, by decide +kernel⟩,
    swaps_of_check 4
      [(false, false, true, true), (false, true, true, false), (true, false, false, true),
        (true, true, false, false)]
      (by unfold LawF; decide +kernel) (by decide +kernel)⟩

private instance instAssocTable7 : Std.Associative (α := Elt 5 (table 7)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood7 : TableGood 5 (table 7) := tableGood_of_elt <|
  RegularBandLaws.fewLetterBased (o := 1)
    ⟨by decide +kernel, by decide +kernel, by unfold DropsMiddle; decide +kernel,
    ⟨0, 2, {s | s ∈ [0]}, {s | s ∈ [2]}, by decide +kernel⟩,
    detectsFirst_op ⟨0, 3, {s | s ∈ [0]}, {s | s ∈ [3]}, by decide +kernel⟩⟩

private instance instAssocTable8 : Std.Associative (α := Elt 5 (table 8)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood8 : TableGood 5 (table 8) := tableGood_of_elt <|
  RegularBandLaws.fewLetterBased (o := 2)
    ⟨by decide +kernel, by decide +kernel, by unfold DropsMiddle; decide +kernel,
    ⟨1, 3, {s | s ∈ [1]}, {s | s ∈ [3]}, by decide +kernel⟩,
    detectsFirst_op ⟨0, 4, {s | s ∈ [0]}, {s | s ∈ [4]}, by decide +kernel⟩⟩

private instance instAssocTable9 : Std.Associative (α := Elt 5 (table 9)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood9 : TableGood 5 (table 9) := tableGood_of_elt <|
  RegularBandLaws.fewLetterBased (o := 2)
    ⟨by decide +kernel, by decide +kernel, by unfold DropsMiddle; decide +kernel,
    ⟨1, 3, {s | s ∈ [1]}, {s | s ∈ [3]}, by decide +kernel⟩,
    detectsFirst_op ⟨0, 4, {s | s ∈ [0]}, {s | s ∈ [4]}, by decide +kernel⟩⟩

private instance instAssocTable10 : Std.Associative (α := Elt 5 (table 10)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood10 : TableGood 5 (table 10) := tableGood_of_elt <|
  ParityLaws.fewLetterBased ⟨by unfold OldComm; decide +kernel,
    by unfold OldSquare; decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
    ⟨1, 3, 0, 2, by decide +kernel⟩⟩

private instance instAssocTable11 : Std.Associative (α := Elt 5 (table 11)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood11 : TableGood 5 (table 11) := tableGood_of_elt <|
  ParityLaws.fewLetterBased ⟨by unfold OldComm; decide +kernel,
    by unfold OldSquare; decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
    ⟨1, 4, 0, 3, by decide +kernel⟩⟩

private instance instAssocTable12 : Std.Associative (α := Elt 5 (table 12)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood12 : TableGood 5 (table 12) := tableGood_of_elt <|
  ParityLaws.fewLetterBased ⟨by unfold OldComm; decide +kernel,
    by unfold OldSquare; decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
    ⟨1, 2, 3, 4, by decide +kernel⟩⟩

private instance instAssocTable13 : Std.Associative (α := Elt 5 (table 13)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood13 : TableGood 5 (table 13) := tableGood_of_elt <|
  ParityLaws.fewLetterBased ⟨by unfold OldComm; decide +kernel,
    by unfold OldSquare; decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
    ⟨1, 4, 0, 3, by decide +kernel⟩⟩

private instance instAssocTable14 : Std.Associative (α := Elt 5 (table 14)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood14 : TableGood 5 (table 14) := tableGood_of_elt <|
  ParityLaws.fewLetterBased ⟨by unfold OldComm; decide +kernel,
    by unfold OldSquare; decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
    ⟨2, 4, 1, 3, by decide +kernel⟩⟩

private instance instAssocTable15 : Std.Associative (α := Elt 5 (table 15)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood15 : TableGood 5 (table 15) := tableGood_of_elt <|
  ParityLaws.fewLetterBased ⟨by unfold OldComm; decide +kernel,
    by unfold OldSquare; decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
    ⟨2, 4, 0, 3, by decide +kernel⟩⟩

private instance instAssocTable16 : Std.Associative (α := Elt 5 (table 16)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood16 : TableGood 5 (table 16) := tableGood_of_elt <|
  ParityLaws.fewLetterBased ⟨by unfold OldComm; decide +kernel,
    by unfold OldSquare; decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
    ⟨0, 2, 3, 4, by decide +kernel⟩⟩

private instance instAssocTable17 : Std.Associative (α := Elt 5 (table 17)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood17 : TableGood 5 (table 17) := tableGood_of_elt <|
  ParityLaws.fewLetterBased ⟨by unfold OldComm; decide +kernel,
    by unfold OldSquare; decide +kernel, by decide +kernel, Or.inr
      ⟨1, 4, {s | s ∈ [1]}, {s | s ∈ [0]}, by decide +kernel⟩,
    ⟨2, 4, 0, 3, by decide +kernel⟩⟩

private instance instAssocTable18 : Std.Associative (α := Elt 5 (table 18)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood18 : TableGood 5 (table 18) := tableGood_of_elt <|
  ParityLaws.fewLetterBased ⟨by unfold OldComm; decide +kernel,
    by unfold OldSquare; decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
    ⟨2, 4, 0, 3, by decide +kernel⟩⟩

private instance instAssocTable19 : Std.Associative (α := Elt 5 (table 19)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood19 : TableGood 5 (table 19) := tableGood_of_elt <|
  GapLaws.fewLetterBased ⟨by decide +kernel, by decide +kernel,
    ⟨2, 0, 3, {s | s ∈ [0]}, {s | s ∈ [3]},
      by and_intros <;> decide +kernel⟩,
    ⟨2, 1, 4, {s | s ∈ [0]}, {s | s ∈ [3]}, {s | s ∈ [0]},
      by and_intros <;> decide +kernel⟩⟩

private instance instAssocTable20 : Std.Associative (α := Elt 5 (table 20)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood20 : TableGood 5 (table 20) := tableGood_of_elt <|
  GapLaws.fewLetterBased ⟨by decide +kernel, by decide +kernel,
    ⟨2, 0, 3, {s | s ∈ [0]}, {s | s ∈ [3]},
      by and_intros <;> decide +kernel⟩,
    ⟨2, 1, 4, {s | s ∈ [0]}, {s | s ∈ [3]}, {s | s ∈ [0]},
      by and_intros <;> decide +kernel⟩⟩

private instance instAssocTable21 : Std.Associative (α := Elt 5 (table 21)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood21 : TableGood 5 (table 21) := tableGood_of_elt <|
  LastLaws.fewLetterBased ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ⟨1, 0, 4, {s | s ∈ [0]}, {s | s ∈ [4]},
      by and_intros <;> decide +kernel⟩,
    ⟨1, 2, 3, {s | s ∈ [0]}, {s | s ∈ [4]},
      by and_intros <;> decide +kernel⟩⟩

private instance instAssocTable22 : Std.Associative (α := Elt 5 (table 22)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood22 : TableGood 5 (table 22) := tableGood_of_elt <|
  HeadLaws.fewLetterBased ⟨by decide +kernel, ⟨3, 0, 4, {s | s ∈ [0, 2]}, {s | s ∈ [4]},
      by and_intros <;> decide +kernel⟩,
    ⟨1, 3, 4, {s | s ∈ [1]}, {s | s ∈ [0]}, {s | s ∈ [2]}, {s | s ∈ [0]},
      by and_intros <;> decide +kernel⟩⟩

private instance instAssocTable23 : Std.Associative (α := Elt 5 (table 23)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood23 : TableGood 5 (table 23) := tableGood_of_elt <|
  HeadLaws.fewLetterBased ⟨by decide +kernel, ⟨2, 0, 4, {s | s ∈ [0]}, {s | s ∈ [4]},
      by and_intros <;> decide +kernel⟩,
    ⟨1, 2, 4, {s | s ∈ [1]}, {s | s ∈ [0]}, {s | s ∈ [3]}, {s | s ∈ [0]},
      by and_intros <;> decide +kernel⟩⟩

private instance instAssocTable24 : Std.Associative (α := Elt 5 (table 24)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood24 : TableGood 5 (table 24) := tableGood_of_elt <|
  LoopLaws.fewLetterBased ⟨by decide +kernel, by decide +kernel⟩
    ⟨0, fun i j => cond i (cond j 1 2) (cond j 3 4), by decide +kernel⟩

private instance instAssocTable25 : Std.Associative (α := Elt 5 (table 25)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood25 : TableGood 5 (table 25) := tableGood_of_elt <|
  BrandtLaws.fewLetterBased ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨0, fun i j => cond i (cond j 3 4) (cond j 1 2), by decide +kernel⟩

private instance instAssocTable26 : Std.Associative (α := Elt 5 (table 26)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood26 : TableGood 5 (table 26) := tableGood_of_elt <|
  RunLaws.fewLetterBased_of_next ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩ ⟨3, 2, 0, by decide +kernel⟩
    ⟨3, 4, {s | s ∈ [3]}, {s | s ∈ [4]}, by decide +kernel⟩ ⟨3, 4, 1, 2, 0, by decide +kernel⟩

private instance instAssocTable27 : Std.Associative (α := Elt 5 (table 27)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood27 : TableGood 5 (table 27) := tableGood_of_elt <|
  RunLaws.fewLetterBased_of_adjacent ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
      ⟨4, 1, 0, by decide +kernel⟩
    ⟨4, 3, 2, 1, 0, by decide +kernel⟩

private instance instAssocTable28 : Std.Associative (α := Elt 5 (table 28)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood28 : TableGood 5 (table 28) := tableGood_of_elt <|
  RunLaws.fewLetterBased_of_adjacent ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
      ⟨4, 1, 0, by decide +kernel⟩
    ⟨4, 3, 2, 1, 0, by decide +kernel⟩

private instance instAssocTable29 : Std.Associative (α := Elt 5 (table 29)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood29 : TableGood 5 (table 29) := tableGood_of_elt <|
  RunLaws.fewLetterBased_of_adjacent ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
      ⟨4, 1, 0, by decide +kernel⟩
    ⟨4, 3, 2, 1, 0, by decide +kernel⟩

private instance instAssocTable30 : Std.Associative (α := Elt 5 (table 30)) (· * ·) :=
  ⟨by decide +kernel⟩

private theorem tableGood30 : TableGood 5 (table 30) := tableGood_of_elt <|
  CentralLaws.fewLetterBased ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨3, 1, 0, by decide +kernel⟩, ⟨3, 4, 1, 2, by decide +kernel⟩⟩

private instance instAssocTableFour : Std.Associative (α := Elt 4 knownTable₄) (· * ·) :=
  ⟨by decide +kernel⟩

-- The semigroups with the multiplication table `knownTable₄` have a basis of identities in few
-- letters.
theorem tableGood_knownTable₄ : TableGood 4 knownTable₄ := tableGood_of_elt <|
  ParityLaws.fewLetterBased ⟨by unfold OldComm; decide +kernel,
    by unfold OldSquare; decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
    ⟨1, 3, 0, 2, by decide +kernel⟩⟩

-- The semigroups with one of the tables in `knownTables` have a basis of identities in few letters.
theorem tableGood_knownTables : ∀ c ∈ knownTables, TableGood 5 c := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have h1 : knownTables[i] = table i := by simp [table, hi]
  have h2 : knownTables.length = 31 := rfl
  rw [h1]
  rw [h2] at hi
  match i, hi with
  | 0, _ => exact tableGood0
  | 1, _ => exact tableGood1
  | 2, _ => exact tableGood2
  | 3, _ => exact tableGood3
  | 4, _ => exact tableGood4
  | 5, _ => exact tableGood5
  | 6, _ => exact tableGood6
  | 7, _ => exact tableGood7
  | 8, _ => exact tableGood8
  | 9, _ => exact tableGood9
  | 10, _ => exact tableGood10
  | 11, _ => exact tableGood11
  | 12, _ => exact tableGood12
  | 13, _ => exact tableGood13
  | 14, _ => exact tableGood14
  | 15, _ => exact tableGood15
  | 16, _ => exact tableGood16
  | 17, _ => exact tableGood17
  | 18, _ => exact tableGood18
  | 19, _ => exact tableGood19
  | 20, _ => exact tableGood20
  | 21, _ => exact tableGood21
  | 22, _ => exact tableGood22
  | 23, _ => exact tableGood23
  | 24, _ => exact tableGood24
  | 25, _ => exact tableGood25
  | 26, _ => exact tableGood26
  | 27, _ => exact tableGood27
  | 28, _ => exact tableGood28
  | 29, _ => exact tableGood29
  | 30, _ => exact tableGood30
  | i + 31, hi => omega

end MathlibExt.Algebra.SemigroupIdentities.Internal
