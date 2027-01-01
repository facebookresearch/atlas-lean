/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LukasiewiczSatisfiabilityDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Łukasiewicz logic satisfiability belongs to NP

A certificate consists of a scale and a list of rows. Each row holds a token of the postfix formula
and the stacks of scaled integer values before and after that token. For a satisfiable formula, the
values of an evaluation trace in the unit interval can be replaced by fractions with a common
denominator that preserve the needed sum comparisons. This gives an accepted certificate whose
encoded length is at most a polynomial in the encoded length of the formula.

The verifier is a Boolean program on the decoded formula and certificate. It checks that the scale
is positive and that the rows list the tokens of the formula in order, and it checks the stack
transitions, the value at the end of evaluation, and agreement between occurrences of each
variable. Membership in NP follows with `mem_NP_of_polyRaw`.

Sources: Zuzana Haniková and Filip Jankovec, "Satisfiability in Łukasiewicz Logic and
Its Unbounded Relative," CSL 2026, LIPIcs 363, article 14, §2, for the language and semantics, and §2, p. 14:4,
attributing the NP-completeness result to Daniele Mundici (1987).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LukasiewiczSatisfiability

open scoped BigOperators Matrix
open Matrix
open MathlibExt.Analysis.Convex.LPBasic

/-! ## A common denominator preserving comparisons -/

private abbrev Quad (α : Type) := (α × α) × (α × α)

private def indicator {ι : Type} [DecidableEq ι] (i j : ι) : ℤ :=
  if j = i then 1 else 0

-- Use one slack coordinate for each comparison and pin the values of zero and one.
private noncomputable def comparisonMatrix (S : Finset ℝ) (z o : S) :
    Matrix (Bool ⊕ Quad S) (S ⊕ Quad S) ℤ := by
  classical
  exact fun r j =>
    match r with
    | .inl b => indicator (.inl (if b then o else z)) j
    | .inr p =>
      if (p.1.1 : ℝ) + p.1.2 ≤ (p.2.1 : ℝ) + p.2.2 then
        indicator (.inl p.1.1) j + indicator (.inl p.1.2) j -
          indicator (.inl p.2.1) j - indicator (.inl p.2.2) j + indicator (.inr p) j
      else 0

private def comparisonTarget {α : Type} : Bool ⊕ Quad α → ℤ
  | .inl true => 1
  | _ => 0

private theorem comparisonMatrix_mulVec {R : Type} [Ring R]
    (S : Finset ℝ) (z o : S) (v : S ⊕ Quad S → R) (r : Bool ⊕ Quad S) :
    ((comparisonMatrix S z o).map (Int.cast : ℤ → R) *ᵥ v) r =
      match r with
      | .inl b => v (.inl (if b then o else z))
      | .inr p =>
        if (p.1.1 : ℝ) + p.1.2 ≤ (p.2.1 : ℝ) + p.2.2 then
          v (.inl p.1.1) + v (.inl p.1.2) - v (.inl p.2.1) - v (.inl p.2.2) + v (.inr p)
        else 0 := by
  classical
  have hs (i : S ⊕ Quad S) : ∑ j, (indicator i j : R) * v j = v i := by
    simp only [indicator, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  cases r with
  | inl b => exact hs (.inl (if b then o else z))
  | inr p =>
    by_cases h : (p.1.1 : ℝ) + p.1.2 ≤ (p.2.1 : ℝ) + p.2.2
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, comparisonMatrix, h, ite_true,
        Int.cast_add, Int.cast_sub, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, hs]
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, comparisonMatrix, h, ite_false,
        Int.cast_zero, zero_mul, Finset.sum_const_zero]

private theorem comparisonMatrix_bound (S : Finset ℝ) (z o : S) (r j) :
    |comparisonMatrix S z o r j| ≤ 2 ^ (3 : ℕ) := by
  cases r with
  | inl b =>
    change |indicator (.inl (if b then o else z)) j| ≤ _
    by_cases h : j = .inl (if b then o else z) <;> norm_num [indicator, h]
  | inr p =>
    simp only [comparisonMatrix]
    split_ifs
    · unfold indicator
      split_ifs <;> norm_num
    · norm_num

private theorem rationalComparisons (S : Finset ℝ) (z o : S)
    (hz : (z : ℝ) = 0) (ho : (o : ℝ) = 1) (hS : ∀ a : S, (0 : ℝ) ≤ a) :
    ∃ q : S → ℚ, (∀ a, 0 ≤ q a) ∧ q z = 0 ∧ q o = 1 ∧
      (∀ a b c d : S, (a : ℝ) + b ≤ (c : ℝ) + d → q a + q b ≤ q c + q d) ∧
      ∀ a, (q a).den.size ≤ (S.card + 2 * S.card ^ 4 + 7) ^ 2 := by
  classical
  let v : S ⊕ Quad S → ℝ := Sum.elim Subtype.val
    (fun p => max 0 ((p.2.1 : ℝ) + p.2.2 - ((p.1.1 : ℝ) + p.1.2)))
  have hv : 0 ≤ v := by
    rintro (a | p)
    · exact hS a
    · exact le_max_left _ _
  have hAv : (comparisonMatrix S z o).map (Int.cast : ℤ → ℝ) *ᵥ v =
      fun r => (comparisonTarget r : ℝ) := by
    funext r
    rw [comparisonMatrix_mulVec]
    rcases r with (_ | p)
    · rename_i b
      cases b <;> simp [v, comparisonTarget, hz, ho]
    · dsimp [comparisonTarget, v]
      split_ifs with h
      · rw [max_eq_right (sub_nonneg.mpr h)]
        ring
      · exact Int.cast_zero.symm
  obtain ⟨q, hq, hAq, hb⟩ := exists_rat_nonneg_mulVec_eq_size_le
    (comparisonMatrix S z o) comparisonTarget 3 (comparisonMatrix_bound S z o)
    (by
      rintro (_ | _)
      · rename_i b
        cases b <;> norm_num [comparisonTarget]
      · norm_num [comparisonTarget]) hv hAv
  have he (r : Bool ⊕ Quad S) := congrFun hAq r
  refine ⟨q ∘ Sum.inl, fun a => hq (.inl a), ?_, ?_, ?_, ?_⟩
  · simpa [comparisonMatrix_mulVec, comparisonTarget] using he (.inl false)
  · simpa [comparisonMatrix_mulVec, comparisonTarget] using he (.inl true)
  · intro a b c d h
    have hh := he (.inr ((a, b), (c, d)))
    simp only [comparisonMatrix_mulVec, h, ite_true, comparisonTarget, Int.cast_zero] at hh
    change q (.inl a) + q (.inl b) ≤ q (.inl c) + q (.inl d)
    have hn : 0 ≤ q (.inr ((a, b), (c, d))) := hq _
    linarith
  · intro a
    have hh := (hb (.inl a)).2
    have hl : Fintype.card (S ⊕ Quad S) + Fintype.card (Bool ⊕ Quad S) + 3 + 2 =
        S.card + 2 * S.card ^ 4 + 7 := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
      ring
    simpa only [Function.comp_apply, hl] using hh

private theorem scaleComparisons (S : Finset ℝ) (z o : S)
    (hz : (z : ℝ) = 0) (ho : (o : ℝ) = 1)
    (hS : ∀ a : S, (a : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    ∃ D : ℕ, 0 < D ∧ D.size ≤ S.card * (S.card + 2 * S.card ^ 4 + 7) ^ 2 + 1 ∧
      ∃ u : S → ℕ, u z = 0 ∧ u o = D ∧ (∀ a, u a ≤ D) ∧
        ∀ a b c d : S, (a : ℝ) + b ≤ (c : ℝ) + d → u a + u b ≤ u c + u d := by
  classical
  obtain ⟨q, hq, hqz, hqo, hcmp, hsize⟩ :=
    rationalComparisons S z o hz ho fun a => (hS a).1
  let D := ∏ a : S, (q a).den
  have hD : 0 < D := Finset.prod_pos fun a _ => (q a).den_pos
  let B := (S.card + 2 * S.card ^ 4 + 7) ^ 2
  have hprod (s : Finset S) : (∏ a ∈ s, (q a).den) ≤ 2 ^ (s.card * B) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul, pow_add,
        mul_comm (2 ^ (s.card * B))]
      exact Nat.mul_le_mul (Nat.size_le.mp (hsize a)).le ih
  have hDb : D.size ≤ S.card * B + 1 := by
    apply Nat.size_le.mpr
    have hp : D ≤ 2 ^ (S.card * B) := by simpa [D] using hprod Finset.univ
    exact hp.trans_lt (Nat.pow_lt_pow_succ (by decide))
  have hint (a : S) : ∃ n : ℕ, (n : ℚ) = q a * D := by
    obtain ⟨k, hk⟩ : (q a).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    have hn : 0 ≤ (q a).num := Rat.num_nonneg.mpr (hq a)
    refine ⟨(q a).num.toNat * k, ?_⟩
    rw [hk, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
    have he : ((q a).num.toNat : ℤ) = (q a).num := Int.toNat_of_nonneg hn
    exact_mod_cast congrArg (fun n : ℤ => n * (k : ℤ)) he
  choose u hu using hint
  have huz : u z = 0 := by exact_mod_cast (by simp [hu, hqz] : (u z : ℚ) = 0)
  have huo : u o = D := by exact_mod_cast (by simp [hu, hqo] : (u o : ℚ) = D)
  have hc (a b c d : S) (h : (a : ℝ) + b ≤ (c : ℝ) + d) : u a + u b ≤ u c + u d := by
    suffices (u a : ℚ) + u b ≤ (u c : ℚ) + u d by exact_mod_cast this
    rw [hu, hu, hu, hu, ← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hcmp a b c d h) (by positivity)
  refine ⟨D, hD, hDb, u, huz, huo, fun a => ?_, hc⟩
  have ha := hc a z o z (by simpa [hz, ho] using (hS a).2)
  simpa [huz, huo] using ha

/-! ## Postfix evaluation traces -/

-- Each comparison is between two sums of two entries. The last clause checks a variable.
private def gate {α : Type} (tag : ℕ → Bool) (cmp : Bool → α → α → α → α → Bool)
    (zero d a b z : α) : Bool :=
  let e := cmp true
  let l := cmp false
  if tag 0 then e z b d zero
  else if tag 1 then
    (e z zero d zero && l d zero a b) || (e z zero a b && l a b d zero)
  else if tag 2 then
    (e z zero zero zero && l a b d zero) || (e z d a b && l d zero a b)
  else if tag 3 then
    (e z zero d zero && l a zero b zero) || (e z a d b && l b zero a zero)
  else if tag 4 then
    (e z zero a zero && l a zero b zero) || (e z zero b zero && l b zero a zero)
  else if tag 5 then
    (e z zero a zero && l b zero a zero) || (e z zero b zero && l a zero b zero)
  else if tag 6 then e z zero zero zero
  else if tag 7 then e z zero d zero
  else l z zero d zero

private def sumTest {α : Type} [Add α] [LE α] [DecidableLE α] [DecidableEq α]
    (eq : Bool) (a b c d : α) : Bool :=
  if eq then decide (a + b = c + d) else decide (a + b ≤ c + d)

private noncomputable def realGate (c : ℕ) (a b z : ℝ) : Bool := by
  classical
  exact gate (fun k => decide (c = k)) sumTest 0 1 a b z

private def natGate (d c a b z : ℕ) : Bool :=
  gate (fun k => decide (c = k)) sumTest 0 d a b z

private theorem tokenCases (c : ℕ) :
    c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ 8 ≤ c := by
  omega

private def arity (c : ℕ) : ℕ := if c = 0 then 1 else if c < 6 then 2 else 0

private def nextTerm (c : ℕ) (s : List MVTerm) : Option MVTerm :=
  if c = 0 then s.head?.map .neg
  else if c = 6 then some .zero
  else if c = 7 then some .one
  else if 8 ≤ c then some (.var (c - 8))
  else s.head?.bind fun b => s.tail.head?.bind fun a => binary c a b

private theorem parse_cons (c : ℕ) (cs : List ℕ) (s : List MVTerm) :
    parse (c :: cs) s = (nextTerm c s).bind fun t => parse cs (t :: s.drop (arity c)) := by
  rcases tokenCases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  all_goals
    first
    | solve
      | cases s with
        | nil => rfl
        | cons b s => cases s <;> rfl
    | obtain ⟨k, rfl⟩ : ∃ k, c = k + 8 := ⟨c - 8, by omega⟩
      change parse cs (.var k :: s) = _
      have h₆ : k + 8 ≠ 6 := by omega
      have h₇ : k + 8 ≠ 7 := by omega
      have hlt : ¬ k + 8 < 6 := by omega
      simp [nextTerm, arity, h₆, h₇, hlt, h]

private theorem eval_mem_unit (σ : ℕ → ℝ) (hσ : ∀ k, σ k ∈ Set.Icc (0 : ℝ) 1) (t : MVTerm) :
    eval σ t ∈ Set.Icc (0 : ℝ) 1 := by
  induction t <;> simp only [eval, Set.mem_Icc, le_min_iff, min_le_iff, le_max_iff, max_le_iff] at *
  all_goals first | exact hσ _ | grind

private abbrev Row (α : Type) := ℕ × (List α × List α)

private def localStep {α : Type} [Zero α] (g : ℕ → α → α → α → Bool) (r : Row α) : Prop :=
  r.2.2 = r.2.2.headD 0 :: r.2.1.drop (arity r.1) ∧ arity r.1 ≤ r.2.1.length ∧
    g r.1 (r.2.1.tail.headD 0) (r.2.1.headD 0) (r.2.2.headD 0) = true

private def realStep (σ : ℕ → ℝ) (r : Row ℝ) : Prop :=
  localStep realGate r ∧ (8 ≤ r.1 → r.2.2.headD 0 = σ (r.1 - 8))

private theorem realStep_iff (σ : ℕ → ℝ) (hσ : ∀ k, σ k ∈ Set.Icc (0 : ℝ) 1)
    (c : ℕ) (s : List MVTerm) (f : List ℝ) :
    realStep σ (c, s.map (eval σ), f) ↔
    ∃ t, nextTerm c s = some t ∧ f = (t :: s.drop (arity c)).map (eval σ) := by
  classical
  rcases tokenCases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hc
  all_goals
    first
    | solve
      | rcases s with _ | ⟨b, _ | ⟨a, s⟩⟩
        all_goals simp [realStep, localStep, arity, nextTerm, binary, eval, realGate, gate, sumTest]
        all_goals grind
    | have h0 : c ≠ 0 := by omega
      have h1 : c ≠ 1 := by omega
      have h2 : c ≠ 2 := by omega
      have h3 : c ≠ 3 := by omega
      have h4 : c ≠ 4 := by omega
      have h5 : c ≠ 5 := by omega
      have h6 : c ≠ 6 := by omega
      have h7 : c ≠ 7 := by omega
      have hn : ¬ c < 6 := by omega
      have hg (a b z : ℝ) : realGate c a b z = true ↔ z ≤ 1 := by
        simp [realGate, gate, h0, h1, h2, h3, h4, h5, h6, h7, sumTest]
      simp only [realStep, localStep, arity, h0, hn, ite_false, List.drop_zero,
        Nat.zero_le, true_and, nextTerm, h6, h7, hc, ite_true, Option.some.injEq,
        exists_eq_left', List.map_cons, eval, hg, true_implies]
      constructor
      · rintro ⟨⟨hf, _⟩, h⟩
        rwa [h] at hf
      · rintro rfl
        exact ⟨⟨rfl, (hσ _).2⟩, rfl⟩

private inductive Trace {α : Type} (P : Row α → Prop) :
    List ℕ → List α → List α → List (Row α) → Prop
  | nil (s) : Trace P [] s s []
  | cons {c cs s t f rs} :
      P (c, s, t) → Trace P cs t f rs → Trace P (c :: cs) s f ((c, s, t) :: rs)

private theorem trace_iff {α : Type} {P : Row α → Prop} (f : List α) (rs : List (Row α))
    (cs : List ℕ) (s : List α) :
    Trace P cs s f rs ↔ rs.map Prod.fst = cs ∧ (∀ r ∈ rs, P r) ∧
      s :: rs.map (fun r => r.2.2) = rs.map (fun r => r.2.1) ++ [f] := by
  induction rs generalizing cs s with
  | nil =>
    constructor
    · rintro ⟨⟩
      simp
    · rintro ⟨rfl, _, h⟩
      obtain rfl : s = f := by simpa using h
      exact .nil _
  | cons r rs ih =>
    obtain ⟨c, a, b⟩ := r
    constructor
    · intro h
      cases h with
      | cons h₁ h₂ => simp_all
    · rintro ⟨rfl, hp, h⟩
      obtain ⟨rfl, h⟩ := List.cons.inj h
      exact .cons (hp _ (by simp)) ((ih _ _).mpr
        ⟨rfl, fun r h => hp r (List.mem_cons_of_mem _ h), h⟩)

private theorem Trace.rows {α : Type} {P : Row α → Prop}
    {cs : List ℕ} {s f : List α} {rs : List (Row α)} (h : Trace P cs s f rs) :
    rs.map Prod.fst = cs ∧ ∀ r ∈ rs, P r :=
  ((trace_iff f rs cs s).mp h).imp_right And.left

private theorem trace_of_parse (σ : ℕ → ℝ) (hσ : ∀ k, σ k ∈ Set.Icc (0 : ℝ) 1)
    {cs : List ℕ} {s : List MVTerm} {t : MVTerm} (h : parse cs s = some t) :
    ∃ rs, Trace (realStep σ) cs (s.map (eval σ)) [eval σ t] rs ∧
      ∀ r ∈ rs, ∀ a ∈ r.2.1 ++ r.2.2, a ∈ Set.Icc (0 : ℝ) 1 := by
  induction cs generalizing s with
  | nil =>
    have hs : s = [t] := by
      rcases s with _ | ⟨a, _ | ⟨b, s⟩⟩ <;> simp_all [parse]
    subst s
    exact ⟨[], .nil _, by simp⟩
  | cons c cs ih =>
    rw [parse_cons] at h
    obtain ⟨a, ha, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs, hr, hmem⟩ := ih ht
    have hp := (realStep_iff σ hσ c s ((a :: s.drop (arity c)).map (eval σ))).mpr
      ⟨a, ha, rfl⟩
    refine ⟨_, .cons hp hr, ?_⟩
    intro r hir b hb
    rcases List.mem_cons.mp hir with rfl | hir
    · rcases List.mem_append.mp hb with hm | hm <;>
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm <;> exact eval_mem_unit σ hσ _
    · exact hmem r hir b hb

private theorem parse_of_trace (σ : ℕ → ℝ) (hσ : ∀ k, σ k ∈ Set.Icc (0 : ℝ) 1)
    {cs : List ℕ} {s : List MVTerm} {v : ℝ} {rs : List (Row ℝ)}
    (h : Trace (realStep σ) cs (s.map (eval σ)) [v] rs) :
    ∃ t, parse cs s = some t ∧ eval σ t = v := by
  generalize hs : s.map (eval σ) = sv at h
  generalize hf : [v] = f at h
  induction h generalizing s with
  | nil a =>
    subst a
    rcases s with _ | ⟨t, _ | ⟨u, s⟩⟩ <;> simp_all [parse]
  | @cons c cs a b f rs hh _ ih =>
    subst a
    obtain ⟨t, ht, he⟩ := (realStep_iff σ hσ c s b).mp hh
    obtain ⟨u, hu, huv⟩ := ih (s := t :: s.drop (arity c)) he.symm hf
    exact ⟨u, by simp [parse_cons, ht, hu], huv⟩

/-! ## A polynomial-time verifier on decoded values -/

open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
  (polyDecodable_list polyDecodable_nat polyDecodable_prod)
open MetaMathlibExt MetaMathlibExt.BitstringEncoding

private def consistent (rs : List (Row ℕ)) : Prop :=
  ∀ a ∈ rs, ∀ b ∈ rs, 8 ≤ a.1 → a.1 = b.1 → a.2.2.headD 0 = b.2.2.headD 0

-- The equation between lists of stacks says that evaluation starts with the empty stack, that every
-- row starts with the stack that the previous row left, and that the last stack holds only the
-- scale.
private def verifier (p : List ℕ × ℕ × List (Row ℕ)) : Bool :=
  let rs := p.2.2
  decide (0 < p.2.1) && decide (rs.map (fun r => r.1) = p.1) &&
    rs.all (fun r => decide (r.2.2 = r.2.2.headD 0 :: r.2.1.drop (arity r.1)) &&
      decide (arity r.1 ≤ r.2.1.length) &&
      natGate p.2.1 r.1 ((r.2.1.drop 1).headD 0) (r.2.1.headD 0) (r.2.2.headD 0)) &&
    decide ([] :: rs.map (fun r => r.2.2) = rs.map (fun r => r.2.1) ++ [[p.2.1]]) &&
    rs.all fun a => rs.all fun b =>
      decide (a.1 < 8) || (!decide (a.1 = b.1) || decide (a.2.2.headD 0 = b.2.2.headD 0))

attribute [local fun_prop] PolyRaw.le in
private theorem polyVerifier : PolyRaw verifier := by
  unfold verifier natGate gate sumTest arity
  simp only [decide_eq_true_eq, ite_true, Bool.false_eq_true, ite_false]
  fun_prop

private theorem verifier_iff {cs : List ℕ} {d : ℕ} {rs : List (Row ℕ)} :
    verifier (cs, d, rs) = true ↔
      0 < d ∧ Trace (localStep (natGate d)) cs [] [d] rs ∧ consistent rs := by
  simp only [verifier, trace_iff, localStep, consistent, List.drop_one, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq,
    decide_eq_false_iff_not, and_assoc, ← not_le, ← imp_iff_not_or]

/-! ## Scaling the trace and bounding its encoding -/

private def mapRow {α β : Type} (f : α → β) (r : Row α) : Row β :=
  (r.1, r.2.1.map f, r.2.2.map f)

private theorem Trace.mapValues {α β : Type} {P : Row α → Prop} {Q : Row β → Prop}
    {cs : List ℕ} {a b : List α} {rs : List (Row α)} (h : Trace P cs a b rs)
    (f : α → β) (hf : ∀ r ∈ rs, P r → Q (mapRow f r)) :
    Trace Q cs (a.map f) (b.map f) (rs.map (mapRow f)) := by
  induction h with
  | nil => exact .nil _
  | cons h₁ _ ih =>
    exact .cons (hf _ (by simp) h₁) (ih fun r hr => hf r (List.mem_cons_of_mem _ hr))

private theorem Trace.stackBound {α : Type} [Zero α] {g : ℕ → α → α → α → Bool}
    {P : Row α → Prop} {cs : List ℕ} {a b : List α} {rs : List (Row α)}
    (h : Trace P cs a b rs) (hP : ∀ r, P r → localStep g r) :
    ∀ r ∈ rs, r.2.1.length ≤ a.length + cs.length ∧ r.2.2.length ≤ a.length + cs.length := by
  induction h with
  | nil => simp
  | @cons c cs a t b rs hstep _ ih =>
    obtain ⟨hz, _, _⟩ := hP _ hstep
    change t = _ :: a.drop (arity c) at hz
    have ht : t.length ≤ a.length + 1 := by
      rw [hz, List.length_cons, List.length_drop]
      omega
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp only [List.length_cons] at ht ⊢
      omega
    · obtain ⟨h₁, h₂⟩ := ih r hr
      simp only [List.length_cons] at ⊢
      omega

private theorem head_map {α β : Type} {f : α → β} {z : α} (s : List α) :
    (s.map f).headD (f z) = f (s.headD z) := by
  cases s <;> rfl

private theorem localStep_map {α β : Type} [Zero α] [Zero β] {g : ℕ → α → α → α → Bool}
    {g' : ℕ → β → β → β → Bool} {f : α → β} (h₀ : f 0 = 0) {r : Row α}
    (hr : localStep g r)
    (hf : r.2.2.headD 0 ∈ r.2.2 →
      g r.1 (r.2.1.tail.headD 0) (r.2.1.headD 0) (r.2.2.headD 0) = true →
      g' r.1 (f (r.2.1.tail.headD 0)) (f (r.2.1.headD 0)) (f (r.2.2.headD 0)) = true) :
    localStep g' (mapRow f r) := by
  obtain ⟨hz, hl, hg⟩ := hr
  have hh (s : List α) : (s.map f).headD 0 = f (s.headD 0) := h₀ ▸ head_map s
  simp only [localStep, mapRow, hh, ← List.map_tail, ← List.map_drop, ← List.map_cons, ← hz,
    List.length_map, true_and]
  exact ⟨hl, hf (by rw [hz]; simp) hg⟩

private theorem gate_transport {α β : Type} (tag : ℕ → Bool)
    (cmp : Bool → α → α → α → α → Bool) (cmp' : Bool → β → β → β → β → Bool)
    (f : α → β) (P : α → Prop) {zero d a b z : α}
    (hzero : P zero) (hd : P d) (ha : P a) (hb : P b) (hz : P z)
    (hcmp : ∀ e x y u v, P x → P y → P u → P v → cmp e x y u v = true →
      cmp' e (f x) (f y) (f u) (f v) = true)
    (h : gate tag cmp zero d a b z = true) :
    gate tag cmp' (f zero) (f d) (f a) (f b) (f z) = true := by
  unfold gate at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢
  all_goals try simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  all_goals
    first
    | exact hcmp _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption) h
    | rcases h with ⟨he, hl⟩ | ⟨he, hl⟩
      · left
        constructor <;> apply hcmp <;> assumption
      · right
        constructor <;> apply hcmp <;> assumption

private theorem headD_mem_or_zero {α : Type} [Zero α] (s : List α) :
    s.headD 0 = 0 ∨ s.headD 0 ∈ s := by
  cases s <;> simp

private theorem natGate_var {D c a b z : ℕ} (hc : 8 ≤ c) :
    natGate D c a b z = true ↔ z ≤ D := by
  unfold natGate gate sumTest
  have hh (k : ℕ) (hk : k < 8) : c ≠ k := by omega
  simp [hh 0, hh 1, hh 2, hh 3, hh 4, hh 5, hh 6, hh 7]

private noncomputable def normalize (D n : ℕ) : ℝ := (n : ℝ) / (D : ℝ)

private theorem natGate_real {D c a b z : ℕ} (hD : 0 < D) (hg : natGate D c a b z = true) :
    realGate c (normalize D a) (normalize D b) (normalize D z) = true := by
  classical
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have h₀ : normalize D 0 = 0 := by simp [normalize]
  have h₁ : normalize D D = 1 := by simp [normalize, hd.ne']
  have ht := gate_transport (fun k => decide (c = k)) sumTest sumTest
    (normalize D) (fun _ => True) trivial trivial trivial trivial trivial ?_ hg
  · simpa [realGate, h₀, h₁] using ht
  · intro e x y u v _ _ _ _ h
    cases e
    · simp only [sumTest, Bool.false_eq_true, ite_false, decide_eq_true_eq] at h ⊢
      simp only [normalize, ← add_div]
      apply (div_le_div_iff_of_pos_right hd).mpr
      exact_mod_cast h
    · simp only [sumTest, ite_true, decide_eq_true_eq] at h ⊢
      simp only [normalize, ← add_div]
      congr 1
      exact_mod_cast h

private theorem trace_feasible {cs : List ℕ} {D : ℕ} (hD : 0 < D) {rs : List (Row ℕ)}
    (ht : Trace (localStep (natGate D)) cs [] [D] rs) (hc : consistent rs) :
    LukasiewiczSatisfiabilityFeasible cs := by
  classical
  let σ (k : ℕ) : ℝ := if h : ∃ r ∈ rs, r.1 = k + 8 then
    normalize D ((Classical.choose h).2.2.headD 0) else 0
  have hrow {r : Row ℕ} (hr : r ∈ rs) (h₈ : 8 ≤ r.1) :
      σ (r.1 - 8) = normalize D (r.2.2.headD 0) := by
    have htag : r.1 - 8 + 8 = r.1 := by omega
    have he : ∃ a ∈ rs, a.1 = r.1 - 8 + 8 := ⟨r, hr, htag.symm⟩
    have ha := Classical.choose_spec he
    dsimp only [σ]
    rw [dite_eq_left he]
    congr 1
    exact (hc r hr _ ha.1 h₈ (ha.2.trans htag).symm).symm
  have hσ k : σ k ∈ Set.Icc (0 : ℝ) 1 := by
    unfold σ
    split_ifs with h
    · obtain ⟨hr, hk⟩ := Classical.choose_spec h
      obtain ⟨_, _, hg⟩ := ht.rows.2 _ hr
      have h₈ : 8 ≤ (Classical.choose h).1 := by omega
      have hzD := (natGate_var h₈).mp hg
      simp only [Set.mem_Icc, normalize]
      have hd : (0 : ℝ) < D := by exact_mod_cast hD
      exact ⟨by positivity, (div_le_one hd).mpr (by exact_mod_cast hzD)⟩
    · simp
  have hzero : normalize D 0 = 0 := by simp [normalize]
  have hone : normalize D D = 1 := by simp [normalize, hD.ne']
  have hm := ht.mapValues (Q := realStep σ) (normalize D) fun r hr hg => by
    refine ⟨localStep_map hzero hg (fun _ h => natGate_real hD h), ?_⟩
    intro h₈
    simpa only [mapRow, ← hzero, head_map] using (hrow hr h₈).symm
  have hr : Trace (realStep σ) cs [] [1] (rs.map (mapRow (normalize D))) := by
    simpa only [List.map_nil, List.map_cons, hone] using hm
  obtain ⟨t, hparse, heval⟩ := parse_of_trace σ hσ (s := []) hr
  exact ⟨t, hparse, σ, hσ, heval⟩

private def values (rs : List (Row ℝ)) : List ℝ :=
  rs.flatMap fun r => r.2.1 ++ r.2.2

private theorem mem_values {rs : List (Row ℝ)} {r : Row ℝ} {a : ℝ} (hr : r ∈ rs)
    (ha : a ∈ r.2.1 ++ r.2.2) : a ∈ values rs :=
  List.mem_flatMap.mpr ⟨r, hr, ha⟩

private theorem values_length (rs : List (Row ℝ)) (n : ℕ)
    (h : ∀ r ∈ rs, r.2.1.length ≤ n ∧ r.2.2.length ≤ n) :
    (values rs).length ≤ rs.length * (2 * n) := by
  induction rs with
  | nil => simp [values]
  | cons r rs ih =>
    have hhead := h r (by simp)
    have htail := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp only [values, List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
      one_mul] at htail ⊢
    omega

private def denominatorBound {R : Type*} [Semiring R] (n : R) : R :=
  let values := 2 * n * n + 2
  let bitsPerValue := (values + 2 * values ^ 4 + 7) ^ 2
  values * bitsPerValue + 1

private theorem trace_scaled {cs : List ℕ} {n : ℕ} (hn : cs.length ≤ n)
    {σ : ℕ → ℝ} {rs : List (Row ℝ)} (ht : Trace (realStep σ) cs [] [1] rs)
    (hmem : ∀ r ∈ rs, ∀ a ∈ r.2.1 ++ r.2.2, a ∈ Set.Icc (0 : ℝ) 1) :
    ∃ D : ℕ, 0 < D ∧ D.size ≤ denominatorBound n ∧ ∃ ws : List (Row ℕ),
      Trace (localStep (natGate D)) cs [] [D] ws ∧ consistent ws ∧
      ∀ r ∈ ws, r.2.1.length ≤ n ∧ r.2.2.length ≤ n ∧
        ∀ a ∈ r.2.1 ++ r.2.2, a ≤ D := by
  classical
  let L := 0 :: 1 :: values rs
  let S := L.toFinset
  have h₀ : (0 : ℝ) ∈ S := by simp [S, L]
  have h₁ : (1 : ℝ) ∈ S := by simp [S, L]
  have hS (a : S) : (a : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    have ha := a.property
    simp only [S, L, List.mem_toFinset, List.mem_cons] at ha
    rcases ha with ha | ha | ha
    · simp [ha]
    · simp [ha]
    · obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp ha
      exact hmem r hr a h
  obtain ⟨D, hD, hDb, u, hu₀, hu₁, hule, hu⟩ :=
    scaleComparisons S ⟨0, h₀⟩ ⟨1, h₁⟩ rfl rfl hS
  let f (a : ℝ) : ℕ := if h : a ∈ S then u ⟨a, h⟩ else 0
  have hf₀ : f 0 = 0 := by simp [f, h₀, hu₀]
  have hf₁ : f 1 = D := by simp [f, h₁, hu₁]
  have hfD (a) : f a ≤ D := by
    unfold f
    split <;> simp_all
  have hsm (e : Bool) (a b c d : ℝ) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
      (h : sumTest e a b c d = true) : sumTest e (f a) (f b) (f c) (f d) = true := by
    have hup (h : a + b ≤ c + d) : f a + f b ≤ f c + f d := by
      simpa only [f, dite_eq_left ha, dite_eq_left hb, dite_eq_left hc, dite_eq_left hd] using
        hu ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ h
    cases e
    · simpa [sumTest] using hup (by simpa [sumTest] using h)
    · simp only [sumTest, ite_true, decide_eq_true_eq] at h ⊢
      apply le_antisymm (hup h.le)
      simpa only [f, dite_eq_left ha, dite_eq_left hb, dite_eq_left hc, dite_eq_left hd] using
        hu ⟨c, hc⟩ ⟨d, hd⟩ ⟨a, ha⟩ ⟨b, hb⟩ h.ge
  have hstack (r : Row ℝ) (hr : r ∈ rs) :
      r.2.1.length ≤ cs.length ∧ r.2.2.length ≤ cs.length := by
    simpa using ht.stackBound (fun _ h => h.1) r hr
  have hlen : rs.length = cs.length := by simpa using congrArg List.length ht.rows.1
  have hcard : S.card ≤ 2 * n * n + 2 := by
    have hL := values_length rs n fun r hr => by
      obtain ⟨ha, hb⟩ := hstack r hr
      simpa using ⟨ha.trans hn, hb.trans hn⟩
    calc S.card ≤ L.length := List.toFinset_card_le _
      _ = (values rs).length + 2 := rfl
      _ ≤ 2 * n * n + 2 := by
        rw [hlen] at hL
        have hh := Nat.mul_le_mul_right (2 * n) hn
        simpa only [Nat.mul_left_comm n 2 n, Nat.mul_assoc] using
          Nat.add_le_add_right (hL.trans hh) 2
  have hDb' : D.size ≤ denominatorBound n := by
    apply hDb.trans
    dsimp only [denominatorBound]
    have hp := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hcard 4)
    have hs := Nat.add_le_add_right (Nat.add_le_add hcard hp) 7
    exact Nat.add_le_add_right (Nat.mul_le_mul hcard (Nat.pow_le_pow_left hs 2)) 1
  have hma : Trace (localStep (natGate D)) cs [] [D] (rs.map (mapRow f)) := by
    have hm := ht.mapValues (Q := localStep (natGate D)) f fun r hr hp => by
      apply localStep_map hf₀ hp.1
      intro hz hg
      have has {a : ℝ} (ha : a ∈ r.2.1 ++ r.2.2) : a ∈ S := by
        simp [S, L, mem_values hr ha]
      have hh (s : List ℝ) (hs : ∀ a ∈ s, a ∈ r.2.1) : s.headD 0 ∈ S := by
        rcases headD_mem_or_zero s with he | he
        · rw [he]
          exact h₀
        · exact has (List.mem_append_left _ (hs _ he))
      have hc := gate_transport (fun k => decide (r.1 = k)) sumTest sumTest f (· ∈ S)
        h₀ h₁ (hh _ (fun _ => List.mem_of_mem_tail)) (hh _ fun _ h => h)
        (has (List.mem_append_right _ hz)) hsm hg
      simpa [hf₀, hf₁, natGate] using hc
    simpa [hf₁] using hm
  refine ⟨D, hD, hDb', _, hma, ?_, ?_⟩
  · intro a ha b hb h₈ hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    change 8 ≤ r.1 at h₈
    change r.1 = s.1 at hc
    have hv := (ht.rows.2 r hr).2 h₈
    have hw := (ht.rows.2 s hs).2 (by omega : 8 ≤ s.1)
    rw [hc] at hv
    simp only [mapRow, ← hf₀, head_map, hv, hw]
  · intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hs, ht⟩ := hstack r hr
    refine ⟨by simpa [mapRow] using hs.trans hn, by simpa [mapRow] using ht.trans hn, ?_⟩
    intro b hb
    simp only [mapRow, List.mem_append, List.mem_map] at hb
    rcases hb with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩ <;> exact hfD _

private def rowBound {R : Type*} [Semiring R] (n : R) : R :=
  6 * n + 2 + 3 * n * (2 * denominatorBound n + 1)

private def certificateBound {R : Type*} [Semiring R] (n : R) : R :=
  2 * denominatorBound n + 1 + n * (2 * rowBound n + 1)

private theorem certificateLength {cs : List ℕ} {D : ℕ} {ws : List (Row ℕ)}
    (ht : Trace (localStep (natGate D)) cs [] [D] ws)
    (hD : D.size ≤ denominatorBound (bitEncode cs).length)
    (hb : ∀ r ∈ ws, r.2.1.length ≤ (bitEncode cs).length ∧ r.2.2.length ≤ (bitEncode cs).length ∧
      ∀ a ∈ r.2.1 ++ r.2.2, a ≤ D) :
    (bitEncode (D, ws)).length ≤ (certificateBound Polynomial.X).eval (bitEncode cs).length := by
  have hlist (s : List ℕ) (hl : s.length ≤ (bitEncode cs).length) (hs : ∀ a ∈ s, a ≤ D) :
      (bitEncode s).length ≤
        (bitEncode cs).length * (2 * denominatorBound (bitEncode cs).length + 1) :=
    (PolyRaw.length_encode_list_le s _ fun a ha => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size (hs a ha)).trans hD).trans (Nat.mul_le_mul_right _ hl)
  have hrow (r : Row ℕ) (hr : r ∈ ws) :
      (bitEncode r).length ≤ rowBound (bitEncode cs).length := by
    have hc := PolyRaw.length_encode_mem_le (ht.rows.1 ▸ List.mem_map_of_mem hr : r.1 ∈ cs)
    obtain ⟨hs, ht, hst⟩ := hb r hr
    have h₁ := hlist _ hs fun a ha => hst a (List.mem_append_left _ ha)
    have h₂ := hlist _ ht fun a ha => hst a (List.mem_append_right _ ha)
    simp only [PolyRaw.length_encode_prod, rowBound, Nat.mul_assoc]
    omega
  have hl : ws.length ≤ (bitEncode cs).length := by
    simpa [← ht.rows.1] using PolyRaw.length_le_encode_list cs
  have hw := (PolyRaw.length_encode_list_le ws _ hrow).trans (Nat.mul_le_mul_right _ hl)
  rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  have hsum := Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hD) 1) hw
  simpa [certificateBound, rowBound, denominatorBound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_pow] using hsum

/-- **ŁUKASIEWICZ LOGIC SATISFIABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem lukasiewiczSatisfiability_mem_NP :
    lukasiewiczSatisfiabilityDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (polyCanonical_list hn) (polyDecodable_list dn)
    (polyCanonical_prod hn (polyCanonical_list (polyCanonical_prod hn
      (polyCanonical_prod (polyCanonical_list hn) (polyCanonical_list hn)))))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn
      (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn)))))
    (P := LukasiewiczSatisfiabilityFeasible) (fun x => ?_) polyVerifier
    (fun cs ⟨D, ws⟩ h => ?_) (certificateBound Polynomial.X) fun cs h => ?_
  · have hw (cs : List ℕ) (h : LukasiewiczSatisfiabilityFeasible cs) : WellFormed cs := by
      obtain ⟨φ, hp, _⟩ := h
      simp [WellFormed, hp]
    unfold lukasiewiczSatisfiabilityDec
    cases bitDecode (α := List ℕ) x with
    | none => simp
    | some cs => simpa using hw cs
  · obtain ⟨hD, ht, hag⟩ := verifier_iff.mp h
    exact trace_feasible hD ht hag
  · obtain ⟨t, hp, σ, hσ, hv⟩ := h
    obtain ⟨rs, ht, hmem⟩ := trace_of_parse σ hσ hp
    have ht' : Trace (realStep σ) cs [] [1] rs := by simpa [hv] using ht
    obtain ⟨D, hD, hDb, ws, hw, hag, hb⟩ :=
      trace_scaled (PolyRaw.length_le_encode_list cs) ht' hmem
    exact ⟨(D, ws), verifier_iff.mpr ⟨hD, hw, hag⟩, certificateLength hw hDb hb⟩

end MetaMathlibExt.Complexity.NPComplete.LukasiewiczSatisfiability
