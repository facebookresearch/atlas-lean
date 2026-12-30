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
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Łukasiewicz logic satisfiability belongs to NP

The certificate records the stack of scaled integer values at each postfix evaluation step.
A short certificate exists because a finite set of real values in the unit interval can be
replaced by small fractions with a common denominator, preserving the needed sum comparisons.

The verifier checks the stack transitions, the value at the end of evaluation, and agreement
between occurrences of each variable. It uses binary addition and comparisons on framed lists.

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
  ∃ z, r.2.2 = z :: r.2.1.drop (arity r.1) ∧ arity r.1 ≤ r.2.1.length ∧
    g r.1 (r.2.1.tail.headD 0) (r.2.1.headD 0) z = true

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
      · rintro ⟨⟨z, rfl, _⟩, h⟩
        rw [List.headD_cons] at h
        simp only [h]
      · rintro rfl
        exact ⟨⟨_, rfl, (hσ _).2⟩, rfl⟩

private inductive Trace {α : Type} (P : Row α → Prop) :
    List ℕ → List α → List α → List (Row α) → Prop
  | nil (s) : Trace P [] s s []
  | cons {c cs s t f rs} :
      P (c, s, t) → Trace P cs t f rs → Trace P (c :: cs) s f ((c, s, t) :: rs)

private theorem Trace.rows {α : Type} {P : Row α → Prop}
    {cs : List ℕ} {s f : List α} {rs : List (Row α)} (h : Trace P cs s f rs) :
    rs.map Prod.fst = cs ∧ ∀ r ∈ rs, P r := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    exact ⟨by simp only [List.map_cons, ih.1], List.forall_mem_cons.mpr ⟨hr, ih.2⟩⟩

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

/-! ## A polynomial-time verifier on bitstrings -/

open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (polyAppend polyDelimit polyBlocks unframeBits unframeBits_encode)
open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private def rawSumTest (eq : Bool) (a b c d : List Bool) : Bool :=
  sumTest eq (decodeNat a) (decodeNat b) (decodeNat c) (decodeNat d)

private theorem polyLe {a b : List Bool → List Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => decide (decodeNat (a s) ≤ decodeNat (b s))) := by
  convert polyNotB (polyNatLt hb ha) using 2 with s
  rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt]

private theorem polySumTest (eq : Bool) {a b c d : List Bool → List Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime fun s => rawSumTest eq (a s) (b s) (c s) (d s) := by
  have h₁ := polyEncodeAdd ha hb
  have h₂ := polyEncodeAdd hc hd
  cases eq
  · simpa [rawSumTest, sumTest, decode_encodeNat] using polyLe h₁ h₂
  · simpa [rawSumTest, sumTest, decode_encodeNat] using polyNatEq h₁ h₂

private def rawGate (d c a b z : List Bool) : Bool :=
  gate (fun k => decide (decodeNat c = k)) rawSumTest [] d a b z

private theorem rawGate_eq (d c a b z : List Bool) :
    rawGate d c a b z = natGate (decodeNat d) (decodeNat c) (decodeNat a) (decodeNat b)
      (decodeNat z) := by
  unfold rawGate natGate gate
  dsimp only
  split_ifs <;> rfl

private theorem polyGate {d c a b z : List Bool → List Bool}
    (hd : IsPolyTime d) (hc : IsPolyTime c)
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hz : IsPolyTime z) :
    IsPolyTime fun s => rawGate (d s) (c s) (a s) (b s) (z s) := by
  unfold rawGate gate
  dsimp only
  have hzero := polyConst []
  repeat' first | apply polyIteB | apply combine Bool.and | apply combine Bool.or
  all_goals
    first
    | apply polySumTest <;> assumption
    | simpa [decode_encodeNat] using polyNatEq hc (polyConst (encodeNat _))

private theorem polySameStack {a b : List Bool → List Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => all2 (fun _ p q => decide (decodeNat p = decodeNat q)) [] (a s) (b s)) :=
  polyAll2 (polyNatEq (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)) (polyConst []) ha hb

private def sameStack (a b : List Bool) : Bool :=
  all2 (fun _ p q => decide (decodeNat p = decodeNat q)) [] a b

private def before (r : List Bool) : List Bool := firstFrame (afterFrame r)
private def after (r : List Bool) : List Bool := afterFrame (afterFrame r)

private theorem polyBefore : IsPolyTime before := polyAfterFrame.comp polyFirstFrame
private theorem polyAfter : IsPolyTime after := polyAfterFrame.comp polyAfterFrame

private def checkStep (d c r : List Bool) : Bool :=
  let s := before r
  let t := after r
  let z := firstFrame t
  let b := firstFrame s
  let a := firstFrame (afterFrame s)
  let code := decodeNat c
  decide (code = decodeNat (firstFrame r)) && !t.isEmpty && rawGate d c a b z &&
    (if code = 0 then !s.isEmpty && sameStack (afterFrame s) (afterFrame t)
     else if code < 6 then !(afterFrame s).isEmpty && sameStack (afterFrame (afterFrame s))
        (afterFrame t)
     else sameStack s (afterFrame t))

private theorem polyPropIte {P : List Bool → Prop} [DecidablePred P]
    {f g : List Bool → Bool} (hP : IsPolyTime fun s => decide (P s)) (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun s => if P s then f s else g s := by
  simpa only [decide_eq_true_eq] using polyIteB hP hf hg

private theorem polyCheckStep :
    IsPolyTime (fun s => checkStep (firstFrame s) (firstFrame (afterFrame s)) (afterFrame
      (afterFrame s))) := by
  let r := afterFrame ∘ afterFrame
  have hr : IsPolyTime r := polyAfterFrame.comp polyAfterFrame
  have hd := polyFirstFrame
  have hc := polyAfterFrame.comp polyFirstFrame
  have hs := hr.comp polyBefore
  have ht := hr.comp polyAfter
  have hs' := hs.comp polyAfterFrame
  have ht' := ht.comp polyAfterFrame
  change IsPolyTime fun s => checkStep (firstFrame s) (firstFrame (afterFrame s)) (r s)
  unfold checkStep
  dsimp only
  refine combine Bool.and (combine Bool.and (combine Bool.and ?_ ?_) ?_) ?_
  · exact polyNatEq hc (hr.comp polyFirstFrame)
  · exact polyNotB (ht.comp polyIsEmpty)
  · exact polyGate hd hc (hs'.comp polyFirstFrame) (hs.comp polyFirstFrame)
      (ht.comp polyFirstFrame)
  · refine polyPropIte ?_ (combine Bool.and (polyNotB (hs.comp polyIsEmpty))
      (polySameStack hs' ht')) (polyPropIte ?_ (combine Bool.and (polyNotB (hs'.comp polyIsEmpty))
        (polySameStack (hs'.comp polyAfterFrame) ht')) (polySameStack hs ht'))
    · simpa [decode_encodeNat] using polyNatEq hc (polyConst (encodeNat 0))
    · simpa [decode_encodeNat] using polyNatLt hc (polyConst (encodeNat 6))

private def link (_ : List Bool) (a b : List Bool) : Bool := sameStack (after a) (before b)

private theorem polyLink :
    IsPolyTime (fun s => link (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) :=
  polySameStack ((polyAfterFrame.comp polyFirstFrame).comp polyAfter)
    ((polyAfterFrame.comp polyAfterFrame).comp polyBefore)

private def agree (a b : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) < 8) ||
    !decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
    decide (decodeNat (firstFrame (after a)) = decodeNat (firstFrame (after b)))

private theorem polyAgree : IsPolyTime (fun s => agree (firstFrame s) (afterFrame s)) := by
  have ha := polyFirstFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyFirstFrame
  have htag := polyNatLt ha (polyConst (encodeNat 8))
  refine combine Bool.or (combine Bool.or ?_ (polyNotB (polyNatEq ha hb))) ?_
  · simpa [Function.comp_def, decode_encodeNat] using htag
  · exact polyNatEq ((polyFirstFrame.comp polyAfter).comp polyFirstFrame)
      ((polyAfterFrame.comp polyAfter).comp polyFirstFrame)

private def rawEnd (d : List Bool) : List Bool := delimit [] ++ delimit (delimit d)

private theorem polyRawEnd {d : List Bool → List Bool} (hd : IsPolyTime d) :
    IsPolyTime (fun s => rawEnd (d s)) :=
  polyAppend (polyConst (delimit [])) ((hd.comp polyDelimit).comp polyDelimit)

private def validTrace (x d rs : List Bool) : Bool :=
  decide (0 < decodeNat d) && !rs.isEmpty && (before (firstFrame rs)).isEmpty &&
    all2 checkStep d x rs &&
    all2 link [] rs (afterFrame rs ++ delimit (rawEnd d)) &&
    allF (fun as a => allF agree a as) rs rs

private def check (x w : List Bool) : Bool :=
  (bitDecode (α := List ℕ) x).isSome && (bitDecode (α := ℕ × List (Row ℕ)) w).isSome &&
    validTrace x (firstFrame w) (afterFrame w)

private theorem polyCheck : IsPolyTime (fun s => check (firstFrame s) (afterFrame s)) := by
  have hx := polyFirstFrame
  have hw := polyAfterFrame
  have hd := hw.comp polyFirstFrame
  have hr := hw.comp polyAfterFrame
  have hα := polyDecodable_nat
  have hc := polyDecodable_prod hα
    (polyDecodable_list (polyDecodable_prod hα (polyDecodable_prod
      (polyDecodable_list hα) (polyDecodable_list hα))))
  unfold check validTrace
  repeat' apply combine Bool.and
  · exact polyDecodable_list hα _ hx
  · exact hc _ hw
  · simpa [decode_encodeNat] using polyNatLt (polyConst (encodeNat 0)) hd
  · exact polyNotB (hr.comp polyIsEmpty)
  · exact ((hr.comp polyFirstFrame).comp polyBefore).comp polyIsEmpty
  · exact polyAll2 polyCheckStep hd hx hr
  · exact polyAll2 polyLink (polyConst []) hr
      (polyAppend (hr.comp polyAfterFrame) ((polyRawEnd hd).comp polyDelimit))
  · exact polyAllF (P := fun as a => allF agree a as)
      (polyAllF polyAgree polyAfterFrame polyFirstFrame) hr hr

private def verifier (p : List Bool × List Bool) : Bool := check p.1 p.2

private theorem verifier_poly : IsPolyTime verifier := by
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hp := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine polyFromRaw (hp.comp polyCheck) fun ⟨a, b⟩ => ?_
  change check (firstFrame (delimit (unframeBits (firstFrame (delimit (bitEncode a) ++
    bitEncode b))) ++ unframeBits (afterFrame (delimit (bitEncode a) ++ bitEncode b))))
    (afterFrame (delimit (unframeBits (firstFrame (delimit (bitEncode a) ++
      bitEncode b))) ++ unframeBits (afterFrame (delimit (bitEncode a) ++ bitEncode b)))) = _
  simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verifier]

/-! ## Correctness of the verifier -/

private theorem decodedFrames {α : Type} [BitstringEncoding α] {s : List Bool} {xs : List α}
    (h : bitDecode s = some xs) :
    ∃ ps : List (List Bool), s = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p x => bitDecode p = some x) ps xs := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = _ at h
  obtain ⟨ps, hp, hxs⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hp, List.mapM_eq_some_iff_forall₂.mp hxs⟩

private theorem decodedListEmpty {α : Type} [BitstringEncoding α] {s : List Bool} {xs : List α}
    (h : bitDecode s = some xs) : s.isEmpty = xs.isEmpty := by
  obtain ⟨ps, rfl, hp⟩ := decodedFrames h
  cases hp with
  | nil => rfl
  | cons _ _ =>
    simp only [List.map_cons, List.flatten_cons, List.isEmpty_cons]
    apply Bool.eq_false_iff.mpr
    intro h
    have hl := congrArg List.length (List.isEmpty_iff.mp h)
    simp only [List.length_append, length_delimit, List.length_nil] at hl
    omega

private theorem decodedListHead {s : List Bool} {xs : List ℕ}
    (h : bitDecode s = some xs) : decodeNat (firstFrame s) = xs.headD 0 := by
  obtain ⟨ps, rfl, hp⟩ := decodedFrames h
  cases hp with
  | nil => rfl
  | @cons p a ps xs hpa _ =>
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, List.headD_cons]
    exact Option.some.inj hpa

private theorem decodedListTail {α : Type} [BitstringEncoding α] {s : List Bool} {xs : List α}
    (h : bitDecode s = some xs) : bitDecode (afterFrame s) = some xs.tail := by
  obtain ⟨ps, rfl, hp⟩ := decodedFrames h
  cases hp with
  | nil => rfl
  | cons _ ht =>
    simp only [List.map_cons, List.flatten_cons, afterFrame_delimit, List.tail_cons]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit]
    exact List.mapM_eq_some_iff_forall₂.mpr ht

private theorem decodedListAppend {α : Type} [BitstringEncoding α] {s t : List Bool}
    {xs ys : List α} (hs : bitDecode s = some xs) (ht : bitDecode t = some ys) :
    bitDecode (s ++ t) = some (xs ++ ys) := by
  obtain ⟨ps, rfl, hp⟩ := decodedFrames hs
  clear hs
  induction hp with
  | nil => exact ht
  | cons ha _ ih =>
    simp [List.append_assoc, decode_list_delimit, ha, ih]

private theorem sameStack_eq {a b : List Bool} {s t : List ℕ}
    (ha : bitDecode a = some s) (hb : bitDecode b = some t) :
    sameStack a b = decide (s = t) := by
  rw [sameStack, all2_decode (Q := fun x y : ℕ => decide (x = y)) ha hb]
  · clear ha hb a b
    induction s generalizing t <;> cases t <;>
      simp_all [Bool.and_left_comm]
  · intro p q a b ha hb
    rw [Option.some.inj ha, Option.some.inj hb]

private theorem rowFields {w : List Bool} {r : Row ℕ} (hw : bitDecode w = some r) :
    decodeNat (firstFrame w) = r.1 ∧ bitDecode (before w) = some r.2.1 ∧
      bitDecode (after w) = some r.2.2 := by
  obtain ⟨c, s, t⟩ := r
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hw
  exact ⟨Option.some.inj h₁, decode_pair_fields h₂⟩

private theorem checkShape (k : ℕ) (s t : List ℕ) :
    (!t.isEmpty && (if k = 0 then !s.isEmpty && decide (s.tail = t.tail)
      else if k < 6 then !s.tail.isEmpty && decide (s.tail.tail = t.tail)
      else decide (s = t.tail))) = true ↔
      ∃ z, t = z :: s.drop (arity k) ∧ arity k ≤ s.length := by
  cases t with
  | nil => simp
  | cons z t =>
    by_cases h₀ : k = 0
    · cases s <;> simp [arity, h₀, eq_comm]
    · by_cases h₁ : k < 6
      · rcases s with _ | ⟨a, _ | ⟨b, s⟩⟩ <;> simp [arity, h₀, h₁, eq_comm]
      · simp only [h₀, h₁, ite_false, List.isEmpty_cons, Bool.not_false, Bool.true_and,
          List.tail_cons, arity, List.drop_zero, Nat.zero_le, and_true,
          List.cons.injEq, exists_eq_left']
        exact ⟨fun h => (of_decide_eq_true h).symm, fun h => decide_eq_true h.symm⟩

private theorem checkStep_iff {d c w : List Bool} {k : ℕ} {r : Row ℕ}
    (hc : bitDecode c = some k) (hw : bitDecode w = some r) :
    checkStep d c w = true ↔ r.1 = k ∧ localStep (natGate (decodeNat d)) r := by
  obtain ⟨j, s, t⟩ := r
  obtain ⟨hj, hs, ht⟩ := rowFields hw
  have hk : decodeNat c = k := Option.some.inj hc
  have hs' := decodedListTail hs
  have ht' := decodedListTail ht
  have hstack₀ := sameStack_eq hs ht'
  have hstack₁ := sameStack_eq hs' ht'
  have hstack₂ := sameStack_eq (decodedListTail hs') ht'
  simp only [checkStep, rawGate_eq, hk, hj, decodedListEmpty hs, decodedListEmpty ht,
    decodedListEmpty hs', decodedListHead hs, decodedListHead hs', decodedListHead ht,
    hstack₀, hstack₁, hstack₂, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h, hne⟩, hg⟩, ht⟩
    subst j
    obtain ⟨z, rfl, hp⟩ := (checkShape k s t).mp (Bool.and_eq_true_iff.mpr ⟨hne, ht⟩)
    exact ⟨rfl, z, rfl, hp, hg⟩
  · rintro ⟨h, z, hz, hp, hg⟩
    subst j
    have hh := Bool.and_eq_true_iff.mp ((checkShape k s t).mpr ⟨z, hz, hp⟩)
    change t = z :: s.drop (arity k) at hz
    subst t
    exact ⟨⟨⟨rfl, hh.1⟩, hg⟩, hh.2⟩

private def consistent (rs : List (Row ℕ)) : Prop :=
  ∀ a ∈ rs, ∀ b ∈ rs, 8 ≤ a.1 → a.1 = b.1 → a.2.2.headD 0 = b.2.2.headD 0

private def linked {α : Type} (f : List α) : List (Row α) → Prop
  | [] => True
  | r :: rs => r.2.2 = (rs.head?.map fun r => r.2.1).getD f ∧ linked f rs

private theorem trace_iff {α : Type} {P : Row α → Prop}
    (f : List α) (rs : List (Row α)) (cs : List ℕ) (s : List α) :
    Trace P cs s f rs ↔ rs.map Prod.fst = cs ∧ (∀ r ∈ rs, P r) ∧
      (rs.head?.map fun r => r.2.1).getD f = s ∧ linked f rs := by
  induction rs generalizing cs s with
  | nil =>
    constructor
    · intro h
      cases h
      simp [linked]
    · rintro ⟨rfl, _, rfl, _⟩
      exact .nil _
  | cons r rs ih =>
    obtain ⟨c, a, b⟩ := r
    constructor
    · intro h
      cases h with
      | cons h₁ h₂ =>
        have hh := (ih _ _).mp h₂
        simp_all [linked, eq_comm]
    · rintro ⟨rfl, hp, hx, hb, hr⟩
      change a = s at hx
      subst s
      exact .cons (hp _ (by simp)) ((ih _ _).mpr
        ⟨rfl, fun r h => hp r (List.mem_cons_of_mem _ h), hb.symm, hr⟩)

private def endRow (d : ℕ) : Row ℕ := (0, [d], [])

private theorem decodePair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : α} {b : β} {p q : List Bool} (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    bitDecode (delimit p ++ q) = some (a, b) := by
  change (match undelimit (delimit p ++ q) with
    | none => none
    | some (p, q) =>
      match bitDecode (α := α) p, bitDecode (α := β) q with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  simp only [undelimit_delimit, hp, hq]

private theorem decodeSingle {α : Type} [BitstringEncoding α] {p : List Bool} {a : α}
    (hp : bitDecode p = some a) : bitDecode (delimit p) = some [a] := by
  have hh := decode_list_delimit (α := α) p []
  rw [hp, List.append_nil] at hh
  exact hh

private theorem rawEnd_decode (d : List Bool) :
    bitDecode (rawEnd d) = some (endRow (decodeNat d)) := by
  have hd : bitDecode (α := ℕ) d = some (decodeNat d) := rfl
  apply decodePair (by rfl : bitDecode [] = some (0 : ℕ))
  rw [← List.append_nil (delimit (delimit d))]
  exact decodePair (decodeSingle hd) (by rfl : bitDecode [] = some ([] : List ℕ))

private theorem allLinks_iff (d : ℕ) (r : Row ℕ) (rs : List (Row ℕ)) :
    (((r :: rs).zip (rs ++ [endRow d])).all fun p => decide (p.1.2.2 = p.2.2.1)) = true ↔
      linked [d] (r :: rs) := by
  induction rs generalizing r with
  | nil => simp [linked, endRow]
  | cons a rs ih => simp [linked, ih]

private theorem agree_eq {a b : List Bool} {r s : Row ℕ}
    (ha : bitDecode a = some r) (hb : bitDecode b = some s) :
    agree a b = decide (8 ≤ r.1 → r.1 = s.1 → r.2.2.headD 0 = s.2.2.headD 0) := by
  obtain ⟨hr, _, ht⟩ := rowFields ha
  obtain ⟨hs, _, hu⟩ := rowFields hb
  rw [Bool.eq_iff_iff]
  simp only [agree, hr, hs, decodedListHead ht, decodedListHead hu, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, ← Nat.not_le]
  tauto

private theorem check_iff {x w : List Bool} {cs : List ℕ} {d : ℕ} {rs : List (Row ℕ)}
    (hx : bitDecode x = some cs) (hw : bitDecode w = some (d, rs)) :
    check x w = true ↔ 0 < d ∧ Trace (localStep (natGate d)) cs [] [d] rs ∧ consistent rs := by
  classical
  obtain ⟨hd', hrs⟩ := decode_pair_fields hw
  have hd : decodeNat (firstFrame w) = d := Option.some.inj hd'
  have hf := decodedListEmpty hrs
  unfold check validTrace
  rw [hx, hw, hd, hf]
  cases rs with
  | nil =>
    simp [trace_iff, linked]
  | cons r rs =>
    obtain ⟨ps, he, hp⟩ := decodedFrames hrs
    cases hp with
    | @cons p _ ps _ hpr _ =>
      have h₀ : bitDecode (firstFrame (afterFrame w)) = some r := by
        simpa [he] using hpr
      have hinit := decodedListEmpty (rowFields h₀).2.1
      rw [hinit]
      have hfull : bitDecode (afterFrame (afterFrame w) ++ delimit (rawEnd (firstFrame w))) =
          some (rs ++ [endRow d]) := by
        apply decodedListAppend (decodedListTail hrs)
        have ht := rawEnd_decode (firstFrame w)
        rw [hd] at ht
        exact decodeSingle ht
      have hs := all2_decode (P := checkStep)
        (Q := fun k r => decide (r.1 = k ∧ localStep (natGate d) r)) (c := firstFrame w) hx hrs
        (fun a b k r ha hb => by
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          simpa only [hd] using checkStep_iff (d := firstFrame w) ha hb)
      have hl := all2_decode (P := link)
        (Q := fun a b => decide (a.2.2 = b.2.1)) (c := []) hrs hfull
        (fun _ _ _ _ ha hb => sameStack_eq (rowFields ha).2.2 (rowFields hb).2.1)
      have ha := allF_decode (P := fun as a => allF agree a as)
        (Q := fun a => (r :: rs).all fun b =>
          decide (8 ≤ a.1 → a.1 = b.1 → a.2.2.headD 0 = b.2.2.headD 0))
        (c := afterFrame w) hrs (fun a _ ha => allF_decode hrs (fun _ _ hb => agree_eq ha hb))
      rw [hs, hl, ha]
      have ht (ls : List (Row ℕ)) (ks : List ℕ) :
          (ks.length = ls.length ∧
            ∀ p ∈ ks.zip ls, p.2.1 = p.1 ∧ localStep (natGate d) p.2) ↔
          ls.map Prod.fst = ks ∧ ∀ r ∈ ls, localStep (natGate d) r := by
        induction ls generalizing ks with
        | nil => cases ks <;> simp
        | cons a ls ih =>
          cases ks with
          | nil => simp
          | cons k ks =>
            simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
              List.forall_mem_cons, List.map_cons, List.cons.injEq]
            have hh := ih ks
            tauto
      have hlen : (r :: rs).length = (rs ++ [endRow d]).length := by simp
      simp only [hlen, decide_true, Bool.true_and] at hl
      have hlink := allLinks_iff d r rs
      rw [List.all_eq_true] at hlink
      simp only [decide_eq_true_eq] at hlink
      simp only [Option.isSome_some, List.isEmpty_cons, Bool.not_false, Bool.true_and,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true,
        trace_iff, List.head?_cons, Option.map_some, Option.getD_some, consistent]
      have hsteps := ht (r :: rs) cs
      tauto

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
    obtain ⟨z, hz, _, _⟩ := hP _ hstep
    change t = z :: a.drop (arity c) at hz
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
    (hf : ∀ z, z ∈ r.2.2 → g r.1 (r.2.1.tail.headD 0) (r.2.1.headD 0) z = true →
      g' r.1 (f (r.2.1.tail.headD 0)) (f (r.2.1.headD 0)) (f z) = true) :
    localStep g' (mapRow f r) := by
  obtain ⟨z, hz, hl, hg⟩ := hr
  refine ⟨f z, ?_, by simpa [mapRow] using hl, ?_⟩
  · simp [mapRow, hz, List.map_drop]
  · have ht := hf z (by simp [hz]) hg
    cases r with
    | mk c r =>
      cases r with
      | mk a b =>
        change g' c ((a.map f).tail.headD 0) ((a.map f).headD 0) (f z) = true
        rw [← h₀]
        cases a <;> simpa [head_map] using ht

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
      obtain ⟨z, hz, _, hg⟩ := ht.rows.2 _ hr
      have h₈ : 8 ≤ (Classical.choose h).1 := by omega
      have hzD := (natGate_var h₈).mp hg
      simp only [hz, List.headD_cons, Set.mem_Icc, normalize]
      have hd : (0 : ℝ) < D := by exact_mod_cast hD
      exact ⟨by positivity, (div_le_one hd).mpr (by exact_mod_cast hzD)⟩
    · simp
  have hzero : normalize D 0 = 0 := by simp [normalize]
  have hone : normalize D D = 1 := by simp [normalize, hD.ne']
  have hm := ht.mapValues (Q := realStep σ) (normalize D) fun r hr hg => by
    refine ⟨localStep_map hzero hg (fun z _ h => natGate_real hD h), ?_⟩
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
      intro z hz hg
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

private theorem tokenSize {cs : List ℕ} {c : ℕ} (hc : c ∈ cs) :
    c.size ≤ (bitEncode cs).length := by
  induction cs with
  | nil => simp at hc
  | cons a cs ih =>
    change _ ≤ (delimit (bitEncode a) ++ bitEncode cs).length
    simp only [length_delimit, List.length_append, BinaryNatEncoding.length_bitEncode]
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · have := ih hc
      omega

private theorem certificateLength {x : List Bool} {cs : List ℕ} (hx : bitDecode x = some cs)
    {D : ℕ} {ws : List (Row ℕ)} (ht : Trace (localStep (natGate D)) cs [] [D] ws)
    (hD : D.size ≤ denominatorBound x.length)
    (hb : ∀ r ∈ ws, r.2.1.length ≤ x.length ∧ r.2.2.length ≤ x.length ∧
        ∀ a ∈ r.2.1 ++ r.2.2, a ≤ D) :
    (bitEncode (D, ws)).length ≤ (certificateBound Polynomial.X).eval x.length := by
  have hrow (r : Row ℕ) (hr : r ∈ ws) : (bitEncode r).length ≤ rowBound x.length := by
    obtain ⟨c, s, t⟩ := r
    have hc : c ∈ cs := ht.rows.1 ▸ (List.mem_map.mpr ⟨(c, s, t), hr, rfl⟩ : c ∈ ws.map Prod.fst)
    have hcs := (tokenSize hc).trans (decoded_list_nat_encode_length_le hx)
    have ⟨hs, ht, hst⟩ := hb (c, s, t) hr
    have hs' := list_nat_encode_length_le s (denominatorBound x.length) fun a ha =>
      (Nat.size_le_size (hst a (List.mem_append_left _ ha))).trans hD
    have ht' := list_nat_encode_length_le t (denominatorBound x.length) fun a ha =>
      (Nat.size_le_size (hst a (List.mem_append_right _ ha))).trans hD
    have h₁ := hs'.trans (Nat.mul_le_mul_right _ hs)
    have h₂ := ht'.trans (Nat.mul_le_mul_right _ ht)
    change (delimit (bitEncode c) ++ (delimit (bitEncode s) ++ bitEncode t)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      rowBound, Nat.mul_assoc]
    omega
  have hl : ws.length = cs.length := by simpa using congrArg List.length ht.rows.1
  let widths := ws.map fun r => (delimit (bitEncode r)).length
  have hwidths : ∀ k ∈ widths, k ≤ 2 * rowBound x.length + 1 := by
    intro k hk
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
    rw [length_delimit]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hrow r hr)) 1
  have hw : (bitEncode ws).length ≤ x.length * (2 * rowBound x.length + 1) := calc
    (bitEncode ws).length = widths.sum := by
      change (((ws.map bitEncode).map delimit).flatten).length = _
      simp [widths, List.length_flatten, List.map_map, Function.comp_def]
    _ ≤ widths.length * (2 * rowBound x.length + 1) :=
      List.sum_le_length_nsmul widths _ hwidths
    _ ≤ x.length * (2 * rowBound x.length + 1) := by
      apply Nat.mul_le_mul_right
      simpa only [widths, List.length_map, hl] using decoded_list_length_le hx
  change (delimit (bitEncode D) ++ bitEncode ws).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hsum := Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hD) 1) hw
  simpa [certificateBound, rowBound, denominatorBound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_pow] using hsum

private theorem decision_iff {x : List Bool} {cs : List ℕ} (hx : bitDecode x = some cs) :
    lukasiewiczSatisfiabilityDec x = true ↔ LukasiewiczSatisfiabilityFeasible cs := by
  classical
  simp only [lukasiewiczSatisfiabilityDec, hx, decide_eq_true_eq]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨φ, hp, _⟩ := h
  simp [WellFormed, hp]

/-- **ŁUKASIEWICZ LOGIC SATISFIABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem lukasiewiczSatisfiability_mem_NP :
    lukasiewiczSatisfiabilityDec ∈ Cslib.Complexity.NP := by
  refine ⟨certificateBound Polynomial.X, verifier, verifier_poly, ?_⟩
  intro x
  constructor
  · intro hx
    cases hc : bitDecode (α := List ℕ) x with
    | none => simp [lukasiewiczSatisfiabilityDec, hc] at hx
    | some cs =>
      obtain ⟨t, hp, σ, hσ, hv⟩ := (decision_iff hc).mp hx
      obtain ⟨rs, ht, hmem⟩ := trace_of_parse σ hσ hp
      have ht' : Trace (realStep σ) cs [] [1] rs := by simpa [hv] using ht
      obtain ⟨D, hD, hDb, ws, hw, hag, hb⟩ :=
        trace_scaled (decoded_list_length_le hc) ht' hmem
      refine ⟨bitEncode (D, ws), certificateLength hc hw hDb hb, ?_⟩
      exact (check_iff hc (bitDecode_bitEncode (D, ws))).mpr ⟨hD, hw, hag⟩
  · rintro ⟨w, _, hw⟩
    change check x w = true at hw
    cases hc : bitDecode (α := List ℕ) x with
    | none => simp [check, hc] at hw
    | some cs =>
      cases hd : bitDecode (α := ℕ × List (Row ℕ)) w with
      | none => simp [check, hd] at hw
      | some cert =>
        obtain ⟨D, ws⟩ := cert
        obtain ⟨hD, ht, hag⟩ := (check_iff hc hd).mp hw
        exact (decision_iff hc).mpr (trace_feasible hD ht hag)

end MetaMathlibExt.Complexity.NPComplete.LukasiewiczSatisfiability
