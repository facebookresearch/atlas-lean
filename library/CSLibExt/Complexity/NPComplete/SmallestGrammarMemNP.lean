/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SmallestGrammarDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Languages.ContextFree.CYK
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Flatten

/-!
# SMALLEST GRAMMAR belongs to NP

We prove membership in NP using a table of factorizations of words.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SmallestGrammar

open Cslib.Language
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

private abbrev Word := List ℕ
private abbrev Row := List Word
private abbrev Table := List Row

-- The left side of a row is implicit: it is the concatenation of its pieces.
private def Listed (c : Table) (w : Word) : Prop := ∃ r ∈ c, r.flatten = w

private def Valid (c : Table) (w : Word) : Prop :=
  Listed c w ∧ ∀ r ∈ c, ∀ u ∈ r,
    u.length = 1 ∨ u.length < r.flatten.length ∧ Listed c u

/-! ### From a table to a grammar -/

private def symbol : Word → Symbol ℕ Word
  | [a] => .terminal a
  | u => .nonterminal u

private def rule (r : Row) : ContextFreeRule ℕ Word := ⟨r.flatten, r.map symbol⟩

private abbrev grammar (w : Word) (c : Table) : ContextFreeGrammar ℕ :=
  ⟨Word, w, c.toFinset.image rule⟩

private def value : Symbol ℕ Word → Word
  | .terminal a => [a]
  | .nonterminal u => u

-- Each production preserves the word spelled by a sentential form, even when two
-- different rows define the same word.
private theorem yield_value {w : Word} {c : Table}
    {α : List (Symbol ℕ (grammar w c).NT)} {v : List ℕ}
    (h : Yields (grammar w c) α v) : α.flatMap value = v := by
  induction h with
  | nil => rfl
  | terminal a _ ih => simp [value, ih]
  | @nonterminal r hr _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨row, -, rfl⟩ := Finset.mem_image.mp hr
    have he : (row.map symbol).flatMap value = row.flatten := by
      have h : value ∘ symbol = id := by
        funext u
        simp only [Function.comp_apply, id_eq]
        unfold symbol
        split <;> rfl
      rw [List.flatMap_def, List.map_map, h, List.map_id]
    change (row.map symbol).flatMap value = _ at ih₁
    rw [he] at ih₁
    simp [value, rule, ih₁, ih₂]

private theorem yield_listed {w : Word} {c : Table} (hc : Valid c w) (v : Word)
    (hv : Listed c v) : Yields (grammar w c) [.nonterminal v] v := by
  induction v using WellFounded.induction (measure List.length).wf with
  | h v ih =>
    obtain ⟨r, hr, rfl⟩ := hv
    apply yields_of_rule (g := grammar w c) (r := rule r)
      (Finset.mem_image.mpr ⟨r, List.mem_toFinset.mpr hr, rfl⟩)
    have hs : ∀ u ∈ r, Yields (grammar w c) [symbol u] u := by
      intro u hu
      by_cases h : u.length = 1
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
        exact .terminal a .nil
      · obtain ⟨hlt, hl⟩ := (hc.2 r hr u hu).resolve_left h
        have he : symbol u = .nonterminal u := by
          unfold symbol
          split
          · exact (h rfl).elim
          · rfl
        rw [he]
        exact ih u hlt hl
    change Yields (grammar w c) (r.map symbol) r.flatten
    clear ih hr
    induction r with
    | nil => exact .nil
    | cons u r ihr =>
      rw [List.forall_mem_cons] at hs
      exact hs.1.append (ihr hs.2)

private theorem feasible_of_valid {w : Word} {K : ℕ} {c : Table} (hc : Valid c w)
    (hk : c.flatten.length ≤ K) : SmallestGrammarFeasible (w, K) := by
  refine ⟨grammar w c, ?_, ?_⟩
  · ext v
    rw [mem_language_iff_yields]
    constructor
    · intro h
      have hv := yield_value h
      change w ++ [] = v at hv
      exact hv.symm.trans (List.append_nil w)
    · rintro rfl
      exact yield_listed hc _ hc.1
  · calc
      grammarSize (grammar w c) ≤ ∑ r ∈ c.toFinset, (rule r).output.length :=
        Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
      _ = (c.dedup.map List.length).sum := by
        simpa [rule] using List.sum_toFinset List.length c.nodup_dedup
      _ ≤ (c.map List.length).sum := ((List.dedup_sublist c).map List.length).sum_le_sum
        fun _ _ => Nat.zero_le _
      _ = c.flatten.length := List.length_flatten.symm
      _ ≤ K := hk

/-! ### Extracting a table without increasing the cost -/

-- On a successful parse of a singleton language, the surrounding context forces
-- every subforest to have a unique yield. Thus the same symbol always contributes
-- the same piece, regardless of which occurrence led us to its production.
private noncomputable def piece (g : ContextFreeGrammar ℕ) (s : Symbol ℕ g.NT) : Word :=
  Classical.epsilon (Yields g [s])

private def UniqueYield (g : ContextFreeGrammar ℕ) (α : List (Symbol ℕ g.NT)) (v : Word) : Prop :=
  ∀ u, Yields g α u → u = v

private def Useful (g : ContextFreeGrammar ℕ) (w : Word) (r : ContextFreeRule ℕ g.NT) : Prop :=
  ∃ v, Yields g r.output v ∧ UniqueYield g r.output v ∧ v.Sublist w ∧
    ∀ u ∈ r.output.map (piece g), u.length = 1 ∨ u.length < v.length

open Classical in
private noncomputable def rows (g : ContextFreeGrammar ℕ) (w : Word) : Finset Row :=
  (g.rules.filter (Useful g w)).image fun r => r.output.map (piece g)

variable {g : ContextFreeGrammar ℕ} {w v : Word} {r : ContextFreeRule ℕ g.NT}

-- A right side with a nonterminal piece as long as its yield adds nothing:
-- the very same word is already covered by that child. This also handles cycles
-- and erasing productions, without a normal-form transformation.
private theorem listed_of_rule (hr : r ∈ g.rules) (hy : Yields g r.output v)
    (hu : UniqueYield g r.output v) (hs : v.Sublist w)
    (he : (r.output.map (piece g)).flatten = v)
    (hp : ∀ u ∈ r.output.map (piece g), u.length = 1 ∨ Listed (rows g w).toList u) :
    Listed (rows g w).toList v := by
  classical
  by_cases h : ∀ u ∈ r.output.map (piece g), u.length = 1 ∨ u.length < v.length
  · exact ⟨_, Finset.mem_toList.mpr (Finset.mem_image.mpr
      ⟨r, Finset.mem_filter.mpr ⟨hr, v, hy, hu, hs, h⟩, rfl⟩), he⟩
  push Not at h
  obtain ⟨u, hm, hn, hle⟩ := h
  have hs' : u.Sublist v := by simpa only [List.flatten_singleton, he] using
    (List.singleton_sublist.mpr hm).flatten
  exact hs'.eq_of_length_le hle ▸ (hp u hm).resolve_left hn

private theorem cover {α : List (Symbol ℕ g.NT)} (hy : Yields g α v)
    (hu : UniqueYield g α v) (hs : v.Sublist w) :
    (α.map (piece g)).flatten = v ∧
      ∀ u ∈ α.map (piece g), u.length = 1 ∨ Listed (rows g w).toList u := by
  induction hy with
  | nil => exact ⟨rfl, by simp⟩
  | @terminal a α v ht ih =>
    have he : piece g (.terminal a) = [a] := by
      apply yields_terminal_singleton_iff.mp
      exact Classical.epsilon_spec ⟨[a], .terminal a .nil⟩
    obtain ⟨hv, hp⟩ := ih (fun u h => (List.cons.inj (hu _ (.terminal a h))).2)
      ((List.tail_sublist (a :: v)).trans hs)
    rw [List.map_cons, he, List.flatten_cons, hv, List.forall_mem_cons]
    exact ⟨rfl, Or.inl rfl, hp⟩
  | @nonterminal r hr α v₁ v₂ ho ht iho iht =>
    have h₁ : UniqueYield g r.output v₁ := fun u h =>
      List.append_cancel_right (hu _ (.nonterminal hr h ht))
    have h₂ : UniqueYield g α v₂ := fun u h =>
      List.append_cancel_left (hu _ (.nonterminal hr ho h))
    have he : piece g (.nonterminal r.input) = v₁ := by
      have h : Yields g [.nonterminal r.input] (piece g (.nonterminal r.input)) :=
        Classical.epsilon_spec ⟨v₁, yields_of_rule hr ho⟩
      exact List.append_cancel_right (hu _ (h.append ht))
    have hs₁ := (List.sublist_append_left v₁ v₂).trans hs
    obtain ⟨hv, hp⟩ := iho h₁ hs₁
    obtain ⟨hv', hp'⟩ := iht h₂ ((List.sublist_append_right v₁ v₂).trans hs)
    rw [List.map_cons, he, List.flatten_cons, hv', List.forall_mem_cons]
    exact ⟨rfl, Or.inr (listed_of_rule hr ho h₁ hs₁ hv hp), hp'⟩

private theorem rows_spec (hg : g.language = {w}) :
    Valid (rows g w).toList w ∧ (∀ a ∈ rows g w, a.flatten.Sublist w) ∧
      (rows g w).toList.flatten.length ≤ grammarSize g := by
  classical
  have hm : w ∈ g.language := by rw [hg]; exact rfl
  obtain ⟨s, hs, hi, hy⟩ := yields_nonterminal_singleton_iff.mp (mem_language_iff_yields.mp hm)
  have hu : UniqueYield g s.output w := by
    intro v hv
    have h : v ∈ g.language := mem_language_iff_yields.mpr (hi ▸ yields_of_rule hs hv)
    rw [hg] at h
    exact h
  obtain ⟨he, hp⟩ := cover hy hu (List.Sublist.refl w)
  refine ⟨⟨listed_of_rule hs hy hu (List.Sublist.refl w) he hp, ?_⟩, ?_, ?_⟩
  · intro a ha u hmem
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ha)
    obtain ⟨v, hv, huniq, hsub, hlt⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨hflat, hpiece⟩ := cover hv huniq hsub
    rw [hflat]
    by_cases h : u.length = 1
    · exact Or.inl h
    · exact Or.inr ⟨(hlt u hmem).resolve_left h, (hpiece u hmem).resolve_left h⟩
  · intro a ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, huniq, hsub, -⟩ := (Finset.mem_filter.mp ht).2
    rwa [(cover hv huniq hsub).1]
  · rw [List.length_flatten, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
    calc
      _ ≤ ∑ r ∈ g.rules.filter (Useful g w), (r.output.map (piece g)).length :=
        Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
      _ ≤ grammarSize g := by
        simp only [List.length_map, grammarSize]
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-! ### Short certificates, including for binary bounds -/

-- The single rule spelling out w caps the number of pieces at |w|, even when
-- the bound itself is exponentially large. For the empty word this rule is empty.
private theorem short_table {K : ℕ} (h : SmallestGrammarFeasible (w, K)) :
    ∃ s : Finset Row, Valid s.toList w ∧ (∀ a ∈ s, a.flatten.Sublist w) ∧
      s.toList.flatten.length ≤ w.length ∧ s.toList.flatten.length ≤ K := by
  by_cases hk : w.length ≤ K
  · let a := w.map fun x => [x]
    have he : a.flatten = w := by simpa only [a, ← List.flatMap_def] using List.flatMap_singleton' w
    refine ⟨{a}, ⟨⟨a, by simp, he⟩, ?_⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_toList, Finset.mem_singleton, forall_eq]
      intro u hu
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hu
      exact Or.inl rfl
    · simp [he]
    · simp [a]
    · simpa [a] using hk
  obtain ⟨g, hg, hsize⟩ := h
  obtain ⟨hc, hs, hl⟩ := rows_spec hg
  exact ⟨_, hc, hs, (hl.trans hsize).trans (le_of_not_ge hk), hl.trans hsize⟩

private noncomputable def bound : Polynomial ℕ :=
  open Polynomial in
  (X + 1) * (C 2 * (X * (C 6 * X + 1)) + 1)

/-- A short table whose rows spell sublists of the input fits the cubic bit bound. The
sublist encoding estimate follows `CSLibExt.Complexity.NPComplete.MinimumStringAttractorMemNP`. -/
private theorem table_length {x : List Bool} {K : ℕ} (hx : bitDecode x = some (w, K))
    {s : Finset Row} (hsub : ∀ a ∈ s, a.flatten.Sublist w)
    (hl : s.toList.flatten.length ≤ w.length) :
    (bitEncode s.toList).length ≤ bound.eval x.length := by
  have hn := decoded_fst_list_length_le hx
  have hw : (bitEncode w).length ≤ 3 * x.length := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
    have := decoded_list_nat_encode_length_le hp
    rw [List.length_append, length_delimit]
    omega
  rw [List.length_flatten, ← List.sum_toFinset _ s.nodup_toList, Finset.toList_toFinset] at hl
  -- All rows except the (unique possible) empty row cost at least one.
  have hcard : s.toList.length ≤ x.length + 1 := by
    have h : (s.erase []).card ≤ w.length := calc
      _ = ∑ _a ∈ s.erase [], 1 := by simp
      _ ≤ ∑ a ∈ s.erase [], a.length := Finset.sum_le_sum fun a ha =>
        List.length_pos_iff.mpr (Finset.mem_erase.mp ha).1
      _ ≤ ∑ a ∈ s, a.length := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ ≤ _ := hl
    have := Finset.pred_card_le_card_erase (s := s) (a := [])
    rw [Finset.length_toList]
    omega
  simp only [bound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C]
  refine (MinimumEquivalentDigraph.length_encode_list_le _ (x.length * (6 * x.length + 1))
    ?_).trans (Nat.mul_le_mul_right _ hcard)
  intro a ha
  have ha' := Finset.mem_toList.mp ha
  have hrow : a.length ≤ x.length :=
    (Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) ha').trans (hl.trans hn)
  rw [show 6 * x.length = 2 * (3 * x.length) by omega]
  refine (MinimumEquivalentDigraph.length_encode_list_le _ (3 * x.length) ?_).trans
    (Nat.mul_le_mul_right _ hrow)
  intro u hu
  have hpiece : u.Sublist a.flatten := by
    simpa only [List.flatten_singleton] using (List.singleton_sublist.mpr hu).flatten
  have hs := hpiece.trans (hsub a ha')
  exact (((hs.map bitEncode).map delimit).flatten.length_le).trans hw

/-! ### Polynomial-time verification -/

private def hasRow (c : Table) (u : Word) : Bool := c.any fun a => decide (a.flatten = u)

private def checkRow (c : Table) (a : Row) : Bool :=
  a.all fun u => decide (u.length = 1) ||
    (decide (u.length < a.flatten.length) && hasRow c u)

private def check (q : SmallestGrammarInstance × Table) : Bool :=
  (hasRow q.2 q.1.1 && q.2.all (checkRow q.2)) && decide (q.2.flatten.length < q.1.2 + 1)

private theorem check_iff {i : SmallestGrammarInstance} {c : Table} :
    check (i, c) = true ↔ Valid c i.1 ∧ c.flatten.length ≤ i.2 := by
  simp only [check, checkRow, hasRow, Valid, Listed, List.all_eq_true, List.any_eq_true,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.lt_succ_iff]

-- Emit one marker per failed test and check that the output is empty.
private theorem polyAll {α β : Type} [encA : BitstringEncoding α] [encB : BitstringEncoding β]
    {l : α → List β} (hl : PolyRaw l) (p : α → β → Bool)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).all (p a) := by
  have h := PolyRaw.listFlatMap (f := fun a b => if p a b then [] else [false]) hl
    (hp.ite PolyRaw.nil (PolyRaw.const [false]))
  refine (((h.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq).congr fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  simp

/-- Compare words by length and matching letters, using the zip criterion as in
`CSLibExt.Complexity.NPComplete.MinimumStringAttractorMemNP`. -/
private theorem polyWordEq : PolyRaw fun p : Word × Word => decide (p.1 = p.2) := by
  have h : PolyRaw fun p : Word × Word => decide (p.1.length = p.2.length) :=
    ((PolyRaw.fst.comp PolyRaw.length).pair (PolyRaw.snd.comp PolyRaw.length)).comp PolyRaw.natEq
  have hz := polyAll (α := Word × Word) PolyRaw.zip (fun _ q => decide (q.1 = q.2))
    (PolyRaw.snd.comp PolyRaw.natEq)
  refine (PolyRaw.boolOp Bool.and h hz).congr fun p => ?_
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  simpa only [List.all_eq_true, Prod.forall, decide_eq_true_eq, List.forall₂_eq_eq_eq] using
    (List.forall₂_iff_zip (R := Eq) (l₁ := p.1) (l₂ := p.2)).symm

private theorem polyHasRow : PolyRaw fun p : Table × Word => hasRow p.1 p.2 := by
  have h : PolyRaw fun q : (Table × Word) × Row => decide (q.2.flatten = q.1.2) :=
    ((PolyRaw.snd.comp PolyRaw.flatten).pair (PolyRaw.fst.comp PolyRaw.snd)).comp polyWordEq
  have hall := polyAll (α := Table × Word) PolyRaw.fst
    (fun p r => !decide (r.flatten = p.2)) (h.ite (PolyRaw.const false) (PolyRaw.const true)
      |>.congr fun _ => by simp)
  refine (hall.ite (PolyRaw.const false) (PolyRaw.const true)).congr fun p => ?_
  rw [hasRow, List.any_eq_not_all_not]
  generalize List.all _ _ = b
  cases b <;> rfl

private theorem polyCheckRow : PolyRaw fun p : Table × Row => checkRow p.1 p.2 := by
  refine polyAll PolyRaw.snd (fun p u => decide (u.length = 1) ||
    (decide (u.length < p.2.flatten.length) && hasRow p.1 u)) ?_
  have hu : PolyRaw fun q : (Table × Row) × Word => q.2.length := PolyRaw.snd.comp PolyRaw.length
  have hr : PolyRaw fun q : (Table × Row) × Word => q.1.2.flatten.length :=
    ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.flatten).comp PolyRaw.length
  exact PolyRaw.boolOp Bool.or ((hu.pair (PolyRaw.const 1)).comp PolyRaw.natEq)
    (PolyRaw.boolOp Bool.and ((hu.pair hr).comp PolyRaw.natLt)
      (((PolyRaw.fst.comp PolyRaw.fst).pair PolyRaw.snd).comp polyHasRow))

private theorem polyCheck : PolyRaw check := by
  have hc : PolyRaw fun q : SmallestGrammarInstance × Table => q.2 := PolyRaw.snd
  have h := polyAll hc (fun q a => checkRow q.2 a)
    (((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp polyCheckRow)
  exact PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and ((hc.pair (PolyRaw.fst.comp PolyRaw.fst)).comp polyHasRow) h)
    ((((hc.comp PolyRaw.flatten).comp PolyRaw.length).pair
      ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.succ)).comp PolyRaw.natLt)

private def verify (p : List Bool × List Bool) : Bool :=
  (bitDecode (α := SmallestGrammarInstance) p.1).elim false fun i =>
    (bitDecode (α := Table) p.2).elim false fun c => check (i, c)

/-- The verifier runs in polynomial time. Unframe the two bitstrings as in
`CSLibExt.Complexity.NPComplete.MinimumStringAttractorMemNP`, then use `PolyRaw.decodeElim`
to decode and canonicalize the instance and certificate together. -/
private theorem polyVerify : IsPolyTime verify := by
  have hw := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  have hc := PolyRaw.decodeElim (polyCanonical_prod (polyCanonical_prod hw polyCanonical_nat)
      (polyCanonical_list (polyCanonical_list hw)))
    (polyDecodable_prod (polyDecodable_prod hd polyDecodable_nat)
      (polyDecodable_list (polyDecodable_list hd))) polyCheck false
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hp := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw (hp.comp hc)
    fun ⟨x, y⟩ => ?_
  simp only [PolyRaw.encode_pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some]
  cases bitDecode (α := SmallestGrammarInstance) x <;> cases bitDecode (α := Table) y <;> rfl

/-- **SMALLEST GRAMMAR belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem smallestGrammar_mem_NP :
    smallestGrammarDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SmallestGrammarInstance) x with
  | none => simp [smallestGrammarDec, hx, verify]
  | some i =>
    obtain ⟨w, K⟩ := i
    simp only [smallestGrammarDec, hx, decide_eq_true_eq]
    constructor
    · intro hf
      obtain ⟨s, hc, hs, hl, hk⟩ := short_table hf
      refine ⟨bitEncode s.toList, table_length hx hs hl, ?_⟩
      simpa [verify, hx] using (check_iff (i := (w, K))).mpr ⟨hc, hk⟩
    · rintro ⟨y, -, hy⟩
      cases h : bitDecode (α := Table) y with
      | none => simp [verify, hx, h] at hy
      | some c =>
        have hpass : check ((w, K), c) = true := by simpa [verify, hx, h] using hy
        obtain ⟨hc, hk⟩ := check_iff.mp hpass
        exact feasible_of_valid hc hk

end MetaMathlibExt.Complexity.NPComplete.SmallestGrammar
