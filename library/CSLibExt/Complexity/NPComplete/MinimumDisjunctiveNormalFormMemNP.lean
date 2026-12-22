/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumDisjunctiveNormalFormDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# MINIMUM DISJUNCTIVE NORMAL FORM belongs to NP

A certificate is a DNF expression `E` and a list `I` of variable indices, `[0, …, n - 1]` when
`A` is nonempty, which the check uses to range over the variables. The check `check i (E, I)` asks
that the instance is well formed, that `E` has at most `K` disjuncts over the variables
`u₀, …, u_{n-1}`, that every listed truth assignment satisfies some disjunct, that `I` has `n`
entries and `I ++ [n]` increases strictly when `A` is nonempty, and that every disjunct `t` of `E`
is satisfied by some listed truth assignment and is closed under flips: a listed truth assignment
that satisfies `t`, with the value of a variable `uₓ` (`x < n`) that does not occur in `t`
negated, is again listed. The check compares truth assignments only with the rows of `A`, and
never lists the truth assignments that satisfy a disjunct.

* `mem_of_flips`: if every row of `A` has length `n`, some row of `A` satisfies a disjunct `t`, and
  the rows of `A` that satisfy `t` are closed under negating any variable `uₓ` (`x < n`) that does
  not occur in `t`, then every truth assignment of length `n` that satisfies `t` is a row of `A`.
* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance, and
  a well-formed feasible instance passes the certificate `certificateOf`, which keeps the
  disjuncts of a witness that some listed truth assignment satisfies, each without repeated
  literals, or, when `|A| ≤ K`, takes one full disjunct per listed truth assignment. On a bit
  string `x` that decodes to the instance it has at most `64 (|x| + 1)³` bits
  (`length_certificateOf_le`).
* `checkRaw`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyCheckRaw`); `checkRaw_eq`
  relates it to `check`, and `verifyWith checkRaw` decodes the instance and the certificate first
  (`polyVerifyWith`).
* `minimumDisjunctiveNormalForm_mem_NP`: MINIMUM DISJUNCTIVE NORMAL FORM belongs to NP.

## Implementation notes

The layout follows `ConjunctiveBooleanQueryMemNP.lean`: a check on decoded values, a raw check
built from the loops of `FrameLoop.lean`, the lemmas `…Raw_eq` that read the raw check on decoded
values, a polynomial-time proof of the raw check, and a bound on the certificate. The section of
helpers copied from other modules holds the only declarations that copy or closely adapt private
code of other modules: `verifyWith` and `polyVerifyWith`, adapted from the private `verify` and
`polyVerify` of `ConjunctiveBooleanQueryMemNP.lean` for any raw check (the private `verify` and
`polyVerify` of `BanksWinnerMemNP.lean` adapt the same code). `MinFeaturesMemNP.lean` has a
private `headD_frameAt` with the same statement and essentially the same proof as the
`headD_frameAt` of this module. The check that `I ++ [n]` increases strictly and the length bound
for encoded lists use the public `ascending`, `ascending_iff`, `mem_of_pairwise`, `natLtRaw`,
`natLtRaw_eq`, `decode_shift` and `length_encode_list_le` of
`CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP`. Other parts follow the structure of
private code of `ConjunctiveBooleanQueryMemNP.lean` without copying it: `checkRaw_eq` and the
`…Raw_eq` lemmas before it follow its `checkRaw_eq` and the lemmas before it, `polyCheckRaw`
follows its `polyCheckRaw`, `length_certificateOf_le` follows its
`length_certificateOf_le_of_decode`, and the proof of `minimumDisjunctiveNormalForm_mem_NP` follows
that of `conjunctiveBooleanQuery_mem_NP`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.KarpLuby (dnfSat)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyBlocks polyDelimit unframeBits
  unframeBits_encode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The check on decoded instances -/

/-- The certificate: a DNF expression and a list of variable indices. -/
private abbrev Certificate := List (List (ℕ × Bool)) × List ℕ

/-- The truth assignment `a` satisfies the disjunct `t`: `a.getD x false = b` for each literal
`(x, b)` of `t`. -/
private def sat (a : List Bool) (t : List (ℕ × Bool)) : Bool :=
  t.all fun l => a.getD l.1 false == l.2

/-- The variable `uₓ` occurs in the disjunct `t`. -/
private def occurs (x : ℕ) (t : List (ℕ × Bool)) : Bool :=
  t.any fun l => decide (l.1 = x)

/-- At each index `y` of `I`, the truth assignments `a` and `s` agree exactly when `y ≠ x`. -/
private def flipAt (I : List ℕ) (x : ℕ) (s a : List Bool) : Bool :=
  I.all fun y => (a.getD y false == s.getD y false) != decide (y = x)

/-- Some row of `A` satisfies the disjunct `t`, and for every row `s` of `A` that satisfies `t` and
every index `x` of `I` that does not occur in `t`, some row of `A` agrees with `s` at the indices
of `I` other than `x` and differs from it at `x`. -/
private def termOk (A : List (List Bool)) (I : List ℕ) (t : List (ℕ × Bool)) : Bool :=
  (A.any fun s => sat s t) &&
    A.all fun s => !sat s t || I.all fun x => occurs x t || A.any fun a => flipAt I x s a

/-- The check on a decoded instance `(n, A, K)` and certificate `(E, I)`. -/
private def check (i : MinimumDisjunctiveNormalFormInstance) (c : Certificate) : Bool :=
  (i.2.1.all fun a => decide (a.length = i.1)) && decide (0 < i.2.2) &&
    !decide (i.2.2 < c.1.length) && (c.1.all fun t => t.all fun l => decide (l.1 < i.1)) &&
    (i.2.1.all fun a => c.1.any fun t => sat a t) &&
    (decide (i.2.1.length = 0) || decide (c.2.length = i.1) &&
      (decide (c.2.length = 0) || MaximumLeafSpanningTree.ascending id c.2 i.1)) &&
    c.1.all (termOk i.2.1 c.2)

/-! ### Soundness and completeness of the decoded check -/

private theorem sat_iff (a : List Bool) (t : List (ℕ × Bool)) :
    sat a t = true ↔ ∀ l ∈ t, a.getD l.1 false = l.2 := by
  rw [sat, List.all_eq_true]
  exact forall₂_congr fun _ _ => beq_iff_eq

private theorem occurs_eq_false_iff (x : ℕ) (t : List (ℕ × Bool)) :
    occurs x t = false ↔ ∀ l ∈ t, l.1 ≠ x := by
  rw [occurs, List.any_eq_false]
  exact forall₂_congr fun _ _ => decide_eq_true_iff.not

private theorem flipAt_iff (I : List ℕ) (x : ℕ) (s a : List Bool) :
    flipAt I x s a = true ↔ ∀ y ∈ I, (a.getD y false = s.getD y false ↔ y ≠ x) := by
  have key (p q : Bool) (P : Prop) [Decidable P] :
      ((p == q) != decide P) = true ↔ (p = q ↔ ¬P) := by
    cases p <;> cases q <;> by_cases P <;> simp_all
  simp only [flipAt, List.all_eq_true, key, ne_eq]

private theorem dnfSat_iff (a : List Bool) (E : List (List (ℕ × Bool))) :
    dnfSat (fun x => a.getD x false) E ↔ ∃ t ∈ E, sat a t = true :=
  exists_congr fun t => and_congr_right fun _ => (sat_iff a t).symm

/-- Negating the entry at an index `y` below the length changes only that entry. -/
private theorem getD_set_not : ∀ {m : List Bool} {y : ℕ}, y < m.length → ∀ z : ℕ,
    (m.set y (!m.getD y false)).getD z false = if z = y then !m.getD y false else m.getD z false
  | _ :: _, 0, _, 0 => by simp
  | _ :: _, 0, _, _ + 1 => by simp
  | _ :: _, _ + 1, _, 0 => by simp
  | _ :: m, y + 1, hy, z + 1 => by
    simpa using getD_set_not (m := m) (y := y) (by simpa using hy) z

/-- **Flipping free variables reaches every satisfying truth assignment.** Let every row of `A`
have length `n`, let the row `s₀` of `A` satisfy the disjunct `t`, and let every row `s` of `A`
that satisfies `t`, flipped at any `x < n` that does not occur in `t`, again be a row of `A`. Then
every truth assignment of length `n` that satisfies `t` is a row of `A`. -/
private theorem mem_of_flips {n : ℕ} {A : List (List Bool)} {t : List (ℕ × Bool)}
    (hA : ∀ a ∈ A, a.length = n) {s₀ : List Bool} (hs₀ : s₀ ∈ A) (hs₀t : sat s₀ t = true)
    (hflip : ∀ s ∈ A, sat s t = true → ∀ x < n, occurs x t = false →
      ∃ a ∈ A, ∀ y < n, (a.getD y false = s.getD y false ↔ y ≠ x))
    {m : List Bool} (hm : m.length = n) (hmt : sat m t = true) : m ∈ A := by
  have hs₀n := hA s₀ hs₀
  suffices h : ∀ k (m : List Bool), m.length = n → sat m t = true →
      ((Finset.range n).filter fun y => m.getD y false ≠ s₀.getD y false).card ≤ k → m ∈ A from
    h _ m hm hmt le_rfl
  intro k
  induction k with
  | zero =>
    intro m hm hmt hk
    have he : m = s₀ := by
      refine List.ext_getElem (by rw [hm, hs₀n]) fun y h₁ h₂ => ?_
      have hy : y ∉ (Finset.range n).filter fun y => m.getD y false ≠ s₀.getD y false := by
        rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hk)]
        exact Finset.notMem_empty _
      simp only [Finset.mem_filter, Finset.mem_range, not_and, not_not] at hy
      have := hy (by omega)
      rwa [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at this
    exact he ▸ hs₀
  | succ k ih =>
    intro m hm hmt hk
    by_cases hD : ((Finset.range n).filter fun y => m.getD y false ≠ s₀.getD y false) = ∅
    · exact ih m hm hmt (by rw [hD]; simp)
    obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hD
    have hy' := Finset.mem_filter.1 hy
    have hyn : y < n := Finset.mem_range.1 hy'.1
    have hym : y < m.length := by omega
    have hfree : occurs y t = false := by
      rw [occurs_eq_false_iff]
      intro l hl hly
      have h₁ := (sat_iff m t).1 hmt l hl
      have h₂ := (sat_iff s₀ t).1 hs₀t l hl
      rw [hly] at h₁ h₂
      exact hy'.2 (h₁.trans h₂.symm)
    set m' := m.set y (!m.getD y false) with hm'
    have hm'n : m'.length = n := by rw [hm', List.length_set, hm]
    have hm't : sat m' t = true := by
      rw [sat_iff] at hmt ⊢
      intro l hl
      have hly := (occurs_eq_false_iff y t).1 hfree l hl
      rw [hm', getD_set_not hym, ite_eq_right hly]
      exact hmt l hl
    have hsub : ((Finset.range n).filter fun z => m'.getD z false ≠ s₀.getD z false) ⊂
        (Finset.range n).filter fun z => m.getD z false ≠ s₀.getD z false := by
      refine Finset.ssubset_iff_of_subset (fun z hz => ?_) |>.2 ⟨y, hy, ?_⟩
      · rw [Finset.mem_filter] at hz ⊢
        refine ⟨hz.1, fun he => hz.2 ?_⟩
        rw [hm', getD_set_not hym]
        split_ifs with hzy
        · subst hzy
          cases hmy : m.getD z false <;> cases hsy : s₀.getD z false <;> simp_all
        · exact he
      · rw [Finset.mem_filter, not_and]
        intro _ hne
        apply hne
        rw [hm', getD_set_not hym, ite_eq_left rfl]
        cases hmy : m.getD y false <;> cases hsy : s₀.getD y false <;> simp_all
    have hm'A := ih m' hm'n hm't (by have := Finset.card_lt_card hsub; omega)
    obtain ⟨a, ha, hfl⟩ := hflip m' hm'A hm't y hyn hfree
    have hea : a = m := by
      refine List.ext_getElem (by rw [hA a ha, hm]) fun z h₁ h₂ => ?_
      rw [← List.getD_eq_getElem _ false h₁, ← List.getD_eq_getElem _ false h₂]
      have hz := hfl z (by rw [hA a ha] at h₁; exact h₁)
      rw [hm', getD_set_not hym] at hz
      by_cases hzy : z = y
      · subst hzy
        rw [ite_eq_left rfl] at hz
        have hne : a.getD z false ≠ !m.getD z false := fun h => (hz.1 h) rfl
        cases hmz : m.getD z false <;> cases haz : a.getD z false <;> simp_all
      · rw [ite_eq_right hzy] at hz
        exact hz.2 hzy
    exact hea ▸ ha

/-- **Soundness.** If the check accepts an instance `i = (n, A, K)` and a certificate, then `i` is
well formed and has a DNF expression with at most `K` disjuncts over `u₀, …, u_{n-1}` that is
true at a truth assignment of length `n` exactly when the assignment is a row of `A`. -/
private theorem check_sound {i : MinimumDisjunctiveNormalFormInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MinimumDisjunctiveNormalFormFeasible i := by
  obtain ⟨n, A, K⟩ := i
  obtain ⟨E, I⟩ := c
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true, not_lt] at h
  obtain ⟨⟨⟨⟨⟨⟨hlen, hK⟩, hEK⟩, hvars⟩, hcover⟩, hidx⟩, hterms⟩ := h
  refine ⟨⟨hlen, hK⟩, E, hEK, hvars, fun a ha => ⟨fun hs => ?_, fun haA => ?_⟩⟩
  · obtain ⟨t, ht, hat⟩ := (dnfSat_iff a E).1 hs
    have hterm := hterms t ht
    simp only [termOk, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at hterm
    obtain ⟨⟨s₀, hs₀, hs₀t⟩, hclos⟩ := hterm
    have hmem : ∀ y < n, y ∈ I := by
      obtain ⟨hl, hI⟩ := hidx.resolve_left fun h0 => by
        rw [List.length_eq_zero_iff] at h0
        subst h0
        simp at hs₀
      intro y hy
      rcases hI with hI | hI
      · omega
      · obtain ⟨-, hp, hb⟩ := MaximumLeafSpanningTree.ascending_iff.1 hI
        exact MaximumLeafSpanningTree.mem_of_pairwise (by simpa using hp) hb hl hy
    refine mem_of_flips hlen hs₀ hs₀t (fun s hs hst x hx hocc => ?_) ha hat
    have hc := (hclos s hs).resolve_left (by rw [hst]; decide)
    rcases hc x (hmem x hx) with hc | ⟨b, hb, hbf⟩
    · rw [hocc] at hc
      exact absurd hc Bool.false_ne_true
    · exact ⟨b, hb, fun y hy => (flipAt_iff I x s b).1 hbf y (hmem y hy)⟩
  · obtain ⟨t, ht, hat⟩ := hcover a haA
    exact (dnfSat_iff a E).2 ⟨t, ht, hat⟩

/-- The disjunct with the literal `(y, a.getD y false)` for each `y < n`: among the truth
assignments of length `n`, only `a` satisfies it when `a` has length `n`. -/
private def minterm (n : ℕ) (a : List Bool) : List (ℕ × Bool) :=
  (List.range n).map fun y => (y, a.getD y false)

/-- The certificate built from a witness `E`: one full disjunct per row of `A` when `|A| ≤ K`, and
otherwise the disjuncts of `E` that some row of `A` satisfies, each without repeated literals; the
indices `0, …, n - 1` when `A` is nonempty, and no index otherwise. -/
private def certificateOf (i : MinimumDisjunctiveNormalFormInstance)
    (E : List (List (ℕ × Bool))) : Certificate :=
  (if i.2.1.length ≤ i.2.2 then i.2.1.map (minterm i.1)
    else (E.filter fun t => i.2.1.any fun s => sat s t).map List.dedup,
    if i.2.1.length = 0 then [] else List.range i.1)

private theorem sat_minterm (n : ℕ) (a : List Bool) : sat a (minterm n a) = true := by
  rw [sat_iff]
  intro l hl
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hl
  rfl

private theorem sat_dedup (a : List Bool) (t : List (ℕ × Bool)) : sat a t.dedup = sat a t := by
  rw [Bool.eq_iff_iff, sat_iff, sat_iff]
  simp only [List.mem_dedup]

private theorem occurs_dedup (x : ℕ) (t : List (ℕ × Bool)) : occurs x t.dedup = occurs x t := by
  rw [Bool.eq_iff_iff, ← Bool.not_eq_false, ← Bool.not_eq_false, occurs_eq_false_iff,
    occurs_eq_false_iff]
  simp only [List.mem_dedup]

/-- **Completeness.** If an instance `i = (n, A, K)` is well formed and `E` is a DNF expression
with at most `K` disjuncts over `u₀, …, u_{n-1}` that is true at a truth assignment of length `n`
exactly when the assignment is a row of `A`, then the check accepts `i` and the certificate
`certificateOf i E`. -/
private theorem check_complete {i : MinimumDisjunctiveNormalFormInstance} (hw : WellFormed i)
    {E : List (List (ℕ × Bool))} (hE : E.length ≤ i.2.2) (hvars : ∀ t ∈ E, ∀ l ∈ t, l.1 < i.1)
    (hsem : ∀ a : List Bool, a.length = i.1 →
      (dnfSat (fun x => a.getD x false) E ↔ a ∈ i.2.1)) :
    check i (certificateOf i E) = true := by
  obtain ⟨n, A, K⟩ := i
  obtain ⟨hlen, hK⟩ := hw
  dsimp only at hE hvars hsem hlen hK
  have hI : (decide (A.length = 0) ||
      decide ((if A.length = 0 then [] else List.range n).length = n) &&
        (decide ((if A.length = 0 then [] else List.range n).length = 0) ||
          MaximumLeafSpanningTree.ascending id (if A.length = 0 then [] else List.range n) n)) =
      true := by
    by_cases h0 : A.length = 0
    · simp [h0]
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hasc : MaximumLeafSpanningTree.ascending id (List.range n) n = true :=
          MaximumLeafSpanningTree.ascending_iff.2 ⟨by simpa using hn.ne',
            by simpa using List.pairwise_lt_range (n := n), fun a ha => List.mem_range.1 ha⟩
        simp [h0, hasc]
  have hIn : ∀ x ∈ (if A.length = 0 then [] else List.range n), x < n ∧ A.length ≠ 0 := by
    intro x hx
    by_cases h0 : A.length = 0
    · simp [h0] at hx
    · simp only [h0, ↓reduceIte, List.mem_range] at hx
      exact ⟨hx, h0⟩
  have c₁ : (A.all fun a => decide (a.length = n)) = true :=
    List.all_eq_true.2 fun a ha => decide_eq_true (hlen a ha)
  have c₂ : decide (0 < K) = true := decide_eq_true hK
  by_cases hAK : A.length ≤ K
  · simp only [check, certificateOf, hAK, ↓reduceIte, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨c₁, c₂⟩, ?_⟩, ?_⟩, ?_⟩, hI⟩, ?_⟩
    · simpa using hAK
    · refine List.all_eq_true.2 fun t ht => List.all_eq_true.2 fun l hl => decide_eq_true ?_
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 ht
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
      exact List.mem_range.1 hy
    · exact List.all_eq_true.2 fun a ha =>
        List.any_eq_true.2 ⟨minterm n a, List.mem_map_of_mem ha, sat_minterm n a⟩
    · refine List.all_eq_true.2 fun t ht => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
      simp only [termOk, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true']
      refine ⟨⟨a, ha, sat_minterm n a⟩, fun s _ => Or.inr fun x hx => Or.inl ?_⟩
      simp only [occurs, minterm, List.any_map, List.any_eq_true, decide_eq_true_eq,
        Function.comp_apply, List.mem_range]
      exact ⟨x, (hIn x hx).1, rfl⟩
  · simp only [check, certificateOf, hAK, ↓reduceIte, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨c₁, c₂⟩, ?_⟩, ?_⟩, ?_⟩, hI⟩, ?_⟩
    · simp only [List.length_map, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      exact (List.length_filter_le _ _).trans hE
    · refine List.all_eq_true.2 fun t ht => List.all_eq_true.2 fun l hl => decide_eq_true ?_
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
      exact hvars t₀ (List.mem_filter.1 ht₀).1 l (List.mem_dedup.1 hl)
    · refine List.all_eq_true.2 fun a ha => ?_
      obtain ⟨t, ht, hat⟩ := (dnfSat_iff a E).1 ((hsem a (hlen a ha)).2 ha)
      refine List.any_eq_true.2 ⟨t.dedup, List.mem_map_of_mem (List.mem_filter.2
        ⟨ht, List.any_eq_true.2 ⟨a, ha, hat⟩⟩), ?_⟩
      rw [sat_dedup]
      exact hat
    · refine List.all_eq_true.2 fun t' ht' => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
      obtain ⟨htE, hts⟩ := List.mem_filter.1 ht
      simp only [termOk, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', sat_dedup, occurs_dedup]
      refine ⟨List.any_eq_true.1 hts, fun s hs => ?_⟩
      by_cases hst : sat s t = true
      · refine Or.inr fun x hx => ?_
        obtain ⟨hxn, -⟩ := hIn x hx
        have hxs : x < s.length := by rw [hlen s hs]; exact hxn
        cases hocc : occurs x t
        · refine Or.inr ⟨s.set x (!s.getD x false), ?_, ?_⟩
          · refine (hsem _ (by rw [List.length_set, hlen s hs])).1
              ((dnfSat_iff _ E).2 ⟨t, htE, ?_⟩)
            rw [sat_iff] at hst ⊢
            intro l hl
            rw [getD_set_not hxs, ite_eq_right ((occurs_eq_false_iff x t).1 hocc l hl)]
            exact hst l hl
          · rw [flipAt_iff]
            intro y _
            rw [getD_set_not hxs]
            by_cases hyx : y = x
            · subst hyx
              simp
            · simp [hyx]
        · exact Or.inl rfl
      · left
        simpa using hst

/-! ### Helpers copied from other modules

Each declaration of this section copies or closely adapts private code of another module, as its
note says. They are kept private so that maintainers can fold the copies into one shared module
later. -/

/-- **The verifier for a raw check `c`.** The instance and the certificate decode, and `c` passes on
the raw instance and certificate. Adapted from the private `verify` of
`ConjunctiveBooleanQueryMemNP.lean`, for any raw check `c` (the private `verify` of
`BanksWinnerMemNP.lean` adapts the same code). -/
private def verifyWith (c : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MinimumDisjunctiveNormalFormInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && c q.1 q.2

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`, for any raw check
-- `c` that is polynomial-time on polynomial-time arguments (the private `polyVerify` of
-- `BanksWinnerMemNP.lean` adapts the same code).
private theorem polyVerifyWith {c : List Bool → List Bool → Bool}
    (hc : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => c (X s) (W s)) : IsPolyTime (verifyWith c) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MinimumDisjunctiveNormalFormInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
        polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))
      (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (hc hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verifyWith]

/-! ### The check on raw bit strings -/

/-- A row `a` satisfying a disjunct `t`, read on `delimit a ++ t`. -/
private def satRaw (a t : List Bool) : Bool :=
  allF (fun a l => (frameAt (firstFrame l) a).headD false == (afterFrame l).headD false) a t

/-- The variable `x` occurring in the literal `l`, read on `delimit x ++ l`. -/
private def occursRaw (x l : List Bool) : Bool :=
  decide (decodeNat (firstFrame l) = decodeNat x)

/-! In `termRaw` and the loops inside it, each loop over the entries of a list passes its body the
context of the enclosing loop with the current entry framed in front, so the contexts are stacks of
frames. -/

/-- At the index `y`, the rows `a` and `s` agree exactly when `y ≠ x`; read on the stack
`delimit (delimit a ++ (delimit x ++ (delimit s ++ r))) ++ y`. -/
private def flipAtRaw (c y : List Bool) : Bool :=
  ((frameAt y (firstFrame c)).headD false ==
      (frameAt y (firstFrame (afterFrame (afterFrame c)))).headD false) !=
    decide (decodeNat y = decodeNat (firstFrame (afterFrame c)))

/-- The index `x` occurs in the disjunct `t`, or some row `a` of `A` is the row `s` flipped at `x`
at the indices of `I`; read on the stack
`delimit (delimit s ++ (delimit t ++ (delimit I ++ A))) ++ x`. -/
private def freeRaw (c x : List Bool) : Bool :=
  anyF occursRaw x (firstFrame (afterFrame c)) ||
    anyF (fun d a => allF flipAtRaw (delimit a ++ d)
        (firstFrame (afterFrame (afterFrame (afterFrame d)))))
      (delimit x ++ c) (afterFrame (afterFrame (afterFrame c)))

/-- The row `s` does not satisfy `t`, or `freeRaw` holds at every index of `I`; read on the stack
`delimit (delimit t ++ (delimit I ++ A)) ++ s`. -/
private def rowRaw (c s : List Bool) : Bool :=
  !satRaw s (firstFrame c) || allF freeRaw (delimit s ++ c) (firstFrame (afterFrame c))

/-- The disjunct `t` passes `termOk`; read on `delimit (delimit I ++ A) ++ t`. -/
private def termRaw (c t : List Bool) : Bool :=
  anyF (fun t s => satRaw s t) t (afterFrame c) && allF rowRaw (delimit t ++ c) (afterFrame c)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF frameCountEq (firstFrame x) (firstFrame (afterFrame x)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    !frameLt (afterFrame (afterFrame x)) (firstFrame w) &&
    allF (fun N t => allF (fun N l => decide (decodeNat (firstFrame l) < decodeNat N)) N t)
      (firstFrame x) (firstFrame w) &&
    allF (fun E a => anyF satRaw a E) (firstFrame w) (firstFrame (afterFrame x)) &&
    (frameCountEq [] (firstFrame (afterFrame x)) ||
      frameCountEq (firstFrame x) (afterFrame w) &&
        (frameCountEq [] (afterFrame w) ||
          all2 MaximumLeafSpanningTree.natLtRaw [] (afterFrame w)
            (afterFrame (afterFrame w) ++ delimit (firstFrame x)))) &&
    allF termRaw (delimit (afterFrame w) ++ firstFrame (afterFrame x)) (firstFrame w)

/-! ### The raw check reads the decoded instance -/

-- The bit of a raw row at a raw index, `false` beyond the row's end.
private theorem headD_frameAt {r : List Bool} {row : List Bool}
    (hr : bitDecode (α := List Bool) r = some row) (j : List Bool) :
    (frameAt j r).headD false = row.getD (decodeNat j) false := by
  by_cases hj : decodeNat j < row.length
  · rw [bool_eq_of_decode (frameAt_decode hr hj), List.getD_eq_getElem _ _ hj]
    rfl
  · rw [List.getD_eq_default _ _ (by omega)]
    change (undelimitBlocks r).bind (List.mapM bitDecode) = some row at hr
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hr
    have hl := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
    simp only [frameAt, hb]
    rw [List.getD_eq_default _ _ (by omega)]
    rfl

private theorem satRaw_eq {a t : List Bool} {row : List Bool} {term : List (ℕ × Bool)}
    (ha : bitDecode a = some row) (ht : bitDecode t = some term) : satRaw a t = sat row term := by
  unfold satRaw sat
  rw [allF_decode (Q := fun l => row.getD l.1 false == l.2) ht]
  intro l lit hl
  obtain ⟨x, b⟩ := lit
  obtain ⟨hx, hb⟩ := decode_pair_fields hl
  rw [headD_frameAt ha, bool_eq_of_decode hb, Option.some.inj hx]
  rfl

-- The innermost loop of `freeRaw`, on the stack of the loop over the rows `a` of `A`.
private theorem flipAt_raw_eq {a x s t Ir Ar : List Bool} {I : List ℕ} {srow arow : List Bool}
    (hI : bitDecode Ir = some I) (hs : bitDecode s = some srow) (ha : bitDecode a = some arow) :
    allF flipAtRaw (delimit a ++ (delimit x ++ (delimit s ++ (delimit t ++ (delimit Ir ++ Ar)))))
      Ir = flipAt I (decodeNat x) srow arow := by
  unfold flipAt
  rw [allF_decode (Q := fun y => (arow.getD y false == srow.getD y false) !=
    decide (y = decodeNat x)) hI]
  intro y yv hy
  simp only [flipAtRaw, firstFrame_delimit, afterFrame_delimit, headD_frameAt ha,
    headD_frameAt hs, Option.some.inj hy]

private theorem freeRaw_eq {s t Ir Ar x : List Bool} {srow : List Bool}
    {term : List (ℕ × Bool)} {I : List ℕ} {A : List (List Bool)} (hs : bitDecode s = some srow)
    (ht : bitDecode t = some term) (hI : bitDecode Ir = some I) (hA : bitDecode Ar = some A) :
    freeRaw (delimit s ++ (delimit t ++ (delimit Ir ++ Ar))) x =
      (occurs (decodeNat x) term || A.any fun a => flipAt I (decodeNat x) srow a) := by
  simp only [freeRaw, firstFrame_delimit, afterFrame_delimit, occurs]
  rw [anyF_decode (Q := fun l => decide (l.1 = decodeNat x)) ht,
    anyF_decode (Q := fun a => flipAt I (decodeNat x) srow a) hA]
  · intro a arow ha
    simp only [firstFrame_delimit, afterFrame_delimit]
    exact flipAt_raw_eq hI hs ha
  · intro l lit hl
    obtain ⟨hx, -⟩ := decode_pair_fields (b := lit.2) (a := lit.1) hl
    simp only [occursRaw, Option.some.inj hx]

private theorem rowRaw_eq {t Ir Ar s : List Bool} {term : List (ℕ × Bool)} {I : List ℕ}
    {A : List (List Bool)} {srow : List Bool} (ht : bitDecode t = some term)
    (hI : bitDecode Ir = some I) (hA : bitDecode Ar = some A) (hs : bitDecode s = some srow) :
    rowRaw (delimit t ++ (delimit Ir ++ Ar)) s =
      (!sat srow term || I.all fun x => occurs x term || A.any fun a => flipAt I x srow a) := by
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, satRaw_eq hs ht]
  rw [allF_decode (Q := fun x => occurs x term || A.any fun a => flipAt I x srow a) hI]
  intro x xv hx
  rw [freeRaw_eq hs ht hI hA, Option.some.inj hx]

private theorem termRaw_eq {Ir Ar t : List Bool} {I : List ℕ} {A : List (List Bool)}
    {term : List (ℕ × Bool)} (hI : bitDecode Ir = some I) (hA : bitDecode Ar = some A)
    (ht : bitDecode t = some term) : termRaw (delimit Ir ++ Ar) t = termOk A I term := by
  simp only [termRaw, afterFrame_delimit, termOk]
  rw [anyF_decode (P := fun t s => satRaw s t) (Q := fun s => sat s term) hA
      (fun s srow hs => satRaw_eq hs ht),
    allF_decode (Q := fun s => !sat s term || I.all fun x => occurs x term ||
      A.any fun a => flipAt I x s a) hA (fun s srow hs => rowRaw_eq ht hI hA hs)]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MinimumDisjunctiveNormalFormInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, A, K⟩ := i
  obtain ⟨E, I⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hA, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hE, hI⟩ := decode_pair_fields hw
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have ek : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have h0 : decodeNat [] = 0 := rfl
  simp only [checkRaw, check, MaximumLeafSpanningTree.ascending, id_eq]
  rw [allF_decode (Q := fun a => decide (a.length = n)) hA
      (fun a row ha => by rw [frameCountEq_decode ha, en]),
    frameLt_decode hE, frameCountEq_decode hA, frameCountEq_decode hI (firstFrame x),
    frameCountEq_decode hI [], en, ek, h0,
    all2_decode (Q := fun a b => decide (a < b)) hI (MaximumLeafSpanningTree.decode_shift hI hN)
      (fun u v a b hu hv => MaximumLeafSpanningTree.natLtRaw_eq [] hu hv),
    allF_decode (Q := fun t => t.all fun l => decide (l.1 < n)) hE (fun t term ht => by
      rw [allF_decode (Q := fun l => decide (l.1 < n)) ht]
      intro l lit hl
      obtain ⟨hl₁, -⟩ := decode_pair_fields (a := lit.1) (b := lit.2) hl
      rw [Option.some.inj hl₁, en]),
    allF_decode (Q := fun a => E.any fun t => sat a t) hA (fun a row ha => by
      rw [anyF_decode (Q := fun t => sat row t) hE (fun t term ht => satRaw_eq ha ht)]),
    allF_decode (Q := termOk A I) hE (fun t term ht => termRaw_eq hI hA ht)]

/-! ### The verifier is polynomial-time -/

private theorem polySatRaw {a t : List Bool → List Bool} (ha : IsPolyTime a)
    (ht : IsPolyTime t) : IsPolyTime fun s => satRaw (a s) (t s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyAllF (combine (fun p q => p == q) (polyHead (polyFrameAt (hA.comp hF) hF))
    (polyHead (hA.comp hA))) ha ht

/-- **The raw check is polynomial-time:** for polynomial-time maps `X` and `W` on bit strings,
so is `s ↦ checkRaw (X s) (W s)`. -/
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hOcc : IsPolyTime fun s => occursRaw (firstFrame s) (afterFrame s) :=
    polyNatEq (hA.comp hF) hF
  have hFlipAt : IsPolyTime fun s => flipAtRaw (firstFrame s) (afterFrame s) :=
    combine (fun p q => p != q)
      (combine (fun p q => p == q) (polyHead (polyFrameAt hA (hF.comp hF)))
        (polyHead (polyFrameAt hA (((hF.comp hA).comp hA).comp hF))))
      (polyNatEq hA ((hF.comp hA).comp hF))
  have hFlip : IsPolyTime fun s => allF flipAtRaw (delimit (afterFrame s) ++ firstFrame s)
      (firstFrame (afterFrame (afterFrame (afterFrame (firstFrame s))))) :=
    polyAllF hFlipAt (polyPack hA hF) ((((hF.comp hA).comp hA).comp hA).comp hF)
  have hFree : IsPolyTime fun s => freeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyAnyF hOcc hA ((hF.comp hA).comp hF))
      (polyAnyF (P := fun d a => allF flipAtRaw (delimit a ++ d)
        (firstFrame (afterFrame (afterFrame (afterFrame d))))) hFlip (polyPack hA hF)
        (((hF.comp hA).comp hA).comp hA))
  have hRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polySatRaw hA (hF.comp hF)))
      (polyAllF hFree (polyPack hA hF) ((hF.comp hA).comp hF))
  have hTerm : IsPolyTime fun s => termRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF (P := fun t s => satRaw s t) (polySatRaw hA hF) hA (hF.comp hA))
      (polyAllF hRow (polyPack hA hF) (hF.comp hA))
  have hN := hX.comp hF
  have hAr := (hX.comp hA).comp hF
  have hKr := (hX.comp hA).comp hA
  have hEr := hW.comp hF
  have hIr := hW.comp hA
  have c₁ := polyAllF (P := frameCountEq) (polyFrameCountEq hF hA) hN hAr
  have c₂ := polyNatLt (polyConst []) hKr
  have c₃ := polyNotB (polyFrameLt hKr hEr)
  have c₄ := polyAllF (P := fun N t => allF (fun N l => decide (decodeNat (firstFrame l) <
    decodeNat N)) N t) (polyAllF (polyNatLt (hA.comp hF) hF) hF hA) hN hEr
  have c₅ := polyAllF (P := fun E a => anyF satRaw a E) (polyAnyF (polySatRaw hF hA) hA hF) hEr hAr
  have c₆ := combine Bool.or (polyFrameCountEq (polyConst []) hAr)
    (combine Bool.and (polyFrameCountEq hN hIr)
      (combine Bool.or (polyFrameCountEq (polyConst []) hIr)
        (polyAll2 (P := MaximumLeafSpanningTree.natLtRaw)
          (polyNatLt (hA.comp hF) (hA.comp hA)) (polyConst []) hIr
          (polyAppend (hIr.comp hA) (hN.comp polyDelimit)))))
  have c₇ := polyAllF hTerm (polyPack hIr hAr) hEr
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and c₁ c₂) c₃) c₄) c₅) c₆) c₇

/-! ### The certificate is short -/

/-- **The certificate is short.** On a bit string `x` that decodes to a well-formed instance
`(n, A, K)`, and for a DNF expression `E` with at most `K` disjuncts over `u₀, …, u_{n-1}`, the
certificate `certificateOf (n, A, K) E` is at most `64 (|x| + 1)³` bits long. -/
private theorem length_certificateOf_le {x : List Bool} {i : MinimumDisjunctiveNormalFormInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {E : List (List (ℕ × Bool))}
    (hE : E.length ≤ i.2.2) (hvars : ∀ t ∈ E, ∀ l ∈ t, l.1 < i.1) :
    (bitEncode (certificateOf i E)).length ≤ 64 * (x.length + 1) ^ 3 := by
  obtain ⟨n, A, K⟩ := i
  obtain ⟨Np, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ap, Kp, rfl, hAp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨hlen, -⟩ := hw
  dsimp only at hE hvars hlen ⊢
  set L := (delimit Np ++ (delimit Ap ++ Kp)).length with hL
  have hAL : A.length ≤ L := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hAp
    simp only [hL, List.length_append, length_delimit]
    omega
  -- The disjuncts: at most `2 n` literals each, on variables below `n`.
  have hterms : ∀ t ∈ (certificateOf (n, A, K) E).1, t.length ≤ 2 * n ∧ ∀ l ∈ t, l.1 < n := by
    intro t ht
    simp only [certificateOf] at ht
    split_ifs at ht with hAK
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 ht
      refine ⟨by simp [minterm]; omega, fun l hl => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
      exact List.mem_range.1 hy
    · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
      have hv : ∀ l ∈ t₀.dedup, l.1 < n := fun l hl =>
        hvars t₀ (List.mem_filter.1 ht₀).1 l (List.mem_dedup.1 hl)
      refine ⟨?_, hv⟩
      have hsub : t₀.dedup.toFinset ⊆ Finset.range n ×ˢ (Finset.univ : Finset Bool) := by
        intro l hl
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
        exact hv l (List.mem_toFinset.1 hl)
      have := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (List.nodup_dedup t₀), Finset.card_product,
        Finset.card_range, Finset.card_univ, Fintype.card_bool] at this
      omega
  have hcount : (certificateOf (n, A, K) E).1.length ≤ A.length := by
    simp only [certificateOf]
    split_ifs with hAK
    · simp
    · rw [List.length_map]
      exact ((List.length_filter_le _ _).trans hE).trans (by omega)
  by_cases hA0 : A.length = 0
  · have he : (certificateOf (n, A, K) E).1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hi : (certificateOf (n, A, K) E).2 = [] := by simp [certificateOf, hA0]
    change (delimit (bitEncode (certificateOf (n, A, K) E).1) ++
      bitEncode (certificateOf (n, A, K) E).2).length ≤ _
    rw [he, hi]
    have h1 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc (delimit (bitEncode ([] : List (List (ℕ × Bool)))) ++ bitEncode ([] : List ℕ)).length
        = 1 := rfl
      _ ≤ 64 * (L + 1) ^ 3 := by omega
  · -- `n` is at most `L`: some row has length `n`.
    obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hA0)
    have hnL : n ≤ L := by
      have hs := sum_le_of_decode (List.length : List Bool → ℕ)
        (fun b r hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hAp
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) ha)
      rw [hlen a ha] at this
      simp only [hL, List.length_append, length_delimit]
      omega
    have hsize : ∀ y < n, y.size ≤ n := fun y hy =>
      Nat.size_le.mpr (hy.trans (Nat.lt_two_pow_self))
    -- A literal `(y, b)` takes `2 |y| + 2` bits, where `|y|` is the number of binary digits of `y`.
    have hlitlen (l : ℕ × Bool) : (bitEncode l).length = 2 * l.1.size + 2 := by
      obtain ⟨y, b⟩ := l
      change (delimit (bitEncode y) ++ [b]).length = _
      simp [length_delimit]
    have hlit : ∀ t ∈ (certificateOf (n, A, K) E).1, (bitEncode t).length ≤
        2 * n * (2 * (2 * n + 2) + 1) := by
      intro t ht
      obtain ⟨htl, htv⟩ := hterms t ht
      have := MaximumLeafSpanningTree.length_encode_list_le t (B := 2 * n + 2) (fun l hl => by
        rw [hlitlen]
        have := hsize l.1 (htv l hl)
        omega)
      exact this.trans (Nat.mul_le_mul_right _ htl)
    have hEc := MaximumLeafSpanningTree.length_encode_list_le _ hlit
    have hIc : (bitEncode (certificateOf (n, A, K) E).2).length ≤ n * (2 * n + 1) := by
      have hi : (certificateOf (n, A, K) E).2 = List.range n := by simp [certificateOf, hA0]
      rw [hi]
      exact Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ n
        (by simp) (fun y hy => List.mem_range.1 hy)
    change (delimit (bitEncode (certificateOf (n, A, K) E).1) ++
      bitEncode (certificateOf (n, A, K) E).2).length ≤ _
    rw [List.length_append, length_delimit]
    have h₁ : (certificateOf (n, A, K) E).1.length * (2 * (2 * n * (2 * (2 * n + 2) + 1)) + 1) ≤
        L * (2 * (2 * L * (2 * (2 * L + 2) + 1)) + 1) :=
      Nat.mul_le_mul (hcount.trans hAL) (by nlinarith)
    have h₂ : n * (2 * n + 1) ≤ L * (2 * L + 1) := Nat.mul_le_mul hnL (by omega)
    nlinarith

/-- **MINIMUM DISJUNCTIVE NORMAL FORM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumDisjunctiveNormalForm_mem_NP :
    minimumDisjunctiveNormalFormDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, verifyWith checkRaw,
    polyVerifyWith polyCheckRaw, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumDisjunctiveNormalFormInstance) x with
  | none => simp [minimumDisjunctiveNormalFormDec, verifyWith, hx]
  | some i =>
    simp only [minimumDisjunctiveNormalFormDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, E, hE, hvars, hsem⟩
      refine ⟨bitEncode (certificateOf i E), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw hE hvars
      · simp only [verifyWith, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
          checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hE hvars hsem
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verifyWith, hw] at hv
      | some c =>
        simp only [verifyWith, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm
