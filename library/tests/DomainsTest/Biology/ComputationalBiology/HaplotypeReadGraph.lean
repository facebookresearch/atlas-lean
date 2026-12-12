/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.HaplotypeReadGraph
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the read graph and minimal explaining haplotypes

Concrete checks, each unfolding the definitions directly, on the reads (alphabet `ℕ`, haplotype
length `3`)

* `ra = ⟨0, [1, 2]⟩`, `rb = ⟨1, [2, 3]⟩`, `rc = ⟨0, [4, 2]⟩`, `rd = ⟨1, [2]⟩`,
* `re = ⟨1, [5]⟩`.

In `R1 = {ra, rb, rc, rd}` the read `rd` is redundant, the read graph has the paths
`source → ra → rb → sink` and `source → rc → rb → sink`, the haplotypes `123` and `423` are
completely consistent, and a smallest explaining set has two haplotypes. The read `re` agrees
with no read starting before it.
-/

@[expose] public section

namespace HaplotypeReadGraphTest

open Digraph Domains.Biology.ComputationalBiology.HaplotypeReadGraph
open Domains.Biology.ComputationalBiology.HaplotypeReadGraph.AlignedRead

/-- The read `12` at position `0`. -/
def ra : AlignedRead ℕ := ⟨0, [1, 2]⟩
/-- The read `23` at position `1`. -/
def rb : AlignedRead ℕ := ⟨1, [2, 3]⟩
/-- The read `42` at position `0`. -/
def rc : AlignedRead ℕ := ⟨0, [4, 2]⟩
/-- The read `2` at position `1`. -/
def rd : AlignedRead ℕ := ⟨1, [2]⟩
/-- The read `5` at position `1`. -/
def re : AlignedRead ℕ := ⟨1, [5]⟩
/-- The read set `{ra, rb, rc, rd}`. -/
def R1 : Finset (AlignedRead ℕ) := {ra, rb, rc, rd}

/-! ### Reads -/

example : ra.start = 0 ∧ ra.seq = [1, 2] := ⟨rfl, rfl⟩
example : ra ≠ rc := by decide

example : ra.stop = 2 ∧ rb.stop = 3 ∧ rd.stop = 2 := ⟨rfl, rfl, rfl⟩

example : ra.letterAt 0 = some 1 ∧ ra.letterAt 1 = some 2 ∧ ra.letterAt 2 = none ∧
    rb.letterAt 0 = none ∧ rb.letterAt 2 = some 3 := by decide

example : ra.Overlaps rb := by decide
example : ¬ ra.Overlaps ⟨2, [3]⟩ := by decide
example : ¬ (⟨0, [1]⟩ : AlignedRead ℕ).Overlaps ⟨1, [1]⟩ := by decide

example : ra.AgreesWith rb := by decide
example : rb.AgreesWith ra := by decide
example : ¬ ra.AgreesWith rc := by decide
example : ¬ re.AgreesWith ra := by decide
/-- Reads that do not overlap agree vacuously. -/
example : ra.AgreesWith ⟨2, [9]⟩ := by decide

example : ra.Precedes rb := by decide
example : rc.Precedes rb := by decide
example : ¬ rb.Precedes ra := by decide
example : ¬ ra.Precedes rc := by decide
example : ¬ ra.Precedes re := by decide
example : ¬ ra.Precedes ⟨2, [3]⟩ := by decide

example : rd.IsRedundantIn R1 := by decide
example : ¬ ra.IsRedundantIn R1 := by decide
example : ¬ rb.IsRedundantIn R1 := by decide
/-- A read is never redundant because of itself. -/
example : ¬ rd.IsRedundantIn {rd} := by decide
/-- A covering read that disagrees does not make a read redundant. -/
example : ¬ re.IsRedundantIn {ra, rb, re} := by decide

example : irredundantReads R1 = {ra, rb, rc} := by decide
example : irredundantReads ({ra, rd} : Finset (AlignedRead ℕ)) = {ra} := by decide

example : IsValidReadSet 3 R1 := by decide
example : ¬ IsValidReadSet 2 R1 := by decide
example : ¬ IsValidReadSet 3 ({⟨0, []⟩} : Finset (AlignedRead ℕ)) := by decide

/-! ### The read graph -/

/-- `ra` as an irredundant read of `R1`. -/
def va : IrredundantRead R1 := ⟨ra, by decide⟩
/-- `rb` as an irredundant read of `R1`. -/
def vb : IrredundantRead R1 := ⟨rb, by decide⟩
/-- `rc` as an irredundant read of `R1`. -/
def vc : IrredundantRead R1 := ⟨rc, by decide⟩

example : Fintype.card (IrredundantRead R1) = 3 := by
  rw [Fintype.card_coe]
  decide

example : Fintype.card (ReadVertex (Fin 2)) = 4 := by decide
example : (Finset.univ : Finset (ReadVertex (Fin 1))) = {.source, .read 0, .sink} := by decide

example : (precedenceGraph R1).Adj va vb := by
  change ra.Precedes rb
  decide
example : ¬ (precedenceGraph R1).Adj vb va := by
  change ¬ rb.Precedes ra
  decide
example : ¬ (precedenceGraph R1).Adj va vc := by
  change ¬ ra.Precedes rc
  decide

theorem start_lt_of_transGen {R : Finset (AlignedRead ℕ)} {x y : IrredundantRead R}
    (h : Relation.TransGen (precedenceGraph R).Adj x y) : x.1.start < y.1.start := by
  induction h with
  | single h => exact h.1
  | tail _ h ih => exact ih.trans h.1

theorem adj_va_vb : (readGraph R1 3).Adj (.read va) (.read vb) := by
  refine ⟨by change ra.Precedes rb; decide, ?_⟩
  rintro ⟨x, h1, h2⟩
  have e1 := start_lt_of_transGen h1
  have e2 := start_lt_of_transGen h2
  change 0 < x.1.start at e1
  change x.1.start < 1 at e2
  omega

theorem adj_vc_vb : (readGraph R1 3).Adj (.read vc) (.read vb) := by
  refine ⟨by change rc.Precedes rb; decide, ?_⟩
  rintro ⟨x, h1, h2⟩
  have e1 := start_lt_of_transGen h1
  have e2 := start_lt_of_transGen h2
  change 0 < x.1.start at e1
  change x.1.start < 1 at e2
  omega

example : (readGraph R1 3).Adj .source (.read va) := (rfl : ra.start = 0)
example : ¬ (readGraph R1 3).Adj .source (.read vb) := by
  intro h
  change rb.start = 0 at h
  exact absurd h (by decide)
example : (readGraph R1 3).Adj (.read vb) .sink := (rfl : rb.stop = 3)
example : ¬ (readGraph R1 3).Adj (.read va) .sink := by
  intro h
  change ra.stop = 3 at h
  exact absurd h (by decide)
example : ¬ (readGraph R1 3).Adj (.read vb) (.read va) := by
  intro h
  have h1 : rb.Precedes ra := h.1
  exact absurd h1 (by decide)
example : ¬ (readGraph R1 3).Adj .source .sink := fun h => h
example : ¬ (readGraph R1 3).Adj (.read va) .source := fun h => h
/-- The read graph uses the haplotype length for the sink arcs. -/
example : ¬ (readGraph R1 4).Adj (.read vb) .sink := by
  intro h
  change rb.stop = 4 at h
  exact absurd h (by decide)

/-- In the read graph of `R1`, walks between read vertices increase the start position. -/
theorem start_lt_of_readGraph {x y : ReadVertex (IrredundantRead R1)}
    (h : Relation.TransGen (readGraph R1 3).Adj x y) :
    ∀ u v, x = .read u → y = .read v → u.1.start < v.1.start := by
  induction h with
  | single hxy =>
    intro u v hu hv
    subst hu hv
    exact hxy.1.1
  | @tail z w hxz hzw ih =>
    intro u v hu hv
    subst hu hv
    cases z with
    | source =>
      exfalso
      cases hxz with
      | single h => exact h
      | @tail b _ _ h => cases b <;> exact h
    | sink => exact absurd hzw (fun h => h)
    | read c => exact (ih u c rfl rfl).trans hzw.1.1

/-! ### Haplotypes -/

/-- The haplotype `123`. -/
def h123 : Fin 3 → ℕ := ![1, 2, 3]
/-- The haplotype `423`. -/
def h423 : Fin 3 → ℕ := ![4, 2, 3]

example : ContainsRead h123 ra ∧ ContainsRead h123 rb ∧ ContainsRead h123 rd := by decide
example : ¬ ContainsRead h123 rc := by decide
example : ContainsRead h423 rc ∧ ¬ ContainsRead h423 ra := by decide
/-- Containment is checked at the aligned position: `2` occurs in `123` but not at position
`0`. -/
example : ¬ ContainsRead h123 ⟨0, [2]⟩ := by decide

theorem consistent_h123 : IsCompletelyConsistent R1 3 h123 := by
  refine ⟨[.source, .read va, .read vb, .sink], ⟨⟨?_, rfl, rfl⟩, by decide⟩, ?_⟩
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨(rfl : ra.start = 0), adj_va_vb, (rfl : rb.stop = 3)⟩
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, reduceCtorEq, false_or, or_false,
      ReadVertex.read.injEq] at hr
    rcases hr with rfl | rfl
    · change ContainsRead h123 ra
      decide
    · change ContainsRead h123 rb
      decide

theorem consistent_h423 : IsCompletelyConsistent R1 3 h423 := by
  refine ⟨[.source, .read vc, .read vb, .sink], ⟨⟨?_, rfl, rfl⟩, by decide⟩, ?_⟩
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨(rfl : rc.start = 0), adj_vc_vb, (rfl : rb.stop = 3)⟩
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, reduceCtorEq, false_or, or_false,
      ReadVertex.read.injEq] at hr
    rcases hr with rfl | rfl
    · change ContainsRead h423 rc
      decide
    · change ContainsRead h423 rb
      decide

/-- A haplotype disagreeing with both reads that start at position `0` is not completely
consistent: every path from the source begins with such a read. -/
example : ¬ IsCompletelyConsistent R1 3 ![9, 9, 9] := by
  rintro ⟨p, ⟨⟨hch, hh, hl⟩, -⟩, hc⟩
  rcases p with _ | ⟨x, rest⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rcases rest with _ | ⟨v, rest⟩
    · simp at hl
    · rw [List.isChain_cons_cons] at hch
      cases v with
      | source => exact hch.1
      | sink => exact hch.1
      | read r =>
        have hstart : r.1.start = 0 := hch.1
        have hcr := hc r (by simp)
        obtain ⟨r, hr⟩ := r
        have hr' : r = ra ∨ r = rb ∨ r = rc := by
          have : r ∈ ({ra, rb, rc} : Finset (AlignedRead ℕ)) := by
            rw [show ({ra, rb, rc} : Finset (AlignedRead ℕ)) = irredundantReads R1 by decide]
            exact hr
          simpa using this
        rcases hr' with rfl | rfl | rfl
        · exact absurd hcr (by change ¬ ContainsRead ![9, 9, 9] ra; decide)
        · exact absurd hstart (by change ¬ rb.start = 0; decide)
        · exact absurd hcr (by change ¬ ContainsRead ![9, 9, 9] rc; decide)

example : IsExplainingSet ({h123, h423} : Set (Fin 3 → ℕ)) R1 := by
  intro r hr
  simp only [R1, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨h123, Or.inl rfl, by decide⟩
  · exact ⟨h123, Or.inl rfl, by decide⟩
  · exact ⟨h423, Or.inr rfl, by decide⟩
  · exact ⟨h423, Or.inr rfl, by decide⟩

example : ¬ IsExplainingSet ({h123} : Set (Fin 3 → ℕ)) R1 := by
  intro h
  obtain ⟨g, hg, hc⟩ := h rc (by decide)
  rw [Set.mem_singleton_iff] at hg
  subst hg
  exact absurd hc (by decide)

/-- A smallest explaining set of completely consistent haplotypes for `R1` has two haplotypes. -/
example : minExplainingSetSize R1 3 = 2 := by
  classical
  apply le_antisymm
  · refine Nat.sInf_le ⟨{h123, h423}, ?_, ?_, by decide⟩
    · intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl
      · exact consistent_h123
      · exact consistent_h423
    · intro r hr
      simp only [R1, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨h123, by simp, by decide⟩
      · exact ⟨h123, by simp, by decide⟩
      · exact ⟨h423, by simp, by decide⟩
      · exact ⟨h423, by simp, by decide⟩
  · rw [minExplainingSetSize]
    apply le_csInf
    · exact ⟨_, ⟨{h123, h423}, fun h hh => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl
        · exact consistent_h123
        · exact consistent_h423, fun r hr => by
        simp only [R1, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact ⟨h123, by simp, by decide⟩
        · exact ⟨h123, by simp, by decide⟩
        · exact ⟨h423, by simp, by decide⟩
        · exact ⟨h423, by simp, by decide⟩, rfl⟩⟩
    rintro k ⟨H, -, hex, rfl⟩
    by_contra hlt
    have hle : H.card ≤ 1 := by omega
    obtain ⟨g, hg, hga⟩ := hex ra (by decide)
    obtain ⟨g', hg', hgc⟩ := hex rc (by decide)
    have hgg : g = g' := Finset.card_le_one.mp hle g hg g' hg'
    subst hgg
    have e1 := hga 0 (by decide)
    have e2 := hgc 0 (by decide)
    have e3 : ra.letterAt ((0 : Fin 3) : ℕ) = rc.letterAt ((0 : Fin 3) : ℕ) := e1.trans e2.symm
    exact absurd e3 (by decide)

/-! ### Path relation between reads -/

example : (readReachability R1 3).Adj va vb := Relation.TransGen.single adj_va_vb

example : ¬ (readReachability R1 3).Adj vb va := fun h =>
  absurd (start_lt_of_readGraph h vb va rfl rfl) (by decide)

/-- Reads starting at the same position are not joined by a path. -/
example : ¬ (readReachability R1 3).Adj va vc := fun h =>
  absurd (start_lt_of_readGraph h va vc rfl rfl) (by decide)

/-! ### Further checks -/

/-- A read covered by a longer read with the same start that agrees with it is redundant. -/
example : (⟨0, [1]⟩ : AlignedRead ℕ).IsRedundantIn {⟨0, [1]⟩, ⟨0, [1, 2]⟩} := by decide

/-- Containment is checked at every aligned position: `15` at position `0` agrees with `123` only
at position `0`. -/
example : ¬ ContainsRead h123 ⟨0, [1, 5]⟩ := by decide

/-- The haplotype `923` contains `rb`, which lies on every path from the source to the sink, but
no read starting at position `0`, so it is not completely consistent. -/
example : ¬ IsCompletelyConsistent R1 3 ![9, 2, 3] := by
  rintro ⟨p, ⟨⟨hch, hh, hl⟩, -⟩, hc⟩
  rcases p with _ | ⟨x, rest⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rcases rest with _ | ⟨v, rest⟩
    · simp at hl
    · rw [List.isChain_cons_cons] at hch
      cases v with
      | source => exact hch.1
      | sink => exact hch.1
      | read r =>
        have hstart : r.1.start = 0 := hch.1
        have hcr := hc r (by simp)
        obtain ⟨r, hr⟩ := r
        have hr3 : r = ra ∨ r = rb ∨ r = rc := by
          have : r ∈ ({ra, rb, rc} : Finset (AlignedRead ℕ)) := by
            rw [show ({ra, rb, rc} : Finset (AlignedRead ℕ)) = irredundantReads R1 by decide]
            exact hr
          simpa using this
        rcases hr3 with rfl | rfl | rfl
        · exact absurd hcr (by change ¬ ContainsRead ![9, 2, 3] ra; decide)
        · exact absurd hstart (by change ¬ rb.start = 0; decide)
        · exact absurd hcr (by change ¬ ContainsRead ![9, 2, 3] rc; decide)

/-- The read `1` at position `0`. -/
def rs : AlignedRead ℕ := ⟨0, [1]⟩

/-- For haplotype length `2` no read of `{rs}` ends at the sink, so no haplotype is completely
consistent and the size of a smallest explaining set is `0` by convention. -/
example : minExplainingSetSize ({rs} : Finset (AlignedRead ℕ)) 2 = 0 := by
  rw [minExplainingSetSize, Nat.sInf_eq_zero]
  refine Or.inr (Set.eq_empty_iff_forall_notMem.mpr ?_)
  rintro k ⟨H, hH, hex, -⟩
  obtain ⟨h, hh, -⟩ := hex rs (Finset.mem_singleton_self _)
  obtain ⟨p, ⟨⟨hch, hhd, hl⟩, -⟩, -⟩ := hH h hh
  have hr : ∀ r : IrredundantRead ({rs} : Finset (AlignedRead ℕ)), r.1 = rs := fun r =>
    Finset.mem_singleton.mp (Finset.mem_filter.mp r.2).1
  have hout : ∀ (r : IrredundantRead ({rs} : Finset (AlignedRead ℕ))) y,
      ¬ (readGraph {rs} 2).Adj (.read r) y := by
    intro r y hy
    cases y with
    | source => exact hy
    | sink =>
      have h2 : r.1.stop = 2 := hy
      rw [hr r] at h2
      exact absurd h2 (by decide)
    | read r₂ =>
      have h1 : r.1.start < r₂.1.start := hy.1.1
      rw [hr r, hr r₂] at h1
      exact lt_irrefl _ h1
  rcases p with _ | ⟨x, rest⟩
  · simp at hhd
  · simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    rcases rest with _ | ⟨v, rest⟩
    · simp at hl
    · rw [List.isChain_cons_cons] at hch
      cases v with
      | source => exact hch.1
      | sink => exact hch.1
      | read r =>
        rcases rest with _ | ⟨w, rest⟩
        · simp at hl
        · rw [List.isChain_cons_cons] at hch
          exact hout r w hch.2.1

/-- The read `123` at position `0`. -/
def r1 : AlignedRead ℕ := ⟨0, [1, 2, 3]⟩
/-- The read `234` at position `1`. -/
def r2 : AlignedRead ℕ := ⟨1, [2, 3, 4]⟩
/-- The read `345` at position `2`. -/
def r3 : AlignedRead ℕ := ⟨2, [3, 4, 5]⟩
/-- The read set `{r1, r2, r3}`, in which every read precedes the later ones. -/
def R2 : Finset (AlignedRead ℕ) := {r1, r2, r3}
/-- `r1` as an irredundant read of `R2`. -/
def w1 : IrredundantRead R2 := ⟨r1, by decide⟩
/-- `r2` as an irredundant read of `R2`. -/
def w2 : IrredundantRead R2 := ⟨r2, by decide⟩
/-- `r3` as an irredundant read of `R2`. -/
def w3 : IrredundantRead R2 := ⟨r3, by decide⟩

theorem adj_w1_w2 : (readGraph R2 5).Adj (.read w1) (.read w2) := by
  refine ⟨by change r1.Precedes r2; decide, ?_⟩
  rintro ⟨x, h1, h2⟩
  have e1 := start_lt_of_transGen h1
  have e2 := start_lt_of_transGen h2
  change 0 < x.1.start at e1
  change x.1.start < 1 at e2
  omega

theorem adj_w2_w3 : (readGraph R2 5).Adj (.read w2) (.read w3) := by
  refine ⟨by change r2.Precedes r3; decide, ?_⟩
  rintro ⟨x, h1, h2⟩
  have e1 := start_lt_of_transGen h1
  have e2 := start_lt_of_transGen h2
  change 1 < x.1.start at e1
  change x.1.start < 2 at e2
  omega

/-- The arc `r1 → r3` of the precedence relation is left out of the read graph: the path
`r1 → r2 → r3` joins its ends. -/
example : (precedenceGraph R2).Adj w1 w3 ∧ ¬ (readGraph R2 5).Adj (.read w1) (.read w3) := by
  refine ⟨by change r1.Precedes r3; decide, ?_⟩
  rintro ⟨-, h⟩
  exact h ⟨w2, Relation.TransGen.single (by change r1.Precedes r2; decide),
    Relation.TransGen.single (by change r2.Precedes r3; decide)⟩

/-- Reads joined only through an intermediate read are joined by a path. -/
example : (readReachability R2 5).Adj w1 w3 :=
  Relation.TransGen.tail (Relation.TransGen.single adj_w1_w2) adj_w2_w3

/-- No read is joined to itself by a path. -/
example : ¬ (readReachability R1 3).Adj va va := fun h =>
  absurd (start_lt_of_readGraph h va va rfl rfl) (lt_irrefl _)

namespace Construction

/-! ### Construction-based complete consistency -/

-- Eriksson et al., "Viral population estimation using pyrosequencing", PLoS Comput. Biol. 4
-- (2008) e1000074, Results, "Haplotype reconstruction": a haplotype is completely consistent with
-- `R` "if the haplotype can be constructed from a subset of overlapping reads of R that agree on
-- their overlaps", and the Proposition: "The set of haplotypes completely consistent with a set of
-- reads is an explaining set for these reads if, and only if, every vertex of the read graph lies
-- on a directed path from the source to the sink." The definition is read here as: some `S ⊆ R`
-- whose reads agree pairwise, give `h` its letters, cover every position, and overlap along `h`
-- (each position `p > 0` lies in one read of `S` with `p - 1`). With this reading, the examples
-- below show that the Proposition's "only if" half fails (`Kb`), and that the constructible
-- haplotypes need not be those spelled by the paths from the source to the sink, even when every
-- vertex lies on such a path (`Kc`). The library definition `IsCompletelyConsistent` is the
-- path-based one.
def IsConstructible (R : Finset (AlignedRead ℕ)) (n : ℕ) (h : Fin n → ℕ) : Prop :=
  ∃ S ⊆ R, (∀ r ∈ S, ∀ r' ∈ S, r.AgreesWith r') ∧ (∀ r ∈ S, ContainsRead h r) ∧
    (∀ p : Fin n, ∃ r ∈ S, r.start ≤ p ∧ (p : ℕ) < r.stop) ∧
    ∀ p : Fin n, 0 < (p : ℕ) → ∃ r ∈ S, r.start < p ∧ (p : ℕ) < r.stop

-- The read `00` at position `0`.
def kx : AlignedRead ℕ := ⟨0, [0, 0]⟩
-- The read `001` at position `0`.
def kz : AlignedRead ℕ := ⟨0, [0, 0, 1]⟩
-- The read `00` at position `1`.
def ky : AlignedRead ℕ := ⟨1, [0, 0]⟩
-- The read `10` at position `0`.
def ku : AlignedRead ℕ := ⟨0, [1, 0]⟩
-- The reads of the first counterexample.
def Kb : Finset (AlignedRead ℕ) := {kx, kz, ky}
-- The reads of the second counterexample.
def Kc : Finset (AlignedRead ℕ) := {kx, kz, ky, ku}

/-! #### First counterexample: the "only if" half fails -/

example : irredundantReads Kb = {kz, ky} := by decide

theorem mem_Kb {r : AlignedRead ℕ} (hr : r ∈ irredundantReads Kb) : r = kz ∨ r = ky := by
  have : r ∈ ({kz, ky} : Finset (AlignedRead ℕ)) := by
    rw [show ({kz, ky} : Finset (AlignedRead ℕ)) = irredundantReads Kb by decide]
    exact hr
  simpa using this

-- No arc enters the vertex of `ky`, so it lies on no path from the source to the sink.
theorem not_mem_path_ky (r : IrredundantRead Kb) (hr : r.1 = ky) :
    ¬ ∃ p, (readGraph Kb 3).IsPathBetween .source .sink p ∧ .read r ∈ p := by
  rw [exists_isPathBetween_mem_iff readGraph_isAcyclic]
  rintro ⟨h, -⟩
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨z, -, hz⟩
  · cases h
  · cases z with
    | source =>
      have h0 : r.1.start = 0 := hz
      rw [hr] at h0
      exact absurd h0 (by decide)
    | sink => exact hz
    | read a =>
      have h1 : a.1.Precedes r.1 := hz.1
      rw [hr] at h1
      rcases mem_Kb a.2 with ha | ha <;> rw [ha] at h1 <;> exact absurd h1 (by decide)

theorem constructible_Kb_000 : IsConstructible Kb 3 ![0, 0, 0] :=
  ⟨{kx, ky}, by decide, by decide, by decide, by decide, by decide⟩

theorem constructible_Kb_001 : IsConstructible Kb 3 ![0, 0, 1] :=
  ⟨{kz}, by decide, by decide, by decide, by decide, by decide⟩

-- The constructible haplotypes `000` and `001` explain `Kb`, yet the vertex of `ky` lies on no
-- path from the source to the sink: the Proposition's "only if" half fails for them.
example : IsExplainingSet {h | IsConstructible Kb 3 h} Kb ∧
    ¬ ∀ v, ∃ p, (readGraph Kb 3).IsPathBetween .source .sink p ∧ v ∈ p := by
  refine ⟨fun r hr => ?_, fun hall => not_mem_path_ky ⟨ky, by decide⟩ rfl (hall _)⟩
  simp only [Kb, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, constructible_Kb_000, by decide⟩
  · exact ⟨_, constructible_Kb_001, by decide⟩
  · exact ⟨_, constructible_Kb_000, by decide⟩

/-! #### Second counterexample: the two definitions differ -/

example : irredundantReads Kc = {kz, ky, ku} := by decide

theorem mem_Kc {r : AlignedRead ℕ} (hr : r ∈ irredundantReads Kc) :
    r = kz ∨ r = ky ∨ r = ku := by
  have : r ∈ ({kz, ky, ku} : Finset (AlignedRead ℕ)) := by
    rw [show ({kz, ky, ku} : Finset (AlignedRead ℕ)) = irredundantReads Kc by decide]
    exact hr
  simpa using this

-- `kz` as an irredundant read of `Kc`.
def wz : IrredundantRead Kc := ⟨kz, by decide⟩
-- `ky` as an irredundant read of `Kc`.
def wy : IrredundantRead Kc := ⟨ky, by decide⟩
-- `ku` as an irredundant read of `Kc`.
def wu : IrredundantRead Kc := ⟨ku, by decide⟩

theorem adj_wu_wy : (readGraph Kc 3).Adj (.read wu) (.read wy) := by
  refine ⟨by change ku.Precedes ky; decide, ?_⟩
  rintro ⟨x, h1, h2⟩
  have e1 := start_lt_of_transGen h1
  have e2 := start_lt_of_transGen h2
  change 0 < x.1.start at e1
  change x.1.start < 1 at e2
  omega

theorem path_z : (readGraph Kc 3).IsPathBetween .source .sink [.source, .read wz, .sink] := by
  refine ⟨⟨?_, rfl, rfl⟩, by decide⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨(rfl : kz.start = 0), (rfl : kz.stop = 3)⟩

theorem path_uy :
    (readGraph Kc 3).IsPathBetween .source .sink [.source, .read wu, .read wy, .sink] := by
  refine ⟨⟨?_, rfl, rfl⟩, by decide⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨(rfl : ku.start = 0), adj_wu_wy, (rfl : ky.stop = 3)⟩

-- Every vertex of the read graph of `Kc` lies on a path from the source to the sink.
theorem forall_mem_path_Kc :
    ∀ v, ∃ p, (readGraph Kc 3).IsPathBetween .source .sink p ∧ v ∈ p := by
  intro v
  cases v with
  | source => exact ⟨_, path_z, by simp⟩
  | sink => exact ⟨_, path_z, by simp⟩
  | read r =>
    obtain ⟨r, hr⟩ := r
    rcases mem_Kc hr with rfl | rfl | rfl
    · exact ⟨_, path_z, by simp [wz]⟩
    · exact ⟨_, path_uy, by simp [wy]⟩
    · exact ⟨_, path_uy, by simp [wu]⟩

theorem consistent_001 : IsCompletelyConsistent Kc 3 ![0, 0, 1] := by
  refine ⟨_, path_z, fun r hr => ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, reduceCtorEq, false_or, or_false,
    ReadVertex.read.injEq] at hr
  subst hr
  change ContainsRead ![0, 0, 1] kz
  decide

theorem consistent_100 : IsCompletelyConsistent Kc 3 ![1, 0, 0] := by
  refine ⟨_, path_uy, fun r hr => ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, reduceCtorEq, false_or, or_false,
    ReadVertex.read.injEq] at hr
  rcases hr with rfl | rfl
  · change ContainsRead ![1, 0, 0] ku
    decide
  · change ContainsRead ![1, 0, 0] ky
    decide

-- `000` is spelled by no path from the source to the sink: every such path begins with `kz` or
-- `ku`, which `000` does not contain.
theorem not_consistent_000 : ¬ IsCompletelyConsistent Kc 3 ![0, 0, 0] := by
  rintro ⟨p, ⟨⟨hch, hh, hl⟩, -⟩, hc⟩
  rcases p with _ | ⟨x, rest⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rcases rest with _ | ⟨v, rest⟩
    · simp at hl
    · rw [List.isChain_cons_cons] at hch
      cases v with
      | source => exact hch.1
      | sink => exact hch.1
      | read r =>
        have hstart : r.1.start = 0 := hch.1
        have hcr := hc r (by simp)
        obtain ⟨r, hr⟩ := r
        rcases mem_Kc hr with rfl | rfl | rfl
        · exact absurd hcr (by change ¬ ContainsRead ![0, 0, 0] kz; decide)
        · exact absurd hstart (by change ¬ ky.start = 0; decide)
        · exact absurd hcr (by change ¬ ContainsRead ![0, 0, 0] ku; decide)

theorem constructible_Kc_000 : IsConstructible Kc 3 ![0, 0, 0] :=
  ⟨{kx, ky}, by decide, by decide, by decide, by decide, by decide⟩

theorem constructible_Kc_001 : IsConstructible Kc 3 ![0, 0, 1] :=
  ⟨{kz}, by decide, by decide, by decide, by decide, by decide⟩

theorem constructible_Kc_100 : IsConstructible Kc 3 ![1, 0, 0] :=
  ⟨{ku, ky}, by decide, by decide, by decide, by decide, by decide⟩

-- A letter of a contained read is the haplotype's letter.
theorem apply_eq_of_containsRead {h : Fin 3 → ℕ} {r : AlignedRead ℕ} (hc : ContainsRead h r)
    (p : Fin 3) {a : ℕ} (hp : r.letterAt p = some a) : h p = a := by
  have e := hc p (by rw [hp]; rfl)
  rw [hp] at e
  exact (Option.some.inj e).symm

theorem eq_001 {h : Fin 3 → ℕ} (hc : ContainsRead h kz) : h = ![0, 0, 1] := by
  funext i
  fin_cases i
  · exact apply_eq_of_containsRead (a := 0) hc 0 (by decide)
  · exact apply_eq_of_containsRead (a := 0) hc 1 (by decide)
  · exact apply_eq_of_containsRead (a := 1) hc 2 (by decide)

theorem eq_of_containsRead_ky {h : Fin 3 → ℕ} {a b : ℕ} (h0 : h 0 = a) (h1 : h 1 = b)
    (hc : ContainsRead h ky) : h = ![a, b, 0] := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact apply_eq_of_containsRead (a := 0) hc 2 (by decide)

-- The paths from the source to the sink spell exactly `001` and `100`.
theorem consistent_Kc {h : Fin 3 → ℕ} (hcons : IsCompletelyConsistent Kc 3 h) :
    h = ![0, 0, 1] ∨ h = ![1, 0, 0] := by
  obtain ⟨p, ⟨⟨hch, hh, hl⟩, -⟩, hc⟩ := hcons
  rcases p with _ | ⟨x, rest⟩
  · simp at hh
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  rcases rest with _ | ⟨v, rest⟩
  · simp at hl
  rw [List.isChain_cons_cons] at hch
  cases v with
  | source => exact absurd hch.1 (fun h => h)
  | sink => exact absurd hch.1 (fun h => h)
  | read r =>
    have hstart : r.1.start = 0 := hch.1
    have hcr := hc r (by simp)
    obtain ⟨r, hr⟩ := r
    rcases mem_Kc hr with rfl | rfl | rfl
    · exact Or.inl (eq_001 hcr)
    · exact absurd hstart (by change ¬ ky.start = 0; decide)
    · right
      rcases rest with _ | ⟨w, rest⟩
      · simp at hl
      rw [List.isChain_cons_cons] at hch
      cases w with
      | source => exact absurd hch.2.1 (fun h => h)
      | sink =>
        have : ku.stop = 3 := hch.2.1
        exact absurd this (by decide)
      | read r' =>
        have hpr : ku.Precedes r'.1 := hch.2.1.1
        have hcr' := hc r' (by simp)
        obtain ⟨r', hr'⟩ := r'
        rcases mem_Kc hr' with rfl | rfl | rfl
        · exact absurd (show ku.Precedes kz from hpr) (by decide)
        · exact eq_of_containsRead_ky
            (apply_eq_of_containsRead (r := ku) (a := 1) hcr 0 (by decide))
            (apply_eq_of_containsRead (r := ku) (a := 0) hcr 1 (by decide)) hcr'
        · exact absurd (show ku.Precedes ku from hpr) (by decide)

-- The constructible haplotypes are exactly `000`, `001` and `100`.
theorem constructible_Kc {h : Fin 3 → ℕ} (hcons : IsConstructible Kc 3 h) :
    h = ![0, 0, 0] ∨ h = ![0, 0, 1] ∨ h = ![1, 0, 0] := by
  obtain ⟨S, hS, -, hc, hcov, -⟩ := hcons
  obtain ⟨r₀, hr₀, h0, h0'⟩ := hcov 0
  obtain ⟨r₂, hr₂, h2, h2'⟩ := hcov 2
  have hm₀ := hS hr₀
  have hm₂ := hS hr₂
  simp only [Kc, Finset.mem_insert, Finset.mem_singleton] at hm₀ hm₂
  have c₀ := hc r₀ hr₀
  have c₂ := hc r₂ hr₂
  rcases hm₂ with rfl | rfl | rfl | rfl
  · exact absurd h2' (by decide)
  · exact Or.inr (Or.inl (eq_001 c₂))
  · rcases hm₀ with rfl | rfl | rfl | rfl
    · exact Or.inl (eq_of_containsRead_ky (apply_eq_of_containsRead (a := 0) c₀ 0 (by decide))
        (apply_eq_of_containsRead (a := 0) c₀ 1 (by decide)) c₂)
    · exact Or.inr (Or.inl (eq_001 c₀))
    · exact absurd h0 (by decide)
    · exact Or.inr (Or.inr (eq_of_containsRead_ky
        (apply_eq_of_containsRead (a := 1) c₀ 0 (by decide))
        (apply_eq_of_containsRead (a := 0) c₀ 1 (by decide)) c₂))
  · exact absurd h2' (by decide)

-- Every vertex of the read graph of `Kc` lies on a path from the source to the sink, yet the
-- haplotypes spelled by those paths are `001` and `100`, while the constructible ones are `000`,
-- `001` and `100`.
example : (∀ v, ∃ p, (readGraph Kc 3).IsPathBetween .source .sink p ∧ v ∈ p) ∧
    {h | IsCompletelyConsistent Kc 3 h} = {![0, 0, 1], ![1, 0, 0]} ∧
    {h | IsConstructible Kc 3 h} = {![0, 0, 0], ![0, 0, 1], ![1, 0, 0]} := by
  refine ⟨forall_mem_path_Kc, Set.ext fun h => ⟨consistent_Kc, ?_⟩,
    Set.ext fun h => ⟨constructible_Kc, ?_⟩⟩
  · rintro (rfl | rfl)
    · exact consistent_001
    · exact consistent_100
  · rintro (rfl | rfl | rfl)
    · exact constructible_Kc_000
    · exact constructible_Kc_001
    · exact constructible_Kc_100

example : ¬ IsCompletelyConsistent Kc 3 ![0, 0, 0] := not_consistent_000

end Construction

end HaplotypeReadGraphTest
