/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharactersDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.CliqueFixedFractionHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to MAXIMUM COMPATIBLE CHARACTER SET for binary characters

This module proves `satDec_polyManyOneRed_maximumCompatibleBinaryCharacters`: SAT reduces to
MAXIMUM COMPATIBLE CHARACTER SET for binary characters.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharacters

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Bioinformatics.Phylogenetics.Splits (FourGametes)
open CliqueFixedFraction (CliqueFixedFractionInstance)

-- The construction. A graph `(n, E)` becomes `n` characters, one per vertex, on two species in
-- state `0` everywhere and three species for each pair `i < j` of vertices that are not joined:
-- one in state `1` at `i` only, one at `j` only, and one at both. Two characters then show all
-- four gametes exactly when their vertices are distinct and not joined, so the sets of pairwise
-- compatible characters are the cliques, and the bound is `⌈n / 2⌉`.

-- The positions of the entries that keep `E` from being a simple edge list on `0, …, n - 1`: an
-- endpoint out of range, a loop, or another position holding the same edge in either
-- orientation.
private def faults (g : CliqueFixedFractionInstance) : List ℕ :=
  g.2.zipIdx.flatMap fun p =>
    (if decide (p.1.1 < g.1) && decide (p.1.2 < g.1) && !decide (p.1.1 = p.1.2) then []
      else [p.2]) ++
    g.2.zipIdx.flatMap fun q =>
      if !decide (q.2 = p.2) && ((decide (q.1.1 = p.1.1) && decide (q.1.2 = p.1.2)) ||
          (decide (q.1.1 = p.1.2) && decide (q.1.2 = p.1.1))) then [p.2] else []

-- The edge list is simple, and there are at most `2 |E| + 2` vertices, as in every graph with a
-- clique on half of its vertices.
private def fits (g : CliqueFixedFractionInstance) : Bool :=
  decide ((faults g).length = 0) && decide (g.1 < g.2.length + g.2.length + 3)

-- The vertices the construction uses.
private def width (g : CliqueFixedFractionInstance) : ℕ := if fits g then g.1 else 0

-- The entries of an edge list equal to `(i, j)` or to `(j, i)`.
private def hits (t : List (ℕ × ℕ) × ℕ × ℕ) : List (ℕ × ℕ) :=
  t.1.flatMap fun e =>
    if decide (e.1 = t.2.1) && decide (e.2 = t.2.2) then [e]
    else if decide (e.1 = t.2.2) && decide (e.2 = t.2.1) then [e] else []

-- The pairs `i < j` of vertices that are not joined.
private def gaps (g : CliqueFixedFractionInstance) : List (ℕ × ℕ) :=
  (List.range (width g)).flatMap fun i => (List.range (width g)).flatMap fun j =>
    if decide (i < j) && decide ((hits (g.2, i, j)).length = 0) then [(i, j)] else []

-- The states of the character of vertex `v`.
private def column (g : CliqueFixedFractionInstance) (v : ℕ) : List Bool :=
  false :: false :: (gaps g).flatMap fun p =>
    [decide (v = p.1), decide (v = p.2), decide (v = p.1) || decide (v = p.2)]

private def out (g : CliqueFixedFractionInstance) : MaximumCompatibleBinaryCharactersInstance :=
  ((gaps g).length * 3 + 2, (List.range (width g)).map (column g), (width g + 1) / 2)

-- The instance of a graph; graphs that do not fit go to an instance without species.
private def image (g : CliqueFixedFractionInstance) : MaximumCompatibleBinaryCharactersInstance :=
  if fits g then out g else (0, [], 0)

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := CliqueFixedFractionInstance) x).elim
    ((0, [], 0) : MaximumCompatibleBinaryCharactersInstance) image)

/-! ### Polynomial time -/

private theorem polyFaults : PolyRaw faults := by
  -- `r = (g, ((e₁, e₂), a))`: the instance and an entry with its position.
  have hn : PolyRaw fun r : CliqueFixedFractionInstance × ((ℕ × ℕ) × ℕ) => r.1.1 :=
    PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have he₁ : PolyRaw fun r : CliqueFixedFractionInstance × ((ℕ × ℕ) × ℕ) => r.2.1.1 :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.fst
  have he₂ : PolyRaw fun r : CliqueFixedFractionInstance × ((ℕ × ℕ) × ℕ) => r.2.1.2 :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.snd
  have ha : PolyRaw fun r : CliqueFixedFractionInstance × ((ℕ × ℕ) × ℕ) => r.2.2 :=
    PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have hloop := PolyRaw.comp (PolyRaw.pair he₁ he₂) PolyRaw.natEq
  have hown : PolyRaw fun r : CliqueFixedFractionInstance × ((ℕ × ℕ) × ℕ) =>
      if decide (r.2.1.1 < r.1.1) && decide (r.2.1.2 < r.1.1) && !decide (r.2.1.1 = r.2.1.2)
      then [] else [r.2.2] :=
    PolyRaw.ite (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·)
      (PolyRaw.comp (PolyRaw.pair he₁ hn) PolyRaw.natLt)
      (PolyRaw.comp (PolyRaw.pair he₂ hn) PolyRaw.natLt))
      (PolyRaw.boolOp (fun b _ => !b) hloop hloop)) PolyRaw.nil (PolyRaw.singleton ha)
  -- `s = (r, ((f₁, f₂), b))`: the context and a second entry with its position.
  have sf₁ : PolyRaw fun s : (CliqueFixedFractionInstance × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
      s.2.1.1 := PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.fst
  have sf₂ : PolyRaw fun s : (CliqueFixedFractionInstance × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
      s.2.1.2 := PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.snd
  have sb : PolyRaw fun s : (CliqueFixedFractionInstance × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
      s.2.2 := PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have se₁ : PolyRaw fun s : (CliqueFixedFractionInstance × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
      s.1.2.1.1 := PolyRaw.comp (f := fun s : (CliqueFixedFractionInstance × ((ℕ × ℕ) × ℕ)) ×
        ((ℕ × ℕ) × ℕ) => s.1) PolyRaw.fst he₁
  have se₂ : PolyRaw fun s : (CliqueFixedFractionInstance × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
      s.1.2.1.2 := PolyRaw.comp (f := fun s : (CliqueFixedFractionInstance × ((ℕ × ℕ) × ℕ)) ×
        ((ℕ × ℕ) × ℕ) => s.1) PolyRaw.fst he₂
  have sa : PolyRaw fun s : (CliqueFixedFractionInstance × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
      s.1.2.2 := PolyRaw.comp (f := fun s : (CliqueFixedFractionInstance × ((ℕ × ℕ) × ℕ)) ×
        ((ℕ × ℕ) × ℕ) => s.1) PolyRaw.fst ha
  have hsame := PolyRaw.comp (PolyRaw.pair sb sa) PolyRaw.natEq
  have hother : PolyRaw fun r : CliqueFixedFractionInstance × ((ℕ × ℕ) × ℕ) =>
      r.1.2.zipIdx.flatMap fun q =>
        if !decide (q.2 = r.2.2) && ((decide (q.1.1 = r.2.1.1) && decide (q.1.2 = r.2.1.2)) ||
            (decide (q.1.1 = r.2.1.2) && decide (q.1.2 = r.2.1.1))) then [r.2.2] else [] :=
    PolyRaw.listFlatMap (h := fun r : CliqueFixedFractionInstance × ((ℕ × ℕ) × ℕ) => r.1.2.zipIdx)
      (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.zipIdx)
      (PolyRaw.ite (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (fun b _ => !b) hsame hsame)
        (PolyRaw.boolOp (· || ·)
          (PolyRaw.boolOp (· && ·) (PolyRaw.comp (PolyRaw.pair sf₁ se₁) PolyRaw.natEq)
            (PolyRaw.comp (PolyRaw.pair sf₂ se₂) PolyRaw.natEq))
          (PolyRaw.boolOp (· && ·) (PolyRaw.comp (PolyRaw.pair sf₁ se₂) PolyRaw.natEq)
            (PolyRaw.comp (PolyRaw.pair sf₂ se₁) PolyRaw.natEq))))
        (PolyRaw.singleton sa) PolyRaw.nil)
  exact PolyRaw.listFlatMap (h := fun g : CliqueFixedFractionInstance => g.2.zipIdx)
    (PolyRaw.comp PolyRaw.snd PolyRaw.zipIdx) (PolyRaw.append hown hother)

private theorem polyFits : PolyRaw fits := by
  have hadd : PolyRaw fun p : ℕ × ℕ => p.1 + p.2 := BinaryNatArith.natAdd_raw
  have hlen : PolyRaw fun g : CliqueFixedFractionInstance => g.2.length :=
    PolyRaw.comp PolyRaw.snd PolyRaw.length
  have hbound : PolyRaw fun g : CliqueFixedFractionInstance => g.2.length + g.2.length + 3 :=
    PolyRaw.comp (PolyRaw.comp (PolyRaw.comp (PolyRaw.comp (PolyRaw.pair hlen hlen) hadd)
      PolyRaw.succ) PolyRaw.succ) PolyRaw.succ
  exact PolyRaw.boolOp (· && ·)
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp polyFaults PolyRaw.length)
      (PolyRaw.const 0)) PolyRaw.natEq)
    (PolyRaw.comp (PolyRaw.pair PolyRaw.fst hbound) PolyRaw.natLt)

private theorem polyWidth : PolyRaw width :=
  PolyRaw.ite polyFits PolyRaw.fst (PolyRaw.const 0)

private theorem width_le (g : CliqueFixedFractionInstance) :
    width g ≤ 2 * (bitEncode g).length + 2 := by
  have hE : g.2.length ≤ (bitEncode g).length :=
    (PolyRaw.length_le_encode_list g.2).trans (by
      simp only [PolyRaw.encode_prod g, List.length_append, Nat.le_add_left])
  unfold width
  split_ifs with h
  · have hb := ((Bool.and_eq_true _ _).mp h).2
    rw [decide_eq_true_eq] at hb
    omega
  · exact Nat.zero_le _

private theorem polyHits : PolyRaw hits := by
  -- `r = ((E, i, j), e)`.
  have hi : PolyRaw fun r : (List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ) => r.1.2.1 :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.fst
  have hj : PolyRaw fun r : (List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ) => r.1.2.2 :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd
  have he₁ : PolyRaw fun r : (List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ) => r.2.1 :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have he₂ : PolyRaw fun r : (List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ) => r.2.2 :=
    PolyRaw.comp PolyRaw.snd PolyRaw.snd
  exact PolyRaw.listFlatMap (h := fun t : List (ℕ × ℕ) × ℕ × ℕ => t.1) PolyRaw.fst
    (PolyRaw.ite (PolyRaw.boolOp (· && ·) (PolyRaw.comp (PolyRaw.pair he₁ hi) PolyRaw.natEq)
        (PolyRaw.comp (PolyRaw.pair he₂ hj) PolyRaw.natEq)) (PolyRaw.singleton PolyRaw.snd)
      (PolyRaw.ite (PolyRaw.boolOp (· && ·) (PolyRaw.comp (PolyRaw.pair he₁ hj) PolyRaw.natEq)
        (PolyRaw.comp (PolyRaw.pair he₂ hi) PolyRaw.natEq)) (PolyRaw.singleton PolyRaw.snd)
        PolyRaw.nil))

private theorem polyGaps : PolyRaw gaps := by
  -- `s = ((g, i), j)`.
  have hi : PolyRaw fun s : (CliqueFixedFractionInstance × ℕ) × ℕ => s.1.2 :=
    PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hj : PolyRaw fun s : (CliqueFixedFractionInstance × ℕ) × ℕ => s.2 := PolyRaw.snd
  have hE : PolyRaw fun s : (CliqueFixedFractionInstance × ℕ) × ℕ => s.1.1.2 :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd
  have hfree := PolyRaw.comp (PolyRaw.pair (PolyRaw.comp (PolyRaw.comp
    (PolyRaw.pair hE (PolyRaw.pair hi hj)) polyHits) PolyRaw.length) (PolyRaw.const 0))
    PolyRaw.natEq
  have hcell := PolyRaw.ite (PolyRaw.boolOp (· && ·)
    (PolyRaw.comp (PolyRaw.pair hi hj) PolyRaw.natLt) hfree)
    (PolyRaw.singleton (PolyRaw.pair hi hj)) PolyRaw.nil
  have hbound : ∀ p : CliqueFixedFractionInstance × ℕ, width p.1 ≤
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval (bitEncode p).length := by
    intro p
    have h₁ := width_le p.1
    have h₂ : (bitEncode p.1).length ≤ (bitEncode p).length := by
      rw [PolyRaw.encode_prod p, List.length_append, length_delimit]
      omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  exact PolyRaw.listFlatMap (h := fun g : CliqueFixedFractionInstance => List.range (width g))
    (PolyRaw.range polyWidth (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) fun g => by
      simpa using width_le g)
    (PolyRaw.listFlatMap (h := fun p : CliqueFixedFractionInstance × ℕ => List.range (width p.1))
      (PolyRaw.range (PolyRaw.comp PolyRaw.fst polyWidth) _ hbound) hcell)

private theorem polyColumn :
    PolyRaw fun p : CliqueFixedFractionInstance × ℕ => column p.1 p.2 := by
  -- `s = ((g, v), (i, j))`.
  have hv : PolyRaw fun s : (CliqueFixedFractionInstance × ℕ) × (ℕ × ℕ) => s.1.2 :=
    PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have h₁ := PolyRaw.comp (PolyRaw.pair hv (PolyRaw.comp PolyRaw.snd PolyRaw.fst)) PolyRaw.natEq
  have h₂ := PolyRaw.comp (PolyRaw.pair hv (PolyRaw.comp PolyRaw.snd PolyRaw.snd)) PolyRaw.natEq
  exact PolyRaw.cons (PolyRaw.const false) (PolyRaw.cons (PolyRaw.const false)
    (PolyRaw.listFlatMap (h := fun p : CliqueFixedFractionInstance × ℕ => gaps p.1)
      (PolyRaw.comp PolyRaw.fst polyGaps)
      (PolyRaw.cons h₁ (PolyRaw.cons h₂ (PolyRaw.singleton (PolyRaw.boolOp (· || ·) h₁ h₂))))))

private theorem polyImage : PolyRaw image := by
  have hmul : PolyRaw fun p : ℕ × ℕ => p.1 * p.2 := BinaryNatArith.natMul_raw
  have hdiv : PolyRaw fun p : ℕ × ℕ => p.1 / p.2 := BinaryNatArith.natDiv_raw
  have hout : PolyRaw out := PolyRaw.pair (PolyRaw.comp (PolyRaw.comp (PolyRaw.comp (PolyRaw.pair
      (PolyRaw.comp polyGaps PolyRaw.length) (PolyRaw.const 3)) hmul) PolyRaw.succ) PolyRaw.succ)
    (PolyRaw.pair
      (PolyRaw.listMap (h := fun g : CliqueFixedFractionInstance => List.range (width g))
        (PolyRaw.range polyWidth (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) fun g => by
          simpa using width_le g) polyColumn)
      (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp polyWidth PolyRaw.succ) (PolyRaw.const 2)) hdiv))
  exact PolyRaw.ite polyFits hout (PolyRaw.const _)

private theorem polyReduce : IsPolyTime reduce :=
  IsPolyTime.comp (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)))
    polyImage _) MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-! ### The simple edge lists -/

private theorem faults_eq_nil {g : CliqueFixedFractionInstance} :
    faults g = [] ↔ CliqueFixedFraction.WellFormed g := by
  obtain ⟨n, E⟩ := g
  have hz : ∀ {x : (ℕ × ℕ) × ℕ}, x ∈ E.zipIdx ↔ E[x.2]? = some x.1 :=
    List.mem_zipIdx_iff_getElem?
  simp only [faults, List.flatMap_eq_nil_iff, List.append_eq_nil_iff, ite_eq_left_iff,
    ite_eq_right_iff, reduceCtorEq, imp_false, Bool.not_eq_true, Prod.forall]
  constructor
  · intro h
    have hown : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
      intro e he
      obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp he
      have := (h e.1 e.2 a (hz.mpr ha)).1
      simpa using this
    have hpair : ∀ (a b : ℕ) (x y : ℕ × ℕ), E[a]? = some x → E[b]? = some y → b ≠ a →
        ¬(y = x ∨ y = (x.2, x.1)) := by
      intro a b x y ha hb hab hyx
      have := (h x.1 x.2 a (hz.mpr ha)).2 y.1 y.2 b (hz.mpr hb)
      simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at this
      rcases hyx with rfl | rfl <;> simp_all
    refine ⟨List.nodup_iff_getElem?_ne_getElem?.mpr fun i j hij hj hE => ?_, fun e he => ?_⟩
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (by simp [List.getElem?_eq_getElem hj] :
        (E[j]?).isSome)
      exact hpair i j y y (hE.trans hy) hy (by omega) (Or.inl rfl)
    · obtain ⟨h₁, h₂, h₃⟩ := hown e he
      refine ⟨h₁, h₂, h₃, fun hsw => ?_⟩
      obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp he
      obtain ⟨b, hb⟩ := List.mem_iff_getElem?.mp hsw
      by_cases hab : b = a
      · subst hab
        rw [ha] at hb
        simp only [Option.some.injEq, Prod.ext_iff] at hb
        exact h₃ hb.1
      · exact hpair a b e _ ha hb hab (Or.inr rfl)
  · rintro ⟨hnd, hall⟩ e₁ e₂ a ha
    have he : (e₁, e₂) ∈ E := List.mem_of_getElem? (hz.mp ha)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hall _ he
    refine ⟨by simpa using ⟨h₁, h₂, h₃⟩, fun f₁ f₂ b hb => ?_⟩
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]
    by_cases hab : b = a
    · exact Or.inl hab
    · refine Or.inr ⟨?_, ?_⟩
      · by_contra hc
        push Not at hc
        obtain ⟨rfl, rfl⟩ := hc
        obtain ⟨hb₁, hb₂⟩ := List.getElem?_eq_some_iff.mp (hz.mp hb)
        obtain ⟨ha₁, ha₂⟩ := List.getElem?_eq_some_iff.mp (hz.mp ha)
        exact hab ((hnd.getElem_inj_iff).mp (hb₂.trans ha₂.symm))
      · by_contra hc
        push Not at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact h₄ (List.mem_of_getElem? (hz.mp hb))

private theorem fits_iff {g : CliqueFixedFractionInstance} :
    fits g = true ↔ CliqueFixedFraction.WellFormed g ∧ g.1 < g.2.length + g.2.length + 3 := by
  simp [fits, List.length_eq_zero_iff, faults_eq_nil]

-- A clique on half of the vertices has more vertices than a star of `E` can join.
private theorem not_feasible {g : CliqueFixedFractionInstance}
    (hn : g.2.length + g.2.length + 3 ≤ g.1) :
    ¬CliqueFixedFraction.CliqueFixedFractionFeasible 1 2 g := by
  classical
  rintro ⟨k, hk, s, hs⟩
  rw [SimpleGraph.isNClique_iff] at hs
  obtain ⟨hcl, rfl⟩ := hs
  obtain ⟨u, hu⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
  have hle : (s.erase u).card ≤ g.2.toFinset.card := by
    refine Finset.card_le_card_of_injOn
      (fun v => if ((u : ℕ), (v : ℕ)) ∈ g.2 then ((u : ℕ), (v : ℕ)) else ((v : ℕ), (u : ℕ)))
      (fun v hv => ?_) (fun v hv w hw hvw => ?_)
    · have hv' := Finset.mem_erase.mp hv
      have hadj := hcl hu hv'.2 (Ne.symm hv'.1)
      simp only [CliqueFixedFraction.Graph, Cslib.Complexity.Karp.edgeGraph,
        SimpleGraph.fromRel_adj] at hadj
      simp only [Finset.mem_coe, List.mem_toFinset]
      split_ifs with h
      · exact h
      · exact hadj.2.resolve_left h
    · have hv' := Finset.mem_erase.mp hv
      have hw' := Finset.mem_erase.mp hw
      have hu' : (u : ℕ) ≠ v := fun h => hv'.1 (Fin.ext h.symm)
      have hu'' : (u : ℕ) ≠ w := fun h => hw'.1 (Fin.ext h.symm)
      simp only at hvw
      split_ifs at hvw <;> simp only [Prod.mk.injEq] at hvw <;> exact Fin.ext (by omega)
  have := List.toFinset_card_le g.2
  rw [Finset.card_erase_of_mem hu] at hle
  omega

/-! ### The characters -/

-- The species, as functions from the vertices to the states.
private def species (g : CliqueFixedFractionInstance) : List (ℕ → Bool) :=
  (fun _ => false) :: (fun _ => false) :: (gaps g).flatMap fun p =>
    [fun v => decide (v = p.1), fun v => decide (v = p.2),
      fun v => decide (v = p.1) || decide (v = p.2)]

private theorem column_eq (g : CliqueFixedFractionInstance) (v : ℕ) :
    column g v = (species g).map fun r => r v := by
  simp [column, species, List.map_flatMap]

private theorem length_species (g : CliqueFixedFractionInstance) :
    (species g).length = (gaps g).length * 3 + 2 := by
  simp only [species, List.length_cons]
  generalize gaps g = l
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

private theorem hits_eq_nil {E : List (ℕ × ℕ)} {i j : ℕ} :
    hits (E, i, j) = [] ↔ (i, j) ∉ E ∧ (j, i) ∉ E := by
  rw [hits, List.flatMap_eq_nil_iff]
  constructor
  · intro h
    refine ⟨fun hm => ?_, fun hm => ?_⟩ <;> have := h _ hm <;> simp at this
  · intro h e he
    have h₁ : e ≠ (i, j) := fun he' => h.1 (he' ▸ he)
    have h₂ : e ≠ (j, i) := fun he' => h.2 (he' ▸ he)
    simp only [Prod.ext_iff, ne_eq, not_and] at h₁ h₂
    split_ifs with hc hc'
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact absurd hc.2 (h₁ hc.1)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
      exact absurd hc'.2 (h₂ hc'.1)
    · rfl

private theorem mem_gaps {g : CliqueFixedFractionInstance} {p : ℕ × ℕ} :
    p ∈ gaps g ↔ p.1 < p.2 ∧ p.2 < width g ∧ p ∉ g.2 ∧ (p.2, p.1) ∉ g.2 := by
  obtain ⟨i, j⟩ := p
  simp only [gaps, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i', hi', j', hj', h⟩
    split_ifs at h with hc
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_eq_zero_iff, hits_eq_nil] at hc
      exact ⟨hc.1, hj', hc.2⟩
    · simp at h
  · rintro ⟨hij, hj, hn⟩
    refine ⟨i, by omega, j, hj, ?_⟩
    have hc : (decide (i < j) && decide ((hits (g.2, i, j)).length = 0)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_eq_zero_iff, hits_eq_nil]
      exact ⟨hij, hn⟩
    simp only [hc, ↓reduceIte, List.mem_singleton]

private theorem mem_species {g : CliqueFixedFractionInstance} {r : ℕ → Bool} :
    r ∈ species g ↔ r = (fun _ => false) ∨ ∃ p ∈ gaps g, r = (fun v => decide (v = p.1)) ∨
      r = (fun v => decide (v = p.2)) ∨ r = fun v => decide (v = p.1) || decide (v = p.2) := by
  simp only [species, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false, or_self_left]

-- Two characters show all four gametes exactly when their vertices form a gap.
private theorem gametes_iff (g : CliqueFixedFractionInstance) (u v : ℕ) :
    (∀ b c : Bool, ∃ r ∈ species g, r u = b ∧ r v = c) ↔ (u, v) ∈ gaps g ∨ (v, u) ∈ gaps g := by
  constructor
  · intro h
    have hne : u ≠ v := by
      rintro rfl
      obtain ⟨r, -, hu, hv⟩ := h true false
      exact absurd (hu.symm.trans hv) (by decide)
    obtain ⟨r, hr, hu, hv⟩ := h true true
    rcases mem_species.mp hr with rfl | ⟨p, hp, rfl | rfl | rfl⟩
    · simp at hu
    · simp only [decide_eq_true_eq] at hu hv
      exact absurd (hu.trans hv.symm) hne
    · simp only [decide_eq_true_eq] at hu hv
      exact absurd (hu.trans hv.symm) hne
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl hp
      · exact Or.inr hp
      · exact absurd rfl hne
  · intro h b c
    obtain ⟨p, hp, hpu⟩ : ∃ p ∈ gaps g, (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u) :=
      h.elim (fun h => ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩) fun h => ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩
    have hlt := (mem_gaps.mp hp).1
    have h₀ : (fun _ : ℕ => false) ∈ species g := mem_species.mpr (Or.inl rfl)
    have h₁ : (fun w => decide (w = p.1)) ∈ species g :=
      mem_species.mpr (Or.inr ⟨p, hp, Or.inl rfl⟩)
    have h₂ : (fun w => decide (w = p.2)) ∈ species g :=
      mem_species.mpr (Or.inr ⟨p, hp, Or.inr (Or.inl rfl)⟩)
    have h₃ : (fun w => decide (w = p.1) || decide (w = p.2)) ∈ species g :=
      mem_species.mpr (Or.inr ⟨p, hp, Or.inr (Or.inr rfl)⟩)
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hpu <;> cases b <;> cases c
    · exact ⟨_, h₀, rfl, rfl⟩
    · exact ⟨_, h₂, by simpa using hlt.ne, by simp⟩
    · exact ⟨_, h₁, by simp, by simpa using hlt.ne'⟩
    · exact ⟨_, h₃, by simp, by simp⟩
    · exact ⟨_, h₀, rfl, rfl⟩
    · exact ⟨_, h₁, by simpa using hlt.ne', by simp⟩
    · exact ⟨_, h₂, by simp, by simpa using hlt.ne⟩
    · exact ⟨_, h₃, by simp, by simp⟩

private theorem fourGametes_iff (g : CliqueFixedFractionInstance) (j k : Character (out g)) :
    FourGametes (character (out g) j) (character (out g) k) ↔
      (j.val, k.val) ∈ gaps g ∨ (k.val, j.val) ∈ gaps g := by
  rw [← gametes_iff]
  have hlen : (out g).1 = (species g).length := (length_species g).symm
  have hch : ∀ (j : Character (out g)) (x : Fin (out g).1),
      character (out g) j x = ((species g)[x.val]'(hlen ▸ x.isLt)) j.val := by
    intro j x
    have hcol : ∀ l : List (List Bool), l = (List.range (width g)).map (column g) →
        ∀ (i : ℕ) (hi : i < l.length), l[i] = column g i := by
      rintro l rfl i hi
      simp
    unfold character
    rw [List.get_eq_getElem, hcol (out g).2.1 rfl, column_eq,
      List.getD_eq_getElem _ _ (by rw [List.length_map, ← hlen]; exact x.isLt), List.getElem_map]
  unfold FourGametes
  refine forall_congr' fun b => forall_congr' fun c => ⟨?_, ?_⟩
  · rintro ⟨x, hx₁, hx₂⟩
    exact ⟨_, List.getElem_mem _, (hch j x).symm.trans hx₁, (hch k x).symm.trans hx₂⟩
  · rintro ⟨r, hr, h₁, h₂⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hr
    exact ⟨⟨x, hlen ▸ hx⟩, (hch j _).trans h₁, (hch k _).trans h₂⟩

private theorem feasible_iff {g : CliqueFixedFractionInstance} (hg : fits g = true) :
    MaximumCompatibleBinaryCharactersFeasible (out g) ↔
      CliqueFixedFraction.CliqueFixedFractionFeasible 1 2 g := by
  classical
  have hw : width g = g.1 := by simp [width, hg]
  have hlen : (out g).2.1.length = g.1 := by simp [out, hw]
  have hadj : ∀ u v : Fin g.1, (CliqueFixedFraction.Graph g).Adj u v ↔
      u ≠ v ∧ ¬((u.val, v.val) ∈ gaps g ∨ (v.val, u.val) ∈ gaps g) := by
    intro u v
    simp only [CliqueFixedFraction.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj, mem_gaps, hw]
    have hu := u.isLt
    have hv := v.isLt
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨hne, ?_⟩
      rintro (⟨-, -, h₁, h₂⟩ | ⟨-, -, h₁, h₂⟩) <;> tauto
    · rintro ⟨hne, h⟩
      refine ⟨hne, ?_⟩
      have hne' : (u : ℕ) ≠ v := fun h => hne (Fin.ext h)
      by_contra hc
      push Not at hc
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
      · exact h (Or.inl ⟨hlt, hv, hc.1, hc.2⟩)
      · exact h (Or.inr ⟨hlt, hu, hc.2, hc.1⟩)
  let e : Character (out g) ↪ Fin g.1 := ⟨Fin.cast hlen, Fin.cast_injective hlen⟩
  constructor
  · rintro ⟨S, hS, hcomp⟩
    refine ⟨S.card, ?_, S.map e, (SimpleGraph.isNClique_iff _).mpr ⟨fun u hu v hv huv => ?_,
      Finset.card_map _⟩⟩
    · change (width g + 1) / 2 ≤ S.card at hS
      omega
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hv
      refine (hadj _ _).mpr ⟨huv, ?_⟩
      simpa [e, fourGametes_iff] using hcomp j hj k hk
  · rintro ⟨k, hk, s, hs⟩
    rw [SimpleGraph.isNClique_iff] at hs
    refine ⟨s.map ⟨Fin.cast hlen.symm, Fin.cast_injective hlen.symm⟩, ?_, fun j hj k' hk' => ?_⟩
    · change (width g + 1) / 2 ≤ _
      rw [Finset.card_map, hs.2]
      omega
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hk'
      rw [fourGametes_iff]
      by_cases huv : u = v
      · subst huv
        rintro (h | h) <;> exact lt_irrefl _ (mem_gaps.mp h).1
      · exact ((hadj u v).mp (hs.1 hu hv huv)).2

private theorem dec_eq (x : List Bool) :
    CliqueFixedFraction.cliqueFixedFractionDec 1 2 x =
      maximumCompatibleBinaryCharactersDec (reduce x) := by
  have hrep : ∀ y : MaximumCompatibleBinaryCharactersInstance,
      maximumCompatibleBinaryCharactersDec (bitEncode y) = true ↔
        WellFormed y ∧ MaximumCompatibleBinaryCharactersFeasible y := fun y => by
    simp [maximumCompatibleBinaryCharactersDec]
  rw [Bool.eq_iff_iff, reduce, hrep]
  unfold CliqueFixedFraction.cliqueFixedFractionDec
  cases hx : bitDecode (α := CliqueFixedFractionInstance) x with
  | none => simp [WellFormed]
  | some g =>
    simp only [Option.elim_some, decide_eq_true_eq]
    by_cases hg : fits g = true
    · have himg : image g = out g := by simp [image, hg]
      rw [himg, ← feasible_iff hg]
      have hwf : WellFormed (out g) := by
        refine ⟨show 2 ≤ (gaps g).length * 3 + 2 by omega, fun col hcol => ?_⟩
        simp only [out, List.mem_map, List.mem_range] at hcol
        obtain ⟨v, -, rfl⟩ := hcol
        rw [column_eq, List.length_map, length_species]
        rfl
      exact ⟨fun h => ⟨hwf, h.2⟩, fun h => ⟨(fits_iff.mp hg).1, h.2⟩⟩
    · have himg : image g = (0, [], 0) := by simp [image, hg]
      rw [himg]
      refine iff_of_false (fun h => ?_) fun h => absurd h.1.1 (by decide)
      rw [fits_iff] at hg
      exact not_feasible (by by_contra hc; exact hg ⟨h.1, by omega⟩) h.2

/-- **SAT reduces to MAXIMUM COMPATIBLE CHARACTER SET for binary characters.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Day and Sankoff (1986); Estabrook, Johnson and McMorris
(1976). -/
public theorem satDec_polyManyOneRed_maximumCompatibleBinaryCharacters :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumCompatibleBinaryCharactersDec :=
  (CliqueFixedFraction.satDec_polyManyOneRed_cliqueFixedFraction 1 2 one_pos one_lt_two).trans
    ⟨reduce, polyReduce, dec_eq⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharacters
