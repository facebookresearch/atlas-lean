/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.Alignment
import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.FragmentMarkers

/-!
# The implicit function theorem for one commutator equation over a free group

Let $F$ be a free group of finite rank, and write $[x, y] = x y x^{-1} y^{-1}$, which is Mathlib's
convention for `⁅x, y⁆` (`commutatorElement_def`). Let $d \ne 1$ be an element of $F$, and let
$T(x, y, z) = 1$ be an equation with constants in $F$ and a family $z = (z_i)$ of unknowns, indexed
by any set. Suppose that for all $x, y \in F$ with $[x, y] d = 1$ there are $z_i \in F$ with
$T(x, y, z) = 1$. Then the $z_i$ can be given by words in $x$, $y$ and the constants, the same words
for all these $x$ and $y$: this is `FreeGroup.exists_words_of_commutator_mul_eq_one`. The word
$[x, y] d$ is the standard quadratic word with one handle and without conjugated coefficients.

## Map of the proof

The helper files are in the folder `Internal` next to this file. They treat the free group on
`Fin r`, and they use the other convention $[x, y] = x^{-1} y^{-1} x y$, as does this map. Below, a
pair $(x, y)$ is *admissible* if $[x, y] d = 1$ in this sense (`CommSolves`).

**Step 1: from the equation $T = 1$ to finitely many cut equations.** For given $x$ and $y$, a
*piece* is an element of length at most one, or a segment of the reduced word of $x$, $y$ or one of
their inverses (`Piece`).

* Suppose that $T = 1$ has a solution for every pair $(x, y)$ with a property `P`. Then there is a
  number $K$ such that for every such pair it has a solution in which each $z_i$ is a product of at
  most $K$ pieces (`Fragments.relative_bound` in `FragmentMarkers`). For this, words are cut into
  gaps, compatibly with finitely many products without cancellation. `Fragments.Markers`
  (`FragmentCodes`) is the statement that this is possible, with bounds that depend only on $r$ and
  the number of the products. `Fragments.markers` (`FragmentMarkers`) proves it, and
  `Fragments.relative_of_markers` (`FragmentCodes`) needs it to shorten a given solution.
* With such a bound $K$, `exists_cuts` (`CutFamily`) gives a finite list of *cut equations*
  (`Cuts`). A cut equation expresses $x$, $y$ or their inverses, finitely many times, by words in
  constants and new unknowns. It also has such words for the $z_i$, its *outputs*. Each cut equation
  in the list is *sound* (`CutSound`): if it holds for some values of $x$, $y$ and the new unknowns,
  then its outputs solve $T = 1$ for these $x$ and $y$. And for every pair with the property `P`,
  some cut equation in the list holds *without cancellation* for some values of the new unknowns
  (`LiteralCut`): the reduced words of the letters in each expression, one after the other, are the
  reduced word of $x$, $y$ or its inverse.

This is used for the admissible pairs. It remains to solve one suitable cut equation of the list by
words in $x$, $y$ and the constants, for all admissible pairs at once.

**Step 2: one admissible pair for a finite list of cut equations.** The *coordinate group* is the
quotient of the free group on the constants and two letters $x$, $y$ by the normal closure of
$[x, y] d$. A solution of a cut equation in this group (`CoordCut`) consists of words in the
constants and the two letters, and at every admissible pair the values of these words solve the cut
equation (`normalClosure_le_ker` in `Transport`). Let $d \ne 1$, and suppose that there is an
admissible pair. Then for every finite list of cut equations there is an admissible pair such that
every cut equation of the list that holds without cancellation at this pair has a solution in the
coordinate group (`exists_solution_with_coordCut` in `Alignment`). The proof has five parts.

* *Twisted pairs* (`TwistedSolutions`). The twists $x \mapsto y^n x$ and $y \mapsto x^n y$ keep
  pairs admissible. `small_base` needs $d \ne 1$ and finds an admissible pair $(u, v)$ such that $u$
  and $v$ do not commute and little cancels in $uu$, $uv$, $vu$ and $vv$ (`SmallBase`). `generic`
  twists it repeatedly, with exponents that are chosen later. The new entries are products of copies
  of $u$ and $v$, recorded by two words in `0` and `1` (`genLetters`), and their reduced words are
  the reduced words of the copies without the letters that cancel between neighbours
  (`generic_toWord`). So the next parts can compare places in the entries by means of these two
  words.
* *Heights* (`LetterHeights`). Let `0` be a step up by $a$ and `1` a step down by $b$, where the two
  words together have $a$ letters `1` and $b$ letters `0`. Then all their prefixes have heights
  between $-a$ and $b$ (`genLetters_height`). For every $K$, `Scales.good_powers` gives exponents
  with three properties (`Scales.GoodScale`). First, every list of at most $K$ lengths has bounds
  $S$ and $T \ge 4 S$ with no length of the list strictly between them. This is used for the lengths
  of the unknowns in the expressions of a cut equation: each of them is *short*, at most $S$, or
  *long*, at least $T$. Second, if a word $w$ of `0` and `1` with $T \le K (|w| + 2)$ begins at two
  places of the two words, then these places have nearly the same height (`Scales.Shared`). Third,
  `CutNetwork.Gap` holds for up to $K^2 (S + 2)$ places, so that the last part can make approximate
  heights exact.
* *Anchors* (`PeriodMarkers`, `RawAnchors`). Let $(u, v)$ be twisted at least twice, with a large
  first exponent $p$ and a positive second one, and let $W$ be a long enough word that occurs in the
  reduced word of an entry. Then $W$ has two positions near its ends, its *anchors*, at which every
  occurrence of $W$ in either entry has the border between two copies of $u$. Between the anchors,
  all occurrences have the same letters `0` and `1`. And $W^{-1}$ occurs in neither entry
  (`RawAnchors`, `Marking.raw_anchors_of_powers`). What is long enough depends only on $u$, $v$ and
  $p$. As the bounds above also satisfy $S \ge K (p + 1)$, for large $K$ all words of length at
  least $T$ that occur in an entry have anchors. `PeriodMarkers` proves the two facts about words
  made of long powers that are needed here (`Markers.Code.common`, `Markers.Code.no_inverse`).
* *Refined cut equations* (`Refinement`, `Alignment`). Let a cut equation hold without cancellation
  at the twisted pair, where the exponents were chosen for a number $K$ that is large enough for the
  lengths of $u$ and $v$ and for the size of the cut equation. The value of a long unknown, or its
  inverse, occurs in an entry. This word is cut at its two anchors, which gives three new unknowns
  (`refine3`), and from now on only the middle one counts as long. The refined cut equation has
  *aligned data* (`AlignedData`, `aligned_of_anchors`): each cut point has a *vertex*, a place with
  nearly the same height and with the same part of a copy of $u$ or $v$ before it. The start and the
  end of every expression have the same vertex, the *root*. All occurrences of a long unknown join
  the same two vertices through the same letters `0` and `1`, in the opposite direction if the
  unknown is inverted. And there are few enough vertices to make their heights exact. A solution of
  the refined cut equation in the coordinate group gives one of the given cut equation
  (`coordCut_of_substCuts`). A finite list of cut equations has a common $K$, so that one twisted
  pair serves all of them.
* *From aligned data to a solution* (`CutNetwork`, `Transport`, `AlignedCuts`). A cut equation with
  aligned data at a twist of an admissible pair has a solution in the coordinate group
  (`exists_coordCut_of_alignedData`). `CutNetwork.correct_heights` makes the heights exact, so that
  each short letter follows a path, forwards or backwards, whose forward steps change the height by
  exactly $a$, $-b$ or $0$. Because $a$ is invertible modulo $a + b$ and fewer than $a + b - 1$
  vertices are used, they can be placed on a line along which the steps by $a$ and $-b$ read one
  sequence of `0` and `1`, except that at one place they may read `0 1` or `1 0`
  (`CutNetwork.exists_strip`, `CutNetwork.Strip.alignment`). Each path has two readings in the
  coordinate group, both corrected by the parts of copies of $u$ and $v$ at its ends: one with $u$
  and $v$ for `0` and `1`, and one with two elements that turn the two words of the twisted pair
  into $x$ and $y$. `formal_pair` (`Transport`) finds these elements, with the same commutator as
  $u$ and $v$. So the two readings of every closed walk at a vertex are conjugates of the same power
  of this commutator, by two elements that depend only on the vertex and are equal at the root
  (`CutNetwork.Track.loops`). Hence each vertex has an element of the coordinate group, which is $1$
  for the root, such that these elements turn one reading of each path into the other
  (`CutNetwork.transport_powers`). The solution keeps the values of the short unknowns, and gives a
  long unknown the second reading of its letters, corrected by the elements of its two vertices.
  These corrections cancel along each expression, from the root back to the root (`production` in
  `Transport`).

`FreeGroupLemmas` has two facts for the first and the third part: centralizers in free groups are
malnormal, and two elements that do not commute are a free basis of the subgroup that they generate.

**Step 3: the words.** `exists_words` in this file applies step 1 to the admissible pairs, and step
2 to the list from step 1. At the pair from step 2, some cut equation of the list holds without
cancellation, so it has a solution in the coordinate group. At every admissible pair, the values of
this solution solve the cut equation, and its outputs solve $T = 1$, because it is sound. So the
outputs, with the solution put in for the new unknowns, are the words $P_i$. If there is no
admissible pair, any words will do. For the theorem, the constants and the unknowns that occur in
$T$ are numbered, and $x$ and $y$ are inverted, which changes the convention for $[x, y]$.

## References

* O. Kharlampovich and A. Myasnikov, *Implicit function theorem over free groups*, J. Algebra 290
  (2005), as read for this formalization: the first proof of the implicit function theorem over free
  groups. Theorem 3 treats the regular standard quadratic equations (Definition 6), and Theorem 9
  the orientable ones with one handle. Only the special case of one commutator equation
  $[x, y] d = 1$ is formalized here, with no claim of independence or priority.
-/

namespace FreeGroup

open MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted
open MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal
open scoped commutatorElement

-- The theorem for words over `Fin r` with numbered unknowns, and for `[x, y] = x⁻¹ y⁻¹ x y`.
private theorem exists_words {r : ℕ} {d : FreeGroup (Fin r)} (hd : d ≠ 1) (T : Equation r)
    (h : ∀ x, CommSolves d x → ∃ y : Env r, value (join x y) T = 1) :
    ∃ P : ℕ → FreeGroup (Fin r ⊕ Fin 2),
      ∀ x, CommSolves d x → value (join x fun j => pairEval x (P (j - 2))) T = 1 := by
  by_cases hsol : ∃ x, CommSolves d x
  · obtain ⟨B, hsound, hcover⟩ :=
      exists_cuts (CommSolves d) T (Fragments.relative_bound (CommSolves d) T h)
    obtain ⟨u, hu, hlift⟩ := exists_solution_with_coordCut hd hsol B
    obtain ⟨C, hC, z, hz⟩ := hcover u hu
    obtain ⟨Z, hZ⟩ := hlift C hC z hz
    refine ⟨fun j => valG Z (C.outputs.getD j []), fun x hx => ?_⟩
    have hg : GroupCut C x fun k => pairEval x (Z k) := by
      intro e he
      have h := normalClosure_le_ker hx (hZ e he)
      rw [MonoidHom.mem_ker, _root_.map_mul, _root_.map_inv, mul_inv_eq_one, pairEval_labelG,
        pairEval_valG] at h
      exact h
    have := hsound C hC x _ hg
    simp only [← pairEval_valG] at this
    exact this
  · exact ⟨fun _ => 1, fun x hx => (hsol ⟨x, hx⟩).elim⟩

variable {α ι : Type*} {r : ℕ}

-- A letter with its constant renamed by `e` and its unknown numbered by `n`. The two parameters are
-- inverted.
private def recode (e : α → Fin r) (n : ι → ℕ) : (α ⊕ Fin 2 ⊕ ι) × Bool → (Fin r ⊕ ℕ) × Bool
  | (.inl a, b) => (.inl (e a), b)
  | (.inr (.inl j), b) => (.inr j, !b)
  | (.inr (.inr i), b) => (.inr (n i + 2), b)

-- The inverses of two parameters, as the values of the first two numbered unknowns.
private def params (φ : FreeGroup α →* FreeGroup (Fin r)) (x y : FreeGroup α) : Env r :=
  fun j => if j = 0 then (φ x)⁻¹ else (φ y)⁻¹

-- Renaming the letters commutes with evaluation.
private theorem value_recode {φ : FreeGroup α →* FreeGroup (Fin r)} {e : α → Fin r}
    (hφ : ∀ a, φ (of a) = of (e a)) {n : ι → ℕ} (x y : FreeGroup α) {z : ι → FreeGroup α}
    {u : Env r} {w : List ((α ⊕ Fin 2 ⊕ ι) × Bool)}
    (hu : ∀ i b, (.inr (.inr i), b) ∈ w → u (n i + 2) = φ (z i)) :
    value (join (params φ x y) u) (w.map (recode e n)) =
      φ (lift (Sum.elim of (Sum.elim ![x, y] z)) (mk w)) := by
  induction w with
  | nil => simp [value_nil, ← one_eq_mk]
  | cons t w ih =>
    rw [List.map_cons, value_cons, ih fun i b hi => hu i b (List.mem_cons_of_mem _ hi),
      ← List.singleton_append (l := w), ← mul_mk, _root_.map_mul, _root_.map_mul]
    congr 1
    obtain ⟨a | j | i, b⟩ := t
    · cases b <;> simp [recode, value, lift_mk, hφ]
    · fin_cases j <;> cases b <;> simp [recode, value, lift_mk, join, params]
    · have := hu i b List.mem_cons_self
      cases b <;> simp [recode, value, lift_mk, join, this]

/-- **Implicit function theorem for one commutator equation over a free group.** Let $F$ be the
free group on a finite set $\alpha$, and let $d \in F$ with $d \ne 1$. Let $T(x, y, z) = 1$ be an
equation with constants in $F$, in two letters $x$, $y$ and a family $z = (z_i)$ of unknowns indexed
by any set $\iota$. Suppose that for all $x, y \in F$ with $[x, y] d = 1$ there are $z_i \in F$ with
$T(x, y, z) = 1$. Then there are words $P_i$ in the constants and the letters $x$, $y$ such that
$T(x, y, z) = 1$ for $z_i = P_i(x, y)$, for all $x, y \in F$ with $[x, y] d = 1$.

Here $[x, y] = x y x^{-1} y^{-1}$. For the convention $[x, y] = x^{-1} y^{-1} x y$, replace $x$ and
$y$ by their inverses. The word $[x, y] d$ is the standard quadratic word with one handle and
without conjugated coefficients. If $[x, y] d = 1$ has no solution in $F$, for instance when
$\alpha$ has at most one element, then the hypothesis on $T$ holds for every $T$, and the
conclusion says nothing.

In `T`, the letter `Sum.inl a` is the constant $a$, the letters `Sum.inr (Sum.inl 0)` and
`Sum.inr (Sum.inl 1)` are $x$ and $y$, and `Sum.inr (Sum.inr i)` is $z_i$.

Source: O. Kharlampovich and A. Myasnikov, "Implicit function theorem over free groups", J. Algebra
290 (2005), as read for this formalization, gave the first proof of the implicit function theorem
over free groups: Theorem 3 there treats the regular standard quadratic equations (Definition 6),
and Theorem 9 the orientable ones with one handle. Only the special case of one commutator equation
$[x, y] d = 1$ is formalized here, with no claim of independence or priority. -/
public theorem exists_words_of_commutator_mul_eq_one [Finite α] {d : FreeGroup α} (hd : d ≠ 1)
    (T : FreeGroup (α ⊕ Fin 2 ⊕ ι))
    (h : ∀ x y : FreeGroup α, ⁅x, y⁆ * d = 1 →
      ∃ z : ι → FreeGroup α, lift (Sum.elim of (Sum.elim ![x, y] z)) T = 1) :
    ∃ P : ι → FreeGroup (α ⊕ Fin 2), ∀ x y : FreeGroup α, ⁅x, y⁆ * d = 1 →
      lift (Sum.elim of (Sum.elim ![x, y] fun i => lift (Sum.elim of ![x, y]) (P i))) T = 1 := by
  classical
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let φ : FreeGroup α ≃* FreeGroup (Fin r) := freeGroupCongr e
  have hφ (a : α) : φ.toMonoidHom (of a) = of (e a) := by simp [φ]
  -- The unknowns that occur in `T` are numbered.
  let L : List ι := T.toWord.filterMap fun t =>
    t.1.elim (fun _ => none) (Sum.elim (fun _ => none) some)
  have hL (i : ι) (b : Bool) (hi : (.inr (.inr i), b) ∈ T.toWord) : i ∈ L :=
    List.mem_filterMap.mpr ⟨_, hi, rfl⟩
  have hsolves (x y : FreeGroup α) :
      CommSolves (φ d) (params φ.toMonoidHom x y) ↔ ⁅x, y⁆ * d = 1 := by
    rw [← map_eq_one_iff φ φ.injective]
    simp [CommSolves, params, commutatorElement_def]
  obtain ⟨P, hP⟩ := exists_words (d := φ d) (fun hd' => hd (by simpa using hd'))
    (T.toWord.map (recode e L.idxOf)) (by
      intro x hx
      let a := φ.symm (x 0)⁻¹
      let b := φ.symm (x 1)⁻¹
      have hab : join (params φ.toMonoidHom a b) = join x := by
        funext u j
        unfold join params
        split_ifs with h₁ h₂
        · simp [a, h₂]
        · obtain rfl : j = 1 := by omega
          simp [b]
        · rfl
      have hx' : CommSolves (φ d) (params φ.toMonoidHom a b) := by
        simpa [CommSolves, params, a, b] using hx
      obtain ⟨z, hz⟩ := h a b ((hsolves a b).mp hx')
      refine ⟨fun j => φ (L[j - 2]?.elim 1 z), ?_⟩
      rw [← hab, value_recode hφ a b (z := z), mk_toWord, hz, _root_.map_one]
      intro i c hi
      simp [List.getElem?_idxOf (hL i c hi)])
  -- The words are renamed back, and the parameters inverted back.
  refine ⟨fun i => lift (Sum.elim (fun k => of (.inl (e.symm k))) fun j => (of (.inr j))⁻¹)
    (P (L.idxOf i)), fun x y hxy => ?_⟩
  have h := hP _ ((hsolves x y).mpr hxy)
  have hhom : (lift (Sum.elim of ![x, y])).comp
      (lift (Sum.elim (fun k => of (.inl (e.symm k))) fun j => (of (.inr j))⁻¹)) =
      φ.symm.toMonoidHom.comp (pairEval (params φ.toMonoidHom x y)) := by
    refine ext_hom _ _ ?_
    rintro (k | j)
    · simp [pairEval, φ]
    · fin_cases j <;> simp [pairEval, params]
  rw [value_recode hφ x y (z := fun i => lift (Sum.elim of ![x, y])
    (lift (Sum.elim (fun k => of (.inl (e.symm k))) fun j => (of (.inr j))⁻¹) (P (L.idxOf i)))),
    mk_toWord] at h
  · exact φ.injective (h.trans (_root_.map_one φ).symm)
  · intro i b _
    rw [Nat.add_sub_cancel, ← MonoidHom.comp_apply (lift _), hhom]
    simp

end FreeGroup
