/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Zip
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs

/-!
# Combinatorial substitutions

A $d$-dimensional combinatorial substitution replaces each cell of a pattern in $\mathbb{Z}^d$ by
a base pattern, and places the images of two cells relative to each other by concatenation rules,
one for each allowed pair of cell types at a given offset. This file defines cells, patterns,
substitutions and the specification of their operations (`Semantics`): translation, base images,
rule vectors, starting patterns, paths, image vectors, covered patterns, consistency and
non-overlapping on a pattern and globally, and domino and domino-to-domino substitutions. It
constructs the semantics of every substitution.

## Main definitions

* `Substitution.semantics`: the semantics of a substitution, in every dimension $d$.
* `combinatorialSubstitution`: the same construction, stated for $d \ge 1$.

## Implementation notes

Each operation of `Substitution.semantics` is defined by its specification, and three facts need
a proof. A translate of a pattern is a pattern (`injOn_translateCells`). The rule vector of two
cells is unique (`RuleVector.unique`): two rules matching the cells in the same orientation share
their left-hand side and so their output, and a rule matching them forwards and another backwards
would have reversed left-hand sides, which substitutions exclude. The image vector is defined on
every path, because each step of a path is a translate of a starting pattern and so has a rule
vector (`exists_eq_translateCells_iff`); `Semantics.isPath_iff` describes the paths of any
semantics through rule vectors. The specification determines
every operation, so a substitution has exactly one semantics (`instSubsingletonSemantics`).
`combinatorialSubstitution` keeps the hypothesis $1 \le d$ of its statement, which the
construction does not use.

## References

* [T. Jolivet and J. Kari, *Consistency of multidimensional combinatorial
  substitutions*][jolivet2014consistency]
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.CombinatorialSubstitutionWanted

/-- Positions in the integer lattice. -/
abbrev Vector (d : ℕ) := Fin d → ℤ

/-- A lattice position and a cell type. -/
abbrev Cell (d : ℕ) (A : Type u) := Vector d × A

/-- A finite set of cells with at most one cell at each position. -/
structure Pattern (d : ℕ) (A : Type u) where
  cells : Set (Cell d A)
  finite : cells.Finite
  distinct : Set.InjOn Prod.fst cells

/-- The occupied lattice positions of a pattern. -/
def support {d : ℕ} {A : Type u} (P : Pattern d A) : Set (Vector d) :=
  Prod.fst '' P.cells

/-- Translation changes positions and preserves cell types. -/
def translateCells {d : ℕ} {A : Type u} (v : Vector d)
    (P : Set (Cell d A)) : Set (Cell d A) :=
  (fun c => (v + c.1, c.2)) '' P

/-- A concatenation rule `(source, target, input) ↦ output`. -/
structure Rule (d : ℕ) (A : Type u) where
  source : A
  target : A
  input : Vector d
  output : Vector d

/-- Base patterns and finitely many deterministic, singly oriented concatenation rules. -/
structure Substitution (d : ℕ) (A : Type u) where
  base : A → Pattern d A
  rules : Set (Rule d A)
  finite : rules.Finite
  startingDistinct : ∀ r ∈ rules,
    Set.InjOn Prod.fst ({(0, r.source), (r.input, r.target)} : Set (Cell d A))
  deterministic : ∀ r ∈ rules, ∀ s ∈ rules,
    r.source = s.source → r.target = s.target → r.input = s.input → r.output = s.output
  noReverse : ∀ r ∈ rules, ∀ s ∈ rules,
    ¬(s.source = r.target ∧ s.target = r.source ∧ s.input = -r.input)

/-- A rule displacement, with the output negated when the rule is traversed backwards. -/
def RuleVector {d : ℕ} {A : Type u} (σ : Substitution d A)
    (c c' : Cell d A) (v : Vector d) : Prop :=
  (∃ r ∈ σ.rules,
    r.source = c.2 ∧ r.target = c'.2 ∧ r.input = c'.1 - c.1 ∧ v = r.output) ∨
  (∃ r ∈ σ.rules,
    r.source = c'.2 ∧ r.target = c.2 ∧ r.input = c.1 - c'.1 ∧ v = -r.output)

/-- A path with specified endpoints whose cells all belong to the pattern. -/
def Joins {d : ℕ} {A : Type u} (isPath : List (Cell d A) → Prop)
    (P : Pattern d A) (γ : List (Cell d A)) (c c' : Cell d A) : Prop :=
  isPath γ ∧ γ.head? = some c ∧ γ.getLast? = some c' ∧ ∀ a ∈ γ, a ∈ P.cells

/-- A signed coordinate unit vector; in dimension two these are the four domino offsets. -/
def UnitOffset {d : ℕ} (v : Vector d) : Prop :=
  ∃ i : Fin d, v = Pi.single i 1 ∨ v = -Pi.single i 1

/-- The operations of a combinatorial substitution, with their defining specifications.
The predicates on individual patterns include coveredness; the global predicates quantify over
all covered patterns. Rule and image vectors are partial, with no displacement for a missing rule.
-/
structure Semantics {d : ℕ} {A : Type u} (σ : Substitution d A) where
  translate : Vector d → Pattern d A → Pattern d A
  translate_spec : ∀ v P, (translate v P).cells = translateCells v P.cells
  baseOnCell : Cell d A → Pattern d A
  baseOnCell_spec : ∀ c, baseOnCell c = σ.base c.2
  ruleVector : Cell d A → Cell d A → Option (Vector d)
  ruleVector_spec : ∀ c c' v, ruleVector c c' = some v ↔ RuleVector σ c c' v
  startingPatterns : Set (Pattern d A)
  startingPatterns_spec : ∀ P, P ∈ startingPatterns ↔
    ∃ r ∈ σ.rules, P.cells = {(0, r.source), (r.input, r.target)}
  isPath : List (Cell d A) → Prop
  isPath_spec : ∀ γ, isPath γ ↔
    γ ≠ [] ∧
    (∀ c ∈ γ, ∀ c' ∈ γ, c.1 = c'.1 → c = c') ∧
    (∀ e ∈ γ.zip γ.tail, ∃ P ∈ startingPatterns, ∃ v,
      ({e.1, e.2} : Set (Cell d A)) = (translate v P).cells)
  imageVector : List (Cell d A) → Option (Vector d)
  imageVector_spec : ∀ γ, imageVector γ =
    (γ.zip γ.tail).foldlM (fun w e => (ruleVector e.1 e.2).map (w + ·)) 0
  imageVector_defined : ∀ γ, isPath γ → ∃ v, imageVector γ = some v
  covered : Pattern d A → Prop
  covered_spec : ∀ P, covered P ↔
    ∀ c ∈ P.cells, ∀ c' ∈ P.cells, ∃ γ, Joins isPath P γ c c'
  consistentOn : Pattern d A → Prop
  consistentOn_spec : ∀ P, consistentOn P ↔ covered P ∧
    ∀ c ∈ P.cells, ∀ c' ∈ P.cells, ∀ γ δ,
      Joins isPath P γ c c' → Joins isPath P δ c c' → imageVector γ = imageVector δ
  nonOverlappingOn : Pattern d A → Prop
  nonOverlappingOn_spec : ∀ P, nonOverlappingOn P ↔ covered P ∧
    ∀ c ∈ P.cells, ∀ c' ∈ P.cells, c ≠ c' → ∀ γ,
      Joins isPath P γ c c' → ∀ v, imageVector γ = some v →
        Disjoint (support (baseOnCell c))
          ((fun w => v + w) '' support (baseOnCell c'))
  consistent : Prop
  consistent_spec : consistent ↔ ∀ P, covered P → consistentOn P
  nonOverlapping : Prop
  nonOverlapping_spec : nonOverlapping ↔ ∀ P, covered P → nonOverlappingOn P
  domino : Prop
  domino_spec : domino ↔ d = 2 ∧ ∀ r ∈ σ.rules, UnitOffset r.input
  dominoToDomino : Prop
  dominoToDomino_spec : dominoToDomino ↔ domino ∧ ∀ r ∈ σ.rules,
    UnitOffset r.output ∧
      (∃ t : A, (σ.base r.source).cells = {(0, t)}) ∧
      (∃ t : A, (σ.base r.target).cells = {(0, t)})

-- The docstrings of the structures describe their data fields, which carry none.
attribute [nolint docBlame] Pattern.cells Rule.source Rule.target Rule.input Rule.output
  Substitution.base Substitution.rules Semantics.translate Semantics.baseOnCell
  Semantics.ruleVector Semantics.startingPatterns Semantics.isPath Semantics.imageVector
  Semantics.covered Semantics.consistentOn Semantics.nonOverlappingOn Semantics.consistent
  Semantics.nonOverlapping Semantics.domino Semantics.dominoToDomino

/-! ### Rule vectors and the steps of a path -/

section Construction

variable {d : ℕ} {A : Type u}

-- Rule vectors are unique: two rules matching two cells in the same orientation have the same
-- left-hand side, and a rule matching them forwards and another backwards would have reversed
-- left-hand sides.
theorem RuleVector.unique {σ : Substitution d A} {c c' : Cell d A} {v w : Vector d}
    (hv : RuleVector σ c c' v) (hw : RuleVector σ c c' w) : v = w := by
  rcases hv with ⟨r, hr, hrs, hrt, hri, rfl⟩ | ⟨r, hr, hrs, hrt, hri, rfl⟩ <;>
    rcases hw with ⟨s, hs, hss, hst, hsi, rfl⟩ | ⟨s, hs, hss, hst, hsi, rfl⟩
  · exact σ.deterministic r hr s hs (hrs.trans hss.symm) (hrt.trans hst.symm)
      (hri.trans hsi.symm)
  · exact (σ.noReverse r hr s hs
      ⟨hss.trans hrt.symm, hst.trans hrs.symm, by rw [hsi, hri, neg_sub]⟩).elim
  · exact (σ.noReverse s hs r hr
      ⟨hrs.trans hst.symm, hrt.trans hss.symm, by rw [hri, hsi, neg_sub]⟩).elim
  · rw [σ.deterministic r hr s hs (hrs.trans hss.symm) (hrt.trans hst.symm)
      (hri.trans hsi.symm)]

-- Two cells form a translate of the starting pattern of a rule exactly when they have a rule
-- vector.
theorem exists_eq_translateCells_iff (σ : Substitution d A) (c c' : Cell d A) :
    (∃ r ∈ σ.rules, ∃ v, ({c, c'} : Set (Cell d A)) =
      translateCells v {(0, r.source), (r.input, r.target)}) ↔ ∃ w, RuleVector σ c c' w := by
  constructor
  · rintro ⟨r, hr, v, h⟩
    simp only [translateCells, Set.image_pair, add_zero] at h
    rcases Set.pair_eq_pair_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨r.output, Or.inl ⟨r, hr, rfl, rfl, by simp, rfl⟩⟩
    · exact ⟨-r.output, Or.inr ⟨r, hr, rfl, rfl, by simp, rfl⟩⟩
  · rintro ⟨w, ⟨r, hr, hs, ht, hi, -⟩ | ⟨r, hr, hs, ht, hi, -⟩⟩
    · exact ⟨r, hr, c.1, by simp [translateCells, hs, ht, hi]⟩
    · exact ⟨r, hr, c'.1, by simp [translateCells, hs, ht, hi, Set.pair_comm]⟩

-- Translating a set of cells keeps its cells at distinct positions.
theorem injOn_translateCells {P : Set (Cell d A)} (hP : Set.InjOn Prod.fst P) (v : Vector d) :
    Set.InjOn Prod.fst (translateCells v P) := by
  rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ h
  rw [hP hc hc' (add_left_cancel h)]

-- Every semantics has the paths whose steps all have rule vectors.
theorem Semantics.isPath_iff {σ : Substitution d A} (S : Semantics σ) (γ : List (Cell d A)) :
    S.isPath γ ↔ γ ≠ [] ∧ (∀ c ∈ γ, ∀ c' ∈ γ, c.1 = c'.1 → c = c') ∧
      ∀ e ∈ γ.zip γ.tail, ∃ w, RuleVector σ e.1 e.2 w := by
  rw [S.isPath_spec]
  refine and_congr_right' (and_congr_right' (forall₂_congr fun e _ => ?_))
  rw [← exists_eq_translateCells_iff]
  constructor
  · rintro ⟨P, hP, v, h⟩
    obtain ⟨r, hr, hPr⟩ := (S.startingPatterns_spec P).mp hP
    exact ⟨r, hr, v, by rw [h, S.translate_spec, hPr]⟩
  · rintro ⟨r, hr, v, h⟩
    refine ⟨⟨_, Set.toFinite _, σ.startingDistinct r hr⟩,
      (S.startingPatterns_spec _).mpr ⟨r, hr, rfl⟩, v, ?_⟩
    rw [S.translate_spec]
    exact h

/-! ### The semantics of a substitution -/

open Classical in
-- The partial rule vector of `Substitution.semantics` is `some v` exactly for the rule vector `v`.
private theorem dite_ruleVector_eq_some_iff (σ : Substitution d A)
    (c c' : Cell d A) (v : Vector d) :
    (if h : ∃ w, RuleVector σ c c' w then some h.choose else none) = some v ↔
      RuleVector σ c c' v := by
  by_cases h : ∃ w, RuleVector σ c c' w
  · rw [dite_eq_left h]
    exact ⟨fun hv => Option.some_injective _ hv ▸ h.choose_spec,
      fun hv => congrArg some (h.choose_spec.unique hv)⟩
  · rw [dite_eq_right h]
    exact ⟨fun hv => (nomatch hv), fun hv => (h ⟨v, hv⟩).elim⟩

-- A sum along a list is defined when each of its terms is.
private theorem exists_foldlM_eq_some {α : Type*} (f : α → Option (Vector d)) :
    ∀ (L : List α), (∀ e ∈ L, ∃ v, f e = some v) → ∀ w : Vector d,
      ∃ v, L.foldlM (fun w e => (f e).map (w + ·)) w = some v
  | [], _, w => ⟨w, rfl⟩
  | e :: L, hL, w => by
    obtain ⟨v, hv⟩ := hL e List.mem_cons_self
    obtain ⟨u, hu⟩ :=
      exists_foldlM_eq_some f L (fun e he => hL e (List.mem_cons_of_mem _ he)) (w + v)
    exact ⟨u, by simp [hv, hu]⟩

open Classical in
-- The image vector of `Substitution.semantics` is defined on its paths.
private theorem exists_imageVector_eq_some (σ : Substitution d A)
    (γ : List (Cell d A))
    (hγ : ∀ e ∈ γ.zip γ.tail, ∃ P ∈ {P : Pattern d A | ∃ r ∈ σ.rules,
      P.cells = {(0, r.source), (r.input, r.target)}}, ∃ v,
        ({e.1, e.2} : Set (Cell d A)) = translateCells v P.cells) :
    ∃ v, (γ.zip γ.tail).foldlM (fun w e =>
      (if h : ∃ w, RuleVector σ e.1 e.2 w then some h.choose else none).map (w + ·)) 0 =
        some v := by
  refine exists_foldlM_eq_some
    (fun e : Cell d A × Cell d A =>
      if h : ∃ w, RuleVector σ e.1 e.2 w then some h.choose else none) _
    (fun e he => ?_) 0
  obtain ⟨P, ⟨r, hr, hP⟩, v, h⟩ := hγ e he
  obtain ⟨w, hw⟩ := (exists_eq_translateCells_iff σ e.1 e.2).mp ⟨r, hr, v, hP ▸ h⟩
  exact ⟨w, (dite_ruleVector_eq_some_iff σ e.1 e.2 w).mpr hw⟩

open Classical in
/-- **Semantics of a combinatorial substitution.** Let $d$ be a natural number, $d = 0$
included, and let $\mathcal{A}$ be an alphabet, an arbitrary type. A $d$-dimensional
substitution $\sigma$ on $\mathcal{A}$ assigns to each type $t \in \mathcal{A}$ a base pattern
$\sigma_{\mathrm{base}}(t)$, a finite set of cells $[v, t'] \in \mathbb{Z}^d \times \mathcal{A}$
with distinct vectors $v$, and has finitely many concatenation rules $(t, t', u) \mapsto v$ with
$t, t' \in \mathcal{A}$ and $u, v \in \mathbb{Z}^d$. In each rule the cells $[0, t]$ and
$[u, t']$ form a pattern, two rules with the same left-hand side have the same output, and no rule
has the left-hand side $(t', t, -u)$ of a rule $(t, t', u) \mapsto v$. The semantics of $\sigma$
consists of the following operations and properties.

- The translate $P + w$ of a pattern $P$ by $w \in \mathbb{Z}^d$ adds $w$ to the vector of each
  cell, and the base image of a cell $[v, t]$ is $\sigma_{\mathrm{base}}(t)$.
- The rule vector $\sigma_{\mathrm{rule}}(c, c')$ of cells $c = [u, t]$ and $c' = [u', t']$ is
  $v$ for a rule $(t, t', u' - u) \mapsto v$, is $-v$ for a rule $(t', t, u - u') \mapsto v$, and
  is undefined when there is no such rule.
- The starting patterns are the patterns $\{[0, t], [u, t']\}$ for the rules
  $(t, t', u) \mapsto v$. A path is a nonempty finite sequence of cells $(c_1, \dots, c_n)$ in
  which cells with the same vector are equal and each $\{c_i, c_{i+1}\}$ is a translate of a
  starting pattern.
- The image vector of a finite sequence of cells $(c_1, \dots, c_n)$ is
  $\sum_{i=1}^{n-1} \sigma_{\mathrm{rule}}(c_i, c_{i+1})$, undefined when one of its terms is
  undefined; it is defined on every path.
- A pattern $P$ is covered when any two of its cells $c$ and $c'$, equal or not, are joined by a
  path from $c$ to $c'$ all of whose cells lie in $P$.
- $\sigma$ is consistent on $P$ when $P$ is covered and any two paths in $P$ with the same first
  cell and the same last cell have the same image vector. It is non-overlapping on $P$ when $P$
  is covered and, for any distinct cells $c$ and $c'$ of $P$ and any path in $P$ from $c$ to
  $c'$ with image vector $w$, the support of $\sigma_{\mathrm{base}}(c)$ is disjoint from the
  support of $\sigma_{\mathrm{base}}(c')$ translated by $w$. It is consistent (non-overlapping)
  when it is so on every covered pattern.
- $\sigma$ is a domino substitution when $d = 2$ and every rule $(t, t', u) \mapsto v$ has
  $u \in \{\pm(1, 0), \pm(0, 1)\}$. It is domino-to-domino when it is a domino substitution and
  every rule $(t, t', u) \mapsto v$ also has $v \in \{\pm(1, 0), \pm(0, 1)\}$, with each of
  $\sigma_{\mathrm{base}}(t)$ and $\sigma_{\mathrm{base}}(t')$ a single cell at the origin.

Source: [T. Jolivet and J. Kari, *Consistency of multidimensional combinatorial substitutions*
(§2.1–§2.4)][jolivet2014consistency], which gives these definitions for deterministic
substitutions on a set of symbols, in any dimension $d$. -/
@[no_expose]
noncomputable def Substitution.semantics (σ : Substitution d A) : Semantics σ :=
  let translate : Vector d → Pattern d A → Pattern d A := fun v P =>
    ⟨translateCells v P.cells, P.finite.image _, injOn_translateCells P.distinct v⟩
  let baseOnCell : Cell d A → Pattern d A := fun c => σ.base c.2
  let ruleVector : Cell d A → Cell d A → Option (Vector d) := fun c c' =>
    if h : ∃ v, RuleVector σ c c' v then some h.choose else none
  let startingPatterns : Set (Pattern d A) :=
    {P | ∃ r ∈ σ.rules, P.cells = {(0, r.source), (r.input, r.target)}}
  let isPath : List (Cell d A) → Prop := fun γ =>
    γ ≠ [] ∧
    (∀ c ∈ γ, ∀ c' ∈ γ, c.1 = c'.1 → c = c') ∧
    (∀ e ∈ γ.zip γ.tail, ∃ P ∈ startingPatterns, ∃ v,
      ({e.1, e.2} : Set (Cell d A)) = (translate v P).cells)
  let imageVector : List (Cell d A) → Option (Vector d) := fun γ =>
    (γ.zip γ.tail).foldlM (fun w e => (ruleVector e.1 e.2).map (w + ·)) 0
  let covered : Pattern d A → Prop := fun P =>
    ∀ c ∈ P.cells, ∀ c' ∈ P.cells, ∃ γ, Joins isPath P γ c c'
  let consistentOn : Pattern d A → Prop := fun P => covered P ∧
    ∀ c ∈ P.cells, ∀ c' ∈ P.cells, ∀ γ δ,
      Joins isPath P γ c c' → Joins isPath P δ c c' → imageVector γ = imageVector δ
  let nonOverlappingOn : Pattern d A → Prop := fun P => covered P ∧
    ∀ c ∈ P.cells, ∀ c' ∈ P.cells, c ≠ c' → ∀ γ,
      Joins isPath P γ c c' → ∀ v, imageVector γ = some v →
        Disjoint (support (baseOnCell c))
          ((fun w => v + w) '' support (baseOnCell c'))
  let domino : Prop := d = 2 ∧ ∀ r ∈ σ.rules, UnitOffset r.input
  { translate
    translate_spec := fun _ _ => rfl
    baseOnCell
    baseOnCell_spec := fun _ => rfl
    ruleVector
    ruleVector_spec := dite_ruleVector_eq_some_iff σ
    startingPatterns
    startingPatterns_spec := fun _ => Iff.rfl
    isPath
    isPath_spec := fun _ => Iff.rfl
    imageVector
    imageVector_spec := fun _ => rfl
    imageVector_defined := fun γ hγ => exists_imageVector_eq_some σ γ hγ.2.2
    covered
    covered_spec := fun _ => Iff.rfl
    consistentOn
    consistentOn_spec := fun _ => Iff.rfl
    nonOverlappingOn
    nonOverlappingOn_spec := fun _ => Iff.rfl
    consistent := ∀ P, covered P → consistentOn P
    consistent_spec := Iff.rfl
    nonOverlapping := ∀ P, covered P → nonOverlappingOn P
    nonOverlapping_spec := Iff.rfl
    domino
    domino_spec := Iff.rfl
    dominoToDomino := domino ∧ ∀ r ∈ σ.rules,
      UnitOffset r.output ∧
        (∃ t : A, (σ.base r.source).cells = {(0, t)}) ∧
        (∃ t : A, (σ.base r.target).cells = {(0, t)})
    dominoToDomino_spec := Iff.rfl }

/-! ### The specification determines the semantics -/

-- Patterns with the same cells are equal.
private theorem pattern_eq {P Q : Pattern d A} (h : P.cells = Q.cells) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

-- The specification fields determine every operation, so a substitution has one semantics.
instance instSubsingletonSemantics (σ : Substitution d A) : Subsingleton (Semantics σ) where
  allEq S T := by
    obtain ⟨tr, trs, bc, bcs, rv, rvs, sp, sps, ip, ips, iv, ivs, ivd, cv, cvs, co, cos, no, nos,
      cg, cgs, ng, ngs, dm, dms, dd, dds⟩ := S
    obtain ⟨tr', trs', bc', bcs', rv', rvs', sp', sps', ip', ips', iv', ivs', ivd', cv', cvs', co',
      cos', no', nos', cg', cgs', ng', ngs', dm', dms', dd', dds'⟩ := T
    obtain rfl : tr = tr' :=
      funext fun v => funext fun P => pattern_eq ((trs v P).trans (trs' v P).symm)
    obtain rfl : bc = bc' := funext fun c => (bcs c).trans (bcs' c).symm
    obtain rfl : rv = rv' := funext fun c => funext fun c' =>
      Option.ext fun v => (rvs c c' v).trans (rvs' c c' v).symm
    obtain rfl : sp = sp' := Set.ext fun P => (sps P).trans (sps' P).symm
    obtain rfl : ip = ip' := funext fun γ => propext ((ips γ).trans (ips' γ).symm)
    obtain rfl : iv = iv' := funext fun γ => (ivs γ).trans (ivs' γ).symm
    obtain rfl : cv = cv' := funext fun P => propext ((cvs P).trans (cvs' P).symm)
    obtain rfl : co = co' := funext fun P => propext ((cos P).trans (cos' P).symm)
    obtain rfl : no = no' := funext fun P => propext ((nos P).trans (nos' P).symm)
    obtain rfl : cg = cg' := propext (cgs.trans cgs'.symm)
    obtain rfl : ng = ng' := propext (ngs.trans ngs'.symm)
    obtain rfl : dm = dm' := propext (dms.trans dms'.symm)
    obtain rfl : dd = dd' := propext (dds.trans dds'.symm)
    rfl

end Construction

-- The construction is `Substitution.semantics`, which does not use the hypothesis `1 ≤ d`.
set_option linter.unusedVariables false in
/-- **Combinatorial substitutions, consistency and non-overlapping.** For an arbitrary
alphabet `A` and dimension `d ≥ 1`, construct the semantics of every substitution with finite
base patterns at distinct positions and finitely many deterministic concatenation rules excluding
reversed left-hand sides. The requirement that starting pairs are patterns is explicit in
`Substitution.startingDistinct`, applying the source's distinct-position condition to left-hand
sides as well as base patterns. The base image of a cell ignores its position. Rules give signed
image displacements, starting pairs generate paths, and path image vectors sum those displacements.
Paths may revisit cells, but cells at the same position must agree. Covered patterns connect every
pair of cells. Consistency compares all paths with the same endpoints; non-overlapping requires
disjoint translated base supports for every path between distinct cells, without assuming
consistency. Both global properties range over all covered patterns. Domino substitutions have
dimension two and signed unit source offsets. Domino-to-domino substitutions also have signed unit
output offsets and singleton base images at the origin for both types in each rule; types in no
rule are unrestricted. The alphabet need not be finite or inhabited.

The image construction up to translation and the domino-complete decidability results are
background results, rather than additional assertions of this definition.

Source: T. Jolivet and J. Kari, "Consistency of multidimensional combinatorial substitutions",
Theoretical Computer Science 454 (2012), 178–188, doi:10.1016/j.tcs.2012.03.050;
arXiv:1112.1841v2, Section 2 (definitions), Section 4 (background decidability results). -/
@[nolint unusedArguments]
noncomputable def combinatorialSubstitution (d : ℕ) (hd : 1 ≤ d) (A : Type u)
    (σ : Substitution d A) : Semantics σ :=
  σ.semantics

end Cslib.CombinatorialSubstitutionWanted
