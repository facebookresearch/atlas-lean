/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SAT reduces to RECTANGULAR SPIRAL GALAXIES

Source:
E. D. Demaine, M. Löffler and C. Schmidt, "Rectangular Spiral Galaxies are still hard",
Computational Geometry 110 (2023), 101949, doi:10.1016/j.comgeo.2022.101949, Section 1
(Rectangular Galaxies) and Theorem 2.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RectangularSpiralGalaxiesDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Completeness
import CSLibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Soundness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to RECTANGULAR SPIRAL GALAXIES

Rectangular Galaxies (Demaine, Löffler and Schmidt, Section 1) is Spiral Galaxies in which the
polyomino galaxies are required to be rectangles, an additional restriction beyond `180°`
rotational symmetry around the unique center contained in each rectangle. The question is
whether the puzzle has such a solution. Demaine, Löffler and Schmidt show it NP-complete even
for puzzles whose solutions use only `1 × 1`, `1 × 3` and `3 × 1` galaxies (Theorem 2).

The board, the centres (doubled coordinates) and the galaxy conditions are those of
`MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies`; the extra condition is that every galaxy
is an axis-parallel rectangle of cells, rows `r₁ ≤ r < r₂` and columns `c₁ ≤ c < c₂`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module proves the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `rectangularSpiralGalaxies_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.RectangularSpiralGalaxiesMemNP`.

The reduction goes through MONOTONE 3-SAT. A formula with `m` clauses in which `V` distinct
variables occur (not the declared number of variables) gives the board of its matrix
(`RectangularSpiralGalaxies.Internal.free`), with the rows `2 * k` and `2 * k + 1` for the two
literals of the `k`-th of these variables and one column for each clause. Every
cell of the board that is not free carries a centre in its middle, and no two free cells share a
side, so the galaxies of a solution are its cells that are not free, alone or with two free cells
on opposite sides; they are `1 × 1`, `1 × 3` and `3 × 1` rectangles. A wire for each row and a
line for each column pass these pairings through tiles of `8` by `12` cells, and the line of a
column can change its state only in the tile of a true literal of its clause.

NP-hardness of RECTANGULAR SPIRAL GALAXIES is Theorem 2 of Demaine, Löffler and Schmidt (2023),
and is formalized here. This formalisation makes no claim of independence or priority.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies

open Internal MonotoneThreeSat
open Cslib.Logic.LegacyPL

/-! ### The matrix of a formula -/

/-- The variables of a formula, without repetitions. -/
private def vars (φ : CNF) : List ℕ := (φ.flatMap fun c => c.map Prod.fst).dedup

/-- The row of a literal: `2 * k` when it is the `k`-th variable, `2 * k + 1` when it is its
negation. -/
private def litRow (φ : CNF) (l : ℕ × Bool) : ℕ :=
  if l.2 then 2 * (vars φ).idxOf l.1 else 2 * (vars φ).idxOf l.1 + 1

/-- The matrix of a formula: entry `(i, j)` is true when the `j`-th clause has the literal of the
row `i`. -/
private def matrix (φ : CNF) (i j : ℕ) : Bool := (φ.getD j []).any fun l => decide (litRow φ l = i)

private theorem mem_vars {φ : CNF} {v : ℕ} : v ∈ vars φ ↔ ∃ c ∈ φ, ∃ l ∈ c, l.1 = v := by
  simp [vars, List.mem_dedup, List.mem_flatMap, List.mem_map]

/-- For a formula whose variables are below `n`: some selection of exactly one of the rows `2 * k`
and `2 * k + 1` for each variable occurring in the formula meets every column of its matrix in a
true entry exactly when some assignment of `n` values satisfies the formula. -/
private theorem rows_iff {φ : CNF} {n : ℕ} (hvar : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) :
    (∃ t : ℕ → Bool, (∀ k < (vars φ).length, t (2 * k + 1) = !t (2 * k)) ∧
      ∀ j < φ.length, ∃ i < 2 * (vars φ).length, matrix φ i j = true ∧ t i = true) ↔
    ∃ assign : List Bool, assign.length = n ∧ CNF.Satisfies (fun x => assign.getD x false) φ := by
  constructor
  · rintro ⟨t, ht, hs⟩
    refine ⟨(List.range n).map fun v => t (2 * (vars φ).idxOf v), by simp, ?_⟩
    rw [CNF.satisfies_def]
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨i, -, hm, hti⟩ := hs j hj
    simp only [matrix, List.getD_eq_getElem _ _ hj, List.any_eq_true, decide_eq_true_eq] at hm
    obtain ⟨l, hl, rfl⟩ := hm
    have hv : l.1 < n := hvar _ hc l hl
    have hk : (vars φ).idxOf l.1 < (vars φ).length :=
      List.idxOf_lt_length_of_mem (mem_vars.2 ⟨_, hc, l, hl, rfl⟩)
    refine ⟨l, hl, ?_⟩
    rw [CNFLiteral.satisfies_def, List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map,
      List.getElem_range]
    cases hb : l.2
    · rw [litRow, hb, ite_eq_right (by simp), ht _ hk] at hti
      simpa using hti
    · rwa [litRow, hb, ite_eq_left rfl] at hti
  · rintro ⟨assign, -, hsat⟩
    rw [CNF.satisfies_def] at hsat
    let σ : ℕ → Bool := fun x => assign.getD x false
    refine ⟨fun i => if i % 2 = 0 then σ ((vars φ).getD (i / 2) 0)
      else !σ ((vars φ).getD (i / 2) 0), fun k _ => ?_, fun j hj => ?_⟩
    · simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega,
        show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega]
      simp
    · obtain ⟨l, hl, hsl⟩ := (CNFClause.satisfies_def.1 (hsat _ (List.getElem_mem hj)))
      have hk : (vars φ).idxOf l.1 < (vars φ).length :=
        List.idxOf_lt_length_of_mem (mem_vars.2 ⟨_, List.getElem_mem hj, l, hl, rfl⟩)
      have hg : (vars φ).getD ((vars φ).idxOf l.1) 0 = l.1 := by
        rw [List.getD_eq_getElem _ _ hk]
        exact List.getElem_idxOf hk
      refine ⟨litRow φ l, ?_, ?_, ?_⟩
      · unfold litRow
        split <;> omega
      · simp only [matrix, List.getD_eq_getElem _ _ hj, List.any_eq_true, decide_eq_true_eq]
        exact ⟨l, hl, rfl⟩
      · cases hb : l.2
        · simp only [litRow, hb, Bool.false_eq_true, ↓reduceIte,
            show (2 * (vars φ).idxOf l.1 + 1) % 2 = 1 by omega,
            show (2 * (vars φ).idxOf l.1 + 1) / 2 = (vars φ).idxOf l.1 by omega, one_ne_zero, hg]
          rw [hb] at hsl
          change (!assign.getD l.1 false) = true
          rw [hsl]
          rfl
        · simp only [litRow, hb, ↓reduceIte, show 2 * (vars φ).idxOf l.1 % 2 = 0 by omega,
            show 2 * (vars φ).idxOf l.1 / 2 = (vars φ).idxOf l.1 by omega, hg]
          rw [hb] at hsl
          exact hsl

/-! ### The reduction -/

/-- The test of well-formedness of a MONOTONE 3-SAT instance. -/
private def wf (I : MonotoneThreeSatInstance) : Bool :=
  I.2.all fun c => decide (c.length = 3) && c.all (fun l => decide (l.1 < I.1)) &&
    (c.all (fun l => l.2) || c.all (fun l => !l.2))

private theorem wf_iff (I : MonotoneThreeSatInstance) :
    wf I = true ↔ MonotoneThreeSat.WellFormed I := by
  simp [wf, MonotoneThreeSat.WellFormed, List.all_eq_true, and_assoc]

/-- The puzzle of a MONOTONE 3-SAT instance: the board of the matrix of its formula, or the empty
array when the instance is malformed. -/
private def convert (I : MonotoneThreeSatInstance) : RectangularSpiralGalaxiesInstance :=
  if wf I then
    puzzle (8 * (2 * (vars I.2).length) + 2) (12 * I.2.length + 5)
      (free (matrix I.2) (2 * (vars I.2).length) I.2.length)
  else []

private theorem convert_correct (I : MonotoneThreeSatInstance) :
    (RectangularSpiralGalaxies.WellFormed (convert I) ∧
      RectangularSpiralGalaxiesFeasible (convert I)) ↔
      MonotoneThreeSat.WellFormed I ∧ MonotoneThreeSatFeasible I := by
  by_cases hw : wf I = true
  · have hw' := (wf_iff I).1 hw
    have hb : RectangularSpiralGalaxies.WellFormed (puzzle (8 * (2 * (vars I.2).length) + 2)
        (12 * I.2.length + 5) (free (matrix I.2) (2 * (vars I.2).length) I.2.length)) :=
      SpiralGalaxies.wellFormed_board (by omega) (by omega)
    rw [convert, ite_eq_left hw, and_iff_right hb, and_iff_right hw']
    rw [MonotoneThreeSatFeasible, ← rows_iff (n := I.1) fun c hc l hl => (hw' c hc).2.1 l hl]
    exact ⟨exists_rows_of_feasible, fun ⟨t, ht, hs⟩ => feasible_of_rows t ht hs⟩
  · rw [convert, ite_eq_right hw]
    have h₁ : ¬ RectangularSpiralGalaxies.WellFormed [] := by
      simp [RectangularSpiralGalaxies.WellFormed, SpiralGalaxies.WellFormed]
    have h₂ : ¬ MonotoneThreeSat.WellFormed I := fun h => hw ((wf_iff I).2 h)
    exact ⟨fun h => (h₁ h.1).elim, fun h => (h₂ h.1).elim⟩

/-! ### Polynomial time -/

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding FrameLoop

attribute [local fun_prop] BinaryNatGcd.mod2

section raw

variable {α : Type} [BitstringEncoding α]

/-- The free cells of the board, with the entry `μ` for the tile of the cell. -/
private def freeWith (μ : Bool) (N m r c : ℕ) : Bool :=
  if r < 8 * N then
    if c = 0 then strip r
    else if c ≤ 12 * m then tile μ (r % 8) ((c - 1) % 12)
    else if c = 12 * m + 2 then decide (r % 8 = 4)
    else if c = 12 * m + 4 then strip r
    else false
  else decide (r = 8 * N + 1 ∧ 1 ≤ c ∧ c ≤ 12 * m ∧ ((c - 1) % 12 = 2 ∨ (c - 1) % 12 = 8))

private theorem rawFlag {β : Type} [BitstringEncoding β] {p : α → Bool} (hp : PolyRaw p)
    (g : Bool → α → β) (h : ∀ b, PolyRaw (g b)) : PolyRaw (fun x => g (p x) x) := by
  refine (hp.ite (h true) (h false)).congr fun x => ?_
  cases p x <;> rfl

@[local fun_prop]
private theorem rawLe {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (f x ≤ g x)) := PolyRaw.le hf hg

@[local fun_prop]
private theorem rawOr {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyRaw (fun a => decide (p a))) (hq : PolyRaw (fun a => decide (q a))) :
    PolyRaw (fun a => decide (p a ∨ q a)) :=
  (PolyRaw.or_comp hp hq).congr fun a => by simp

@[local fun_prop]
private theorem rawTile (β : Bool) {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => tile β (a x) (b x)) := by
  unfold tile
  fun_prop

@[local fun_prop]
private theorem rawStrip {r : α → ℕ} (hr : PolyRaw r) : PolyRaw (fun x => strip (r x)) := by
  unfold strip
  fun_prop

private theorem rawFreeWith (β : Bool) {N m r c : α → ℕ} (hN : PolyRaw N) (hm : PolyRaw m)
    (hr : PolyRaw r) (hc : PolyRaw c) :
    PolyRaw (fun x => freeWith β (N x) (m x) (r x) (c x)) := by
  unfold freeWith
  fun_prop

private theorem length_vars_le (I : MonotoneThreeSatInstance) :
    (vars I.2).length ≤ (bitEncode I).length ∧ I.2.length ≤ (bitEncode I).length := by
  have h₁ : (bitEncode I.2).length ≤ (bitEncode I).length := by
    rw [PolyRaw.encode_prod, List.length_append]
    omega
  have h₂ : ∀ φ : CNF, (φ.flatMap fun c => c.map Prod.fst).length ≤ (bitEncode φ).length := by
    intro φ
    induction φ with
    | nil => simp
    | cons c φ ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, PolyRaw.encode_cons,
        List.length_append, length_delimit]
      have := PolyRaw.length_le_encode_list c
      omega
  exact ⟨(List.dedup_sublist _).length_le.trans ((h₂ I.2).trans h₁),
    (PolyRaw.length_le_encode_list I.2).trans h₁⟩

/-- The puzzle of an instance is written in polynomial time. -/
private theorem rawConvert : PolyRaw convert := by
  have hwf : PolyRaw wf := by
    unfold wf
    fun_prop
  have hrows : PolyRaw (fun I : MonotoneThreeSatInstance =>
      List.range (2 * (8 * (2 * (vars I.2).length) + 2) + 1)) := by
    refine PolyRaw.range (by unfold vars; fun_prop) (Polynomial.C 32 * Polynomial.X + 5)
      fun I => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    have := (length_vars_le I).1
    omega
  have hcols : PolyRaw (fun I : MonotoneThreeSatInstance =>
      List.range (2 * (12 * I.2.length + 5) + 1)) := by
    refine PolyRaw.range (by fun_prop) (Polynomial.C 24 * Polynomial.X + 11) fun I => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    have := (length_vars_le I).2
    omega
  have hpix : PolyRaw (fun q : (MonotoneThreeSatInstance × ℕ) × ℕ =>
      decide (q.1.2 % 2 = 1 ∧ q.2 % 2 = 1 ∧
        free (matrix q.1.1.2) (2 * (vars q.1.1.2).length) q.1.1.2.length (q.1.2 / 2) (q.2 / 2) =
          false)) := by
    have hM : PolyRaw (fun q : (MonotoneThreeSatInstance × ℕ) × ℕ =>
        matrix q.1.1.2 (q.1.2 / 2 / 8) ((q.2 / 2 - 1) / 12)) := by
      unfold matrix litRow vars
      fun_prop
    have hF := rawFlag hM (fun β q => freeWith β (2 * (vars q.1.1.2).length) q.1.1.2.length
      (q.1.2 / 2) (q.2 / 2)) fun β => rawFreeWith β (by unfold vars; fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop)
    exact PolyRaw.decide_and (by fun_prop) (PolyRaw.decide_and (by fun_prop)
      (PolyRaw.decide_eq hF (PolyRaw.const false)))
  have hinner : PolyRaw (fun p : MonotoneThreeSatInstance × ℕ =>
      (List.range (2 * (12 * p.1.2.length + 5) + 1)).map fun b =>
        decide (p.2 % 2 = 1 ∧ b % 2 = 1 ∧
          free (matrix p.1.2) (2 * (vars p.1.2).length) p.1.2.length (p.2 / 2) (b / 2) = false)) :=
    PolyRaw.listMap (h := fun p : MonotoneThreeSatInstance × ℕ =>
      List.range (2 * (12 * p.1.2.length + 5) + 1))
      (PolyRaw.comp (f := fun p : MonotoneThreeSatInstance × ℕ => p.1)
        (g := fun I : MonotoneThreeSatInstance => List.range (2 * (12 * I.2.length + 5) + 1))
        PolyRaw.fst hcols) hpix
  have hboard := PolyRaw.listMap (h := fun I : MonotoneThreeSatInstance =>
      List.range (2 * (8 * (2 * (vars I.2).length) + 2) + 1))
    (f := fun I a => (List.range (2 * (12 * I.2.length + 5) + 1)).map fun b =>
        decide (a % 2 = 1 ∧ b % 2 = 1 ∧
          free (matrix I.2) (2 * (vars I.2).length) I.2.length (a / 2) (b / 2) = false))
    hrows hinner
  refine (PolyRaw.ite hwf hboard PolyRaw.nil).congr fun I => ?_
  rfl

end raw

/-- **MONOTONE 3-SAT reduces to RECTANGULAR SPIRAL GALAXIES.** -/
private theorem reduction :
    Cslib.Complexity.PolyManyOneRed monotoneThreeSatDec rectangularSpiralGalaxiesDec := by
  classical
  have h := PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      polyCanonical_bool))))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_bool))))
    rawConvert []
  refine ⟨_, h.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff, Function.comp_apply]
  unfold monotoneThreeSatDec rectangularSpiralGalaxiesDec
  rw [bitDecode_bitEncode]
  cases bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp [RectangularSpiralGalaxies.WellFormed, SpiralGalaxies.WellFormed]
  | some I =>
    rw [decide_eq_true_eq, decide_eq_true_eq]
    exact (convert_correct I).symm

/-- **SAT reduces to RECTANGULAR SPIRAL GALAXIES.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Demaine, Löffler and Schmidt (2023), Theorem 2. -/
public theorem satDec_polyManyOneRed_rectangularSpiralGalaxies :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec rectangularSpiralGalaxiesDec :=
  (monotoneThreeSat_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    reduction

end MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies
