/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NumericalTaxonomyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# NUMERICAL TAXONOMY is NP-complete

For hardness, two auxiliary points per vertex force a midpoint on a common segment.
The edge constraints separate those midpoints, and three intervals give a coloring.
For membership, choose a branch of each four-point inequality and scale the distances
so strict positivity becomes a closed linear constraint. A small rational solution of
this system gives a certificate that can be checked without reconstructing the tree.
-/

namespace MetaMathlibExt.Complexity.NPComplete.NumericalTaxonomy

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp
open MathlibExt.Biology.Phylogenetics.Buneman

private abbrev Pair := ℕ × ℕ
private abbrev Rows := List (List Pair)

private theorem tree_laws {X : Type} {d : X → X → ℝ} (h : IsTreeMetric d) :
    (∀ a, d a a = 0) ∧ ∀ a b, d a b = d b a := by
  obtain ⟨V, _, G, hG, w, ι, _, hd⟩ := h
  refine ⟨fun a => by simpa using hd a a .nil SimpleGraph.Walk.IsPath.nil, fun a b => ?_⟩
  obtain ⟨p, hp, -⟩ := hG.existsUnique_path (ι a) (ι b)
  rw [hd a b p hp, hd b a p.reverse hp.reverse, SimpleGraph.Walk.edges_reverse,
    List.map_reverse, List.sum_reverse]

private def table (n : ℕ) (f : ℕ → ℕ → Pair) : Rows :=
  (List.range n).map fun a => (List.range n).map (f a)

private theorem table_get {n a b : ℕ} (f : ℕ → ℕ → Pair) (ha : a < n) (hb : b < n) :
    ((table n f).getD a []).getD b (0, 1) = f a b := by
  simp [table, ha, hb]

/-! ### Forced midpoints and distances along a line -/

private theorem triangle_from_four {X : Type} {d : X → X → ℝ}
    (h : FourPointCondition d) (s : ∀ i j, d i j = d j i) (z : ∀ i, d i i = 0)
    (a b c : X) : d a b ≤ d a c + d c b := by
  have w := h a b c c
  rw [z, add_zero, max_self, s b c] at w
  exact w

private theorem forced_between {X : Type} {d : X → X → ℝ}
    (h : FourPointCondition d) (s : ∀ i j, d i j = d j i) (z : ∀ i, d i i = 0)
    (A B u v x : X) (hu : d A u ≤ 40) (hv : d B v ≤ 40) (huv : 230 ≤ d u v)
    (hx : d x u ≤ 115) (hy : d x v ≤ 115) :
    d A x + d B x = d A B ∧ 75 ≤ d A x ∧ 75 ≤ d B x := by
  have tri := triangle_from_four h s z
  have ht := tri u v x
  rw [s u x] at ht
  have w₁ := tri x u A
  have w₂ := tri x v B
  rw [s x A] at w₁
  rw [s x B] at w₂
  have h₁ : 75 ≤ d A x := by linarith
  have h₂ : 75 ≤ d B x := by linarith
  have l := h u v A x
  have r := h u v B x
  rw [s u A, s v x, s u x, s v A] at l
  rw [s u B, s v x, s u x, s v B] at r
  have w := h A v B u
  rw [s v u, s v B] at w
  have b := tri A B x
  rw [s x B] at b
  refine ⟨?_, h₁, h₂⟩
  rcases le_max_iff.mp l with l | l <;> rcases le_max_iff.mp r with r | r <;>
    rcases le_max_iff.mp w with w | w <;> linarith

private theorem spine_distance {X : Type} {d : X → X → ℝ}
    (h : FourPointCondition d)
    (A B x y : X) (hx : d A x + d B x = d A B) (hy : d A y + d B y = d A B) :
    d x y ≤ |d A x - d A y| := by
  have w := h A B x y
  rcases le_max_iff.mp w with w | w
  · linarith [le_abs_self (d A x - d A y)]
  · linarith [neg_le_abs (d A x - d A y)]

private theorem line_four (a b c d : ℝ) :
    |a - b| + |c - d| ≤ max (|a - c| + |b - d|) (|a - d| + |b - c|) := by
  rw [le_max_iff]
  rcases le_total a b with h | h <;> rcases le_total c d with g | g
  · right
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr g)]
    linarith [neg_le_abs (a - d), le_abs_self (b - c)]
  · left
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr g)]
    linarith [neg_le_abs (a - c), le_abs_self (b - d)]
  · left
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr g)]
    linarith [le_abs_self (a - c), neg_le_abs (b - d)]
  · right
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr g)]
    linarith [le_abs_self (a - d), neg_le_abs (b - c)]

/-! ### From a list of edges to a distance matrix -/

private inductive Site where
  | left | right | mid (i : ℕ) | low (i : ℕ) | high (i : ℕ)

open Site

private def code : Site → ℕ
  | left => 0
  | right => 1
  | mid i => 3 * i + 2
  | low i => 3 * i + 3
  | high i => 3 * i + 4

private def tag (a : ℕ) := if a < 2 then a else (a - 2) % 3 + 2
private def idx (a : ℕ) := (a - 2) / 3

private def site (a : ℕ) : Site :=
  if tag a = 0 then left else if tag a = 1 then right else if tag a = 2 then mid (idx a)
  else if tag a = 3 then low (idx a) else high (idx a)

private theorem code_site (a : ℕ) : code (site a) = a := by
  by_cases h : a < 2
  · interval_cases a <;> rfl
  have hr : (a - 2) % 3 = 0 ∨ (a - 2) % 3 = 1 ∨ (a - 2) % 3 = 2 := by omega
  rcases hr with hr | hr | hr <;> norm_num [site, tag, h, hr, code, idx] <;> omega

private theorem tag_code (s : Site) : tag (code s) = match s with
    | left => 0 | right => 1 | mid _ => 2 | low _ => 3 | high _ => 4 := by
  cases s <;> simp [tag, code]

private theorem idx_code (s : Site) : idx (code s) = match s with
    | left | right => 0 | mid i | low i | high i => i := by
  cases s <;> simp only [idx, code] <;> omega

-- Only one orientation of each pair of different tags carries a nonzero value.
private def oriented (E : List Pair) (a b : ℕ) : ℕ :=
  if tag a = 0 then
    if tag b = 1 then 120 else if tag b = 2 then 80 else if tag b = 4 then 195 else 0
  else if tag a = 1 then
    if tag b = 2 then 80 else if tag b = 3 then 195 else 0
  else if tag a = 2 then
    if tag b = 2 then if (idx a, idx b) ∈ E then 44 else 0
    else if 2 < tag b then if idx a = idx b then 75 else 115
    else 0
  else if tag a = 3 ∧ tag b = 4 then if idx a = idx b then 270 else 230
  else 0

private def center (E : List Pair) (a b : ℕ) : ℕ :=
  if a = b then 0 else max (oriented E a b) (oriented E b a)

private theorem center_symm (E : List Pair) (a b : ℕ) : center E a b = center E b a := by
  simp only [center, eq_comm (a := a), max_comm (oriented E a b)]

private def instanceOf (n : ℕ) (E : List Pair) : NumericalTaxonomyInstance :=
  (table (3 * n + 2) fun a b => (center E a b, 1), (40, 1))

private theorem instance_size (n : ℕ) (E : List Pair) :
    (instanceOf n E).1.length = 3 * n + 2 := by simp [instanceOf, table]

private theorem instance_cell {n a b : ℕ} {E : List Pair}
    (ha : a < (instanceOf n E).1.length) (hb : b < (instanceOf n E).1.length) :
    cell (instanceOf n E) a b = (center E a b, 1) := by
  rw [instance_size] at ha hb
  exact table_get (fun i j => (center E i j, 1)) ha hb

private theorem instance_wf (n : ℕ) (E : List Pair) : WellFormed (instanceOf n E) := by
  refine ⟨?_, Nat.zero_lt_one, fun a ha b hb => ?_, fun a ha => ?_⟩
  · simp [instanceOf, table]
    grind
  · rw [instance_cell ha hb, instance_cell hb ha, center_symm E a b]
  · simp [instance_cell ha ha, center]

private noncomputable def coord (c : ℕ → Fin 3) (i : ℕ) : ℝ :=
  75 + 9 * (c i).val / 2 + 1 / (2 * ((i : ℝ) + 2))

private theorem coord_bounds (c : ℕ → Fin 3) (i : ℕ) :
    75 + 9 * ((c i).val : ℝ) / 2 < coord c i ∧
      coord c i < 75 + 9 * ((c i).val : ℝ) / 2 + 1 / 2 := by
  unfold coord
  exact ⟨lt_add_of_pos_right _ (by positivity), add_lt_add_right
    (one_div_lt_one_div_of_lt (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) i)])) _⟩

private theorem coord_range (c : ℕ → Fin 3) (i : ℕ) : 75 ≤ coord c i ∧ coord c i ≤ 85 := by
  have hi : ((c i).val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (c i).isLt
  obtain ⟨h, h'⟩ := coord_bounds c i
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (c i).val]

private theorem coord_sep {c : ℕ → Fin 3} {i j : ℕ} (h : c i ≠ c j) :
    4 ≤ |coord c i - coord c j| := by
  obtain ⟨h₁, h₂⟩ := coord_bounds c i
  obtain ⟨h₃, h₄⟩ := coord_bounds c j
  rcases lt_or_gt_of_ne h with h | h
  · have ht : ((c i).val : ℝ) + 1 ≤ (c j).val := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [neg_le_abs (coord c i - coord c j)]
  · have ht : ((c j).val : ℝ) + 1 ≤ (c i).val := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [le_abs_self (coord c i - coord c j)]

private theorem coord_inj (c : ℕ → Fin 3) : Function.Injective (coord c) := by
  intro i j h
  by_cases he : c i = c j
  · unfold coord at h
    rw [he, add_right_inj, one_div, one_div, inv_inj] at h
    exact_mod_cast (show (i : ℝ) = j by linarith)
  · have := coord_sep he
    norm_num [h] at this

private noncomputable def pos (c : ℕ → Fin 3) : Site → ℝ
  | left => 0
  | right => 160
  | mid i => coord c i
  | low i => coord c i - 115
  | high i => coord c i + 115

private theorem pos_inj (c : ℕ → Fin 3) : Function.Injective (pos c) := by
  intro a b h
  cases a <;> cases b <;> simp only [pos, add_left_inj, sub_left_inj] at h
  all_goals try rfl
  all_goals try exact congrArg _ (coord_inj c h)
  all_goals
    first
    | rename_i i j; linarith [coord_range c i, coord_range c j]
    | rename_i i; linarith [coord_range c i]
    | norm_num at h

set_option maxHeartbeats 2000000 in
-- There are 25 pairs of site types, with additional branches for edges and shared indices.
private theorem fits_line {c : ℕ → Fin 3} {E : List Pair} (hc : ColProper c E)
    (a b : Site) : |(|pos c a - pos c b| - center E (code a) (code b) : ℝ)| ≤ 40 := by
  by_cases h : code a = code b
  · have hs (s : Site) : site (code s) = s := by cases s <;> simp [site, tag_code, idx_code]
    have h' : a = b := by simpa [hs] using congrArg site h
    subst b
    norm_num [center]
  rw [center, ite_eq_right h, abs_le]
  have edge (i j : ℕ) (he : (i, j) ∈ E) : 4 ≤ |coord c i - coord c j| := coord_sep (hc _ he)
  have ha := coord_range c (idx (code a))
  have hb := coord_range c (idx (code b))
  cases a <;> cases b <;>
    norm_num [pos, oriented, tag_code, idx_code] at ha hb ⊢
  all_goals try (split_ifs <;> norm_num)
  all_goals grind [abs_le, abs_sub_comm]

private theorem feasible_of_coloring (n : ℕ) {E : List Pair} {c : ℕ → Fin 3}
    (hc : ColProper c E) : NumericalTaxonomyFeasible (instanceOf n E) := by
  let f (a : Fin (instanceOf n E).1.length) := pos c (site a.val)
  refine ⟨fun a b => |f a - f b|, isTreeMetric_of_fourPointCondition _ (by simp)
    (fun _ _ => abs_sub_comm _ _) (fun _ _ _ _ => line_four _ _ _ _), ?_, ?_⟩
  · intro a b h
    apply abs_pos.mpr
    intro he
    apply h
    have := congrArg code (pos_inj c (sub_eq_zero.mp he))
    exact Fin.ext (by simpa [code_site] using this)
  · intro a b _
    rw [entry, instance_cell a.isLt b.isLt]
    have := fits_line hc (site a) (site b)
    rw [code_site, code_site] at this
    change |(|f a - f b| - ratValue (center E a b, 1))| ≤ ratValue (40, 1)
    simpa [ratValue, f] using this

private noncomputable def color (x : ℝ) : Fin 3 :=
  if x < 79 then 0 else if x < 83 then 1 else 2

private theorem color_ne {x y : ℝ} (hx : 75 ≤ x) (hx' : x ≤ 85) (hy : 75 ≤ y) (hy' : y ≤ 85)
    (h : 4 ≤ |x - y|) : color x ≠ color y := by
  rw [le_abs] at h
  unfold color
  split_ifs <;> first | decide | (rcases h with h | h <;> linarith)

private theorem coloring_of_feasible {n : ℕ} {E : List Pair}
    (hb : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hf : NumericalTaxonomyFeasible (instanceOf n E)) : ∃ c, ColProper c E := by
  obtain ⟨d, ht, _, fit⟩ := hf
  have ⟨z, s⟩ := tree_laws ht
  have h := ht.fourPointCondition
  let N := (instanceOf n E).1.length
  have hn : N = 3 * n + 2 := instance_size n E
  have bound (a b : Fin N) : |d a b - (center E a b : ℝ)| ≤ 40 := by
    have step (i j : Fin N) (hij : i < j) : |d i j - (center E i j : ℝ)| ≤ 40 := by
      have hh := fit i j hij
      rw [entry, instance_cell i.isLt j.isLt] at hh
      change |d i j - ratValue (center E i j, 1)| ≤ ratValue (40, 1) at hh
      simpa [ratValue] using hh
    rcases lt_trichotomy a b with he | rfl | he
    · exact step _ _ he
    · norm_num [z, center]
    · rw [s, center_symm]; exact step _ _ he
  let A : Fin N := ⟨0, by omega⟩
  let B : Fin N := ⟨1, by omega⟩
  let X (i : ℕ) : Fin N := if hi : i < n then ⟨code (mid i), by simp [code]; omega⟩ else A
  have hX (i : ℕ) (hi : i < n) : (X i).val = code (mid i) := by simp [X, hi]
  have hab : d A B ≤ 160 := by
    have he := bound A B
    rw [show center E A B = 120 by rfl] at he
    norm_num [abs_le] at he
    linarith
  have middle (i : ℕ) (hi : i < n) :
      d A (X i) + d B (X i) = d A B ∧ 75 ≤ d A (X i) ∧ 75 ≤ d B (X i) := by
    let u : Fin N := ⟨code (low i), by simp [code]; omega⟩
    let v : Fin N := ⟨code (high i), by simp [code]; omega⟩
    have hu := bound A u
    have hv := bound B v
    have huv := bound u v
    have hx := bound (X i) u
    have hy := bound (X i) v
    have ha : A.val = code left := rfl
    have hb' : B.val = code right := rfl
    have h₁ : u.val = code (low i) := rfl
    have h₂ : v.val = code (high i) := rfl
    simp only [ha, hb', h₁, h₂, hX i hi, center, oriented, tag_code, idx_code] at hu hv huv hx hy
    norm_num [code, abs_le] at hu hv huv hx hy
    apply forced_between h s z A B u v (X i) <;> linarith
  refine ⟨fun i => color (d A (X i)), ?_⟩
  rintro ⟨i, j⟩ he
  obtain ⟨hi, hj, hij⟩ := hb _ he
  obtain ⟨ei, li, ri⟩ := middle i hi
  obtain ⟨ej, lj, rj⟩ := middle j hj
  apply color_ne li (by linarith) lj (by linarith)
  apply le_trans _ (spine_distance h A B _ _ ei ej)
  have hh := bound (X i) (X j)
  have hne : code (mid i) ≠ code (mid j) := by simp [code]; omega
  rw [hX i hi, hX j hj, center, ite_eq_right hne] at hh
  norm_num [oriented, tag_code, idx_code, he, abs_le] at hh
  split_ifs at hh <;> norm_num at hh <;> linarith

/-! ### Bounded tests on the canonical encodings -/

section Tests

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

open Classical in
private def Test (P : A → Prop) := PolyRaw (fun a => decide (P a))

private theorem Test.congr {P Q : A → Prop} (hp : Test P) (h : ∀ a, P a ↔ Q a) : Test Q :=
  (funext fun a => propext (h a) : P = Q) ▸ hp

private theorem Test.and {P Q : A → Prop} (hp : Test P) (hq : Test Q) :
    Test (fun a => P a ∧ Q a) := by
  unfold Test at *
  exact (PolyRaw.boolOp Bool.and hp hq).congr fun a => Bool.eq_iff_iff.mpr (by simp)

private theorem Test.not {P : A → Prop} (hp : Test P) : Test (fun a => ¬ P a) := by
  unfold Test at *
  exact (PolyRaw.boolOp (fun b _ => !b) hp hp).congr fun a => by simp

private theorem Test.or {P Q : A → Prop} (hp : Test P) (hq : Test Q) :
    Test (fun a => P a ∨ Q a) := by
  unfold Test at *
  exact (PolyRaw.boolOp Bool.or hp hq).congr fun a => Bool.eq_iff_iff.mpr (by simp)

private theorem Test.imp {P Q : A → Prop} (hp : Test P) (hq : Test Q) :
    Test (fun a => P a → Q a) := (hp.not.or hq).congr fun _ => or_iff_not_imp_left.trans (by simp)

private theorem Test.cond {P : A → Prop} [DecidablePred P] (hp : Test P) {f g : A → B}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => if P a then f a else g a) := by
  unfold Test at hp
  exact (PolyRaw.ite hp hf hg).congr fun a => by simp

private theorem testEq {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Test (fun a => f a = g a) := by
  unfold Test
  exact ((hf.pair hg).comp PolyRaw.natEq).congr fun _ => by simp

private theorem testLt {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Test (fun a => f a < g a) := by
  unfold Test
  exact ((hf.pair hg).comp PolyRaw.natLt).congr fun _ => by simp

private theorem testAll {f : A → List B} (hf : PolyRaw f) {P : A → B → Prop}
    (hp : Test (fun p : A × B => P p.1 p.2)) : Test (fun a => ∀ b ∈ f a, P a b) := by
  classical
  have h := PolyRaw.listFlatMap (f := fun a b => if P a b then [] else [true]) hf
    (hp.cond PolyRaw.nil (PolyRaw.const [true]))
  exact (testEq (h.comp PolyRaw.length) (PolyRaw.const 0)).congr fun _ => by
    rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
    simp

private theorem testFor {f : A → List B} (hf : PolyRaw f) {P : A → ℕ → Prop}
    (hp : Test (fun p : A × ℕ => P p.1 p.2)) : Test (fun a => ∀ b < (f a).length, P a b) :=
  (testAll (P := P) (hf.comp PolyRaw.rangeLength) hp).congr fun _ => by simp

private theorem rawGet {f : A → List B} {j : A → ℕ} (hf : PolyRaw f) (hj : PolyRaw j) (d : B) :
    PolyRaw (fun a => (f a).getD (j a) d) := by
  have h : PolyRaw (fun l : List B => l.headD d) := by
    obtain ⟨g, hg, he⟩ := PolyRaw.append PolyRaw.id (PolyRaw.const [d])
    refine ⟨_, hg.comp polyFirstFrame, fun l => ?_⟩
    rw [Function.comp_apply, he]
    cases l <;> simp [PolyRaw.encode_cons, firstFrame_delimit]
  refine (((hf.pair hj).comp PolyRaw.dropTakeOne).comp h).congr fun a => ?_
  simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getD_eq_getElem?_getD]

end Tests

private theorem pairCanon : PolyCanonical Pair :=
  polyCanonical_prod polyCanonical_nat polyCanonical_nat

private theorem pairDecode : PolyDecodable Pair :=
  polyDecodable_prod polyDecodable_nat polyDecodable_nat

/-! ### The polynomial-time reduction -/

section Reduction

variable {A : Type} [BitstringEncoding A] {a b : A → ℕ} {e : A → List Pair}

private theorem rawTag (ha : PolyRaw a) : PolyRaw (fun s => tag (a s)) := by
  have ht := (ha.natSub (PolyRaw.const 2)).pair (PolyRaw.const 3)
  exact (testLt ha (PolyRaw.const 2)).cond ha
    ((ht.comp (show PolyRaw (fun p : Pair => p.1 % p.2) from BinaryNatArith.natMod_raw)).natAdd
      (PolyRaw.const 2))

private theorem rawIdx (ha : PolyRaw a) : PolyRaw (fun s => idx (a s)) :=
  (ha.natSub (PolyRaw.const 2)).natDiv (PolyRaw.const 3)

private theorem rawMember (he : PolyRaw e) (ha : PolyRaw a) (hb : PolyRaw b) :
    Test (fun s => (a s, b s) ∈ e s) := by
  have h : Test (fun s => ∀ p ∈ e s, ¬ (a s = p.1 ∧ b s = p.2)) := by
    apply testAll he
    exact ((testEq (PolyRaw.fst.comp ha) (PolyRaw.snd.comp PolyRaw.fst)).and
      (testEq (PolyRaw.fst.comp hb) (PolyRaw.snd.comp PolyRaw.snd))).not
  exact h.not.congr fun s => by simp [Prod.forall]

private theorem rawOriented (he : PolyRaw e) (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun s => oriented (e s) (a s) (b s)) := by
  have ta (k : ℕ) := testEq (rawTag ha) (PolyRaw.const k)
  have tb (k : ℕ) := testEq (rawTag hb) (PolyRaw.const k)
  have eq := testEq (rawIdx ha) (rawIdx hb)
  have mem := rawMember he (rawIdx ha) (rawIdx hb)
  have k (n : ℕ) := PolyRaw.const (α := A) n
  exact (ta 0).cond ((tb 1).cond (k 120) ((tb 2).cond (k 80) ((tb 4).cond (k 195) (k 0))))
    ((ta 1).cond ((tb 2).cond (k 80) ((tb 3).cond (k 195) (k 0)))
      ((ta 2).cond ((tb 2).cond (mem.cond (k 44) (k 0))
        ((testLt (k 2) (rawTag hb)).cond (eq.cond (k 75) (k 115)) (k 0)))
        (((ta 3).and (tb 4)).cond (eq.cond (k 270) (k 230)) (k 0))))

private theorem rawCenter (he : PolyRaw e) (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun s => center (e s) (a s) (b s)) := by
  have u := rawOriented he ha hb
  have v := rawOriented he hb ha
  refine (testEq ha hb).cond (PolyRaw.const 0) (((testLt u v).cond v u).congr ?_)
  intro s
  split <;> [exact (max_eq_right (by omega)).symm; exact (max_eq_left (by omega)).symm]

open GraphColoring.Hardness GraphColoring.Transducer

private def edgeList (s : List Bool) : List Pair :=
  (bitDecode (α := GraphColoring.GraphColoringInstance) (convF s)).elim [] (fun p => p.2.1)

-- The gadget graph uses `n + 3 * |E|` vertices. Padding with isolated vertices up to
-- three times the unary input length avoids tabulating a range from a binary field.
private def buildInstance (s : List Bool) := instanceOf (3 * s.length) (edgeList s)

private theorem rawBuild : PolyRaw buildInstance := by
  have he : PolyRaw edgeList := PolyRaw.of_bits (isPolyTime_convF.comp (PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list pairCanon)
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list pairDecode)
      polyDecodable_nat)) PolyRaw.snd_fst []))
  have hr : PolyRaw (fun s : List Bool => List.range (3 * (3 * s.length) + 2)) := by
    have h := (PolyRaw.const 3).natMul (PolyRaw.length (α := Bool))
    refine PolyRaw.range (((PolyRaw.const 3).natMul h).natAdd (PolyRaw.const 2))
      (Polynomial.C 9 * Polynomial.X + Polynomial.C 2) ?_
    intro s
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have := PolyRaw.length_le_encode_list s
    omega
  unfold buildInstance instanceOf table
  apply PolyRaw.pair _ (PolyRaw.const (40, 1))
  apply PolyRaw.listMap hr
  apply PolyRaw.listMap (PolyRaw.fst.comp hr)
  exact (rawCenter (PolyRaw.fst.comp (PolyRaw.fst.comp he)) (PolyRaw.fst.comp PolyRaw.snd)
    PolyRaw.snd).pair (PolyRaw.const 1)

private theorem edges_length (E : List Pair) : E.length ≤ (edgeBits E).length := by
  induction E with
  | nil => simp
  | cons p E ih =>
    simp [edgeBits] at ih ⊢
    omega

private theorem reduction : Cslib.CookLevin.PolyManyOneRed Cslib.CookLevin.satDec
    numericalTaxonomyDec := by
  refine ⟨fun x => bitEncode (buildInstance (reduceCol x)),
    (isPolyTime_reduceCol.comp rawBuild.isPolyTime).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  have hg := (gad_good n es n le_rfl hb').2
  have bounds : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e h => ⟨(hg e h).2.1, (hg e h).2.2.1, (hg e h).2.2.2.1⟩
  have hlen : n + 3 * es.length ≤ 3 * (encodeE n es).length := by
    simp only [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    have := edges_length es
    omega
  have ht := colorable_target_iff hb
  change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _ at ht
  rw [colorable_iff_exists_colProper bounds] at ht
  rw [satDec_eq_col3Dec_reduceCol, hx]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, ← ht, and_iff_right hb']
  simp only [numericalTaxonomyDec, buildInstance, edgeList, hx, convF_encodeE,
    bitDecode_bitEncode, Option.elim_some, target, decide_eq_true_eq, instance_wf, true_and]
  exact ⟨fun ⟨_, hc⟩ => feasible_of_coloring _ hc,
    coloring_of_feasible (fun e h => ⟨lt_of_lt_of_le (bounds e h).1 hlen,
      lt_of_lt_of_le (bounds e h).2.1 hlen, (bounds e h).2.2⟩)⟩

end Reduction

/-! ### Small witnesses for homogeneous linear tests

Retain each weak inequality that holds at the given point and give a unit margin to the
strict ones, after scaling. In particular this retains whichever side of a four-point
maximum witnessed the inequality. A nonnegative slack variable per row puts these
constraints in the equality form of the rational feasibility bound.
-/

private def Preserves (a b : ℝ) : Prop := (0 ≤ a → 0 ≤ b) ∧ (0 < a → 0 < b)

private def Short (m : ℕ) (q : ℚ) := q.num.natAbs.size ≤ m ∧ q.den.size ≤ m

section Linear

variable {I R : Type} [Fintype I] [Fintype R]

private noncomputable def lin (a : I → ℤ) (x : I → ℝ) : ℝ := ∑ j, a j * x j

private theorem small_solution (A : R → I → ℤ) (b : R → ℤ) (B : ℕ)
    (hA : ∀ r j, |A r j| ≤ 2 ^ B) (hb : ∀ r, |b r| ≤ 2 ^ B)
    (x : I → ℝ) (hx : 0 ≤ x) (h : ∀ r, (b r : ℝ) ≤ lin (A r) x) :
    ∃ q : I → ℚ, 0 ≤ q ∧ (∀ r, (b r : ℝ) ≤ lin (A r) (fun j => q j)) ∧
      ∀ j, Short ((Fintype.card I + Fintype.card R + Fintype.card R + B + 2) ^ 2) (q j) := by
  classical
  let M : Matrix R (I ⊕ R) ℤ := Matrix.of fun r =>
    Sum.elim (A r) (fun k => if k = r then -1 else 0)
  let y : I ⊕ R → ℝ := Sum.elim x (fun r => lin (A r) x - b r)
  have hy : 0 ≤ y := by
    rintro (j | r)
    · exact hx j
    · exact sub_nonneg.mpr (h r)
  have hM : ∀ r j, |M r j| ≤ 2 ^ B := by
    rintro r (j | k)
    · exact hA r j
    · have h1 : (1 : ℤ) ≤ 2 ^ B := one_le_pow₀ (by norm_num)
      simp only [M, Matrix.of_apply, Sum.elim_inr]
      split <;> norm_num
      omega
  have eval (v : I ⊕ R → ℝ) (r : R) :
      (M.map (Int.cast : ℤ → ℝ)).mulVec v r = lin (A r) (fun j => v (.inl j)) - v (.inr r) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, lin, ite_mul, sub_eq_add_neg]
  have he : (M.map (Int.cast : ℤ → ℝ)).mulVec y = fun r => (b r : ℝ) := by
    funext r
    rw [eval]
    simp [y]
  obtain ⟨u, hu, hm, hsize⟩ :=
    MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_size_le M b B hM hb hy he
  refine ⟨fun j => u (.inl j), fun j => hu (.inl j), fun r => ?_, fun j => ?_⟩
  · have e := congrArg (fun f : R → ℚ => (f r : ℝ)) hm
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_intCast] at e
    have t := eval (fun j => (u j : ℝ)) r
    rw [show (M.map (Int.cast : ℤ → ℝ)).mulVec (fun j => (u j : ℝ)) r = (b r : ℝ) from e] at t
    have hr : 0 ≤ (u (.inr r) : ℝ) := by exact_mod_cast (show 0 ≤ u (.inr r) from hu _)
    exact t.le.trans (sub_le_self _ hr)
  · simpa [Short, Fintype.card_sum] using hsize (.inl j)

private theorem preserve_rows (A : R → I → ℤ) (B : ℕ) (hA : ∀ r j, |A r j| ≤ 2 ^ B)
    (x : I → ℝ) (hx : 0 ≤ x) :
    ∃ q : I → ℚ, 0 ≤ q ∧ (∀ r, Preserves (lin (A r) x) (lin (A r) (fun j => q j))) ∧
      ∀ j, Short ((Fintype.card I + Fintype.card R + Fintype.card R + B + 2) ^ 2) (q j) := by
  let M (r : R) := if 0 ≤ lin (A r) x then A r else 0
  let b (r : R) : ℤ := if 0 < lin (A r) x then 1 else 0
  obtain ⟨t, ht⟩ := Finite.bddAbove_range fun r => 1 / lin (A r) x
  let s := max t 1
  have hs : 0 ≤ s := le_trans zero_le_one (le_max_right _ _)
  have hm (r : R) (j : I) : |M r j| ≤ 2 ^ B := by
    unfold M
    split
    · exact hA r j
    · simp
  have hb (r : R) : |b r| ≤ 2 ^ B := by
    unfold b
    split
    · simpa using (show (1 : ℤ) ≤ 2 ^ B from one_le_pow₀ (by norm_num))
    · simp
  have he (r : R) : (b r : ℝ) ≤ lin (M r) (fun j => x j * s) := by
    have eq : lin (M r) (fun j => x j * s) = lin (M r) x * s := by
      simp [lin, Finset.sum_mul, mul_assoc]
    rw [eq]
    by_cases h : 0 < lin (A r) x
    · have ht' : 1 / lin (A r) x ≤ s := (ht (Set.mem_range_self r)).trans (le_max_left _ _)
      simpa [M, b, h, h.le, mul_comm s] using (div_le_iff₀ h).mp ht'
    · simp only [b, ite_eq_right h, Int.cast_zero]
      apply mul_nonneg _ hs
      unfold M
      split
      · assumption
      · simp [lin]
  obtain ⟨q, hq, eq, hsize⟩ := small_solution M b B hm hb (fun j => x j * s)
    (fun j => mul_nonneg (hx j) hs) he
  refine ⟨q, hq, fun r => ⟨fun h => ?_, fun h => ?_⟩, hsize⟩
  · have hb' : 0 ≤ (b r : ℝ) := by unfold b; split <;> norm_num
    simpa [M, h] using hb'.trans (eq r)
  · have hb' : 0 < (b r : ℝ) := by simp [b, h]
    simpa [M, h.le] using hb'.trans_le (eq r)

private def unitRow [DecidableEq I] (j : I) (k : ℤ) : I → ℤ := fun i => if i = j then k else 0

private theorem lin_unit [DecidableEq I] (j : I) (k : ℤ) (x : I → ℝ) :
    lin (unitRow j k) x = k * x j := by simp [lin, unitRow, ite_mul]

private theorem lin_add (a b : I → ℤ) (x : I → ℝ) :
    lin (a + b) x = lin a x + lin b x := by simp [lin, add_mul, Finset.sum_add_distrib]

private theorem lin_sub (a b : I → ℤ) (x : I → ℝ) :
    lin (a - b) x = lin a x - lin b x := by simp [lin, sub_mul, Finset.sum_sub_distrib]

private theorem lin_div (a : I → ℤ) (x : I → ℝ) (s : ℝ) :
    lin a (fun j => x j / s) = lin a x / s := by simp [lin, Finset.sum_div, mul_div_assoc]

end Linear

/-! ### The rows encoding the metric conditions -/

private abbrev Vertex (i : NumericalTaxonomyInstance) := Fin i.1.length
private abbrev Index (i : NumericalTaxonomyInstance) := Vertex i × Vertex i
private abbrev Var (i : NumericalTaxonomyInstance) := Option (Index i)
private abbrev Constraint (i : NumericalTaxonomyInstance) :=
  Option (Index i ⊕ Index i ⊕ Index i ⊕ Index i ⊕ Index i × Index i)

-- `none` is the scale coordinate. The two rows encode the lower and upper
-- bounds after multiplying by the two positive input denominators.
private def lower {I : Type} [DecidableEq I] (p : I) (d t : Pair) : Option I → ℤ :=
  unitRow (some p) ((d.2 : ℤ) * t.2) - unitRow none ((d.1 : ℤ) * t.2 - t.1 * (d.2 : ℤ))

private def upper {I : Type} [DecidableEq I] (p : I) (d t : Pair) : Option I → ℤ :=
  unitRow none ((d.1 : ℤ) * t.2 + t.1 * (d.2 : ℤ)) - unitRow (some p) ((d.2 : ℤ) * t.2)

private theorem fit_iff {I : Type} [Fintype I] [DecidableEq I] (p : I) (d t : Pair)
    (hd : 0 < d.2) (ht : 0 < t.2) (x : Option I → ℝ) (hx : x none = 1) :
    |x (some p) - ratValue d| ≤ ratValue t ↔
      0 ≤ lin (lower p d t) x ∧ 0 ≤ lin (upper p d t) x := by
  simp only [abs_le, ratValue, lower, upper, lin_sub, lin_unit, hx, mul_one]
  push_cast
  constructor
  · rintro ⟨h₁, h₂⟩
    field_simp at h₁ h₂
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> field_simp <;> linarith

private def metricRow (i : NumericalTaxonomyInstance) : Constraint i → Var i → ℤ :=
  let e (p : Index i) := unitRow (some p) 1
  fun r => Option.elim r (unitRow none 1) (Sum.elim
    (fun p => unitRow (some p) (if p.1 = p.2 then -1 else 1)) (Sum.elim
    (fun p => e p - e p.swap) (Sum.elim
    (fun p => lower p (cell i p.1 p.2) i.2) (Sum.elim
    (fun p => upper p (cell i p.1 p.2) i.2)
    (fun z => e (z.1.1, z.2.1) + e (z.1.2, z.2.2) - (e z.1 + e z.2))))))

private def MetricFit (i : NumericalTaxonomyInstance) (d : Vertex i → Vertex i → ℝ) :=
  (∀ a, d a a = 0) ∧ (∀ a b, d a b = d b a) ∧ (∀ a b, a ≠ b → 0 < d a b) ∧
    (∀ a b, a < b → |d a b - entry i a b| ≤ ratValue i.2) ∧ FourPointCondition d

private theorem cell_data {i : NumericalTaxonomyInstance} (hw : WellFormed i) (a b : Vertex i) :
    0 < (cell i a b).2 ∧ (bitEncode (cell i a b)).length ≤ (bitEncode i).length := by
  have mem {A : Type} [BitstringEncoding A] (l : List A) (x : A) (h : x ∈ l) :
      (bitEncode x).length ≤ (bitEncode l).length := by
    induction l with
    | nil => simp at h
    | cons y l ih =>
      rw [PolyRaw.encode_cons, List.length_append, length_delimit]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · exact (ih h).trans (Nat.le_add_left _ _)
  have hr := List.getElem_mem a.isLt
  have ⟨hlen, hden⟩ := hw.1 _ hr
  have hb : b.val < i.1[a.val].length := hlen.symm ▸ b.isLt
  have he := List.getElem_mem hb
  rw [cell, List.getD_eq_getElem _ _ a.isLt, List.getD_eq_getElem _ _ hb]
  refine ⟨hden _ he, (mem _ _ he).trans ((mem _ _ hr).trans ?_)⟩
  rw [PolyRaw.encode_prod i, List.length_append, length_delimit]
  omega

private theorem transfer {i : NumericalTaxonomyInstance} (hw : WellFormed i)
    (x y : Var i → ℝ) (hx : x none = 1) (hy : y none = 1) (hn : 0 ≤ y)
    (h : ∀ r, Preserves (lin (metricRow i r) x) (lin (metricRow i r) y))
    (fit : MetricFit i (fun a b => x (some (a, b)))) :
    MetricFit i (fun a b => y (some (a, b))) := by
  obtain ⟨hz, hs, hp, hf, h4⟩ := fit
  have base (a b : Vertex i) := h (some (.inl (a, b)))
  have symm (a b : Vertex i) : y (some (b, a)) ≤ y (some (a, b)) := by
    have t := (h (some (.inr (.inl (a, b))))).1
    simpa [metricRow, lin_sub, lin_unit, hs a b] using t
  have sy (a b : Vertex i) := le_antisymm (symm b a) (symm a b)
  refine ⟨fun a => ?_, sy, fun a b hab => ?_, fun a b hab => ?_, fun a b c d => ?_⟩
  · apply le_antisymm _ (hn _)
    simpa [metricRow, lin_unit, hz] using (base a a).1
  · simpa [metricRow, lin_unit, hab] using (base a b).2
      (by simpa [metricRow, lin_unit, hab] using hp a b hab)
  · have eq := fit_iff (a, b) (cell i a b) i.2 (cell_data hw a b).1 hw.2.1
    obtain ⟨l, u⟩ := (eq x hx).mp (hf a b hab)
    exact (eq y hy).mpr ⟨(h (some (.inr (.inr (.inl (a, b)))))).1 l,
      (h (some (.inr (.inr (.inr (.inl (a, b))))))).1 u⟩
  · have step (w z : Vertex i) : x (some (a, b)) + x (some (w, z)) ≤
        x (some (a, w)) + x (some (b, z)) → y (some (a, b)) + y (some (w, z)) ≤
        y (some (a, w)) + y (some (b, z)) := by
      have t := (h (some (.inr (.inr (.inr (.inr ((a, b), w, z))))))).1
      simpa [metricRow, lin_add, lin_sub, lin_unit] using t
    rcases le_max_iff.mp (h4 a b c d) with hl | hr
    · exact le_max_of_le_left (step c d hl)
    · apply le_max_of_le_right
      dsimp only
      rw [sy c d]
      apply step d c
      simpa only [hs d c] using hr

private theorem pair_bounds {p : Pair} {m : ℕ} (h : (bitEncode p).length ≤ m) :
    (p.1 : ℤ) ≤ 2 ^ m ∧ (p.2 : ℤ) ≤ 2 ^ m := by
  rw [PolyRaw.encode_prod, List.length_append, length_delimit, PolyRaw.encode_nat,
    PolyRaw.encode_nat, BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.length_encodeNat] at h
  constructor
  · exact_mod_cast (Nat.size_le.mp (show p.1.size ≤ m by omega)).le
  · exact_mod_cast (Nat.size_le.mp (show p.2.size ≤ m by omega)).le

private theorem row_bound {i : NumericalTaxonomyInstance} (hw : WellFormed i)
    {m : ℕ} (hi : (bitEncode i).length ≤ m) (r : Constraint i) (j : Var i) :
    |metricRow i r j| ≤ 2 ^ (m + m + 2) := by
  have h := hi
  rw [PolyRaw.encode_prod i, List.length_append] at h
  have ht := pair_bounds (p := i.2) (m := m) (by omega)
  have bounds (p : Index i) := pair_bounds ((cell_data hw p.1 p.2).2.trans hi)
  have prod (p : Index i) :
      let d := cell i p.1 p.2
      let t := i.2
      let H := (2 : ℤ) ^ m * 2 ^ m
      (d.1 : ℤ) * t.2 ≤ H ∧ (d.2 : ℤ) * t.2 ≤ H ∧ (t.1 : ℤ) * d.2 ≤ H := by
    exact ⟨mul_le_mul (bounds p).1 ht.2 (by positivity) (by positivity),
      mul_le_mul (bounds p).2 ht.2 (by positivity) (by positivity),
      mul_le_mul ht.1 (bounds p).2 (by positivity) (by positivity)⟩
  have h₁ : (1 : ℤ) ≤ 2 ^ m * 2 ^ m := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  rw [pow_add _ (m + m), pow_add, show (2 : ℤ) ^ 2 = 4 by norm_num]
  rcases r with _ | (p | p | p | p | z)
  all_goals try
    have hh := prod p
    dsimp only at hh
    have h₂ : 0 ≤ ((cell i p.1 p.2).1 : ℤ) * i.2.2 := by positivity
    have h₃ : 0 ≤ ((cell i p.1 p.2).2 : ℤ) * i.2.2 := by positivity
    have h₄ : 0 ≤ (i.2.1 : ℤ) * (cell i p.1 p.2).2 := by positivity
  all_goals
    simp [metricRow, lower, upper, unitRow, abs_le]
    split_ifs <;> omega

private def width {S : Type} [Semiring S] (m : S) : S :=
  let p := m * m
  let rows := p + (p + (p + (p + p * p))) + 1
  (p + 1 + rows + rows + (m + m + 2) + 2) ^ 2

private theorem small_metric {i : NumericalTaxonomyInstance} (hw : WellFormed i)
    {m : ℕ} (hi : (bitEncode i).length ≤ m) (hf : NumericalTaxonomyFeasible i) :
    ∃ q : Var i → ℚ, 0 ≤ q ∧ (∀ j, Short (width m) (q j)) ∧
      MetricFit i (fun a b => (q (some (a, b)) : ℝ) / q none) := by
  obtain ⟨d, hd, hp, hfit⟩ := hf
  obtain ⟨hz, hs⟩ := tree_laws hd
  let x : Var i → ℝ := fun j => j.elim 1 (fun p => d p.1 p.2)
  have hx : 0 ≤ x := by
    rintro (_ | ⟨a, b⟩)
    · exact zero_le_one
    · change 0 ≤ d a b
      by_cases h : a = b
      · simp [h, hz]
      · exact (hp _ _ h).le
  obtain ⟨q, hq, test, size⟩ := preserve_rows (metricRow i) _ (row_bound hw hi) x hx
  have hq0 : 0 < (q none : ℝ) := by
    have h := (test none).2
    simpa [metricRow, lin_unit, x] using h
  let y (j : Var i) : ℝ := q j / (q none : ℝ)
  refine ⟨q, hq, fun j => ?_, transfer hw x y rfl (div_self hq0.ne') ?_ ?_
    ⟨hz, hs, hp, hfit, hd.fourPointCondition⟩⟩
  · have hn := (PolyRaw.length_le_encode_list i.1).trans (show (bitEncode i.1).length ≤ m by
      rw [PolyRaw.encode_prod i, List.length_append, length_delimit] at hi
      omega)
    have hsize := size j
    simp only [Var, Index, Vertex, Constraint, Fintype.card_option, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin] at hsize
    exact ⟨hsize.1.trans (by simp only [width]; gcongr),
      hsize.2.trans (by simp only [width]; gcongr)⟩
  · intro j
    exact div_nonneg (by exact_mod_cast (show 0 ≤ q j from hq j)) hq0.le
  · intro r
    unfold y
    rw [lin_div]
    exact ⟨fun h => div_nonneg ((test r).1 h) hq0.le, fun h => div_pos ((test r).2 h) hq0⟩

/-! ### Verification by arithmetic on pairs of natural numbers -/

private noncomputable def value (w : Rows) (a b : ℕ) := ratValue ((w.getD a []).getD b (0, 1))

-- Certificates need only specify a total distance function. Missing cells and zero
-- denominators read as zero, but all off-diagonal values must pass strict positivity.
private def Accept (i : NumericalTaxonomyInstance) (w : Rows) : Prop :=
  WellFormed i ∧ MetricFit i (fun a b => value w a b)

section Arithmetic

variable {A : Type} [BitstringEncoding A] {f g : A → ℝ}

private def Reads (f : A → ℝ) : Prop :=
  ∃ p : A → Pair, PolyRaw p ∧ (∀ a, 0 < (p a).2) ∧ ∀ a, ratValue (p a) = f a

-- Division by zero in `ratValue` gives zero, also on malformed inputs.
private theorem readsRat {p : A → Pair} (hp : PolyRaw p) : Reads (fun a => ratValue (p a)) := by
  refine ⟨_, (testEq (hp.comp PolyRaw.snd) (PolyRaw.const 0)).cond (PolyRaw.const (0, 1)) hp,
    fun a => ?_, fun a => ?_⟩
  · split <;> simp_all [Nat.pos_iff_ne_zero]
  · split <;> simp_all [ratValue]

private theorem readsZero : Reads (fun _ : A => 0) :=
  ⟨_, PolyRaw.const (0, 1), fun _ => Nat.zero_lt_one, fun _ => by simp [ratValue]⟩

private theorem Reads.add (hf : Reads f) (hg : Reads g) : Reads (fun a => f a + g a) := by
  obtain ⟨p, hp, dp, ep⟩ := hf
  obtain ⟨q, hq, dq, eq⟩ := hg
  have u := hp.comp PolyRaw.fst
  have v := hp.comp PolyRaw.snd
  have s := hq.comp PolyRaw.fst
  have t := hq.comp PolyRaw.snd
  refine ⟨_, ((u.natMul t).natAdd (s.natMul v)).pair (v.natMul t),
    fun a => Nat.mul_pos (dp a) (dq a), fun a => ?_⟩
  dsimp only
  rw [← ep, ← eq]
  simp only [ratValue, Nat.cast_mul, Nat.cast_add]
  have hd := dp a
  have hd' := dq a
  field_simp

private theorem Reads.le (hf : Reads f) (hg : Reads g) : Test (fun a => f a ≤ g a) := by
  obtain ⟨p, hp, dp, ep⟩ := hf
  obtain ⟨q, hq, dq, eq⟩ := hg
  have u := (hp.comp PolyRaw.fst).natMul (hq.comp PolyRaw.snd)
  have v := (hq.comp PolyRaw.fst).natMul (hp.comp PolyRaw.snd)
  apply (testLt v u).not.congr
  intro a
  rw [← ep, ← eq, not_lt, ratValue, ratValue,
    div_le_div_iff₀ (by exact_mod_cast dp a) (by exact_mod_cast dq a)]
  norm_cast

private theorem Reads.eq (hf : Reads f) (hg : Reads g) : Test (fun a => f a = g a) :=
  ((hf.le hg).and (hg.le hf)).congr fun _ => le_antisymm_iff.symm

private theorem Reads.fit {t : A → ℝ} (hf : Reads f) (hg : Reads g) (ht : Reads t) :
    Test (fun a => |f a - g a| ≤ t a) :=
  ((hf.le (ht.add hg)).and (hg.le (ht.add hf))).congr fun _ => by
    rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]

private theorem readCell {w : A → Rows} {a b : A → ℕ} (hw : PolyRaw w) (ha : PolyRaw a)
    (hb : PolyRaw b) : PolyRaw (fun s => ((w s).getD (a s) []).getD (b s) (0, 1)) :=
  rawGet (rawGet hw ha []) hb (0, 1)

private theorem testWF {i : A → NumericalTaxonomyInstance} (hi : PolyRaw i) :
    Test (fun a => WellFormed (i a)) := by
  have m := hi.comp PolyRaw.fst
  have z (B : Type) [BitstringEncoding B] := PolyRaw.const (α := B) (0 : ℕ)
  unfold WellFormed
  apply Test.and
  · apply testAll m
    apply Test.and
    · exact testEq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.fst.comp (m.comp PolyRaw.length))
    · apply testAll PolyRaw.snd
      exact testLt (z _) (PolyRaw.snd.comp PolyRaw.snd)
  apply Test.and (testLt (z _) (hi.comp PolyRaw.snd_snd))
  apply Test.and
  · apply testFor m
    apply testFor (PolyRaw.fst.comp m)
    have mm : PolyRaw (fun p : (A × ℕ) × ℕ => (i p.1.1).1) :=
      PolyRaw.fst.comp (PolyRaw.fst.comp m)
    have ab := readCell mm (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd
    have ba := readCell mm PolyRaw.snd (PolyRaw.fst.comp PolyRaw.snd)
    exact testEq ((ab.comp PolyRaw.fst).natMul (ba.comp PolyRaw.snd))
      ((ba.comp PolyRaw.fst).natMul (ab.comp PolyRaw.snd))
  · apply testFor m
    exact testEq ((readCell (PolyRaw.fst.comp m) PolyRaw.snd PolyRaw.snd).comp PolyRaw.fst) (z _)

private theorem testAccept : Test (fun p : NumericalTaxonomyInstance × Rows => Accept p.1 p.2) := by
  let U := NumericalTaxonomyInstance × Rows
  let V := U × ℕ
  let W := V × ℕ
  let Z := (W × ℕ) × ℕ
  have m : PolyRaw (fun p : U => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have m₁ : PolyRaw (fun p : V => p.1.1.1) := PolyRaw.fst.comp m
  have m₂ : PolyRaw (fun p : W => p.1.1.1.1) := PolyRaw.fst.comp m₁
  have a : PolyRaw (fun p : W => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have b : PolyRaw (fun p : W => p.2) := PolyRaw.snd
  have w : PolyRaw (fun p : W => p.1.1.2) := PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd)
  have ab := readsRat (readCell w a b)
  unfold Accept MetricFit FourPointCondition
  simp only [Vertex, Fin.forall_iff, ne_eq, Fin.mk.injEq, Fin.lt_def]
  apply Test.and (testWF PolyRaw.fst)
  apply Test.and
  · apply testFor m
    exact (readsRat (readCell (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd PolyRaw.snd)).eq readsZero
  apply Test.and
  · apply testFor m
    apply testFor m₁
    exact ab.eq (readsRat (readCell w b a))
  apply Test.and
  · apply testFor m
    apply testFor m₁
    exact (testEq a b).not.imp ((ab.le readsZero).not.congr fun _ => not_le)
  apply Test.and
  · apply testFor m
    apply testFor m₁
    have t : PolyRaw (fun p : W => p.1.1.1.2) :=
      PolyRaw.fst.comp (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd))
    exact (testLt a b).imp (ab.fit (readsRat (readCell m₂ a b)) (readsRat t))
  · apply testFor m
    apply testFor m₁
    apply testFor m₂
    apply testFor (PolyRaw.fst.comp m₂)
    have w' : PolyRaw (fun p : Z => p.1.1.1.1.2) := PolyRaw.fst.comp (PolyRaw.fst.comp w)
    have x : PolyRaw (fun p : Z => p.1.1.1.2) := PolyRaw.fst.comp (PolyRaw.fst.comp a)
    have y : PolyRaw (fun p : Z => p.1.1.2) := PolyRaw.fst.comp (PolyRaw.fst.comp b)
    have u : PolyRaw (fun p : Z => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
    have v : PolyRaw (fun p : Z => p.2) := PolyRaw.snd
    have r {f g : Z → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) := readsRat (readCell w' hf hg)
    have l := (r x y).add (r u v)
    exact ((l.le ((r x u).add (r y v))).or (l.le ((r x v).add (r y u)))).congr fun _ =>
      le_max_iff.symm

end Arithmetic

/-! ### Encoding a bounded certificate -/

private def quotient (u v : ℚ) : Pair := (u.num.natAbs * v.den, u.den * v.num.natAbs)

private theorem quotient_value {u v : ℚ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ratValue (quotient u v) = (u : ℝ) / v := by
  have eq (q : ℚ) (hq : 0 ≤ q) : (q.num.natAbs : ℝ) = q.num := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg (Rat.num_nonneg.mpr hq)]
  simp only [quotient, ratValue, Nat.cast_mul, eq u hu, eq v hv, Rat.cast_def]
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div]

private theorem quotient_length {u v : ℚ} {m : ℕ} (hu : Short m u) (hv : Short m v) :
    (bitEncode (quotient u v)).length ≤ 2 * (m + m) + 1 + (m + m) := by
  have mul {a b : ℕ} (ha : a.size ≤ m) (hb : b.size ≤ m) : (a * b).size ≤ m + m := by
    rw [Nat.size_le, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp ha) (Nat.size_le.mp hb)
  rw [PolyRaw.encode_prod, List.length_append, length_delimit, PolyRaw.encode_nat,
    PolyRaw.encode_nat, BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.length_encodeNat]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (mul hu.1 hv.2)) _)
    (mul hu.2 hv.1)

private def budget {S : Type} [Semiring S] (m : S) : S :=
  let s := width m + width m
  let entrySize := 2 * s + 1 + s
  m * (2 * (m * (2 * entrySize + 1)) + 1)

private theorem complete {i : NumericalTaxonomyInstance} (hw : WellFormed i)
    {m : ℕ} (hi : (bitEncode i).length ≤ m) (hf : NumericalTaxonomyFeasible i) :
    ∃ w, Accept i w ∧ (bitEncode w).length ≤ budget m := by
  obtain ⟨q, hq, size, fit⟩ := small_metric hw hi hf
  let get (a b : ℕ) := if h : a < i.1.length ∧ b < i.1.length then
      quotient (q (some (⟨a, h.1⟩, ⟨b, h.2⟩))) (q none) else (0, 1)
  let w := table i.1.length get
  have hn : i.1.length ≤ m := (PolyRaw.length_le_encode_list i.1).trans (by
    rw [PolyRaw.encode_prod i, List.length_append, length_delimit] at hi
    omega)
  refine ⟨w, ⟨hw, ?_⟩, ?_⟩
  · have he : (fun a b : Vertex i => value w a b) =
        fun a b => (q (some (a, b)) : ℝ) / q none := by
      funext a b
      rw [value, table_get get a.isLt b.isLt]
      simp only [get, a.isLt, b.isLt, and_self, dite_true]
      exact quotient_value (hq _) (hq _)
    rw [he]
    exact fit
  · let s := width m + width m
    let B := 2 * s + 1 + s
    apply le_trans (MinimumEquivalentDigraph.length_encode_list_le w (m * (2 * B + 1)) ?_)
    · exact Nat.mul_le_mul_right _ (by simpa [w, table] using hn)
    intro row hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    apply le_trans (MinimumEquivalentDigraph.length_encode_list_le _ B ?_)
    · exact Nat.mul_le_mul_right _ (by simpa using hn)
    intro z hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    have h := And.intro (List.mem_range.mp ha) (List.mem_range.mp hb)
    simp only [get, dite_eq_left h]
    exact quotient_length (size _) (size _)

private theorem membership : numericalTaxonomyDec ∈ MetaMathlibExt.ComplexityTheory.NP := by
  classical
  have cw := polyCanonical_list (polyCanonical_list pairCanon)
  have ci := polyCanonical_prod cw pairCanon
  have dw := polyDecodable_list (polyDecodable_list pairDecode)
  have di := polyDecodable_prod dw pairDecode
  obtain ⟨g, hg, he⟩ := ci
  obtain ⟨p, hp⟩ := hg.length_bound
  let check (i : NumericalTaxonomyInstance) (w : Rows) := decide (Accept i w)
  let R (x y : List Bool) := (bitDecode (α := NumericalTaxonomyInstance × Rows)
    (delimit x ++ y)).elim false fun u => check u.1 u.2
  apply DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i => WellFormed i ∧ NumericalTaxonomyFeasible i)
    (check := check) (R := R) _ _ di dw _ (budget p)
  · intro i w h
    obtain ⟨hw, hz, hs, hpos, hfit, h4⟩ := of_decide_eq_true h
    exact ⟨hw, _, isTreeMetric_of_fourPointCondition _ hz hs h4, hpos, hfit⟩
  · intro x i hi h
    have hh := hp x
    rw [he _ i hi] at hh
    obtain ⟨w, hw, hsize⟩ := complete h.1 hh h.2
    refine ⟨w, decide_eq_true hw, ?_⟩
    simpa [budget, width] using hsize
  · intro x
    cases hx : bitDecode (α := NumericalTaxonomyInstance) x <;> simp [numericalTaxonomyDec, hx]
  · intro x y i w hx hy
    simp [R, MultipleDepotVehicleScheduling.decodePair hx hy]
  · intro X W hX hW
    have hc : PolyRaw (fun u : NumericalTaxonomyInstance × Rows => check u.1 u.2) := testAccept
    exact (polyPack hX hW).comp (PolyRaw.decodeElim (polyCanonical_prod ⟨g, hg, he⟩ cw)
      (polyDecodable_prod di dw) hc false)

/-- **NUMERICAL TAXONOMY is NP-complete.** Source: Agarwala, Bafna, Farach, Paterson and Thorup
(1999), Theorem 5.1. -/
public theorem numericalTaxonomy_npComplete :
    numericalTaxonomyDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L numericalTaxonomyDec :=
  ⟨membership, fun L hL => Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2 L hL) reduction⟩

end MetaMathlibExt.Complexity.NPComplete.NumericalTaxonomy
