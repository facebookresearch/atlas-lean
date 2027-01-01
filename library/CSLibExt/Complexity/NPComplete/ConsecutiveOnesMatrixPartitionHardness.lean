/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartitionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumErrorCorrectionHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRange
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to CONSECUTIVE ONES MATRIX PARTITION

We give a reduction from the split triples used for MINIMUM ERROR CORRECTION. View rows as
vertices and columns as edges, with a one at each endpoint. A triangle must split: its middle
column separates the two ones of the opposite row. A center cannot have three same-side
neighbors with private edges outside the center: their shared columns would all have to be
extreme in the center's interval.

Give each label a center and two private triangles joined to it. These use both ends of the
center's interval. Each test triple gets a triangle, with each position joined to its label's
center. Each such wire must cross the partition. Conversely a splitting puts each occurrence
opposite its center; the remaining same-side components are isolated vertices, pairs or stars
with two leaves, for which we give the two column orders explicitly.

This reduction is derived here. The problem is [SR15] in M. R. Garey and D. S. Johnson,
*Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979),
p. 229, attributed to W. Lipski, Jr. (private communication, 1978), with a transformation from
HAMILTONIAN PATH for cubic graphs (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartition

noncomputable section

open BitstringEncoding ComplexityTheory

private abbrev Label := ℕ × ℕ
private abbrev Triple := Label × Label × Label
private abbrev Part := (Label × Bool) ⊕ Triple
private abbrev Row := Label ⊕ (Part × Fin 3)
private abbrev Pin := Bool × Fin 3
private abbrev Col := Part × Pin
private abbrev Kind := Option (Fin 3 × Bool)

private def getLabel (t : Triple) (i : Fin 3) : Label :=
  if i = 0 then t.1 else if i = 1 then t.2.1 else t.2.2

private def part (t : Triple) : Kind → Part
  | none => .inr t
  | some (i, d) => .inl (getLabel t i, d)

private def target : Part → Fin 3 → Label
  | .inl (x, _), _ => x
  | .inr t, i => getLabel t i

-- A wire (true) meets its named position, an internal edge (false) the other two positions.
private def meets (i : Fin 3) (p : Pin) : Bool := decide (i = p.2) == p.1

private def hit : Row → Col → Bool
  | .inl x, (l, p) => p.1 && decide (x = target l p.2)
  | .inr (l, i), (l', p) => decide (l = l') && meets i p

private def allOf (α : Type) [Fintype α] := (Finset.univ : Finset α).toList

@[simp] private theorem mem_allOf {α : Type} [Fintype α] (x : α) : x ∈ allOf α := by
  simp [allOf]

-- Repeating a label or triple simply duplicates rows and columns.
private def rowBlock (t : Triple) : List Row :=
  ((allOf (Fin 3)).map fun i => .inl (getLabel t i)) ++
    (allOf Kind).flatMap fun k => (allOf (Fin 3)).map fun i => .inr (part t k, i)

private def colBlock (t : Triple) : List Col :=
  (allOf Kind).flatMap fun k => (allOf Pin).map fun p => (part t k, p)

private def matrix (rs : List Row) (cs : List Col) : ConsecutiveOnesMatrixPartitionInstance :=
  (cs.length, rs.map fun r => cs.map (hit r))

private def build (ts : List Triple) := matrix (ts.flatMap rowBlock) (ts.flatMap colBlock)

private theorem wellFormed_matrix (rs : List Row) (cs : List Col) : WellFormed (matrix rs cs) := by
  intro row hr
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
  exact List.length_map _

/-! ### Passing between column permutations and ranks on column names -/

private def Interval (cs : List Col) (k : Col → ℕ) (r : Row) :=
  ∀ a ∈ cs, ∀ b ∈ cs, ∀ c ∈ cs, k a ≤ k b → k b ≤ k c →
    hit r a = true → hit r c = true → hit r b = true

private theorem feasible_iff (rs : List Row) (cs : List Col) :
    ConsecutiveOnesMatrixPartitionFeasible (matrix rs cs) ↔
      ∃ g : Row → Bool, ∀ b : Bool, ∃ k, ∀ r ∈ rs, g r = b → Interval cs k r := by
  let M := matrix rs cs
  let name (i : Fin M.2.length) := rs[i.val]'(by simpa [M, matrix] using i.isLt)
  have cell (i : Fin M.2.length) (j : Fin M.1) : entry M i j = hit (name i) (cs.get j) := by
    have hi : M.2.get i = cs.map (hit (name i)) := by
      change (rs.map fun r => cs.map (hit r)).get ⟨i.val, i.isLt⟩ = _
      rw [List.get_eq_getElem, List.getElem_map]
    rw [entry, hi, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact j.isLt),
      List.getElem_map]
    rfl
  have split (g : Fin M.2.length → Bool) (b : Bool) :
      ConsecutiveOnesMatrixAugmentation.HasConsecutiveOnes
        (fun i j => (g i == b) && entry M i j) ↔
      ∃ σ : Equiv.Perm (Fin cs.length), ∀ i, g i = b → ∀ a d c, a ≤ d → d ≤ c →
        hit (name i) (cs.get (σ a)) = true → hit (name i) (cs.get (σ c)) = true →
        hit (name i) (cs.get (σ d)) = true := by
    unfold ConsecutiveOnesMatrixAugmentation.HasConsecutiveOnes
    simp only [cell, Bool.and_eq_true, beq_iff_eq]
    apply exists_congr
    intro σ
    constructor
    · intro h i hi a d c had hdc ha hc
      exact (h i a d c had hdc ⟨hi, ha⟩ ⟨hi, hc⟩).2
    · rintro h i a d c had hdc ⟨hi, ha⟩ ⟨_, hc⟩
      exact ⟨hi, h i hi a d c had hdc ha hc⟩
  have reform : ConsecutiveOnesMatrixPartitionFeasible M ↔
      ∃ g : Fin M.2.length → Bool, ∀ b : Bool,
        ConsecutiveOnesMatrixAugmentation.HasConsecutiveOnes
          (fun i j => (g i == b) && entry M i j) := by
    simp [ConsecutiveOnesMatrixPartitionFeasible, Bool.forall_bool, and_comm]
  rw [reform]
  constructor
  · rintro ⟨g, hg⟩
    have names (r) (hr : r ∈ rs) : ∃ i, name i = r := by
      obtain ⟨i, hi⟩ := List.get_of_mem hr
      exact ⟨⟨i, by simp [M, matrix]⟩, hi⟩
    refine ⟨fun r => if h : r ∈ rs then g (names r h).choose else false, fun b => ?_⟩
    obtain ⟨σ, hσ⟩ := (split g b).mp (hg b)
    have cols (c) (hc : c ∈ cs) : ∃ j, cs.get (σ j) = c := by
      obtain ⟨i, hi⟩ := List.get_of_mem hc
      exact ⟨σ.symm i, by rw [Equiv.apply_symm_apply, hi]⟩
    refine ⟨fun c => if h : c ∈ cs then (cols c h).choose.val else 0, ?_⟩
    intro r hr h a ha d hd c hc had hdc
    simp only [dite_eq_left hr, dite_eq_left ha, dite_eq_left hd, dite_eq_left hc] at h had hdc
    have H := hσ _ h (cols a ha).choose (cols d hd).choose (cols c hc).choose had hdc
    rwa [(names r hr).choose_spec, (cols a ha).choose_spec, (cols d hd).choose_spec,
      (cols c hc).choose_spec] at H
  · rintro ⟨g, hg⟩
    refine ⟨fun i => g (name i), fun b => (split _ b).mpr ?_⟩
    obtain ⟨k, hk⟩ := hg b
    let f := k ∘ cs.get
    refine ⟨Tuple.sort f, fun i hi a d c had hdc => ?_⟩
    exact hk (name i) (List.getElem_mem _) hi _ (List.get_mem ..) _ (List.get_mem ..)
      _ (List.get_mem ..) (Tuple.monotone_sort f had) (Tuple.monotone_sort f hdc)

/-! ### Every feasible partition splits the triples -/

private def Present (ts : List Triple) (l : Part) := ∃ t ∈ ts, ∃ k, part t k = l

private theorem Present.row {ts : List Triple} {l : Part} (h : Present ts l) (i : Fin 3) :
    (.inr (l, i) : Row) ∈ ts.flatMap rowBlock := by
  obtain ⟨t, ht, k, rfl⟩ := h
  exact List.mem_flatMap.mpr ⟨t, ht, List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨k, mem_allOf _, List.mem_map.mpr ⟨i, mem_allOf _, rfl⟩⟩)⟩

private theorem Present.col {ts : List Triple} {l : Part} (h : Present ts l) (p : Pin) :
    (l, p) ∈ ts.flatMap colBlock := by
  obtain ⟨t, ht, k, rfl⟩ := h
  exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr
    ⟨k, mem_allOf _, List.mem_map.mpr ⟨p, mem_allOf _, rfl⟩⟩⟩

private def Extreme (u v w : ℕ) := ¬(u ≤ v ∧ v ≤ w) ∧ ¬(w ≤ v ∧ v ≤ u)

private theorem middle {u v w : ℕ} (hu : Extreme v u w) (hv : Extreme u v w)
    (hw : Extreme u w v) : False := by unfold Extreme at *; omega

private theorem split_part {ts : List Triple} {l : Part} (hl : Present ts l)
    {g : Row → Bool} (hg : ∀ b, ∃ k, ∀ r ∈ ts.flatMap rowBlock,
      g r = b → Interval (ts.flatMap colBlock) k r) (b : Bool) :
    ∃ i, g (.inr (l, i)) = b := by
  by_contra! h
  obtain ⟨k, hk⟩ := hg (!b)
  let e (i : Fin 3) : Col := (l, false, i)
  have ext (i j m : Fin 3) (hij : i ≠ j) (him : i ≠ m) : Extreme (k (e j)) (k (e i)) (k (e m)) := by
    have hi := hk _ (hl.row i) (by have := h i; cases b <;> simp_all only [Bool.not_true,
      Bool.not_false, Bool.not_eq_true, Bool.not_eq_false])
    have off : hit (.inr (l, i)) (e i) ≠ true := by simp [hit, e, meets]
    have hj : hit (.inr (l, i)) (e j) = true := by simp [hit, e, meets, hij]
    have hm : hit (.inr (l, i)) (e m) = true := by simp [hit, e, meets, him]
    exact ⟨fun p => off (hi _ (hl.col _) _ (hl.col _) _ (hl.col _) p.1 p.2 hj hm),
      fun p => off (hi _ (hl.col _) _ (hl.col _) _ (hl.col _) p.1 p.2 hm hj)⟩
  exact middle (ext 0 1 2 (by decide) (by decide)) (ext 1 0 2 (by decide) (by decide))
    (ext 2 0 1 (by decide) (by decide))

-- A row meeting the center at just one wire and extending beyond it forces that wire to an end.
private theorem wire_extreme {ts : List Triple} {k : Col → ℕ} {x : Label}
    (hx : Interval (ts.flatMap colBlock) k (.inl x)) {l : Part} (hl : Present ts l)
    {i : Fin 3} (hi : Interval (ts.flatMap colBlock) k (.inr (l, i)))
    {a c : Col} (ha : a ∈ ts.flatMap colBlock) (hc : c ∈ ts.flatMap colBlock)
    (xa : hit (.inl x) a = true) (xc : hit (.inl x) c = true)
    (ia : hit (.inr (l, i)) a ≠ true) (ic : hit (.inr (l, i)) c ≠ true) :
    Extreme (k a) (k (l, true, i)) (k c) := by
  let j : Fin 3 := if i = 0 then 1 else 0
  have ne : i ≠ j := by unfold j; split <;> omega
  let z : Col := (l, false, j)
  let w : Col := (l, true, i)
  have hz : hit (.inr (l, i)) z = true := by simp [z, hit, meets, ne]
  have hw : hit (.inr (l, i)) w = true := by simp [w, hit, meets]
  have nz : hit (.inl x) z ≠ true := by simp [z, hit]
  have za : ¬ (k z ≤ k a ∧ k a ≤ k w) := fun p =>
    ia (hi z (hl.col _) a ha w (hl.col _) p.1 p.2 hz hw)
  have az : ¬ (k w ≤ k a ∧ k a ≤ k z) := fun p =>
    ia (hi w (hl.col _) a ha z (hl.col _) p.1 p.2 hw hz)
  have zc : ¬ (k z ≤ k c ∧ k c ≤ k w) := fun p =>
    ic (hi z (hl.col _) c hc w (hl.col _) p.1 p.2 hz hw)
  have cz : ¬ (k w ≤ k c ∧ k c ≤ k z) := fun p =>
    ic (hi w (hl.col _) c hc z (hl.col _) p.1 p.2 hw hz)
  have ac : ¬ (k a ≤ k z ∧ k z ≤ k c) := fun p => nz (hx a ha z (hl.col _) c hc p.1 p.2 xa xc)
  have ca : ¬ (k c ≤ k z ∧ k z ≤ k a) := fun p => nz (hx c hc z (hl.col _) a ha p.1 p.2 xc xa)
  change Extreme (k a) (k w) (k c)
  unfold Extreme
  omega

private theorem sound {ts : List Triple} (h : ConsecutiveOnesMatrixPartitionFeasible (build ts)) :
    ∃ s : Label → Bool, ∀ t ∈ ts, ¬(s t.1 = s t.2.1 ∧ s t.2.1 = s t.2.2) := by
  obtain ⟨g, hg⟩ := (feasible_iff _ _).mp h
  refine ⟨fun x => g (.inl x), fun t ht => ?_⟩
  have ht' : Present ts (.inr t) := ⟨t, ht, none, rfl⟩
  have wire (i : Fin 3) : g (.inr (.inr t, i)) ≠ g (.inl (getLabel t i)) := by
    let x := getLabel t i
    have hx : (.inl x : Row) ∈ ts.flatMap rowBlock := List.mem_flatMap.mpr
      ⟨t, ht, List.mem_append_left _ (List.mem_map.mpr ⟨i, mem_allOf _, rfl⟩)⟩
    have aux (d : Bool) : Present ts (.inl (x, d)) := ⟨t, ht, some (i, d), rfl⟩
    obtain ⟨u, hu⟩ := split_part (aux false) hg (g (.inl x))
    obtain ⟨v, hv⟩ := split_part (aux true) hg (g (.inl x))
    obtain ⟨k, hk⟩ := hg (g (.inl x))
    have H {l : Part} (hl : Present ts l) := @wire_extreme ts k x (hk _ hx rfl) l hl
    intro hi
    exact middle
      (H (aux false) (hk _ ((aux false).row u) hu) ((aux true).col (true, v))
        (ht'.col (true, i)) (by simp [hit, target]) (by simp [hit, target, x])
        (by simp [hit]) (by simp [hit]))
      (H (aux true) (hk _ ((aux true).row v) hv) ((aux false).col (true, u))
        (ht'.col (true, i)) (by simp [hit, target]) (by simp [hit, target, x])
        (by simp [hit]) (by simp [hit]))
      (H ht' (hk _ (ht'.row i) hi) ((aux false).col (true, u)) ((aux true).col (true, v))
        (by simp [hit, target]) (by simp [hit, target]) (by simp [hit]) (by simp [hit]))
  obtain ⟨i, hi⟩ := split_part ht' hg (g (.inl t.1))
  rintro ⟨h₁, h₂⟩
  apply wire i
  rw [hi]
  unfold getLabel
  split_ifs <;> grind

/-! ### Column orders from a splitting -/

private abbrev Tag := Label ⊕ Part
private abbrev Key := Tag × Fin 6

private def rank (k : Key) := 6 * Encodable.encode k.1 + k.2.val

private theorem interval_key {cs : List Col} {key : Col → Key} {r : Row}
    (tag : Tag) (lo hi : Fin 6)
    (h : ∀ c, hit r c = true ↔ (key c).1 = tag ∧ lo ≤ (key c).2 ∧ (key c).2 ≤ hi) :
    Interval cs (rank ∘ key) r := by
  intro a _ b _ c _ hab hbc ha hc
  obtain ⟨ea, la, _⟩ := (h a).mp ha
  obtain ⟨ec, _, uc⟩ := (h c).mp hc
  simp only [Function.comp_apply, rank, ea, ec] at hab hbc
  exact (h b).mpr ⟨Encodable.encode_injective (by omega), by omega, by omega⟩

-- In an ordinary triangle one position is absent. Sort by membership in the remaining two
-- rows: left only, both, right only, neither.
private def ordinary (m : Fin 3) (p : Pin) : Fin 6 :=
  let a : Fin 3 := if m = 0 then 1 else 0
  let c : Fin 3 := if m = 2 then 1 else 2
  if meets a p then (if meets c p then 1 else 0) else (if meets c p then 2 else 3)

private theorem ordinary_ok : ∀ m i : Fin 3, i ≠ m → ∃ lo hi : Fin 6, ∀ p : Pin,
    meets i p = true ↔ lo ≤ ordinary m p ∧ ordinary m p ≤ hi := by decide

-- For an active center, ranks 1 and 3 are the wires shared with the two private leaves.
-- Rank 2 is for center-only wires, 0 and 4 for leaf-only edges, 5 for unused edges.
private def star (d : Bool) (p : Pin) : Fin 6 :=
  if p.1 then (if p.2 = 0 then (if d then 3 else 1) else 2)
  else if p.2 = 0 then 5 else if d then 4 else 0

private theorem star_center : ∀ d p, p.1 = true ↔ 1 ≤ star d p ∧ star d p ≤ 3 := by decide

private def low (d : Bool) : Fin 6 := if d then 3 else 0
private def high (d : Bool) : Fin 6 := if d then 4 else 1

private theorem star_leaf : ∀ d e p, (d = e ∧ meets 0 p = true) ↔
    low d ≤ star e p ∧ star e p ≤ high d := by decide

private def key (s : Label → Bool) (b : Bool) (miss : Triple → Fin 3) : Col → Key
  | (.inl (x, d), p) => if s x = b then (.inr (.inl (x, d)), ordinary 0 p)
      else (.inl x, star d p)
  | (.inr t, p) => if p.1 = true ∧ s (getLabel t p.2) ≠ b then (.inl (getLabel t p.2), 2)
      else (.inr (.inr t), ordinary (miss t) p)

private def side (s : Label → Bool) : Row → Bool
  | .inl x => !s x
  | .inr (.inl (x, _), i) => if i = 0 then !s x else s x
  | .inr (.inr t, i) => s (getLabel t i)

private theorem center_interval {s : Label → Bool} {b : Bool} (miss : Triple → Fin 3)
    {x : Label} (hx : s x ≠ b) (cs : List Col) :
    Interval cs (rank ∘ key s b miss) (.inl x) := by
  apply interval_key (.inl x) 1 3
  rintro (⟨⟨y, d⟩, p⟩ | ⟨t, p⟩)
  · simp only [hit, Bool.and_eq_true, target, key]
    split
    · simp; grind
    · simp only [Sum.inl.injEq, ← star_center]
      grind
  · simp only [hit, Bool.and_eq_true, target, key]
    split <;> simp <;> grind

private theorem leaf_interval {s : Label → Bool} {b : Bool} (miss : Triple → Fin 3)
    {x : Label} (hx : s x ≠ b) (d : Bool) (cs : List Col) :
    Interval cs (rank ∘ key s b miss) (.inr (.inl (x, d), 0)) := by
  apply interval_key (.inl x) (low d) (high d)
  rintro (⟨⟨y, e⟩, p⟩ | ⟨t, p⟩)
  · simp only [hit, Bool.and_eq_true, decide_eq_true_eq, Sum.inl.injEq, Prod.mk.injEq, key]
    split
    · simp; grind
    · simp only [Sum.inl.injEq, ← star_leaf]
      grind
  · simp only [hit, key]
    split <;> cases d <;> simp [low, high]

private theorem ordinary_interval {s : Label → Bool} {b : Bool} (miss : Triple → Fin 3)
    {l : Part} {i m : Fin 3} (hne : i ≠ m)
    (h : ∀ p, key s b miss (l, p) = (.inr l, ordinary m p) ∨
      ((key s b miss (l, p)).1 ≠ .inr l ∧ meets i p ≠ true)) (cs : List Col) :
    Interval cs (rank ∘ key s b miss) (.inr (l, i)) := by
  obtain ⟨lo, hi, hp⟩ := ordinary_ok m i hne
  apply interval_key (.inr l) lo hi
  rintro ⟨l', p⟩
  by_cases eq : l = l'
  · subst l'
    rcases h p with he | ⟨he, hn⟩
    · simp [hit, he, hp]
    · simp [hit, he, hn]
  · have ne : (key s b miss (l', p)).1 ≠ .inr l := by
      rcases l' with ⟨x, d⟩ | t <;> simp only [key] <;> split <;> simp [Ne.symm eq]
    simp [hit, eq, ne]

private theorem complete {ts : List Triple} {s : Label → Bool}
    (hs : ∀ t ∈ ts, ¬(s t.1 = s t.2.1 ∧ s t.2.1 = s t.2.2)) :
    ConsecutiveOnesMatrixPartitionFeasible (build ts) := by
  apply (feasible_iff _ _).mpr
  refine ⟨side s, fun b => ?_⟩
  have missing (t : Triple) : ∃ i : Fin 3, t ∈ ts → s (getLabel t i) ≠ b := by
    by_contra! h
    exact hs t (h 0).1 ⟨(h 0).2.trans (h 1).2.symm, (h 1).2.trans (h 2).2.symm⟩
  choose miss hm using missing
  refine ⟨rank ∘ key s b miss, ?_⟩
  rintro (x | ⟨⟨x, d⟩ | t, i⟩) hr hi
  · exact center_interval miss (by simp only [side] at hi; grind) _
  · by_cases h : i = 0
    · subst i
      exact leaf_interval miss (by simp [side] at hi; grind) _ _
    · simp only [side, h, ↓reduceIte] at hi
      exact ordinary_interval miss h (fun p => .inl (by simp [key, hi])) _
  · have ht : t ∈ ts := by
      obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp hr
      rcases List.mem_append.mp h with h | h
      · obtain ⟨j, _, h⟩ := List.mem_map.mp h
        contradiction
      obtain ⟨k, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨j, _, h⟩ := List.mem_map.mp h
      rcases k with _ | ⟨a, d⟩
      · have hu' : u = t := Sum.inr.inj (congrArg Prod.fst (Sum.inr.inj h))
        exact hu' ▸ hu
      · simp [part] at h
    change s (getLabel t i) = b at hi
    have ne : i ≠ miss t := fun h => hm t ht (h ▸ hi)
    refine ordinary_interval miss ne (fun p => ?_) _
    simp only [key]
    split
    · rename_i h
      have hn : i ≠ p.2 := fun he => h.2 (he ▸ hi)
      exact .inr ⟨by simp, by simp [meets, hn, h.1]⟩
    · exact .inl rfl

/-! ### Writing the matrix in polynomial time

The outer loop emits a fixed block of rows per triple; the inner loop writes a fixed block
of columns per triple. A cell uses only equality of labels or of triples and fixed tags.
-/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Word := List Bool

private def Code {α : Type} [BitstringEncoding α] (u : Word → α) :=
  IsPolyTime (fun x => bitEncode (u x))

private theorem Code.fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {u : Word → α × β} (h : Code u) : Code (fun x => (u x).1) := by
  unfold Code at *
  convert h.comp polyFirstFrame using 2 with x
  exact (firstFrame_delimit (bitEncode (u x).1) (bitEncode (u x).2)).symm

private theorem Code.snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {u : Word → α × β} (h : Code u) : Code (fun x => (u x).2) := by
  unfold Code at *
  convert h.comp polyAfterFrame using 2 with x
  exact (afterFrame_delimit (bitEncode (u x).1) (bitEncode (u x).2)).symm

private theorem Code.slot {t : Word → Triple} (h : Code t) (i : Fin 3) :
    Code (fun x => getLabel (t x) i) := by
  fin_cases i
  · exact h.fst
  · exact h.snd.fst
  · exact h.snd.snd

private theorem codeEqNat {u v : Word → ℕ} (hu : Code u) (hv : Code v) :
    IsPolyTime (fun x => decide (u x = v x)) := by
  unfold Code at *
  simpa [BinaryNatEncoding.bitEncode_nat] using polyNatEq hu hv

private theorem codeEqPair {α β : Type} [DecidableEq α] [DecidableEq β] {u v : Word → α × β}
    (ha : IsPolyTime fun x => decide ((u x).1 = (v x).1))
    (hb : IsPolyTime fun x => decide ((u x).2 = (v x).2)) :
    IsPolyTime fun x => decide (u x = v x) := by
  convert ha.combine Bool.and hb using 2 with x

private theorem codeEqLabel {u v : Word → Label} (hu : Code u) (hv : Code v) :
    IsPolyTime (fun x => decide (u x = v x)) :=
  codeEqPair (codeEqNat hu.fst hv.fst) (codeEqNat hu.snd hv.snd)

private theorem polyPart {t u : Word → Triple} (ht : Code t) (hu : Code u) (k l : Kind) :
    IsPolyTime fun x => decide (part (t x) k = part (u x) l) := by
  rcases k with _ | ⟨i, d⟩ <;> rcases l with _ | ⟨j, e⟩
  · have h : IsPolyTime fun x => decide (t x = u x) :=
      codeEqPair (codeEqLabel ht.fst hu.fst) (codeEqPair (codeEqLabel ht.snd.fst hu.snd.fst)
        (codeEqLabel ht.snd.snd hu.snd.snd))
    simpa [part] using h
  · simpa [part] using polyHead (polyConst [false])
  · simpa [part] using polyHead (polyConst [false])
  · by_cases he : d = e
    · simpa [part, he] using codeEqLabel (ht.slot i) (hu.slot j)
    · simpa [part, he] using polyHead (polyConst [false])

private theorem polyCenter {t u : Word → Triple} (ht : Code t) (hu : Code u) (i : Fin 3)
    (k : Kind) (p : Pin) : IsPolyTime fun x =>
      hit (.inl (getLabel (t x) i)) (part (u x) k, p) := by
  have h : Code (fun x => target (part (u x) k) p.2) := by
    rcases k with _ | ⟨j, d⟩
    · exact hu.slot p.2
    · exact hu.slot j
  exact (polyHead (polyConst [p.1])).combine Bool.and (codeEqLabel (ht.slot i) h)

private theorem polyFixed {α : Type} (as : List α) (f : Word → α → Word)
    (h : ∀ a, IsPolyTime fun x => f x a) : IsPolyTime fun x => as.flatMap (f x) := by
  induction as with
  | nil => exact polyConst []
  | cons a as ih => exact polyAppend (h a) ih

private def Emits (ts : Word → List Triple) :=
  ∀ (g : Word → Word) (f : Word → Triple → Word), IsPolyTime g →
    (∀ (u : Word → Word) (t : Word → Triple), IsPolyTime u → Code t →
      IsPolyTime (fun x => f (u x) (t x))) → IsPolyTime (fun x => (ts (g x)).flatMap (f x))

private theorem polyRow {ts : Word → List Triple} (hts : Emits ts)
    {g : Word → Word} {t : Word → Triple} (hg : IsPolyTime g) (ht : Code t)
    (r : Triple → Row) (hr : ∀ {a b : Word → Triple}, Code a → Code b → ∀ k p,
      IsPolyTime (fun x => hit (r (a x)) (part (b x) k, p))) :
    IsPolyTime fun x =>
      delimit (bitEncode (((ts (g x)).flatMap colBlock).map (hit (r (t x))))) := by
  let f (x : Word) (u : Triple) := (colBlock u).flatMap fun c =>
    delimit (bitEncode (hit (r (t x)) c))
  have h : IsPolyTime (fun x => (ts (g x)).flatMap (f x)) := by
    apply hts g f hg
    intro w u hw hu
    simp only [f, colBlock, List.flatMap_assoc, List.flatMap_map]
    apply polyFixed
    intro k
    apply polyFixed
    intro p
    have ha : Code (fun x => t (w x)) := hw.comp (show IsPolyTime _ from ht)
    convert polyIte (hr ha hu k p) (polyConst (delimit (bitEncode true)))
      (polyConst (delimit (bitEncode false))) using 2 with x
    cases hit (r (t (w x))) (part (u x) k, p) <;> rfl
  simpa only [Function.comp_def, bitEncode_eq_flatMap, List.flatMap_map, List.flatMap_assoc, f]
    using h.comp polyDelimit

private theorem polyBuild {ts : Word → List Triple} (hts : Emits ts) :
    IsPolyTime fun x => bitEncode (build (ts x)) := by
  have hid : IsPolyTime (fun x : Word => x) := Cslib.Complexity.isPolyTime_id
  have hw : IsPolyTime (fun x => bitEncode ((ts x).flatMap colBlock).length) := by
    have h := hts id (fun _ t => (colBlock t).map fun _ => false) hid (by
      intro w t _ _
      simp only [List.map_const', colBlock, List.length_flatMap, List.length_map]
      exact polyConst _)
    convert h.comp polyLength using 2 with x
    simp [List.length_flatMap]
  have hm : IsPolyTime fun x => bitEncode (build (ts x)).2 := by
    simp only [build, matrix, bitEncode_eq_flatMap (α := Word), List.flatMap_map,
      List.flatMap_assoc]
    apply hts id _ hid
    intro g t hg ht
    simp only [rowBlock, List.flatMap_append, List.flatMap_map, List.flatMap_assoc]
    apply polyAppend
    · apply polyFixed
      intro i
      exact polyRow hts hg ht (fun u => .inl (getLabel u i)) fun ha hb => polyCenter ha hb i
    · apply polyFixed
      intro l
      apply polyFixed
      intro i
      apply polyRow hts hg ht (fun u => .inr (part u l, i))
      intro a b ha hb k p
      exact (polyPart ha hb l k).combine Bool.and (polyHead (polyConst [meets i p]))
  exact polyPack hw hm

/-- **SAT reduces to CONSECUTIVE ONES MATRIX PARTITION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Lipski, "Generalizations of the consecutive ones property and
related NP-complete problems", Coordinated Science Laboratory Report T-67, University of Illinois at
Urbana-Champaign (1978), Theorem 1 (Problem 6: partitioning a family of sets into two linear
families, i.e. families whose incidence matrix has the consecutive ones property) (unrefereed
technical report). -/
public theorem satDec_polyManyOneRed_consecutiveOnesMatrixPartition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec consecutiveOnesMatrixPartitionDec := by
  obtain ⟨ts, hs, ht⟩ := MinimumErrorCorrection.satDec_splitTriples
  refine ⟨_, polyBuild (ts := ts) ht, fun x => ?_⟩
  rw [Bool.eq_iff_iff, hs]
  simp only [consecutiveOnesMatrixPartitionDec, bitDecode_bitEncode, decide_eq_true_eq,
    build, wellFormed_matrix, true_and]
  exact ⟨fun ⟨_, h⟩ => complete h, sound⟩

end

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartition
