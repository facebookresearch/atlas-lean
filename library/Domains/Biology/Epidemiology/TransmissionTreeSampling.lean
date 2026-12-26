/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.TransmissionTreeCount
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Uniform sampling of transmission trees on a phylogeny

`postorderTips` stores the counts indexed by the tip sharing the root's part at each subtree.
`preorderLabels` draws a labeling from this table. To identify the counts, we first prove that
every admissible labeling gets at least the reciprocal of the known partition count: each
numerator in the traversal cancels the two child denominators. These lower bounds exhaust the
mass. Comparing root marginals then gives the recurrence without a second partition bijection.

## References

* [M. D. Hall and C. Colijn, *Transmission trees on a known pathogen phylogeny: enumeration
  and sampling*
  (Proposition 4 and § Sampling Uniformly) (not read; unverified)][hall2019transmission].
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.TransmissionTrees

open Finset MathlibExt.Biology.PopulationGenetics.CoalescentHistories Cslib.Algorithms.Lean
open scoped ENNReal

local notation "Addr" => List Bool
local notation "Tree" => BinaryTree Unit
local notation "parts(" T ")" => admissiblePartitions (nodeAddrs T) (leafAddrs T)
local notation "stars(" T ")" => admissiblePartitions (plantedNodes T) (plantedTips T)

/-- Counts for one subtree. `weight` is indexed by tip addresses in the whole tree; `extra`
counts the choices in which the subtree root belongs to an outside host. -/
structure TipRow where
  weight : Addr →₀ ℕ
  total : ℕ
  extra : ℕ

/-- Count with an extra tip above the subtree root. -/
def TipRow.star (x : TipRow) := x.total + x.extra

/-- Combine the two child rows. A tip on one side leaves a planted tree on the other. -/
noncomputable def TipRow.fork (x y : TipRow) : TipRow :=
  ⟨y.star • x.weight + x.star • y.weight, x.total * y.star + y.total * x.star, x.star * y.star⟩

/-- The stored rows, with a singleton row at each leaf. -/
inductive TipTable where
  | tip (p : Addr)
  | node (row : TipRow) (left right : TipTable)

/-- The row at the root of a table. -/
noncomputable def TipTable.row : TipTable → TipRow
  | .tip p => ⟨Finsupp.single p 1, 1, 0⟩
  | .node x _ _ => x

/-- Compute all rows in postorder, starting at address `p`. Count five scalar operations at
an internal node (as in `postorderCounts`, caching the two planted counts) and one product
per descendant tip: the two scaled rows have disjoint keys and are concatenated. -/
noncomputable def postorderTips : Tree → Addr → TimeM ℕ TipTable
  | .nil, p => pure (.tip p)
  | .node _ l r, p => do
    let x ← postorderTips l (p ++ [false])
    let y ← postorderTips r (p ++ [true])
    ✓[5 + x.row.weight.support.card + y.row.weight.support.card] pure (.node (x.row.fork y.row) x y)

/-- Root counts for `T` embedded at prefix `p`. -/
noncomputable def tipRow (T : Tree) (p : Addr) := (postorderTips T p).ret.row

private theorem row_nil (p : Addr) : tipRow .nil p = ⟨Finsupp.single p 1, 1, 0⟩ := rfl

private theorem row_node (l r : Tree) (p : Addr) : tipRow (.node () l r) p =
    (tipRow l (p ++ [false])).fork (tipRow r (p ++ [true])) := by
  simp only [tipRow, postorderTips, TimeM.ret_bind, TimeM.ret_pure, TipTable.row]

private theorem row_spec (T : Tree) (p : Addr) :
    (tipRow T p).total = #(parts(T)) ∧ (tipRow T p).star = #(stars(T)) ∧
    0 < (tipRow T p).total ∧
    (tipRow T p).weight.sum (fun _ n => n) = (tipRow T p).total := by
  induction T generalizing p with
  | nil =>
    rw [row_nil, card_admissiblePartitions_nil, card_admissiblePartitions_plantedNil]
    exact ⟨rfl, rfl, Nat.one_pos, Finsupp.sum_single_index (by rfl)⟩
  | node _ l r ihl ihr =>
    obtain ⟨hl, hls, pl, sl⟩ := ihl (p ++ [false])
    obtain ⟨hr, hrs, pr, sr⟩ := ihr (p ++ [true])
    rw [row_node, card_admissiblePartitions_plantedNode, card_admissiblePartitions_node,
      ← hl, ← hls, ← hr, ← hrs]
    refine ⟨rfl, rfl, Nat.add_pos_left (Nat.mul_pos pl (Nat.add_pos_left pr _)) _, ?_⟩
    simp only [TipRow.fork]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_smul_index (fun _ => rfl), Finsupp.sum_smul_index (fun _ => rfl)]
    simp only [Finsupp.sum, ← Finset.mul_sum] at sl sr ⊢
    rw [sl, sr, mul_comm, mul_comm (tipRow l _).star]

private theorem star_pos (T : Tree) (p : Addr) : 0 < (tipRow T p).star :=
  Nat.add_pos_left (row_spec T p).2.2.1 _

private theorem fork_weight (x y : TipRow) (t : Addr) :
    (x.fork y).weight t = y.star * x.weight t + x.star * y.weight t := by
  simp [TipRow.fork]

private theorem row_support (T : Tree) (p t : Addr) :
    (tipRow T p).weight t ≠ 0 ↔ ∃ i ∈ leafAddrs T, p ++ i = t := by
  induction T generalizing p with
  | nil => simp [row_nil, Finsupp.single_apply, leafAddrs, eq_comm]
  | node _ l r ihl ihr =>
    have hn (a b : ℕ) : a + b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by omega
    rw [row_node, fork_weight, hn, mul_ne_zero_iff, mul_ne_zero_iff,
      and_iff_right (star_pos _ _).ne', and_iff_right (star_pos _ _).ne', ihl, ihr]
    simp [leafAddrs, or_and_right, exists_or]

private theorem weight_other (T : Tree) (p i : Addr) (a b : Bool) (h : a ≠ b) :
    (tipRow T (p ++ [a])).weight (p ++ b :: i) = 0 := by
  by_contra hn
  obtain ⟨j, _, e⟩ := (row_support _ _ _).mp hn
  simp [List.append_assoc, h] at e

private theorem weight_left (l r : Tree) (p i : Addr) :
    (tipRow (.node () l r) p).weight (p ++ false :: i) =
      (tipRow l (p ++ [false])).weight ((p ++ [false]) ++ i) * #(stars(r)) := by
  rw [row_node, fork_weight, weight_other r p i true false (by decide),
    (row_spec r _).2.1, mul_zero, add_zero, mul_comm, List.append_assoc]
  rfl

private theorem weight_right (l r : Tree) (p i : Addr) :
    (tipRow (.node () l r) p).weight (p ++ true :: i) =
      (tipRow r (p ++ [true])).weight ((p ++ [true]) ++ i) * #(stars(l)) := by
  rw [row_node, fork_weight, weight_other l p i false true (by decide),
    (row_spec l _).2.1, mul_zero, zero_add, mul_comm, List.append_assoc]
  rfl

private theorem weight_prefix (T : Tree) (p q i : Addr) :
    (tipRow T p).weight (p ++ i) = (tipRow T q).weight (q ++ i) := by
  induction T generalizing p q i with
  | nil => simp [row_nil, Finsupp.single_apply]
  | node _ l r ihl ihr =>
    match i with
    | [] =>
      have h (s : Addr) : (tipRow (.node () l r) s).weight (s ++ []) = 0 := by
        by_contra hn
        simpa [leafAddrs] using (row_support _ _ _).mp hn
      rw [h, h]
    | false :: i => rw [weight_left, weight_left, ihl _ (q ++ [false]) i]
    | true :: i => rw [weight_right, weight_right, ihr _ (q ++ [true]) i]

private theorem row_size (T : Tree) (p : Addr) :
    (postorderTips T p).ret.row.weight.support.card = T.numLeaves := by
  have e : (tipRow T p).weight.support = (leafAddrs T).image (p ++ ·) := by
    ext t
    rw [Finsupp.mem_support_iff, row_support, Finset.mem_image]
  change (tipRow T p).weight.support.card = _
  rw [e, Finset.card_image_of_injective _ (fun _ _ h => List.append_cancel_left h)]
  clear e
  induction T with
  | nil => simp [leafAddrs]
  | node _ l r ihl ihr =>
    rw [leafAddrs, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, ihl, ihr]
    · rfl
    · rw [Finset.disjoint_left]
      intro t hl hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hl
      obtain ⟨j, _, h⟩ := Finset.mem_map.mp hr
      simp at h

/-- The postorder pass costs at most `n² + 5(n - 1)` arithmetic operations for `n` tips. -/
theorem time_postorderTips (T : Tree) (p : Addr) :
    (postorderTips T p).time ≤ T.numLeaves ^ 2 + 5 * (T.numLeaves - 1) := by
  induction T generalizing p with
  | nil => exact Nat.zero_le _
  | node _ l r ihl ihr =>
    have hl := ihl (p ++ [false])
    have hr := ihr (p ++ [true])
    have a := l.numLeaves_pos
    have b := r.numLeaves_pos
    have h : (l.numLeaves + r.numLeaves) ^ 2 =
        l.numLeaves ^ 2 + r.numLeaves ^ 2 + 2 * (l.numLeaves * r.numLeaves) := by ring
    have := Nat.mul_le_mul_left l.numLeaves b
    have := Nat.mul_le_mul_right r.numLeaves a
    simp only [postorderTips, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      row_size, BinaryTree.numLeaves, h]
    omega

/-! ### The preorder sampler -/

/-- Draw with weights `w`. The default at zero total is unused on the computed tables. -/
noncomputable def drawTip (w : Addr →₀ ℕ) : PMF Addr :=
  if h : w.sum (fun _ n => n) ≠ 0 then
    PMF.ofFinset (fun t => (w t : ℝ≥0∞) / w.sum (fun _ n => n)) w.support (by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr h) (ENNReal.natCast_ne_top _))
      (by intro a ha; simp [Finsupp.notMem_support_iff.mp ha])
  else PMF.pure []

private theorem drawTip_apply (w : Addr →₀ ℕ) {n : ℕ} (hs : w.sum (fun _ k => k) = n)
    (hn : 0 < n) (t : Addr) : drawTip w t = (w t : ℝ≥0∞) / n := by
  simp only [drawTip, hs, dite_eq_left hn.ne', PMF.ofFinset_apply]

/-- With no parent draw from the tip row. A parent label in the row forces the same label;
otherwise include the parent as an additional choice with the outside weight. -/
noncomputable def TipRow.choose (x : TipRow) : Option Addr → PMF Addr
  | none => drawTip x.weight
  | some a => if x.weight a = 0 then drawTip (x.weight + Finsupp.single a x.extra)
    else PMF.pure a

/-- Read a labeling by its value at the root and its two child labelings. -/
def forkLabels (t : Addr) (g h : Addr → Addr) : Addr → Addr
  | [] => t
  | false :: q => g q
  | true :: q => h q

/-- Preorder law given the optional parent label, with one unit per node visited. Each
internal node makes one choice from a preprocessed row (unit-cost categorical draw and
membership test); leaves are fixed. This counts sampling steps, not random bits. Labels
are global tip addresses, indexed by paths relative to the current subtree root. -/
noncomputable def preorderLabels : TipTable → TimeM ℕ (Option Addr → PMF (Addr → Addr))
  | .tip p => do ✓[1] pure (fun _ => PMF.pure (p ++ ·))
  | .node x l r => do
    ✓[1] do
      let L ← preorderLabels l
      let R ← preorderLabels r
      pure fun a => (x.choose a).bind fun t =>
        (L (some t)).bind fun g => (R (some t)).map (forkLabels t g)

/-- The number of visits in a single sample is exactly `2n - 1`. -/
theorem time_preorderLabels (T : Tree) (p : Addr) :
    (preorderLabels (postorderTips T p).ret).time = 2 * T.numLeaves - 1 := by
  induction T generalizing p with
  | nil => rfl
  | node _ l r ihl ihr =>
    have := l.numLeaves_pos
    have := r.numLeaves_pos
    simp only [postorderTips, TimeM.ret_bind, TimeM.ret_pure, preorderLabels, TimeM.time_bind,
      TimeM.time_tick, TimeM.time_pure, ihl, ihr, BinaryTree.numLeaves]
    omega

-- Denominator on arrival: ordinary count at the root, fixed-tip count on a forced
-- path, and planted count off that path.
private def budget (x : TipRow) : Option Addr → ℕ
  | none => x.total
  | some a => if x.weight a = 0 then x.star else x.weight a

private def completions (x : TipRow) (t : Addr) : ℕ :=
  if x.weight t = 0 then x.extra else x.weight t

private theorem budget_pos (T : Tree) (p : Addr) (a : Option Addr) :
    0 < budget (tipRow T p) a := by
  cases a with
  | none => exact (row_spec _ _).2.2.1
  | some a =>
    rw [budget]
    split
    · exact star_pos _ _
    · exact Nat.pos_of_ne_zero ‹_›

private theorem choice_mass {T : Tree} {p t : Addr} {a : Option Addr}
    (h : match a with
      | none => (tipRow T p).weight t ≠ 0
      | some b => t = b ∨ ((tipRow T p).weight b = 0 ∧ (tipRow T p).weight t ≠ 0)) :
    (tipRow T p).choose a t =
      (completions (tipRow T p) t : ℝ≥0∞) / budget (tipRow T p) a := by
  obtain ⟨_, _, hp, hs⟩ := row_spec T p
  cases a with
  | none =>
    change (tipRow T p).weight t ≠ 0 at h
    rw [TipRow.choose, drawTip_apply _ hs hp, completions, ite_eq_right h, budget]
  | some b =>
    change t = b ∨ ((tipRow T p).weight b = 0 ∧ (tipRow T p).weight t ≠ 0) at h
    have hw : ((tipRow T p).weight + Finsupp.single b (tipRow T p).extra).sum
        (fun _ n => n) = (tipRow T p).star := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hs,
        Finsupp.sum_single_index (by rfl)]; rfl
    rw [TipRow.choose, budget, completions]
    split_ifs with hb ht
    · have e : t = b := h.resolve_right (fun k => k.2 ht)
      rw [drawTip_apply _ hw (star_pos _ _)]
      simp [e, hb]
    · have hne : b ≠ t := fun e => ht (e ▸ hb)
      rw [drawTip_apply _ hw (star_pos _ _)]
      simp [hne]
    · obtain rfl := h.resolve_right (fun k => hb k.1)
      contradiction
    · obtain rfl := h.resolve_right (fun k => hb k.1)
      rw [PMF.pure_apply_self, ENNReal.div_self (Nat.cast_ne_zero.mpr hb)
        (ENNReal.natCast_ne_top _)]

private theorem completions_fork (l r : Tree) (p t : Addr) :
    completions (tipRow (.node () l r) p) t =
      budget (tipRow l (p ++ [false])) (some t) * budget (tipRow r (p ++ [true])) (some t) := by
  have hl := (star_pos l (p ++ [false])).ne'
  have hr := (star_pos r (p ++ [true])).ne'
  rw [row_node, completions, fork_weight, budget, budget]
  by_cases h : (tipRow l (p ++ [false])).weight t = 0
  · by_cases k : (tipRow r (p ++ [true])).weight t = 0
    · simp only [h, k, mul_zero, add_zero, ite_true]; rfl
    · simp [h, k, hl]
  · obtain ⟨i, _, rfl⟩ := (row_support _ _ _).mp h
    have k := weight_other r p i true false (by decide)
    simp only [List.append_assoc, List.singleton_append] at h ⊢
    simp [h, k, hr, mul_comm]

private def parent (f : Addr → Addr) (p : Addr) : Option Addr :=
  if p = [] then none else some (f p.dropLast)

private theorem local_mass {U T : Tree} {f : Addr → Addr}
    (hf : IsLocalLabeling [] (nodeAddrs U) (leafAddrs U) f) {p : Addr} (hp : p ∈ nodeAddrs U)
    (ht : ∀ q : Addr, p ++ q ∈ leafAddrs U ↔ q ∈ leafAddrs T) :
    (tipRow T p).choose (parent f p) (f p) =
      (completions (tipRow T p) (f p) : ℝ≥0∞) / budget (tipRow T p) (parent f p) := by
  have below (h : p <+: f p) : (tipRow T p).weight (f p) ≠ 0 := by
    obtain ⟨q, e⟩ := h
    exact (row_support _ _ _).mpr ⟨q, (ht q).mp (e.symm ▸ hf.mem _ hp), e⟩
  apply choice_mass
  unfold parent
  by_cases e : p = []
  · rw [ite_eq_left e]
    exact below (by rw [e]; exact List.nil_prefix)
  · rw [ite_eq_right e]
    by_cases he : f p = f p.dropLast
    · exact Or.inl he
    refine Or.inr ⟨?_, below ((hf.up _ hp).resolve_right (fun k => he k.2))⟩
    by_contra hn
    obtain ⟨q, _, eq⟩ := (row_support _ _ _).mp hn
    exact he (hf.down _ hp e ⟨q, eq⟩)

private theorem cancel_budgets {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (d : ℕ) :
    (↑d : ℝ≥0∞)⁻¹ = ((↑(a * b) : ℝ≥0∞) / d) * ((↑a : ℝ≥0∞)⁻¹ * (↑b : ℝ≥0∞)⁻¹) := by
  rw [← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    ← Nat.cast_mul, div_eq_mul_inv, mul_right_comm,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.mul_pos ha hb).ne')
      (ENNReal.natCast_ne_top _), one_mul]

private noncomputable abbrev law (T : Tree) (p : Addr) :=
  (preorderLabels (postorderTips T p).ret).ret

private theorem label_mass {U : Tree} {f : Addr → Addr}
    (hf : IsLocalLabeling [] (nodeAddrs U) (leafAddrs U) f) (T : Tree) (p : Addr)
    (hn : ∀ q : Addr, p ++ q ∈ nodeAddrs U ↔ q ∈ nodeAddrs T)
    (ht : ∀ q : Addr, p ++ q ∈ leafAddrs U ↔ q ∈ leafAddrs T) :
    (↑(budget (tipRow T p) (parent f p)) : ℝ≥0∞)⁻¹ ≤
      law T p (parent f p) (fun q => f (p ++ q)) := by
  classical
  induction T generalizing p with
  | nil =>
    have e : (fun q => f (p ++ q)) = (p ++ ·) := by
      funext q
      by_cases h : q = []
      · exact hf.tip _ ((ht q).mpr (by simp [h, leafAddrs]))
      · exact hf.out _ (by rw [hn]; simpa [nodeAddrs])
    have hb : budget (tipRow .nil p) (parent f p) = 1 := by
      cases parent f p with
      | none => rfl
      | some a =>
        by_cases h : p = a <;> simp [budget, row_nil, TipRow.star, h]
    rw [hb, e]
    change (↑(1 : ℕ) : ℝ≥0∞)⁻¹ ≤ PMF.pure (p ++ ·) (p ++ ·)
    simp
  | node _ l r ihl ihr =>
    have hp : p ∈ nodeAddrs U := by simpa using (hn []).mpr (by simp [nodeAddrs])
    have hl := ihl (p ++ [false]) (fun q => by simp [List.append_assoc, hn, nodeAddrs])
      (fun q => by simp [List.append_assoc, ht, leafAddrs])
    have hr := ihr (p ++ [true]) (fun q => by simp [List.append_assoc, hn, nodeAddrs])
      (fun q => by simp [List.append_assoc, ht, leafAddrs])
    have ep (b : Bool) : parent f (p ++ [b]) = some (f p) := by simp [parent]
    rw [ep] at hl hr
    let g := fun q : Addr => f ((p ++ [false]) ++ q)
    let k := fun q : Addr => f ((p ++ [true]) ++ q)
    have he : (fun q => f (p ++ q)) = forkLabels (f p) g k := by
      funext q
      match q with
      | [] => simp [forkLabels]
      | false :: q | true :: q => simp [forkLabels, g, k, List.append_assoc]
    have hc := local_mass hf hp ht
    rw [completions_fork] at hc
    change _ ≤ ((tipRow (.node () l r) p).choose (parent f p) |>.bind fun t =>
      (law l (p ++ [false]) (some t)).bind fun u =>
        (law r (p ++ [true]) (some t)).map (forkLabels t u)) _
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (f p))
    rw [hc, cancel_budgets (budget_pos l (p ++ [false]) (some (f p)))
      (budget_pos r (p ++ [true]) (some (f p))) (budget _ _)]
    apply mul_le_mul_right
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ g)
    refine mul_le_mul' hl ?_
    rw [PMF.map_apply]
    refine le_trans ?_ (le_tsum _ k)
    rw [ite_eq_left he]
    exact hr

/-! ### Uniformity and root marginals -/

private theorem count_pos (T : Tree) : 0 < #(parts(T)) :=
  (row_spec T []).1 ▸ (row_spec T []).2.2.1

private noncomputable def uniformParts (T : Tree) : PMF (Finpartition (nodeAddrs T)) := by
  classical
  refine PMF.ofFinset (fun P => if P ∈ parts(T) then (#(parts(T)) : ℝ≥0∞)⁻¹ else 0)
    (parts(T)) ?_ (by intro P h; simp [h])
  rw [Finset.sum_congr rfl (fun P h => ite_eq_left h), Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (count_pos T).ne') (ENNReal.natCast_ne_top _)

private theorem map_uniform {β : Type} [DecidableEq β] (T : Tree)
    (g : Finpartition (nodeAddrs T) → β) (b : β) :
    (uniformParts T).map g b = (#{P ∈ parts(T) | g P = b} : ℝ≥0∞) / #(parts(T)) := by
  classical
  rw [PMF.map_apply, tsum_eq_sum (s := parts(T)) (by
    intro P h; simp [uniformParts, h]), div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun P hP => ?_
  by_cases h : g P = b <;> simp [uniformParts, hP, h, Ne.symm]

private theorem law_eq_uniform (T : Tree) :
    law T [] none = (uniformParts T).map (fun P => labelOf P (leafAddrs T)) := by
  classical
  have hle (f : Addr → Addr) :
      (uniformParts T).map (fun P => labelOf P (leafAddrs T)) f ≤ law T [] none f := by
    rw [map_uniform]
    by_cases h : ∃ P ∈ parts(T), labelOf P (leafAddrs T) = f
    · obtain ⟨P, hP, rfl⟩ := h
      have he : {Q ∈ parts(T) | labelOf Q (leafAddrs T) = labelOf P (leafAddrs T)} = {P} := by
        ext Q
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hQ, e⟩
          exact (labelOf_tree hQ).2.symm.trans
            ((congrArg (ofLabeling (nodeAddrs T)) e).trans (labelOf_tree hP).2)
        · rintro rfl; exact ⟨hP, rfl⟩
      rw [he, Finset.card_singleton, Nat.cast_one, one_div]
      have hm := label_mass (labelOf_tree hP).1 T [] (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      simpa only [parent, ite_true, budget, (row_spec T []).1, List.nil_append] using hm
    · have he : {P ∈ parts(T) | labelOf P (leafAddrs T) = f} = ∅ := by
        ext P; simp only [mem_filter, notMem_empty, iff_false]; exact fun k => h ⟨P, k⟩
      simp [he]
  apply PMF.ext
  intro f
  refine le_antisymm (le_of_not_gt fun h => ?_) (hle f)
  have hlt := ENNReal.tsum_lt_tsum (PMF.tsum_coe_ne_top _) hle h
  rw [PMF.tsum_coe, PMF.tsum_coe] at hlt
  exact lt_irrefl _ hlt

/-- The partition law obtained by the preorder choices on the precomputed table. The
partition is represented by its tip labels during sampling. -/
noncomputable def samplePartition (T : Tree) : PMF (Finpartition (nodeAddrs T)) :=
  ((preorderLabels (postorderTips T []).ret).ret none).map (ofLabeling (nodeAddrs T))

/-- Each admissible partition has reciprocal-count probability and all others have zero
probability under the preorder sampler. -/
theorem samplePartition_apply (T : Tree) (P : Finpartition (nodeAddrs T)) :
    samplePartition T P = if P ∈ parts(T) then (#(parts(T)) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  change (law T [] none).map _ P = _
  rw [law_eq_uniform, PMF.map_comp, map_uniform]
  have e : {Q ∈ parts(T) | (ofLabeling (nodeAddrs T) ∘
      (fun R => labelOf R (leafAddrs T))) Q = P} = {Q ∈ parts(T) | Q = P} := by
    apply Finset.filter_congr
    intro Q hQ
    rw [Function.comp_apply, (labelOf_tree hQ).2]
  rw [e]
  by_cases h : P ∈ parts(T) <;> simp [Finset.filter_eq', h]

private theorem root_law (T : Tree) (t : Addr) :
    (law T [] none).map (fun f => f []) t = ((tipRow T []).weight t : ℝ≥0∞) / #(parts(T)) := by
  cases T with
  | nil =>
    change (PMF.pure ([] ++ · : Addr → Addr)).map (fun f => f []) t = _
    rw [PMF.pure_map, row_nil, card_admissiblePartitions_nil]
    by_cases h : t = [] <;> simp [PMF.pure_apply, h]
  | node _ l r =>
    change (((tipRow (.node () l r) []).choose none).bind fun s =>
      (law l [false] (some s)).bind fun g => (law r [true] (some s)).map (forkLabels s g)).map
        (fun f => f []) t = _
    simp only [PMF.map_bind, PMF.map_comp]
    change (((tipRow (.node () l r) []).choose none).bind fun s =>
      (law l [false] (some s)).bind fun _ => (law r [true] (some s)).map
        (Function.const _ s)) t = _
    simp only [PMF.map_const, PMF.bind_const, PMF.bind_pure, TipRow.choose]
    obtain ⟨e, _, hp, hs⟩ := row_spec (.node () l r) []
    rw [drawTip_apply _ hs hp, e]

/-- `|𝒫ᵢ(T)|`: the number of admissible partitions whose root is labeled by tip `i`. -/
noncomputable def rootTipCount (T : Tree) (i : Addr) : ℕ :=
  #{P ∈ parts(T) | labelOf P (leafAddrs T) [] = i}

/-- Each computed row gives the actual root-part counts, with prefix `p` converting
subtree addresses to addresses in the original tree. -/
theorem tipRow_weight (T : Tree) (p i : Addr) :
    (tipRow T p).weight (p ++ i) = rootTipCount T i := by
  rw [weight_prefix T p [] i, List.nil_append]
  have h := root_law T i
  rw [law_eq_uniform, PMF.map_comp, map_uniform] at h
  have h0 : (#(parts(T)) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (count_pos T).ne'
  have he := congrArg (· * (#(parts(T)) : ℝ≥0∞)) h
  rw [ENNReal.div_mul_cancel h0 (ENNReal.natCast_ne_top _),
    ENNReal.div_mul_cancel h0 (ENNReal.natCast_ne_top _)] at he
  exact Nat.cast_injective (R := ℝ≥0∞) he.symm

/-- All rows of one table are correct: the shape and tip addresses agree with `T` placed at
`p`, and at every internal node the row gives the actual counts for its subtree. -/
def TipTable.Correct : TipTable → Tree → Addr → Prop
  | .tip q, .nil, p => q = p
  | .node x L R, .node _ l r, p =>
    (∀ i, x.weight (p ++ i) = rootTipCount (.node () l r) i) ∧
      L.Correct l (p ++ [false]) ∧ R.Correct r (p ++ [true])
  | _, _, _ => False

/-- The one postorder pass stores all internal-node counts simultaneously. -/
theorem postorderTips_correct (T : Tree) (p : Addr) : (postorderTips T p).ret.Correct T p := by
  induction T generalizing p with
  | nil => exact rfl
  | node _ l r ihl ihr =>
    simp only [postorderTips, TimeM.ret_bind, TimeM.ret_pure, TipTable.Correct]
    exact ⟨tipRow_weight (.node () l r) p, ihl _, ihr _⟩

/-- At a binary node, fixing a tip forces the child on its side and leaves a planted
subtree on the opposite side. -/
theorem rootTipCount_node (l r : Tree) (i : Addr) :
    rootTipCount (.node () l r) (false :: i) = rootTipCount l i * #(stars(r)) ∧
    rootTipCount (.node () l r) (true :: i) = rootTipCount r i * #(stars(l)) := by
  constructor
  · rw [← tipRow_weight _ [] (false :: i), weight_left, tipRow_weight]
  · rw [← tipRow_weight _ [] (true :: i), weight_right, tipRow_weight]

/-- A parent tip below this node forces its own label. -/
theorem choose_descendant (T : Tree) (p i : Addr) (hi : i ∈ leafAddrs T) :
    (tipRow T p).choose (some (p ++ i)) = PMF.pure (p ++ i) := by
  rw [TipRow.choose, ite_eq_right ((row_support _ _ _).mpr ⟨i, hi, rfl⟩)]

/-- When the parent label `a` is not a tip of the subtree, its probability is the planted
surplus divided by the planted count. Each local tip has its own root count divided by
that same denominator. -/
theorem choose_outside (T : Tree) (p a : Addr) (ha : ∀ i ∈ leafAddrs T, p ++ i ≠ a) :
    (tipRow T p).choose (some a) a = ((#(stars(T)) - #(parts(T)) : ℕ) : ℝ≥0∞) / #(stars(T)) ∧
    ∀ i ∈ leafAddrs T, (tipRow T p).choose (some a) (p ++ i) =
      (rootTipCount T i : ℝ≥0∞) / #(stars(T)) := by
  have hz : (tipRow T p).weight a = 0 := by
    by_contra h
    obtain ⟨i, hi, e⟩ := (row_support _ _ _).mp h
    exact ha i hi e
  obtain ⟨e, es, _⟩ := row_spec T p
  constructor
  · rw [choice_mass (a := some a) (t := a) (Or.inl rfl), budget, completions,
      ite_eq_left hz, ite_eq_left hz, ← es, ← e, TipRow.star, Nat.add_sub_cancel_left]
  · intro i hi
    have h := (row_support T p (p ++ i)).mpr ⟨i, hi, rfl⟩
    rw [choice_mass (a := some a) (t := p ++ i) (Or.inr ⟨hz, h⟩), budget, completions,
      ite_eq_left hz, ite_eq_right h, es, tipRow_weight]

/-- The root is assigned to tip `i` with probability `|𝒫ᵢ(T)| / |𝒫(T)|`. -/
theorem preorderLabels_root (T : Tree) (i : Addr) :
    ((preorderLabels (postorderTips T []).ret).ret none).map (fun f => f []) i =
      (rootTipCount T i : ℝ≥0∞) / #(parts(T)) := by
  rw [← tipRow_weight T [] i, List.nil_append]
  exact root_law T i

/-- **Uniform sampling of transmission trees on a phylogeny.** For a rooted binary tree with
one host per tip, let `𝒫` consist of the partitions into connected parts with one tip each.
`rootTipCount T i` counts those with the root in the part of tip `i`. These counts sum to
`|𝒫|` and the single tip has count one. At a fork, a tip's count is its count on its own
side times the number of partitions on the opposite side with an extra tip above its root.

The postorder table computes these counts for each subtree at its prefix `p` in at most
`n² + 5(n - 1)` arithmetic operations on `n` tips. The preorder pass draws the root according
to `preorderLabels_root` and uses `choose_descendant` and `choose_outside` below it. It makes
`2n - 1` visits with unit-cost draws from prepared categorical rows, returning each admissible
partition with probability `1 / |𝒫|` and every other partition with probability zero.

Source: [M. D. Hall and C. Colijn, *Transmission trees on a known pathogen phylogeny:
enumeration and sampling*
(Proposition 4 and § Sampling Uniformly) (not read; unverified)][hall2019transmission].
The precise operation counts use the cost model of this formalization. -/
theorem uniform_sampling_transmission_trees :
    (∀ T : Tree, ∑ i ∈ leafAddrs T, rootTipCount T i = #(parts(T))) ∧
    rootTipCount .nil [] = 1 ∧
    (∀ (l r : Tree) (i : Addr),
      rootTipCount (.node () l r) (false :: i) = rootTipCount l i * #(stars(r)) ∧
      rootTipCount (.node () l r) (true :: i) = rootTipCount r i * #(stars(l))) ∧
    (∀ (T : Tree) (p : Addr),
      (postorderTips T p).ret.Correct T p ∧
      (postorderTips T p).time ≤ T.numLeaves ^ 2 + 5 * (T.numLeaves - 1) ∧
      (preorderLabels (postorderTips T p).ret).time = 2 * T.numLeaves - 1) ∧
    (∀ (T : Tree) (P : Finpartition (nodeAddrs T)),
      samplePartition T P = if P ∈ parts(T) then (#(parts(T)) : ℝ≥0∞)⁻¹ else 0) := by
  refine ⟨fun T => ?_, ?_, rootTipCount_node,
    fun T p => ⟨postorderTips_correct T p, time_postorderTips T p, time_preorderLabels T p⟩,
    samplePartition_apply⟩
  · symm
    apply Finset.card_eq_sum_card_fiberwise (f := fun P => labelOf P (leafAddrs T) [])
    exact fun P hP => (labelOf_tree hP).1.mem [] (by cases T <;> simp [nodeAddrs])
  · rw [← tipRow_weight .nil [] [], row_nil]
    simp

end Domains.Biology.Epidemiology.TransmissionTrees
