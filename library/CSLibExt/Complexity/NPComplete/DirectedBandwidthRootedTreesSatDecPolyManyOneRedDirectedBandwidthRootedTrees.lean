/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import CSLibExt.Complexity.NPComplete.DirectedBandwidthDefs
public import CSLibExt.Complexity.NPComplete.DirectedBandwidthRootedTreesDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# SAT reduces to directed bandwidth on binary rooted trees

`satDec_polyManyOneRed_directedBandwidthRootedTrees` reduces SAT to directed bandwidth
on rooted trees of in-degree at most one and out-degree at most two.

The reduction first constructs a graph for 3-coloring. It uses one path per vertex
and one more per edge, with additional paths to allow space for the initial layout. Three
leaves repeatedly test the two endpoints of each edge and its additional path.
In a sufficiently long interval the paths have constant spacing, leaving one
position per period for the leaves. Path offsets modulo three determine a proper
coloring. Conversely, a coloring specifies the initial offset of each path.

Source: M. R. Garey, R. L. Graham, D. S. Johnson, and D. E. Knuth, "Complexity results for
bandwidth minimization", SIAM Journal on Applied Mathematics 34 (1978), 477-495, Section 9
(not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedBandwidthRootedTrees

open MetaMathlibExt.Complexity.NPComplete.DirectedBandwidth (DirectedBandwidthInstance)

open DirectedBandwidth (DirectedBandwidthFeasible)
open Finset

private def tree (n k : ℕ) (a : ℕ → ℕ) : DirectedBandwidthInstance :=
  (n, (List.range (n - 1)).map fun i => (a (i + 1), i + 1), k)

private theorem arc {n k u v : ℕ} {a : ℕ → ℕ} :
    (u, v) ∈ (tree n k a).2.1 ↔ 0 < v ∧ v < n ∧ a v = u := by
  simp only [tree, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    omega
  · rintro ⟨hv, h, rfl⟩
    exact ⟨v - 1, by omega, by rw [Nat.sub_add_cancel hv], by omega⟩

private theorem valid {n k : ℕ} {a : ℕ → ℕ} (hk : 0 < k) (hn : k ≤ n)
    (lt : ∀ v, 0 < v → v < n → a v < v)
    (two : ∀ u, ∃ b c, ∀ v, 0 < v → v < n → a v = u → v = b ∨ v = c) :
    WellFormed (tree n k a) := by
  let G := (Graph (tree n k a)).toSimpleGraphInclusive
  let z : Fin n := ⟨0, by omega⟩
  have reach (i : ℕ) (hi : i < n) : G.Reachable ⟨i, hi⟩ z := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases h : i = 0
      · subst i
        exact .rfl
      have hl := lt i (by omega) hi
      have adj : G.Adj ⟨i, hi⟩ ⟨a i, hl.trans hi⟩ :=
        ⟨fun e => hl.ne (congrArg Fin.val e.symm), .inr (arc.mpr ⟨Nat.pos_of_ne_zero h, hi, rfl⟩)⟩
      exact adj.reachable.trans (ih _ hl _)
  let instLocalAuto1 : Nonempty (Fin (tree n k a).1) := ⟨z⟩
  have conn : G.Connected :=
    ⟨fun x y => (reach x x.isLt).trans (reach y y.isLt).symm⟩
  refine ⟨⟨⟨List.nodup_range.map (by intro x y e; simpa using congrArg Prod.snd e), ?_⟩,
    ?_, hk, hn⟩, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨conn, ?_⟩, ?_⟩
  · rintro ⟨u, v⟩ h
    obtain ⟨hv, hlt, rfl⟩ := arc.mp h
    exact ⟨(lt v hv hlt).trans hlt, hlt, (lt v hv hlt).ne⟩
  · have inc {x y : ℕ} (h : Relation.TransGen
        (fun u v => (u, v) ∈ (tree n k a).2.1) x y) : x < y := by
      have one {u v : ℕ} (h : (u, v) ∈ (tree n k a).2.1) : u < v := by
        obtain ⟨hv, hlt, rfl⟩ := arc.mp h
        exact lt v hv hlt
      induction h with
      | single h => exact one h
      | tail _ h ih => exact ih.trans (one h)
    exact fun _ h => (inc h).false
  · apply le_antisymm _ conn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_fin]
    let E := (tree n k a).2.1.map fun e => s(e.1, e.2)
    have sub : Sym2.map Fin.val '' G.edgeSet ⊆ (E.toFinset : Set (Sym2 ℕ)) := by
      rintro _ ⟨e, he, rfl⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        apply List.mem_toFinset.mpr
        rcases (G.mem_edgeSet.mp he).2 with h | h
        · exact List.mem_map.mpr ⟨(_, _), h, rfl⟩
        · exact List.mem_map.mpr ⟨(_, _), h, Sym2.eq_swap⟩
    have hc := Set.ncard_le_ncard sub
    rw [Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective),
      Set.ncard_coe_finset] at hc
    have := hc.trans E.toFinset_card_le
    simp only [E, tree, List.length_map, List.length_range] at this
    change G.edgeSet.ncard + 1 ≤ n
    exact (Nat.add_le_add_right (show G.edgeSet.ncard ≤ n - 1 from this) 1).trans (by omega)
  · intro u
    obtain ⟨b, c, h⟩ := two u
    constructor
    · refine le_trans (card_le_card (t := {a u}) ?_) (by simp)
      exact fun v hv => mem_singleton.mpr (arc.mp (mem_filter.mp hv).2).2.2.symm
    · refine le_trans (card_le_card (t := {b, c}) ?_)
        (by simpa using card_insert_le b ({c} : Finset ℕ))
      intro v hv
      obtain ⟨hp, hn, he⟩ := arc.mp (mem_filter.mp hv).2
      simpa using h v hp hn he

-- A layout may leave holes. Sorting by the assigned times closes the holes
-- without increasing the distance between the ends of any arc.
private theorem compress {n k : ℕ} {a f : ℕ → ℕ}
    (lt : ∀ v, 0 < v → v < n → a v < v)
    (inj : ∀ x < n, ∀ y < n, f x = f y → x = y)
    (step : ∀ v, 0 < v → v < n → f (a v) < f v ∧ f v ≤ f (a v) + k) :
    DirectedBandwidthFeasible (tree n k a) := by
  let l := (List.range n).mergeSort fun x y => decide (f x ≤ f y)
  have perm : l.Perm (List.range n) := List.mergeSort_perm _ _
  have sorted : l.Pairwise (fun x y => decide (f x ≤ f y) = true) :=
    List.pairwise_mergeSort (by simp only [decide_eq_true_eq]; intros; omega)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; intros; omega) _
  have mono : StrictMono fun i : Fin l.length => f (l.get i) := by
    intro i j hij
    have h := List.pairwise_iff_getElem.mp sorted _ _ i.isLt j.isLt hij
    refine (of_decide_eq_true h).lt_of_ne fun e => hij.ne ?_
    exact (perm.nodup_iff.mpr List.nodup_range).get_inj_iff.mp
      (inj _ (List.mem_range.mp (perm.mem_iff.mp (l.get_mem i)))
        _ (List.mem_range.mp (perm.mem_iff.mp (l.get_mem j))) e)
  let ix (x : ℕ) (hx : x < n) : Fin l.length :=
    ⟨l.idxOf x, List.idxOf_lt_length_of_mem (perm.mem_iff.mpr (List.mem_range.mpr hx))⟩
  have val (x : ℕ) (hx : x < n) : l.get (ix x hx) = x := List.getElem_idxOf (ix x hx).isLt
  refine ⟨l, perm, ?_⟩
  rintro ⟨u, v⟩ h
  obtain ⟨hp, hv, rfl⟩ := arc.mp h
  have hu := (lt v hp hv).trans hv
  obtain ⟨h₁, h₂⟩ := step v hp hv
  have less : ix (a v) hu < ix v hv := mono.lt_iff_lt.mp (by simpa only [val] using h₁)
  have gap (i j : Fin l.length) (h : i ≤ j) :
      j.val - i.val ≤ f (l.get j) - f (l.get i) := by
    generalize he : j.val - i.val = d
    induction d generalizing j with
    | zero => omega
    | succ d ih =>
      let w : Fin l.length := ⟨j.val - 1, by omega⟩
      have hw : w.val = j.val - 1 := rfl
      have := ih w (by omega) (by omega)
      have hstep := mono (show w < j by omega)
      have hprev := mono.monotone (show i ≤ w by omega)
      dsimp only at hstep hprev
      omega
  have g := gap _ _ less.le
  rw [val _ hv, val _ hu] at g
  exact ⟨less, g.trans (show f v - f (a v) ≤ k by omega)⟩

-- Rows of p vertices form the paths. Row zero is also the spine.
private def base (p L : ℕ) := (L + 6) * p

private def level (x : ℕ) := 3 * (x / 3) + 4

private def parent (p L : ℕ) (A : ℕ → ℕ) (v : ℕ) :=
  if v < p then v - 1 else if v < base p L then v - p
  else level (v - base p L) * p + A (v - base p L)

private def net (p L : ℕ) (A : ℕ → ℕ) :=
  tree (base p L + L) (p + 1) (parent p L A)

private theorem row_lt {i d p r : ℕ} (hi : i < p) (hd : d < r) :
    d * p + i < r * p := by
  have := Nat.mul_le_mul_right p hd
  rw [Nat.succ_mul] at this
  omega

private theorem split_row {x p : ℕ} (hp : 0 < p) :
    ∃ d i, i < p ∧ x = d * p + i :=
  ⟨x / p, x % p, Nat.mod_lt _ hp, (Nat.div_add_mod' x p).symm⟩

private theorem row_eq {i j d e p : ℕ} (hi : i < p) (hj : j < p)
    (h : d * p + i = e * p + j) : d = e ∧ i = j := by
  rcases lt_trichotomy d e with h' | h' | h'
  · have := row_lt hi h'
    omega
  · subst d
    exact ⟨rfl, by omega⟩
  · have := row_lt hj h'
    omega

variable {p L : ℕ} {A : ℕ → ℕ}

private theorem big (hp : 0 < p) (L : ℕ) : p + 1 ≤ base p L := by
  have := Nat.mul_le_mul_right p (show 2 ≤ L + 6 by omega)
  unfold base
  omega

private theorem leaf (hp : 0 < p) (A : ℕ → ℕ) (L x : ℕ) :
    parent p L A (base p L + x) = level x * p + A x := by
  have := big hp L
  simp [parent, show ¬ base p L + x < p by omega]

private theorem earlier (hp : 0 < p) (ha : ∀ x < L, A x < p)
    (v : ℕ) (hv : 0 < v) (hn : v < base p L + L) :
    parent p L A v < v := by
  unfold parent
  split_ifs with h g
  · omega
  · omega
  · have := row_lt (ha (v - base p L) (by omega))
      (show level (v - base p L) < L + 6 by unfold level; omega)
    exact this.trans_le (le_of_not_gt g)

private theorem form (hp : 0 < p) (ha : ∀ x < L, A x < p)
    (distinct : ∀ x < L, ∀ y < L, x / 3 = y / 3 → A x = A y → x = y) :
    WellFormed (net p L A) := by
  have hb := big hp L
  apply valid (by omega) (by omega) (earlier hp ha)
  intro u
  let S := fun v => base p L ≤ v ∧ v < base p L + L ∧ parent p L A v = u
  have uniq (v w : ℕ) (hv : S v) (hw : S w) : v = w := by
    obtain ⟨bv, nv, ev⟩ := hv
    obtain ⟨bw, nw, ew⟩ := hw
    have e := ev.trans ew.symm
    simp only [parent, ite_eq_right (show ¬ v < p by omega), ite_eq_right (show ¬ w < p by omega),
      ite_eq_right (not_lt.mpr bv), ite_eq_right (not_lt.mpr bw)] at e
    obtain ⟨h, h'⟩ := row_eq (ha _ (by omega)) (ha _ (by omega)) e
    unfold level at h
    have := distinct _ (by omega) _ (by omega) (by omega) h'
    omega
  by_cases ex : ∃ v, S v
  · obtain ⟨w, hw⟩ := ex
    refine ⟨u + p, w, fun v hv hn he => ?_⟩
    have hu : p ≤ u := by
      obtain ⟨bw, _, ew⟩ := hw
      simp only [parent, ite_eq_right (show ¬ w < p by omega), ite_eq_right (not_lt.mpr bw)] at ew
      have := Nat.mul_le_mul_right p (show 1 ≤ level (w - base p L) by unfold level; omega)
      omega
    by_cases h : v < base p L
    · simp only [parent, ite_eq_left h] at he
      split at he <;> omega
    · exact Or.inr (uniq _ _ ⟨by omega, hn, he⟩ hw)
  · refine ⟨u + p, u + 1, fun v hv hn he => ?_⟩
    have h : v < base p L := by
      by_contra! h
      exact ex ⟨v, h, hn, he⟩
    simp only [parent, ite_eq_left h] at he
    split at he <;> omega

-- For the first q paths, the color chooses how many vertices to place
-- before the regular rows. The other paths supply the remaining columns.
private def slot (q p : ℕ) (c : ℕ → ℕ) (i d : ℕ) :=
  if i < q ∧ d = 0 then i else
  if i < q ∧ d ≤ c i + 1 then q + 3 * i + d - 1 else
  4 * q + (if i < q then d - (c i + 2) else d) * (p + 1) + i

private def lastSlot (q p : ℕ) (c : ℕ → ℕ) (A : ℕ → ℕ) (x : ℕ) :=
  4 * q + (level x - (c (A x) + 2)) * (p + 1) + p

private theorem slot_step {q i d : ℕ} {c : ℕ → ℕ} (hc : c i < 3) (hp : 6 * q ≤ p)
    (hi : i < p) :
    slot q p c i d < slot q p c i (d + 1) ∧
      slot q p c i (d + 1) ≤ slot q p c i d + (p + 1) := by
  by_cases h : i < q
  · have z : ∀ r, slot q p c i r =
        if r = 0 then i else if r ≤ c i + 1 then q + 3 * i + r - 1
        else 4 * q + (r - (c i + 2)) * (p + 1) + i := by
      intro r
      simp only [slot, h, true_and, ↓reduceIte]
    rw [z, z, ite_eq_right (Nat.succ_ne_zero d)]
    by_cases hd : d ≤ c i + 1
    · rw [ite_eq_left hd]
      by_cases he : d = c i + 1
      · rw [ite_eq_right (show d ≠ 0 by omega),
          ite_eq_right (show ¬ d + 1 ≤ c i + 1 by omega),
          show d + 1 - (c i + 2) = 0 by omega, zero_mul]
        omega
      · rw [ite_eq_left (show d + 1 ≤ c i + 1 by omega)]
        split <;> omega
    · rw [ite_eq_right (show d ≠ 0 by omega), ite_eq_right hd,
        ite_eq_right (show ¬ d + 1 ≤ c i + 1 by omega),
        show d + 1 - (c i + 2) = d - (c i + 2) + 1 by omega, Nat.succ_mul (d - (c i + 2))]
      omega
  · simp only [slot, h, false_and, ↓reduceIte, Nat.succ_mul]
    omega

private theorem slots {q i j d e : ℕ} {c : ℕ → ℕ} (hc : ∀ i, c i < 3)
    (hp : 6 * q ≤ p) (hi : i < p) (hj : j < p)
    (h : slot q p c i d = slot q p c j e) : d = e ∧ i = j := by
  have hci := hc i
  have hcj := hc j
  have eq : i = j := by
    unfold slot at h
    split_ifs at h <;> try omega
    all_goals
      rw [add_assoc, add_assoc (4 * q)] at h
      exact (row_eq (p := p + 1) (i := i) (j := j) (by omega) (by omega)
        (Nat.add_left_cancel h)).2
  subst j
  have mono : StrictMono (slot q p c i) := strictMono_nat_of_lt_succ
    fun _ => (slot_step hci hp hi).1
  exact ⟨mono.injective h, rfl⟩

private theorem other {q i d x : ℕ} {c : ℕ → ℕ} (hc : c i < 3) (hi : i < p) :
    slot q p c i d ≠ lastSlot q p c A x := by
  unfold slot lastSlot
  intro h
  split_ifs at h <;> try omega
  all_goals
    rw [add_assoc, add_assoc (4 * q)] at h
    have := (row_eq (p := p + 1) (i := i) (j := p) (by omega) (by omega)
      (Nat.add_left_cancel h)).2
    omega

private theorem layout {q : ℕ} (hq : 0 < q) (hp : 6 * q ≤ p) (ha : ∀ x < L, A x < q)
    (c : ℕ → ℕ) (hc : ∀ i, c i < 3)
    (good : ∀ x < L, ∀ y < L, x / 3 = y / 3 → c (A x) = c (A y) → x = y) :
    DirectedBandwidthFeasible (net p L A) := by
  have pos : 0 < p := by omega
  have ap (x) (h : x < L) : A x < p := (ha x h).trans_le (by omega)
  let f := fun v => if v < base p L then slot q p c (v % p) (v / p)
    else lastSlot q p c A (v - base p L)
  have main (d i) (hi : i < p) (hb : d * p + i < base p L) :
      f (d * p + i) = slot q p c i d := by
    obtain ⟨hd, he⟩ := row_eq (Nat.mod_lt (d * p + i) pos) hi (Nat.div_add_mod' _ _)
    simp only [f, hb, ↓reduceIte, hd, he]
  have start (i) (hi : i < p) : f i = slot q p c i 0 := by
    simpa using main 0 i hi (by have := big pos L; simpa using hi.trans_le (by omega :
      p ≤ base p L))
  apply compress (earlier pos ap) (f := f)
  · intro x hx y hy h
    dsimp only [f] at h
    split_ifs at h with h₁ h₂ h₂
    · obtain ⟨d, e⟩ := slots hc hp (Nat.mod_lt x pos) (Nat.mod_lt y pos) h
      rw [← Nat.div_add_mod' x p, d, e, Nat.div_add_mod']
    · exact (other (hc _) (Nat.mod_lt _ pos) h).elim
    · exact (other (hc _) (Nat.mod_lt _ pos) h.symm).elim
    · unfold lastSlot level at h
      have := Nat.eq_of_mul_eq_mul_right (show 0 < p + 1 by omega)
        (Nat.add_left_cancel (Nat.add_right_cancel h))
      have hcx := hc (A (x - base p L))
      have hcy := hc (A (y - base p L))
      have := good (x - base p L) (by omega) (y - base p L) (by omega) (by omega) (by omega)
      omega
  · intro v hv hn
    by_cases h : v < p
    · rw [parent, ite_eq_left h, start v h, start (v - 1) (by omega)]
      unfold slot
      simp only [Nat.zero_sub, Nat.zero_le, and_true, add_zero]
      split_ifs <;> omega
    by_cases hb : v < base p L
    · obtain ⟨d, i, hi, hd⟩ := split_row (x := v - p) pos
      have eq : v = (d + 1) * p + i := by rw [Nat.succ_mul]; omega
      rw [parent, ite_eq_right h, ite_eq_left hb, show v - p = d * p + i by omega,
        main d i hi (by omega), eq, main _ _ hi (by omega)]
      exact slot_step (hc i) hp hi
    · let x := v - base p L
      have hx : x < L := by unfold x; omega
      have hi := ha x hx
      have hlevel := row_lt (ap x hx) (show level x < L + 6 by unfold level; omega)
      have hleaf : f v = lastSlot q p c A x := ite_eq_right hb
      rw [hleaf, parent, ite_eq_right h, ite_eq_right hb, main _ _ (ap x hx) hlevel]
      have hh := hc (A x)
      have hh₁ : ¬ (A x < q ∧ level x = 0) := by unfold level; omega
      have hh₂ : ¬ (A x < q ∧ level x ≤ c (A x) + 1) := by unfold level; omega
      simp only [slot, ite_eq_right hh₁, ite_eq_right hh₂, ite_eq_left hi, lastSlot]
      omega

private def reserve (p : ℕ) := (p + 7) * (p + 1)
private def bound (p : ℕ) := (p + reserve p) * (p + 1)

private structure Times (p L : ℕ) (A f : ℕ → ℕ) : Prop where
  pos : 0 < p
  cols : ∀ x < L, A x < p
  inj : ∀ x < base p L + L, ∀ y < base p L + L, f x = f y → x = y
  step : ∀ v, 0 < v → v < base p L + L →
    f (parent p L A v) < f v ∧ f v ≤ f (parent p L A v) + (p + 1)

namespace Times

variable {f : ℕ → ℕ}

private theorem next (t : Times p L A f) (i d : ℕ) (hi : i < p) (hd : d + 1 < L + 6) :
    f (d * p + i) < f ((d + 1) * p + i) ∧
    f ((d + 1) * p + i) ≤ f (d * p + i) + (p + 1) := by
  have hb : (d + 1) * p + i < base p L := row_lt hi hd
  have h : p ≤ (d + 1) * p + i := by rw [Nat.succ_mul]; omega
  have e := t.step _ (t.pos.trans_le h) (hb.trans_le (Nat.le_add_right _ _))
  rw [parent, ite_eq_right (not_lt.mpr h), ite_eq_left hb,
    show (d + 1) * p + i - p = d * p + i by rw [Nat.succ_mul]; omega] at e
  exact e

private theorem walk (t : Times p L A f) (i d e : ℕ) (hi : i < p) (h : d ≤ e) (he : e < L + 6) :
    f (d * p + i) ≤ f (e * p + i) ∧
    f (e * p + i) ≤ f (d * p + i) + (e - d) * (p + 1) := by
  induction e, h using Nat.le_induction with
  | base => simp
  | succ e h ih =>
    have := ih (by omega)
    have := t.next i e hi he
    rw [show e + 1 - d = e - d + 1 by omega, Nat.succ_mul (e - d)]
    omega

private theorem upper (t : Times p L A f) (i d : ℕ) (hi : i < p) (hd : d < L + 6) :
    f 0 ≤ f (d * p + i) ∧ f (d * p + i) ≤ f 0 + (p + d) * (p + 1) := by
  have s : f 0 ≤ f i ∧ f i ≤ f 0 + i * (p + 1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := ih (by omega)
      have hb := big t.pos L
      have h := t.step (i + 1) (by omega) (by omega)
      rw [parent, ite_eq_left hi, Nat.add_sub_cancel] at h
      rw [Nat.succ_mul]
      omega
  have w := t.walk i 0 d hi (by omega) hd
  simp only [zero_mul, zero_add, Nat.sub_zero] at w
  have := Nat.mul_le_mul_right (p + 1) hi.le
  rw [Nat.add_mul]
  omega

private theorem bud (t : Times p L A f) (x : ℕ) (hx : x < L) :
    f (level x * p + A x) < f (base p L + x) ∧
    f (base p L + x) ≤ f (level x * p + A x) + (p + 1) := by
  have := big t.pos L
  have h := t.step (base p L + x) (by omega) (by omega)
  rw [leaf t.pos] at h
  exact h

-- If one path were too early, its extra vertices would not fit alongside
-- the initial rows and all their leaves in the available time interval.
private theorem lower (t : Times p L A f) (i d : ℕ) (hi : i < p) (hd : d ≤ L) :
    f 0 + (p + d) * (p + 1) ≤ f (d * p + i) + bound p := by
  have hu := t.upper i d hi (by omega)
  by_cases h : d ≤ reserve p
  · have := Nat.mul_le_mul_right (p + 1) (Nat.add_le_add_left h p)
    unfold bound
    omega
  let r := d - reserve p
  have dr : d = r + reserve p := by unfold r; omega
  let T := (p + r + 5) * (p + 1)
  suffices f 0 + T < f (d * p + i) by
    have eq : (p + d) * (p + 1) = r * (p + 1) + bound p := by
      rw [dr]; unfold bound; ring
    have := Nat.mul_le_mul_right (p + 1) (show r ≤ p + r + 5 by omega)
    unfold T at *
    omega
  by_contra! he
  let S := Finset.range (r * p)
  let U := (Finset.range r).image (base p L + ·)
  let V := (Finset.range (reserve p)).image fun j => (r + j) * p + i
  have s (x) (hx : x ∈ S) : x < r * p := mem_range.mp hx
  have rb : r * p ≤ base p L := Nat.mul_le_mul_right _ (by omega : r ≤ L + 6)
  have u (x) (hx : x ∈ U) : ∃ j < r, base p L + j = x := by
    simpa [U] using hx
  have v (x) (hx : x ∈ V) : ∃ j < reserve p, (r + j) * p + i = x := by
    simpa [V] using hx
  have vb (x) (hx : x ∈ V) : r * p ≤ x ∧ x < base p L := by
    obtain ⟨j, hj, rfl⟩ := v _ hx
    exact ⟨(Nat.mul_le_mul_right p (by omega : r ≤ r + j)).trans (Nat.le_add_right _ _),
      row_lt hi (by omega)⟩
  have su : Disjoint S U := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨j, _, rfl⟩ := u _ hy
    have := s _ hx
    omega
  have suv : Disjoint (S ∪ U) V := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have := vb _ hy
    rcases mem_union.mp hx with hx | hx
    · have := s _ hx
      omega
    · obtain ⟨j, _, rfl⟩ := u _ hx
      omega
  have room (x) (hx : x ∈ S ∪ U ∪ V) :
      x < base p L + L ∧ f 0 ≤ f x ∧ f x ≤ f 0 + T := by
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · have hxr := s _ hx
        obtain ⟨e, j, hj, rfl⟩ := split_row (x := x) t.pos
        have er : e < r := by
          by_contra! hn
          have := Nat.mul_le_mul_right p hn
          omega
        have := t.upper j e hj (by omega)
        have := Nat.mul_le_mul_right (p + 1) (by omega : p + e ≤ p + r + 5)
        unfold T
        omega
      · obtain ⟨j, hj, rfl⟩ := u _ hx
        have := t.bud j (by omega)
        have := t.upper _ (level j) (t.cols j (by omega)) (by unfold level; omega)
        have hm := Nat.mul_le_mul_right (p + 1)
          (show p + level j + 1 ≤ p + r + 5 by unfold level; omega)
        rw [Nat.succ_mul] at hm
        unfold T
        omega
    · have := vb _ hx
      obtain ⟨j, hj, rfl⟩ := v _ hx
      have := t.upper i (r + j) hi (by omega)
      have := t.walk i (r + j) d hi (by omega) (by omega)
      omega
  have hc : (S ∪ U ∪ V).card ≤ (Finset.range (T + 1)).card := by
    apply card_le_card_of_injOn (fun x => f x - f 0)
    · intro x hx
      have := room _ hx
      exact mem_range.mpr (by dsimp; omega)
    · intro x hx y hy e
      obtain ⟨h₁, h₂, _⟩ := room x hx
      obtain ⟨h₃, h₄, _⟩ := room y hy
      exact t.inj _ h₁ _ h₃ (by dsimp at e; omega)
  rw [card_union_of_disjoint suv, card_union_of_disjoint su, card_range (T + 1)] at hc
  have cu : U.card = r := by
    unfold U
    rw [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h), card_range]
  have cv : V.card = reserve p := by
    unfold V
    rw [card_image_of_injective, card_range]
    intro x y e
    exact Nat.add_left_cancel (row_eq hi hi e).1
  rw [cu, cv, show S.card = r * p from card_range _] at hc
  have eq : r * p + r + reserve p = T + 2 * (p + 1) := by unfold T reserve; ring
  omega

-- Each path accumulates one unit of loss for every unit by which a step falls
-- short of p + 1. The total shortfall is nondecreasing and at most p * bound p,
-- so among p * bound p + 1 blocks one has no shortfall on any step.
private def loss (p : ℕ) (f : ℕ → ℕ) (d i : ℕ) :=
  f 0 + (p + d) * (p + 1) - f (d * p + i)

private theorem stable (t : Times p L A f) (w : ℕ)
    (hl : (p * bound p + 1) * w ≤ L) :
    ∃ j < p * bound p + 1, ∀ i < p, ∀ r ≤ w,
      f ((j * w + r) * p + i) = f (j * w * p + i) + r * (p + 1) := by
  let S := fun j => ∑ i ∈ Finset.range p, loss p f (j * w) i
  have lim (j) (hj : j ≤ p * bound p + 1) : j * w ≤ L :=
    (Nat.mul_le_mul_right w hj).trans hl
  have mono (i a b : ℕ) (hi : i < p) (hab : a ≤ b) (hb : b ≤ L) :
      loss p f a i ≤ loss p f b i := by
    have := t.walk i a b hi hab (by omega)
    have he : (p + b) * (p + 1) = (p + a) * (p + 1) + (b - a) * (p + 1) := by
      rw [← Nat.add_mul, show p + a + (b - a) = p + b by omega]
    unfold loss
    omega
  have ex : ∃ j < p * bound p + 1, S (j + 1) ≤ S j := by
    by_contra! h
    have high (j) (hj : j ≤ p * bound p + 1) : j ≤ S j := by
      induction j with
      | zero => omega
      | succ j ih => exact (ih (by omega)).trans_lt (h j hj)
    have low : S (p * bound p + 1) ≤ ∑ _i ∈ Finset.range p, bound p := by
      apply sum_le_sum
      intro i hi
      have := t.lower i _ (mem_range.mp hi) hl
      unfold loss
      omega
    simp only [sum_const, card_range, smul_eq_mul] at low
    have := high _ le_rfl
    omega
  obtain ⟨j, hj, h⟩ := ex
  have end_le := lim (j + 1) hj
  rw [Nat.succ_mul] at end_le
  refine ⟨j, hj, fun i hi r hr => ?_⟩
  have eq : loss p f (j * w + r) i ≤ loss p f (j * w) i := by
    by_contra! he
    apply (not_lt_of_ge h)
    unfold S
    rw [Nat.succ_mul]
    exact sum_lt_sum (fun k hk => mono k _ _ (mem_range.mp hk) (by omega) end_le)
      ⟨i, mem_range.mpr hi, he.trans_le (mono i _ _ hi (by omega) end_le)⟩
  have := t.upper i (j * w) hi (by omega)
  have := t.walk i (j * w) (j * w + r) hi (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at this
  unfold loss at eq
  rw [← Nat.add_assoc, Nat.add_mul (p + j * w)] at eq
  omega

-- Shift the origin of a period to the unique unused position. The first
-- occurrence of path i after that origin has depth d + h i.
private def margin (p : ℕ) := bound p + 2

private theorem align (t : Times p L A f) (d : ℕ) (hd : d ≤ L) :
    ∃ (T : ℕ) (h : ℕ → ℕ), ∀ i < p, h i ≤ margin p ∧
      T < f (d * p + i) + h i * (p + 1) ∧
      f (d * p + i) + h i * (p + 1) < T + (p + 1) := by
  let U := f 0 + (p + d) * (p + 1)
  let a := fun i => U - f (d * p + i)
  let R := (Finset.range p).image fun i => a i % (p + 1)
  have ex : ∃ m ∈ Finset.range (p + 1), m ∉ R := by
    by_contra! h
    have le := (card_le_card (show Finset.range (p + 1) ⊆ R from fun _ hx => h _ hx)).trans
      (card_image_le (s := Finset.range p))
    simp at le
  obtain ⟨m, hm, hR⟩ := ex
  refine ⟨U + (p + 1) - m,
    fun i => a i / (p + 1) + if a i % (p + 1) < m then 1 else 2, ?_⟩
  intro i hi
  have ne : a i % (p + 1) ≠ m := fun e => hR (mem_image.mpr ⟨i, mem_range.mpr hi, e⟩)
  have hu : f (d * p + i) ≤ U := (t.upper i d hi (by omega)).2
  have hl : U ≤ f (d * p + i) + bound p := t.lower i d hi hd
  have e : a i = U - f (d * p + i) := rfl
  have := Nat.div_add_mod' (a i) (p + 1)
  have := Nat.div_le_self (a i) (p + 1)
  have := Nat.mod_lt (a i) (by omega : 0 < p + 1)
  have := mem_range.mp hm
  unfold margin
  dsimp only
  rw [Nat.add_mul]
  split <;> omega

-- The p paths occupy every position strictly between two successive period
-- boundaries. A leaf must therefore land on the boundary after its parent.
private theorem force (t : Times p L A f) (d w : ℕ) (hd : d + w ≤ L)
    (steady : ∀ i < p, ∀ r ≤ w,
      f ((d + r) * p + i) = f (d * p + i) + r * (p + 1)) :
    ∃ (T : ℕ) (h : ℕ → ℕ), (∀ i < p, h i ≤ margin p) ∧
      ∀ x < L, ∀ r, level x = d + (h (A x) + r) → margin p + r + 1 ≤ w →
        f (base p L + x) = T + (r + 1) * (p + 1) := by
  obtain ⟨T, h, hh⟩ := t.align d (by omega)
  let v := fun r i => (d + (h i + r)) * p + i
  let start := fun r => T + r * (p + 1)
  have interval (r i : ℕ) (hr : margin p + r ≤ w) (hi : i < p) :
      v r i < base p L ∧ start r < f (v r i) ∧ f (v r i) < start r + (p + 1) := by
    obtain ⟨h₁, h₂, h₃⟩ := hh i hi
    refine ⟨row_lt hi (by omega), ?_⟩
    unfold v start
    rw [steady i hi _ (by omega), Nat.add_mul]
    omega
  have full (r x : ℕ) (hr : margin p + r ≤ w) (hx : x < L)
      (lo : start r < f (base p L + x)) (up : f (base p L + x) < start r + (p + 1)) :
      False := by
    let g := fun i => f (v r i) - (start r + 1)
    have cover : (Finset.range p).image g = Finset.range p := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
        have := interval r i hr (mem_range.mp hi)
        unfold g
        exact mem_range.mpr (by omega)
      · rw [card_image_of_injOn]
        intro i hi j hj he
        obtain ⟨bi, li, _⟩ := interval r i hr (mem_range.mp hi)
        obtain ⟨bj, lj, _⟩ := interval r j hr (mem_range.mp hj)
        have e := t.inj (v r i) (by omega) (v r j) (by omega) (by unfold g at he; omega)
        exact (row_eq (mem_range.mp hi) (mem_range.mp hj) e).2
    have mem : f (base p L + x) - (start r + 1) ∈ (Finset.range p).image g :=
      by rw [cover]; exact mem_range.mpr (by omega)
    obtain ⟨i, hi, he⟩ := mem_image.mp mem
    obtain ⟨bi, li, _⟩ := interval r i hr (mem_range.mp hi)
    have := t.inj (v r i) (by omega) (base p L + x) (by omega) (by unfold g at he; omega)
    omega
  refine ⟨T, h, fun i hi => (hh i hi).1, fun x hx r e hr => ?_⟩
  have hit := t.bud x hx
  rw [e] at hit
  change f (v r (A x)) < _ ∧ _ ≤ f (v r (A x)) + _ at hit
  have := interval r (A x) (by omega) (t.cols x hx)
  have left := full r x (by omega) hx (by omega)
  have right := full (r + 1) x (by omega) hx
  unfold start at *
  rw [Nat.succ_mul] at right ⊢
  apply le_antisymm
  · by_contra! hlt
    exact right hlt (by omega)
  · simpa only [add_assoc] using le_of_not_gt left

end Times

open Times Cslib.Complexity.Karp

private abbrev Edges := List (ℕ × ℕ)

-- A block tests all m edges. Each edge gets consecutive triples of leaves,
-- one triple every three rows. Extra repetitions absorb the path offsets.
private def reps (p : ℕ) := 3 * margin p + 10

private def width (p m : ℕ) := 3 * (m * reps p)

private def size (p m : ℕ) := (p * bound p + 1) * width p m

private def index (p m x : ℕ) := x / 3 / reps p % m

private def pick (e : ℕ × ℕ) (k b : ℕ) :=
  if b = 0 then e.1 else if b = 1 then e.2 else k

private def column (p n : ℕ) (es : Edges) (x : ℕ) :=
  let j := index p es.length x
  pick (es.getD j (0, 0)) (n + j) (x % 3)

private theorem index_lt {m x : ℕ} (hx : x < size p m) : index p m x < m := by
  apply Nat.mod_lt
  by_contra! h
  simp [size, width, Nat.eq_zero_of_le_zero h] at hx

private theorem edge_at {es : Edges} {j : ℕ} (hj : j < es.length) :
    es.getD j (0, 0) ∈ es := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem _

private theorem column_lt {es : Edges} {n : ℕ}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ x < size p es.length, column p n es x < n + es.length + 1 := by
  intro x hx
  have hj := index_lt hx
  have := hb _ (edge_at hj)
  simp only [column, pick]
  split_ifs <;> omega

private def third (a b : ℕ) := 3 - (a + b)

private theorem rainbow {es : Edges} {n : ℕ} (p : ℕ)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (c : ℕ → Fin 3) (hc : ColProper c es) :
    ∃ g : ℕ → ℕ, (∀ i, g i < 3) ∧
      ∀ x < size p es.length, ∀ y < size p es.length, x / 3 = y / 3 →
        g (column p n es x) = g (column p n es y) → x = y := by
  let more := fun j =>
    let e := es.getD j (0, 0)
    third (c e.1) (c e.2) % 3
  let g := fun i => if i < n then (c i).val else more (i - n)
  refine ⟨g, fun i => ?_, fun x hx y _ he eq => ?_⟩
  · unfold g
    split
    · exact (c i).isLt
    · exact Nat.mod_lt _ (by decide)
  · let j := index p es.length x
    let e := es.getD j (0, 0)
    have hy : index p es.length y = j := by unfold j index; rw [he]
    have hm : e ∈ es := edge_at (index_lt hx)
    obtain ⟨ha, hb'⟩ := hb _ hm
    have hne : (c e.1).val ≠ (c e.2).val := fun h => hc e hm (Fin.ext h)
    have ga : g e.1 = (c e.1).val := ite_eq_left ha
    have gb : g e.2 = (c e.2).val := ite_eq_left hb'
    have gz : g (n + j) = (3 - ((c e.1).val + (c e.2).val)) % 3 := by
      simp [g, more, third, e]
    simp only [column, hy] at eq
    change g (pick e (n + j) (x % 3)) = g (pick e (n + j) (y % 3)) at eq
    unfold pick at eq
    split_ifs at eq <;> simp only [ga, gb, gz] at eq <;> omega

private theorem timing (hp : 0 < p) (ha : ∀ x < L, A x < p)
    (feas : DirectedBandwidthFeasible (net p L A)) : ∃ f, Times p L A f := by
  obtain ⟨l, perm, h⟩ := feas
  change l.Perm (List.range (base p L + L)) at perm
  refine ⟨fun x => l.idxOf x, hp, ha, ?_, ?_⟩
  · intro x hx y hy e
    have get (z) (hz : z < base p L + L) : l[l.idxOf z]? = some z := by
      have hm := perm.mem_iff.mpr (List.mem_range.mpr hz)
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm), List.getElem_idxOf]
    exact Option.some.inj ((get x hx).symm.trans ((congrArg (l[·]?) e).trans (get y hy)))
  · intro v hv hn
    have e := h (parent p L A v, v) (arc.mpr ⟨hv, hn, rfl⟩)
    exact ⟨e.1, (Nat.sub_le_iff_le_add.mp e.2).trans (Nat.add_comm _ _).le⟩

-- For offset i, choose repetition margin p + i / 3. Advancing the test
-- by three rows per repetition cancels the quotient part of the offset.
private theorem locate {m j k i b : ℕ} (hj : j < m) (hk : k < p * bound p + 1)
    (hi : i ≤ margin p) (hb : b < 3) :
    ∃ x < size p m, index p m x = j ∧ x % 3 = b ∧
      level x = k * width p m + (i + (3 * (j * reps p + margin p) + 4 - i % 3)) := by
  let z := (k * m + j) * reps p + (margin p + i / 3)
  let x := 3 * z + b
  have hx : x / 3 = z := by unfold x; omega
  have div : z / reps p = k * m + j := by
    have hpos : 0 < reps p := by unfold reps; omega
    exact (row_eq (Nat.mod_lt z hpos)
      (show margin p + i / 3 < reps p by unfold reps; omega) (Nat.div_add_mod' z _)).1
  have eq : 3 * z = k * width p m + 3 * (j * reps p + margin p) + 3 * (i / 3) := by
    unfold z width
    ring
  have lim := Nat.mul_le_mul_right (width p m) hk
  rw [Nat.succ_mul] at lim
  have le := Nat.mul_le_mul_right (reps p) hj
  rw [Nat.succ_mul] at le
  refine ⟨x, ?_, ?_, by unfold x; omega, ?_⟩
  · unfold x size
    unfold width at *
    have : reps p = 3 * margin p + 10 := rfl
    omega
  · rw [index, hx, div]
    exact (row_eq (Nat.mod_lt (k * m + j) (by omega : 0 < m)) hj
      (Nat.div_add_mod' _ _)).2
  · rw [level, hx]
    omega

-- Equal residues at the ends of an edge would assign the same time to
-- two leaves whose indices are distinct modulo three.
private theorem readColors {n : ℕ} {es : Edges} {f : ℕ → ℕ}
    (t : Times p (size p es.length) (column p n es) f) :
    ∃ c, ColProper c es := by
  let w := width p es.length
  obtain ⟨k, hk, hs⟩ := t.stable w le_rfl
  have end_le : k * w + w ≤ size p es.length := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right w hk
  obtain ⟨T, h, hh, hit⟩ := t.force _ _ end_le hs
  refine ⟨fun i => ⟨h i % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
  intro e he bad
  have same : h e.1 % 3 = h e.2 % 3 := congrArg Fin.val bad
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  let e := es[j]
  have eg : es.getD j (0, 0) = e := by
    simp [List.getD_eq_getElem?_getD, hj, e]
  have test (b : ℕ) (hb : b < 2) :
      ∃ x < size p es.length, x % 3 = b ∧
        f (base p (size p es.length) + x) =
          T + (3 * (j * reps p + margin p) + 4 - h e.1 % 3 + 1) * (p + 1) := by
    let u := pick e (n + j) b
    have col (x) (hj' : index p es.length x = j) (hx : x % 3 = b) :
        column p n es x = u := by simp only [column, hj', eg, hx, u]
    obtain ⟨y, hy, hj', hb', _⟩ := locate hj hk (Nat.zero_le (margin p)) (by omega : b < 3)
    have hu := t.cols y hy
    rw [col y hj' hb'] at hu
    obtain ⟨x, hx, he, hmod, hl⟩ := locate hj hk (hh u hu) (by omega : b < 3)
    refine ⟨x, hx, hmod, hit x hx _ ?_ ?_⟩
    · rw [col x he hmod]
      have eq : h u % 3 = h e.1 % 3 := by
        unfold u pick
        split_ifs
        · rfl
        · exact same.symm
        · omega
      rw [eq] at hl
      exact hl
    · have le := Nat.mul_le_mul_right (reps p) hj
      rw [Nat.succ_mul] at le
      unfold w width
      have : reps p = 3 * margin p + 10 := rfl
      omega
  obtain ⟨x, hx, mx, fx⟩ := test 0 (by decide)
  obtain ⟨y, hy, my, fy⟩ := test 1 (by decide)
  have := t.inj _ (Nat.add_lt_add_left hx _) _ (Nat.add_lt_add_left hy _) (fx.trans fy.symm)
  omega

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

-- The first component retains the unary graph encoding. Its length bounds
-- the original vertex count as well as the number of edges before conversion.
private abbrev Input := List Bool × Edges

private def fresh (a : Input) := 4 * a.1.length
private def paths (a : Input) := 6 * (fresh a + a.2.length + 1)
private def rows (a : Input) := size (paths a) a.2.length
private def vertices (a : Input) := base (paths a) (rows a) + rows a
private def output (a : Input) :=
  net (paths a) (rows a) (column (paths a) (fresh a) a.2)

private theorem correct (a : Input) (hb : ∀ e ∈ a.2, e.1 < fresh a ∧ e.2 < fresh a) :
    directedBandwidthRootedTreesDec (bitEncode (output a)) = true ↔ ∃ c, ColProper c a.2 := by
  simp only [directedBandwidthRootedTreesDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hp : 0 < paths a := by unfold paths; omega
  have ha := column_lt (p := paths a) hb
  have ap : ∀ x < rows a, column (paths a) (fresh a) a.2 x < paths a := by
    intro x hx
    have := ha x hx
    unfold paths at *
    omega
  constructor
  · rintro ⟨_, feas⟩
    obtain ⟨f, t⟩ := timing hp ap feas
    exact readColors t
  · rintro ⟨c, hc⟩
    obtain ⟨g, hg, good⟩ := rainbow (paths a) hb c hc
    exact ⟨form hp ap (fun x hx y hy h e => good x hx y hy h (congrArg g e)),
      layout (by omega) (le_refl _) ha g hg good⟩

open FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open MetaMathlibExt.ComplexityTheory

private theorem lookup : PolyRaw (fun a : Edges × ℕ => a.1.getD a.2 (0, 0)) := by
  obtain ⟨F, hF, spec⟩ := PolyRaw.append
    (PolyRaw.dropTakeOne (β := ℕ × ℕ)) (PolyRaw.const [(0, 0)])
  refine ⟨_, hF.comp polyFirstFrame, ?_⟩
  rintro ⟨es, i⟩
  simp only [Function.comp_apply, spec]
  by_cases h : i < es.length
  · rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem _ _ h]
    change firstFrame (bitEncode (es[i] :: [(0, 0)])) = _
    rw [PolyRaw.encode_cons, firstFrame_delimit]
  · rw [List.drop_eq_nil_of_le (by omega)]
    simp [PolyRaw.encode_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega :
      es.length ≤ i)]

variable {α : Type} [MetaMathlibExt.BitstringEncoding α] {u v : α → ℕ}

private theorem rawMod (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun a => u a % v a) := by
  refine (hu.natSub (hv.natMul (hu.natDiv hv))).congr fun a => ?_
  exact Nat.mod_eq_sub_mul_div.symm

private theorem branch {b c : α → ℕ} (hu : PolyRaw u) (hv : PolyRaw v)
    (hb : PolyRaw b) (hc : PolyRaw c) :
    PolyRaw (fun a => if u a < v a then b a else c a) :=
  (((hu.pair hv).comp PolyRaw.natLt).ite hb hc).congr fun _ => by simp

private theorem rawPick {b k : α → ℕ} {e : α → ℕ × ℕ} (he : PolyRaw e)
    (hk : PolyRaw k) (hb : PolyRaw b) :
    PolyRaw (fun a => pick (e a) (k a) (b a)) := by
  have test (i : ℕ) := (hb.pair (PolyRaw.const i)).comp PolyRaw.natEq
  exact ((test 0).ite (he.comp PolyRaw.fst) ((test 1).ite (he.comp PolyRaw.snd) hk)).congr
    fun _ => by simp [pick]

private theorem rawBound (hu : PolyRaw u) : PolyRaw (fun a => bound (u a)) :=
  (hu.natAdd ((hu.natAdd (.const 7)).natMul (hu.natAdd (.const 1)))).natMul
    (hu.natAdd (.const 1))

private theorem rawReps (hu : PolyRaw u) : PolyRaw (fun a => reps (u a)) :=
  ((PolyRaw.const 3).natMul ((rawBound hu).natAdd (.const 2))).natAdd (.const 10)

private theorem rawFresh : PolyRaw fresh :=
  (PolyRaw.const 4).natMul (PolyRaw.fst.comp PolyRaw.length)

private theorem rawPaths : PolyRaw paths :=
  (PolyRaw.const 6).natMul
    ((rawFresh.natAdd (PolyRaw.snd.comp PolyRaw.length)).natAdd (.const 1))

private theorem rawRows : PolyRaw rows :=
  ((rawPaths.natMul (rawBound rawPaths)).natAdd (.const 1)).natMul
    ((PolyRaw.const 3).natMul ((PolyRaw.snd.comp PolyRaw.length).natMul (rawReps rawPaths)))

private theorem rawBase : PolyRaw (fun a => base (paths a) (rows a)) :=
  (rawRows.natAdd (.const 6)).natMul rawPaths

private theorem rawColumn {x : Input × ℕ → ℕ} (hx : PolyRaw x) :
    PolyRaw (fun a => column (paths a.1) (fresh a.1) a.1.2 (x a)) := by
  have es : PolyRaw (fun a : Input × ℕ => a.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have j := rawMod ((hx.natDiv (.const 3)).natDiv (rawReps (PolyRaw.fst.comp rawPaths)))
    (es.comp PolyRaw.length)
  exact rawPick ((es.pair j).comp lookup) ((PolyRaw.fst.comp rawFresh).natAdd j)
    (rawMod hx (.const 3))

private theorem rawParent : PolyRaw (fun a : Input × ℕ =>
    parent (paths a.1) (rows a.1) (column (paths a.1) (fresh a.1) a.1.2) (a.2 + 1)) := by
  have hp : PolyRaw (fun a : Input × ℕ => paths a.1) := PolyRaw.fst.comp rawPaths
  have hb : PolyRaw (fun a : Input × ℕ => base (paths a.1) (rows a.1)) :=
    PolyRaw.fst.comp rawBase
  have hv : PolyRaw (fun a : Input × ℕ => a.2 + 1) := PolyRaw.snd.comp PolyRaw.succ
  have hx := hv.natSub hb
  have hl := ((PolyRaw.const 3).natMul (hx.natDiv (.const 3))).natAdd (.const 4)
  exact branch hv hp (hv.natSub (.const 1))
    (branch hv hb (hv.natSub hp) ((hl.natMul hp).natAdd (rawColumn hx)))

open Polynomial (X C)

-- Replace both list lengths in the vertex count by the full input length.
-- This bounds the range used to enumerate all nonroot vertices.
private noncomputable def vertexBound : Polynomial ℕ :=
  let P := C 6 * (C 4 * X + X + 1)
  let B := (P + (P + C 7) * (P + 1)) * (P + 1)
  let R := C 3 * (B + C 2) + C 10
  let D := (P * B + 1) * (C 3 * (X * R))
  (D + C 6) * P + D

private theorem vertices_le (a : Input) :
    vertices a - 1 ≤ vertexBound.eval (bitEncode a).length := by
  have pair_len : (bitEncode a).length =
      2 * (bitEncode a.1).length + 1 + (bitEncode a.2).length := by
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  have := PolyRaw.length_le_encode_list a.1
  have := PolyRaw.length_le_encode_list a.2
  have h₁ : a.1.length ≤ (bitEncode a).length := by omega
  have h₂ : a.2.length ≤ (bitEncode a).length := by omega
  apply (Nat.sub_le _ 1).trans
  simp only [vertices, base, rows, paths, fresh, size, width, reps, margin, bound, reserve,
    vertexBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one, Polynomial.eval_X]
  gcongr

private theorem rawOutput : PolyRaw output := by
  have hn : PolyRaw vertices := rawBase.natAdd rawRows
  have hr := (hn.natSub (.const 1)).range vertexBound vertices_le
  have arcs := hr.listMap (f := fun a i =>
    (parent (paths a) (rows a) (column (paths a) (fresh a) a.2) (i + 1), i + 1))
    (rawParent.pair (PolyRaw.snd.comp PolyRaw.succ))
  exact hn.pair (arcs.pair (rawPaths.natAdd (.const 1)))

open GraphColoring.Hardness GraphColoring.Transducer

private def prepare (x : List Bool) :=
  delimit (bitEncode x) ++ firstFrame (afterFrame (convF x))

private theorem polyPrepare : IsPolyTime prepare :=
  polyPack polyEncode ((isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame)

private theorem edgeCount (es : Edges) : es.length ≤ (edgeBits es).length := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    unfold edgeBits at *
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem transfer {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) =
      directedBandwidthRootedTreesDec (bitEncode (output (encodeE n es, gad n es))) := by
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have h := (gad_good n es n le_rfl hb').2
  have hg : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(h e he).2.1, (h e he).2.2.1, (h e he).2.2.2.1⟩
  have lim : n + 3 * es.length ≤ fresh (encodeE n es, gad n es) := by
    have := edgeCount es
    simp only [fresh, encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right hb', ← colorable_target_iff hb,
    correct _ (fun e he => ⟨(hg e he).1.trans_le lim, (hg e he).2.1.trans_le lim⟩)]
  exact colorable_iff_exists_colProper hg

/-- **SAT reduces to DIRECTED BANDWIDTH for rooted directed trees with maximum in-degree 1 and
maximum out-degree at most 2.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Garey, Graham, Johnson and Knuth (1978), Section 9, Theorem,
which states it for the reversed orientation (oriented trees: out-degree at most 1, no vertex of
in-degree greater than 2); reversing every arc and replacing $f$ by $|V| + 1 - f$, for a numbering
$f$ of the vertex set $V$, gives the stated form. -/
public theorem satDec_polyManyOneRed_directedBandwidthRootedTrees :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec directedBandwidthRootedTreesDec
    := by
  obtain ⟨F, hF, spec⟩ := rawOutput
  refine ⟨F ∘ prepare ∘ reduceCol, (isPolyTime_reduceCol.comp polyPrepare).comp hF,
    fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  have prep : prepare (encodeE n es) = bitEncode (encodeE n es, gad n es) := by
    rw [prepare, convF_encodeE, target, PolyRaw.encode_pair, afterFrame_delimit,
      PolyRaw.encode_pair, firstFrame_delimit, PolyRaw.encode_pair]
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, he, prep, spec]
  exact transfer hb

end MetaMathlibExt.Complexity.NPComplete.DirectedBandwidthRootedTrees
