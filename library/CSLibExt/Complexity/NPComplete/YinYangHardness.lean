/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.YinYangDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.ExactHittingSetSatDecPolyManyOneRedExactHittingSet
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.Dedup
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# SAT reduces to YIN-YANG

Start with exact hitting set. One fixed tile per incidence crosses a column signal with a
one-bit row counter. Three parity tests implement the crossover. A further test adds the
selected incidence to the counter, rejecting overflow. The ends of each row force the counter
to go from zero to one. The reduction enumerates only the elements that occur in the input.

Each tile consists of small black trees and switches. Turning a switch on joins its ports;
turning it off separates them. The logical tests are trees that must each attach exactly once
to the row of switches. The proof contracts the local trees by transferring Boolean edge
differences. Finite checks of the drawings use kernel reduction.

To see why a tree is the relevant condition, impose a white frame and count descents to a
cell of the same color closer to the root of that color. Each descent
from an interior cell contributes to two squares. A nonconstant square has at most two
monochromatic edges, and the edges along the white frame already use one unit each. The two
bounds agree, leaving no room for a checkerboard or a second descent from a black cell.
Conversely, peeling black leaves shows that a black tree without a checkerboard has a
connected white complement.

For the underlying result: E. D. Demaine, J. Lynch, M. Rudoy and Y. Uno, *Yin-Yang puzzles
are NP-complete*, CCCG 2021, arXiv:2106.15585 (not read; unverified). The construction here
is independent of that source.
-/

namespace MetaMathlibExt.Complexity.NPComplete.YinYang

open Finset

private abbrev Site := ℕ × ℕ

private def Inner (h w : ℕ) (p : Site) : Prop :=
  0 < p.1 ∧ p.1 ≤ h ∧ 0 < p.2 ∧ p.2 ≤ w

private instance instDecidableInner (h w : ℕ) (p : Site) : Decidable (Inner h w p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private def total (h w : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  ∑ i ∈ range h, ∑ j ∈ range w, f i j

private theorem total_add (h w : ℕ) (f g : ℕ → ℕ → ℕ) :
    total h w (fun i j => f i j + g i j) = total h w f + total h w g := by
  simp only [total, sum_add_distrib]

private theorem total_le {h w : ℕ} {f g : ℕ → ℕ → ℕ}
    (hf : ∀ i < h, ∀ j < w, f i j ≤ g i j) : total h w f ≤ total h w g :=
  sum_le_sum fun i hi => sum_le_sum fun j hj => hf i (mem_range.mp hi) j (mem_range.mp hj)

private theorem total_tight {h w : ℕ} {f g : ℕ → ℕ → ℕ}
    (hf : ∀ i < h, ∀ j < w, f i j ≤ g i j) (he : total h w f = total h w g) :
    ∀ i < h, ∀ j < w, f i j = g i j := by
  have hr := (sum_eq_sum_iff_of_le (s := range h)
    (f := fun i => ∑ j ∈ range w, f i j) (g := fun i => ∑ j ∈ range w, g i j)
    (fun i hi => sum_le_sum fun j hj => hf i (mem_range.mp hi) j (mem_range.mp hj))).mp he
  intro i hi j hj
  exact (sum_eq_sum_iff_of_le (fun k hk => hf i hi k (mem_range.mp hk))).mp
    (hr i (mem_range.mpr hi)) j (mem_range.mpr hj)

-- At each corner of a square, count the two edges directed out of that corner.
private def corner (a : Site → Site → ℕ) (r c i j : ℕ) :=
  a (i + r, j + c) (i + (1 - r), j + c) + a (i + r, j + c) (i + r, j + (1 - c))

private def out (a : Site → Site → ℕ) (i j : ℕ) :=
  a (i + 1, j + 1) (i, j + 1) + a (i + 1, j + 1) (i + 2, j + 1) +
    a (i + 1, j + 1) (i + 1, j) + a (i + 1, j + 1) (i + 1, j + 2)

private def frame (h w i j : ℕ) :=
  (if i = 0 then 1 else 0) + (if i = h then 1 else 0) +
    (if j = 0 then 1 else 0) + (if j = w then 1 else 0)

private def load (h w : ℕ) (a : Site → Site → ℕ) (i j : ℕ) :=
  corner a 0 0 i j + corner a 1 0 i j + corner a 0 1 i j + corner a 1 1 i j + frame h w i j

private theorem frame_total (h w : ℕ) :
    total (h + 1) (w + 1) (frame h w) = 2 * (h + w + 2) := by
  unfold frame
  rw [total_add, total_add, total_add]
  simp only [total, sum_const, card_range, smul_eq_mul, ← mul_sum, sum_ite_eq', mem_range,
    Nat.zero_lt_succ, Nat.lt_succ_self, ↓reduceIte]
  ring

private theorem shift_corner {h w : ℕ} {a : Site → Site → ℕ}
    (ha : ∀ p q, ¬Inner h w p → a p q = 0) (r c : ℕ) (hr : r ≤ 1) (hc : c ≤ 1) :
    total (h + 1) (w + 1) (corner a r c) =
      total h w (fun i j => corner a r c (i + (1 - r)) (j + (1 - c))) := by
  have zero (i j) (hij : ¬Inner h w (i + r, j + c)) : corner a r c i j = 0 := by
    simp only [corner, ha _ _ hij, Nat.add_zero]
  unfold total
  have rows (i) : (∑ j ∈ range (w + 1), corner a r c i j) =
      ∑ j ∈ range w, corner a r c i (j + (1 - c)) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
    · rw [sum_range_succ', zero i 0 (by simp [Inner]), Nat.add_zero]
    · rw [sum_range_succ, zero i w (by simp [Inner]), Nat.add_zero]
      simp only [Nat.sub_self, Nat.add_zero]
  simp_rw [rows]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
  · rw [sum_range_succ', show (∑ j ∈ range w, corner a 0 c 0 (j + (1 - c))) = 0 from
      sum_eq_zero (fun j _ => zero _ _ (by simp [Inner])), Nat.add_zero]
  · rw [sum_range_succ, show (∑ j ∈ range w, corner a 1 c h (j + (1 - c))) = 0 from
      sum_eq_zero (fun j _ => zero _ _ (by simp [Inner])), Nat.add_zero]
    simp only [Nat.sub_self, Nat.add_zero]

private theorem load_total {h w : ℕ} {a : Site → Site → ℕ}
    (ha : ∀ p q, ¬Inner h w p → a p q = 0) :
    total (h + 1) (w + 1) (load h w a) = 2 * total h w (out a) + 2 * (h + w + 2) := by
  unfold load
  rw [total_add, total_add, total_add, total_add, frame_total,
    shift_corner ha 0 0 (by decide) (by decide), shift_corner ha 1 0 (by decide) (by decide),
    shift_corner ha 0 1 (by decide) (by decide), shift_corner ha 1 1 (by decide) (by decide)]
  simp only [total, corner, out, Nat.sub_zero, Nat.sub_self, Nat.add_zero, sum_add_distrib]
  ring

-- A descent is a step to a strictly lower level of the same color.
private def dropAt (h w : ℕ) (b : Site → Bool) (k : Site → ℕ) (p q : Site) : ℕ :=
  if Inner h w p ∧ b p = b q ∧ k q < k p then 1 else 0

private def Framed (h w : ℕ) (b : Site → Bool) := ∀ p, ¬Inner h w p → b p = false

private def same (x y : Bool) : ℕ := if x = y then 1 else 0

private theorem edge_bound {h w : ℕ} {b : Site → Bool} (hb : Framed h w b)
    (k : Site → ℕ) (p q : Site) (t n : ℕ)
    (hside : t = 0 ∨ t = n → ¬Inner h w p ∧ ¬Inner h w q) (hn : 0 < n) :
    dropAt h w b k p q + dropAt h w b k q p + (if t = 0 then 1 else 0) +
      (if t = n then 1 else 0) ≤ same (b p) (b q) := by
  by_cases he : t = 0 ∨ t = n
  · obtain ⟨hp, hq⟩ := hside he
    simp only [dropAt, hp, hq, false_and, ↓reduceIte, same, hb p hp, hb q hq]
    split_ifs <;> omega
  · simp only [not_or] at he
    simp only [dropAt, same, he.1, he.2, ↓reduceIte]
    split_ifs <;> first | omega | grind

private def MonoFree (h w : ℕ) (b : Site → Bool) :=
  ∀ i ≤ h, ∀ j ≤ w, ¬(b (i + 1, j) = b (i, j) ∧ b (i, j + 1) = b (i, j) ∧
    b (i + 1, j + 1) = b (i, j))

private def Regular (h w : ℕ) (b : Site → Bool) :=
  ∀ i ≤ h, ∀ j ≤ w, ¬(b (i + 1, j + 1) = b (i, j) ∧ b (i + 1, j) = b (i, j + 1))

private def sides (b : Site → Bool) (i j : ℕ) :=
  same (b (i, j)) (b (i, j + 1)) + same (b (i + 1, j)) (b (i + 1, j + 1)) +
    same (b (i, j)) (b (i + 1, j)) + same (b (i, j + 1)) (b (i + 1, j + 1))

private theorem load_le {h w : ℕ} {b : Site → Bool} (hb : Framed h w b)
    (k : Site → ℕ) (i : ℕ) (hi : i ≤ h) (j : ℕ) (hj : j ≤ w) :
    load h w (dropAt h w b k) i j ≤ sides b i j := by
  have h₁ := edge_bound hb k (i, j) (i, j + 1) i (h + 1)
    (by simp only [Inner]; omega) (by omega)
  have h₂ := edge_bound hb k (i + 1, j) (i + 1, j + 1) (i + 1) (h + 1)
    (by simp only [Inner]; omega) (by omega)
  have h₃ := edge_bound hb k (i, j) (i + 1, j) j (w + 1)
    (by simp only [Inner]; omega) (by omega)
  have h₄ := edge_bound hb k (i, j + 1) (i + 1, j + 1) (j + 1) (w + 1)
    (by simp only [Inner]; omega) (by omega)
  simp only [load, corner, sides, frame, Nat.sub_zero, Nat.sub_self, Nat.add_zero,
    Nat.succ.injEq, Nat.succ_ne_zero, ↓reduceIte, show i ≠ h + 1 by omega,
    show j ≠ w + 1 by omega] at h₁ h₂ h₃ h₄ ⊢
  omega

private theorem sides_bound {h w : ℕ} {b : Site → Bool} (hm : MonoFree h w b)
    (i : ℕ) (hi : i ≤ h) (j : ℕ) (hj : j ≤ w) : sides b i j ≤ 2 ∧
    (sides b i j = 2 → ¬(b (i + 1, j + 1) = b (i, j) ∧ b (i + 1, j) = b (i, j + 1))) := by
  specialize hm i hi j hj
  unfold sides
  revert hm
  generalize b (i, j) = a, b (i + 1, j) = d, b (i, j + 1) = r, b (i + 1, j + 1) = s
  cases a <;> cases d <;> cases r <;> cases s <;> decide

private def rootMark (root : Site) (i j : ℕ) : ℕ :=
  if i = root.1 - 1 then if j = root.2 - 1 then 1 else 0 else 0

-- A descent from every interior cell except the root exhausts the square bound.
private theorem tight {h w : ℕ} {b : Site → Bool} (hb : Framed h w b) (hm : MonoFree h w b)
    (k : Site → ℕ) (root : Site) (hr : Inner h w root)
    (hk : ∀ i < h, ∀ j < w, 1 ≤ out (dropAt h w b k) i j + rootMark root i j) :
    Regular h w b ∧ ∀ i < h, ∀ j < w, out (dropAt h w b k) i j ≤ 1 := by
  let a := dropAt h w b k
  have lo := total_le (f := fun _ _ => 1) (g := fun i j => out a i j + rootMark root i j) hk
  have up (i) (hi : i < h + 1) (j) (hj : j < w + 1) : load h w a i j ≤ 2 :=
    (load_le hb k i (Nat.le_of_lt_succ hi) j (Nat.le_of_lt_succ hj)).trans
      (sides_bound hm i (Nat.le_of_lt_succ hi) j (Nat.le_of_lt_succ hj)).1
  have hi := total_le (g := fun _ _ => 2) up
  have hz : ∀ p q, ¬Inner h w p → a p q = 0 := by
    intro p q hp
    simp [a, dropAt, hp]
  have mark : total h w (rootMark root) = 1 := by
    unfold Inner at hr
    have row (i : ℕ) : (∑ j ∈ range w, rootMark root i j) =
        if i = root.1 - 1 then 1 else 0 := by
      by_cases hi : i = root.1 - 1 <;> simp [rootMark, hi, show root.2 - 1 < w by omega]
    unfold total
    simp_rw [row]
    simp [show root.1 - 1 < h by omega]
  have count : total h w (fun _ _ => 1) = h * w := by simp [total]
  have limit : total (h + 1) (w + 1) (fun _ _ => 2) = 2 * (h * w + h + w + 1) := by
    simp [total]
    ring
  have lowEq : total h w (fun _ _ => 1) = total h w (fun i j => out a i j + rootMark root i j) :=
    by rw [count, total_add, mark] at lo ⊢; rw [load_total hz, limit] at hi; omega
  have highEq : total (h + 1) (w + 1) (load h w a) = total (h + 1) (w + 1) (fun _ _ => 2) := by
    rw [count, total_add, mark] at lowEq
    rw [load_total hz, limit]
    omega
  constructor
  · intro i hi j hj
    have eq := total_tight up highEq i (by omega) j (by omega)
    have hun := load_le hb k i hi j hj
    change load h w a i j ≤ _ at hun
    exact (sides_bound hm i hi j hj).2 (le_antisymm (sides_bound hm i hi j hj).1 (eq ▸ hun))
  · intro i hi j hj
    have eq := total_tight (f := fun _ _ => 1) (g := fun i j => out a i j + rootMark root i j)
      hk lowEq i hi j hj
    exact (Nat.le_add_right _ _).trans eq.ge

private def Near (p q : Site) : Prop :=
  ((p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2) ∨
    ((p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) ∧ p.1 = q.1)

private theorem near_iff {i j : ℕ} {q : Site} : Near (i + 1, j + 1) q ↔
    q = (i, j + 1) ∨ q = (i + 2, j + 1) ∨ q = (i + 1, j) ∨ q = (i + 1, j + 2) := by
  simp only [Near, Prod.ext_iff]
  omega

private abbrev Board (h w : ℕ) := Fin (h + 2) × Fin (w + 2)

private def pos {h w : ℕ} (u : Board h w) : Site := (u.1, u.2)

private abbrev Region (h w : ℕ) (b : Site → Bool) (t : Bool) :=
  {u : Board h w | b (pos u) = t}

private abbrev network (h w : ℕ) (b : Site → Bool) (t : Bool) :=
  (SimpleGraph.pathGraph (h + 2) □ SimpleGraph.pathGraph (w + 2)).induce (Region h w b t)

private theorem pos_injective (h w : ℕ) : Function.Injective (@pos h w) := by
  intro p q he
  exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))

private theorem near_pos {h w : ℕ} {b : Site → Bool} {t : Bool} {u v : Region h w b t} :
    (network h w b t).Adj u v ↔ Near (pos u.val) (pos v.val) := by
  simp only [network, SimpleGraph.induce_adj, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj,
    Near, pos, Fin.ext_iff]

private theorem levels {h w : ℕ} {b : Site → Bool}
    (conn : ∀ t, (network h w b t).Connected) (s : ∀ t, Region h w b t) :
    ∃ d : Site → ℕ, ∀ t (u : Region h w b t), u ≠ s t →
      ∃ q, Near (pos u.val) q ∧ b q = t ∧ d q < d (pos u.val) := by
  let key (t : Bool) : Region h w b t → Site := fun u => pos u.val
  have inj (t) : Function.Injective (key t) := fun _ _ he =>
    Subtype.ext (pos_injective h w he)
  let dist (t : Bool) := (network h w b t).dist (s t)
  let d (p : Site) := Function.extend (key (b p)) (dist (b p)) (fun _ => 0) p
  have hd (t) (u : Region h w b t) : d (pos u.val) = dist t u := by
    have he : b (pos u.val) = t := u.property
    unfold d
    rw [he]
    exact (inj t).extend_apply _ _ _
  refine ⟨d, ?_⟩
  intro t u hu
  obtain ⟨v, hv, hvd⟩ := SimpleGraph.exists_parent (conn t) hu
  refine ⟨pos v.val, near_pos.mp hv, v.property, ?_⟩
  rw [hd t v, hd t u]
  exact Nat.lt_of_succ_le hvd.le

-- No finite set of black cells has minimum internal degree two: take a highest cell.
private def Forest (b : Site → Bool) :=
  ∀ S : Finset Site, S.Nonempty → (∀ p ∈ S, b p = true) →
    ∃ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, Near p q → Near p r → q = r

private theorem unique_lower {h w : ℕ} {b : Site → Bool} {k : Site → ℕ}
    {i j : ℕ} (hp : Inner h w (i + 1, j + 1))
    (hu : out (dropAt h w b k) i j ≤ 1) {q r : Site}
    (hq : Near (i + 1, j + 1) q) (hr : Near (i + 1, j + 1) r)
    (hq' : b (i + 1, j + 1) = b q ∧ k q < k (i + 1, j + 1))
    (hr' : b (i + 1, j + 1) = b r ∧ k r < k (i + 1, j + 1)) : q = r := by
  have dq : dropAt h w b k (i + 1, j + 1) q = 1 := ite_eq_left ⟨hp, hq'⟩
  have dr : dropAt h w b k (i + 1, j + 1) r = 1 := ite_eq_left ⟨hp, hr'⟩
  unfold out at hu
  rcases near_iff.mp hq with rfl | rfl | rfl | rfl <;>
    rcases near_iff.mp hr with rfl | rfl | rfl | rfl <;> first | rfl | omega

private theorem to_interior {h w : ℕ} {p : Site} (hp : Inner h w p) :
    ∃ i < h, ∃ j < w, p = (i + 1, j + 1) := by
  unfold Inner at hp
  exact ⟨p.1 - 1, by omega, p.2 - 1, by omega, Prod.ext (by simp; omega) (by simp; omega)⟩

private theorem framed_forest {h w : ℕ} {b : Site → Bool} (hb : Framed h w b)
    (hm : MonoFree h w b) (conn : ∀ t, (network h w b t).Connected) :
    Regular h w b ∧ Forest b := by
  obtain ⟨black⟩ := (conn true).nonempty
  have inner (p : Site) (hp : b p = true) : Inner h w p := by
    by_contra hn
    exact Bool.noConfusion ((hb p hn).symm.trans hp)
  let white : Region h w b false := ⟨(0, 0), hb _ (by simp [pos, Inner])⟩
  let s : ∀ t, Region h w b t
    | false => white
    | true => black
  obtain ⟨d, hd⟩ := levels conn s
  -- Break distance ties by parity. This keeps descents and separates adjacent levels.
  let k (p : Site) := 2 * d p + (p.1 + p.2) % 2
  have ne (p q : Site) (hpq : Near p q) : k p ≠ k q := by
    unfold Near at hpq
    unfold k
    omega
  let root := pos black.val
  have lower (i) (hi : i < h) (j) (hj : j < w) :
      1 ≤ out (dropAt h w b k) i j + rootMark root i j := by
    by_cases he : (i + 1, j + 1) = root
    · rw [← he]
      simp [rootMark]
    have hp : Inner h w (i + 1, j + 1) := by simp only [Inner]; omega
    let u : Region h w b (b (i + 1, j + 1)) := ⟨(⟨i + 1, by omega⟩, ⟨j + 1, by omega⟩), rfl⟩
    have hne : u ≠ s (b (i + 1, j + 1)) := by
      intro eq
      have heq : (i + 1, j + 1) = pos (s (b (i + 1, j + 1))).val :=
        congrArg (fun z : Region h w b (b (i + 1, j + 1)) => pos z.val) eq
      cases ht : b (i + 1, j + 1)
      all_goals rw [ht] at heq
      · simp [s, white, pos] at heq
      · exact he heq
    obtain ⟨q, hq, hcol, hdist⟩ := hd _ u hne
    change Near (i + 1, j + 1) q at hq
    change d q < d (i + 1, j + 1) at hdist
    have dq : dropAt h w b k (i + 1, j + 1) q = 1 :=
      ite_eq_left ⟨hp, hcol.symm, by unfold k; omega⟩
    unfold out
    rcases near_iff.mp hq with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨reg, unique⟩ := tight hb hm k root (inner _ black.property) lower
  refine ⟨reg, ?_⟩
  intro S hS col
  obtain ⟨p, hp, hmax⟩ := exists_max_image S k hS
  have hp' := inner p (col p hp)
  obtain ⟨i, hi, j, hj, rfl⟩ := to_interior hp'
  refine ⟨_, hp, ?_⟩
  intro q hq r hr pq pr
  exact unique_lower hp' (unique i hi j hj) pq pr
    ⟨(col _ hp).trans (col _ hq).symm, lt_of_le_of_ne (hmax _ hq) (ne _ _ pq).symm⟩
    ⟨(col _ hp).trans (col _ hr).symm, lt_of_le_of_ne (hmax _ hr) (ne _ _ pr).symm⟩

/-! ### The white complement of a forest -/

private def InBox (h w : ℕ) (p : Site) := p.1 ≤ h + 1 ∧ p.2 ≤ w + 1

private def Gapless (h w : ℕ) (S : Finset Site) :=
  ∀ i ≤ h, ∀ j ≤ w,
    ((i, j) ∈ S → (i + 1, j + 1) ∈ S → (i + 1, j) ∈ S ∨ (i, j + 1) ∈ S) ∧
    ((i + 1, j) ∈ S → (i, j + 1) ∈ S → (i, j) ∈ S ∨ (i + 1, j + 1) ∈ S)

private def Leaf (S : Finset Site) (p : Site) :=
  ∀ q ∈ S, ∀ r ∈ S, Near p q → Near p r → q = r

-- Erasing a leaf cannot break the link between two black corners of a square.
private theorem erase_gapless {h w : ℕ} {S : Finset Site} {p : Site}
    (hs : Gapless h w S) (hl : Leaf S p) : Gapless h w (S.erase p) := by
  have keep (a b c : Site) (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b)
      (hca : Near c a) (hcb : Near c b) (hc : c ∈ S) : c ∈ S.erase p := by
    refine mem_erase.mpr ⟨?_, hc⟩
    rintro rfl
    exact hne (hl a ha b hb hca hcb)
  intro i hi j hj
  obtain ⟨h₁, h₂⟩ := hs i hi j hj
  constructor
  · intro a b
    have ha := mem_of_mem_erase a
    have hb := mem_of_mem_erase b
    exact (h₁ ha hb).imp
      (keep _ _ _ ha hb (by simp) (by simp [Near]) (by simp [Near]))
      (keep _ _ _ ha hb (by simp) (by simp [Near]) (by simp [Near]))
  · intro a b
    have ha := mem_of_mem_erase a
    have hb := mem_of_mem_erase b
    exact (h₂ ha hb).imp
      (keep _ _ _ ha hb (by simp) (by simp [Near]) (by simp [Near]))
      (keep _ _ _ ha hb (by simp) (by simp [Near]) (by simp [Near]))

-- Labels constant along white edges test whether the white region is connected.
private def Consistent (h w : ℕ) (S : Finset Site) (f : Site → Prop) :=
  ∀ p q, InBox h w p → InBox h w q → p ∉ S → q ∉ S → Near p q → (f p ↔ f q)

private theorem leaf_label {h w : ℕ} {S : Finset Site} {p : Site} {f : Site → Prop}
    (hs : Gapless h w S) (hp : Inner h w p) (hm : p ∈ S) (hl : Leaf S p)
    (hf : Consistent h w S f) : ∃ a : Prop, ∀ q, Near p q → q ∉ S → (f q ↔ a) := by
  obtain ⟨i, hi, j, hj, rfl⟩ := to_interior hp
  let n : Site := (i, j + 1)
  let s : Site := (i + 2, j + 1)
  let l : Site := (i + 1, j)
  let r : Site := (i + 1, j + 2)
  have vert : n ∉ S ∨ s ∉ S := by
    by_contra! h
    exact (show n ≠ s by simp [n, s]) (hl n h.1 s h.2 (by simp [n, Near]) (by simp [s, Near]))
  have horiz : l ∉ S ∨ r ∉ S := by
    by_contra! h
    exact (show l ≠ r by simp [l, r]) (hl l h.1 r h.2 (by simp [l, Near]) (by simp [r, Near]))
  have turn (u v x : Site) (hu : u ∉ S) (hv : v ∉ S) (hx : x ∈ S → u ∈ S ∨ v ∈ S)
      (hu' : InBox h w u) (hv' : InBox h w v) (hx' : InBox h w x)
      (h₁ : Near u x) (h₂ : Near v x) : f u ↔ f v := by
    have hxw : x ∉ S := fun he => (hx he).elim hu hv
    exact (hf u x hu' hx' hu hxw h₁).trans (hf v x hv' hx' hv hxw h₂).symm
  have cross (u v : Site) (hu : u = n ∨ u = s) (hv : v = l ∨ v = r)
      (hw₁ : u ∉ S) (hw₂ : v ∉ S) : f u ↔ f v := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · apply turn _ _ (i, j) hw₁ hw₂ (fun he => ((hs i hi.le j hj.le).1 he hm).symm)
      all_goals simp [InBox, Near, n, l]
      all_goals omega
    · apply turn _ _ (i, j + 2) hw₁ hw₂ ((hs i hi.le (j + 1) hj).2 hm)
      all_goals simp [InBox, Near, n, r]
      all_goals omega
    · apply turn _ _ (i + 2, j) hw₁ hw₂ (fun he => ((hs (i + 1) hi j hj.le).2 he hm).symm)
      all_goals simp [InBox, Near, s, l]
      all_goals omega
    · apply turn _ _ (i + 2, j + 2) hw₁ hw₂ ((hs (i + 1) hi (j + 1) hj).1 hm)
      all_goals simp [InBox, Near, s, r]
      all_goals omega
  obtain ⟨u, hu, hwu⟩ : ∃ u, (u = n ∨ u = s) ∧ u ∉ S :=
    vert.elim (fun hn => ⟨n, .inl rfl, hn⟩) (fun h => ⟨s, .inr rfl, h⟩)
  obtain ⟨v, hv, hwv⟩ : ∃ v, (v = l ∨ v = r) ∧ v ∉ S :=
    horiz.elim (fun h => ⟨l, .inl rfl, h⟩) (fun h => ⟨r, .inr rfl, h⟩)
  refine ⟨f v, ?_⟩
  intro q hn hw
  have hq : (q = n ∨ q = s) ∨ (q = l ∨ q = r) := or_assoc.mpr (near_iff.mp hn)
  exact hq.elim (fun h => cross q v h hv hw hwv) fun h =>
    (cross u q hu h hwu hw).symm.trans (cross u v hu hv hwu hwv)

private theorem near_symm {p q : Site} (h : Near p q) : Near q p := by
  unfold Near at *
  omega

private theorem peel {h w : ℕ} {b : Site → Bool} (forest : Forest b) (S : Finset Site)
    (hs : Gapless h w S) (hi : ∀ p ∈ S, Inner h w p) (hb : ∀ p ∈ S, b p = true)
    (f : Site → Prop) (hf : Consistent h w S f) (p : Site) (hp : InBox h w p) (hw : p ∉ S) :
    f p ↔ f (0, 0) := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | he
    · clear ih
      obtain ⟨i, j⟩ := p
      have hcol (j : ℕ) (hj : j ≤ w + 1) : f (0, j) ↔ f (0, 0) := by
        induction j with
        | zero => rfl
        | succ j ih =>
          exact (hf (0, j + 1) (0, j) (by simp [InBox, hj]) (by simp [InBox]; omega)
            (by simp) (by simp) (by simp [Near])).trans (ih (by omega))
      clear hw
      induction i with
      | zero => exact hcol j hp.2
      | succ i ih =>
        have hu : InBox h w (i, j) := ⟨le_trans (Nat.le_succ i) hp.1, hp.2⟩
        exact (hf (i + 1, j) (i, j) hp hu (by simp) (by simp) (by simp [Near])).trans (ih hu)
    obtain ⟨x, hx, hl⟩ := forest S he hb
    obtain ⟨a, ha⟩ := leaf_label hs (hi x hx) hx hl hf
    let g (q : Site) : Prop := if q = x then a else f q
    have agree (q) (hq : q ∉ S) : g q ↔ f q := by
      have hn : q ≠ x := fun eq => hq (eq.symm ▸ hx)
      simp [g, hn]
    have hg : Consistent h w (S.erase x) g := by
      intro u v hu hv wu wv adj
      by_cases hux : u = x
      · subst u
        have hvx : v ≠ x := by intro eq; subst v; simp [Near] at adj
        have hwv : v ∉ S := fun h => wv (mem_erase.mpr ⟨hvx, h⟩)
        rw [agree v hwv, ha v adj hwv]
        simp [g]
      have hwu : u ∉ S := fun h => wu (mem_erase.mpr ⟨hux, h⟩)
      rw [agree u hwu]
      by_cases hvx : v = x
      · subst v
        rw [ha u (near_symm adj) hwu]
        simp [g]
      have hwv : v ∉ S := fun h => wv (mem_erase.mpr ⟨hvx, h⟩)
      rw [agree v hwv]
      exact hf u v hu hv hwu hwv adj
    have h₀ : (0, 0) ∉ S := fun h => by simpa [Inner] using hi _ h
    rw [← agree p hw, ← agree _ h₀]
    exact ih (S.erase x) (erase_ssubset hx) (erase_gapless hs hl)
      (fun _ h => hi _ (mem_of_mem_erase h)) (fun _ h => hb _ (mem_of_mem_erase h))
      g hg (fun h => hw (mem_of_mem_erase h))

private theorem white_connected {h w : ℕ} {b : Site → Bool} (hb : Framed h w b)
    (reg : Regular h w b) (forest : Forest b) : (network h w b false).Connected := by
  let S := ((range (h + 2)) ×ˢ (range (w + 2))).filter (fun p => b p = true)
  have inside (p : Site) (hp : b p = true) : Inner h w p := by
    by_contra he
    simp [hb p he] at hp
  have mem (p : Site) : p ∈ S ↔ b p = true := by
    refine ⟨fun m => (mem_filter.mp m).2, fun m => mem_filter.mpr ⟨?_, m⟩⟩
    have := inside p m
    unfold Inner at this
    simp only [mem_product, mem_range]
    omega
  have hs : Gapless h w S := by
    intro i hi j hj
    specialize reg i hi j hj
    simp only [mem]
    grind
  let root : Region h w b false := ⟨(0, 0), hb _ (by simp [pos, Inner])⟩
  let f (p : Site) : Prop := ∃ v : Region h w b false, pos v.val = p ∧
    (network h w b false).Reachable root v
  have cell (p : Site) (hp : InBox h w p) (hw : p ∉ S) :
      ∃ v : Region h w b false, pos v.val = p := by
    have he : b p = false := Bool.eq_false_iff.mpr (mt (mem p).mpr hw)
    exact ⟨⟨(⟨p.1, Nat.lt_succ_of_le hp.1⟩, ⟨p.2, Nat.lt_succ_of_le hp.2⟩), he⟩, rfl⟩
  have step (p q) (hq : InBox h w q) (hw : q ∉ S) (hn : Near p q) : f p → f q := by
    rintro ⟨u, rfl, hu⟩
    obtain ⟨v, rfl⟩ := cell q hq hw
    exact ⟨v, rfl, hu.trans (near_pos.mpr hn).reachable⟩
  have hf : Consistent h w S f := fun p q hp hq wp wq hn =>
    ⟨step p q hq wq hn, step q p hp wp (near_symm hn)⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨root, ?_⟩
  intro u
  have hbox : InBox h w (pos u.val) := ⟨Nat.le_of_lt_succ u.val.1.isLt,
    Nat.le_of_lt_succ u.val.2.isLt⟩
  have hw : pos u.val ∉ S := fun hu => Bool.noConfusion ((mem _).mp hu |>.symm.trans u.property)
  have hf' := peel forest S hs (fun p m => inside p ((mem p).mp m)) (fun p => (mem p).mp)
    f hf _ hbox hw
  obtain ⟨v, he, hpath⟩ := hf'.mpr ⟨root, rfl, .refl _⟩
  exact (show v = u from Subtype.ext (pos_injective h w he)) ▸ hpath

/-! ### Passing between rectangular arrays and the decision problem -/

private def puzzle (h w : ℕ) (clue : Site → ℕ) : YinYangInstance :=
  (w + 2, (List.range (h + 2)).map fun i => (List.range (w + 2)).map fun j => clue (i, j))

private theorem puzzle_wellFormed {h w : ℕ} {clue : Site → ℕ}
    (hc : ∀ p, InBox h w p → clue p ≤ 2) : WellFormed (puzzle h w clue) := by
  rw [wellFormed_iff]
  simp only [puzzle, List.mem_map, List.mem_range]
  rintro _ ⟨i, hi, rfl⟩
  refine ⟨by simp, ?_⟩
  simp only [List.mem_map, List.mem_range]
  rintro _ ⟨j, hj, rfl⟩
  exact hc _ ⟨Nat.le_of_lt_succ hi, Nat.le_of_lt_succ hj⟩

private def Filled (m n : ℕ) (f : Site → ℕ) :=
  ∃ c : Fin m × Fin n → Bool,
    (∀ u, f (u.1, u.2) = 1 → c u = true) ∧ (∀ u, f (u.1, u.2) = 2 → c u = false) ∧
    ((SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n).induce {u | c u = true}).Connected ∧
    ((SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n).induce {u | c u = false}).Connected ∧
    ∀ u : Fin m × Fin n, ∀ (hi : u.1.val + 1 < m) (hj : u.2.val + 1 < n),
      ¬(c (⟨u.1 + 1, hi⟩, u.2) = c u ∧ c (u.1, ⟨u.2 + 1, hj⟩) = c u ∧
        c (⟨u.1 + 1, hi⟩, ⟨u.2 + 1, hj⟩) = c u)

private theorem puzzle_filled (h w : ℕ) (clue : Site → ℕ) :
    YinYangFeasible (puzzle h w clue) ↔ Filled (h + 2) (w + 2) clue := by
  let rows := (puzzle h w clue).2
  rw [yinYangFeasible_iff]
  simp only [entry_eq_getD]
  change Filled rows.length (w + 2) (fun p => (rows.getD p.1 []).getD p.2 0) ↔ _
  rw [show rows.length = h + 2 by simp [rows, puzzle]]
  have entry (p : Board h w) : (rows.getD p.1 []).getD p.2 0 = clue (pos p) := by
    simp [rows, puzzle, List.getD, pos, p.1.isLt, p.2.isLt]
  unfold Filled
  simp only [entry, pos]

private def Matches (h w : ℕ) (clue : Site → ℕ) (b : Site → Bool) :=
  ∀ p, InBox h w p → (clue p = 1 → b p = true) ∧ (clue p = 2 → b p = false)

private theorem puzzle_iff {h w : ℕ} {clue : Site → ℕ}
    (border : ∀ p, InBox h w p → ¬Inner h w p → clue p = 2) :
    YinYangFeasible (puzzle h w clue) ↔ ∃ b, Framed h w b ∧ Matches h w clue b ∧
      Regular h w b ∧ (network h w b true).Connected ∧ Forest b := by
  rw [puzzle_filled]
  have box (p : Board h w) : InBox h w (pos p) :=
    ⟨Nat.le_of_lt_succ p.1.isLt, Nat.le_of_lt_succ p.2.isLt⟩
  constructor
  · rintro ⟨c, h1, h2, hc1, hc2, squares⟩
    let b (p : Site) := if hi : p.1 < h + 2 then
      if hj : p.2 < w + 2 then c (⟨p.1, hi⟩, ⟨p.2, hj⟩) else false else false
    have atCell (p : Board h w) : b (pos p) = c p := by simp [b, pos, p.1.isLt, p.2.isLt]
    have hm : Matches h w clue b := by
      intro p hp
      let u : Board h w := (⟨p.1, Nat.lt_succ_of_le hp.1⟩, ⟨p.2, Nat.lt_succ_of_le hp.2⟩)
      change (clue p = 1 → b (pos u) = true) ∧ (clue p = 2 → b (pos u) = false)
      rw [atCell]
      exact ⟨h1 u, h2 u⟩
    have frameB : Framed h w b := by
      intro p hp
      by_cases hi : InBox h w p
      · exact (hm p hi).2 (border p hi hp)
      · unfold InBox at hi
        unfold b
        split_ifs <;> first | rfl | omega
    have hn : MonoFree h w b := by
      intro i hi j hj
      let u : Board h w := (⟨i, by omega⟩, ⟨j, by omega⟩)
      specialize squares u (by simp [u]; omega) (by simp [u]; omega)
      simpa [u, b, show i < h + 2 by omega, show j < w + 2 by omega,
        show i + 1 < h + 2 by omega, show j + 1 < w + 2 by omega] using squares
    have conn (t) : (network h w b t).Connected := by
      have he : Region h w b t = {u : Board h w | c u = t} := by
        ext u
        exact congrArg (· = t) (atCell u) |>.to_iff
      unfold network
      rw [he]
      cases t
      · exact hc2
      · exact hc1
    obtain ⟨reg, tree⟩ := framed_forest frameB hn conn
    exact ⟨b, frameB, hm, reg, conn true, tree⟩
  · rintro ⟨b, frameB, hm, reg, hc, tree⟩
    refine ⟨fun p => b (pos p), fun p => (hm _ (box p)).1, fun p => (hm _ (box p)).2,
      hc, white_connected frameB reg tree, ?_⟩
    intro u hi hj eq
    exact reg u.1.val (by omega) u.2.val (by omega) ⟨eq.2.2, eq.1.trans eq.2.1.symm⟩

/-! ### Small switches

Both states have the same boundary. The clues retain the cells where the two states agree.
Read each row from its least significant bit, with one denoting a black cell.
-/

private def switchRows : Bool → Bool → List ℕ
  | false, true => [8, 42, 58, 110, 4, 62, 8]
  | false, false => [8, 58, 18, 70, 20, 62, 8]
  | true, true => [8, 42, 62, 99, 56, 46, 8]
  | true, false => [8, 62, 20, 65, 20, 62, 8]

private def mask (four on : Bool) (i j : ℕ) : Bool :=
  ((switchRows four on).getD i 0).testBit j

private def validSquare (c : ℕ → ℕ → Bool) (i j : ℕ) : Prop :=
  ¬(c (i + 1) (j + 1) = c i j ∧ c (i + 1) j = c i (j + 1))

private theorem mask_regular (four on : Bool) (i j : Fin 6) :
    validSquare (mask four on) i j := by
  unfold validSquare
  revert four on i j
  decide +kernel

private def Pinned (four : Bool) (c : ℕ → ℕ → Bool) :=
  ∀ i < 7, ∀ j < 7, mask four true i j = mask four false i j → c i j = mask four true i j

private theorem three_switch {c : ℕ → ℕ → Bool} (pin : Pinned false c)
    (reg : ∀ i < 6, ∀ j < 6, validSquare c i j) :
    ∃ on, ∀ i < 7, ∀ j < 7, c i j = mask false on i j := by
  have h13 := reg 1 (by decide) 3 (by decide)
  have h14 := reg 1 (by decide) 4 (by decide)
  have h22 := reg 2 (by decide) 2 (by decide)
  have h23 := reg 2 (by decide) 3 (by decide)
  have h24 := reg 2 (by decide) 4 (by decide)
  have h25 := reg 2 (by decide) 5 (by decide)
  have h33 := reg 3 (by decide) 3 (by decide)
  have chain : c 1 4 = !c 2 3 ∧ c 2 5 = c 2 3 ∧ c 3 3 = c 2 3 ∧ c 3 5 = c 2 3 ∧
      c 4 4 = !c 2 3 := by
    simp only [validSquare, Nat.reduceAdd,
      pin 1 (by decide) 3 (by decide) (by decide), pin 1 (by decide) 5 (by decide) (by decide),
      pin 2 (by decide) 2 (by decide) (by decide), pin 2 (by decide) 4 (by decide) (by decide),
      pin 2 (by decide) 6 (by decide) (by decide), pin 3 (by decide) 2 (by decide) (by decide),
      pin 3 (by decide) 4 (by decide) (by decide), pin 3 (by decide) 6 (by decide) (by decide),
      pin 4 (by decide) 3 (by decide) (by decide)] at h13 h14 h22 h23 h24 h25 h33
    simp +ground only [mask, switchRows] at h13 h14 h22 h23 h24 h25 h33
    cases he : c 2 3 <;> grind
  refine ⟨c 2 3, ?_⟩
  intro i hi j hj
  have free : ∀ x y : Fin 7, mask false true x y = mask false false x y ∨
      (x.val = 1 ∧ y.val = 4) ∨ ((x.val = 2 ∨ x.val = 3) ∧ (y.val = 3 ∨ y.val = 5)) ∨
      (x.val = 4 ∧ y.val = 4) := by decide +kernel
  rcases free ⟨i, hi⟩ ⟨j, hj⟩ with hp | hp
  · rw [pin i hi j hj hp]
    cases c 2 3
    · exact hp
    · rfl
  · simp only at hp
    obtain ⟨a, b, d, e, g⟩ := chain
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [mask, a, b, d, e, g] <;> cases c 2 3 <;> decide

private theorem four_switch {c : ℕ → ℕ → Bool} (pin : Pinned true c)
    (reg : ∀ i < 6, ∀ j < 6, validSquare c i j) :
    ∃ on, ∀ i < 7, ∀ j < 7, c i j = mask true on i j := by
  have h11 := reg 1 (by decide) 1 (by decide)
  have h12 := reg 1 (by decide) 2 (by decide)
  have h13 := reg 1 (by decide) 3 (by decide)
  have h14 := reg 1 (by decide) 4 (by decide)
  have h20 := reg 2 (by decide) 0 (by decide)
  have h21 := reg 2 (by decide) 1 (by decide)
  have h24 := reg 2 (by decide) 4 (by decide)
  have h25 := reg 2 (by decide) 5 (by decide)
  have h31 := reg 3 (by decide) 1 (by decide)
  have h32 := reg 3 (by decide) 2 (by decide)
  have h34 := reg 3 (by decide) 4 (by decide)
  have h35 := reg 3 (by decide) 5 (by decide)
  have h42 := reg 4 (by decide) 2 (by decide)
  have h43 := reg 4 (by decide) 3 (by decide)
  have chain : c 1 2 = !c 2 1 ∧ c 1 4 = !c 2 1 ∧ c 2 3 = c 2 1 ∧ c 2 5 = c 2 1 ∧
      c 3 1 = c 2 1 ∧ c 3 5 = c 2 1 ∧ c 4 2 = !c 2 1 ∧ c 4 3 = c 2 1 ∧
      c 4 5 = c 2 1 ∧ c 5 4 = !c 2 1 := by
    simp only [validSquare, Nat.reduceAdd,
      pin 1 (by decide) 1 (by decide) (by decide), pin 1 (by decide) 3 (by decide) (by decide),
      pin 1 (by decide) 5 (by decide) (by decide), pin 2 (by decide) 0 (by decide) (by decide),
      pin 2 (by decide) 2 (by decide) (by decide), pin 2 (by decide) 4 (by decide) (by decide),
      pin 2 (by decide) 6 (by decide) (by decide), pin 3 (by decide) 0 (by decide) (by decide),
      pin 3 (by decide) 2 (by decide) (by decide), pin 3 (by decide) 3 (by decide) (by decide),
      pin 3 (by decide) 4 (by decide) (by decide), pin 3 (by decide) 6 (by decide) (by decide),
      pin 4 (by decide) 1 (by decide) (by decide), pin 4 (by decide) 4 (by decide) (by decide),
      pin 4 (by decide) 6 (by decide) (by decide), pin 5 (by decide) 2 (by decide) (by decide),
      pin 5 (by decide) 3 (by decide) (by decide)]
      at h11 h12 h13 h14 h20 h21 h24 h25 h31 h32 h34 h35 h42 h43
    simp +ground only [mask, switchRows] at h11 h12 h13 h14 h20 h21 h24 h25 h31 h32 h34 h35 h42 h43
    cases he : c 2 1 <;> grind
  refine ⟨c 2 1, ?_⟩
  intro i hi j hj
  have free : ∀ x y : Fin 7, mask true true x y = mask true false x y ∨
      (x.val = 1 ∧ (y.val = 2 ∨ y.val = 4)) ∨ (x.val = 2 ∧ (y.val = 1 ∨ y.val = 3 ∨ y.val = 5)) ∨
      (x.val = 3 ∧ (y.val = 1 ∨ y.val = 5)) ∨ (x.val = 4 ∧ (y.val = 2 ∨ y.val = 3 ∨ y.val = 5)) ∨
      (x.val = 5 ∧ y.val = 4) := by decide +kernel
  rcases free ⟨i, hi⟩ ⟨j, hj⟩ with hp | hp
  · rw [pin i hi j hj hp]
    cases c 2 1
    · exact hp
    · rfl
  · simp only at hp
    obtain ⟨a, b, d, e, f, g, k, l, m, n⟩ := chain
    rcases hp with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [mask, a, b, d, e, f, g, k, l, m, n] <;> cases c 2 1 <;> decide

private theorem switch_states (four : Bool) (c : ℕ → ℕ → Bool) (pin : Pinned four c)
    (reg : ∀ i < 6, ∀ j < 6, validSquare c i j) :
    ∃ on, ∀ i < 7, ∀ j < 7, c i j = mask four on i j := by
  cases four
  · exact three_switch pin reg
  · exact four_switch pin reg

/-! ### Contracting the trees inside the switches

A forest admits arbitrary Boolean differences on its edges. This formulation lets us erase
the interior of a tile: with the differences fixed, each component has one free value.
-/

private def Integrable (b : Site → Bool) :=
  ∀ d : Site → Site → Bool, ∃ f : Site → Bool, ∀ p q, b p = true → b q = true → Near p q →
    xor (f p) (f q) = xor (d p q) (d q p)

private theorem integrate {b : Site → Bool} (ht : Forest b) (d : Site → Site → Bool)
    (S : Finset Site) (hs : ∀ p ∈ S, b p = true) :
    ∃ f : Site → Bool, ∀ p ∈ S, ∀ q ∈ S, Near p q → xor (f p) (f q) = xor (d p q) (d q p) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | he
    · exact ⟨fun _ => false, by simp⟩
    obtain ⟨v, hv, hl⟩ := ht S he hs
    obtain ⟨g, hg⟩ := ih (S.erase v) (erase_ssubset hv) (fun _ hp => hs _ (mem_of_mem_erase hp))
    have choose : ∃ t : Bool, ∀ q ∈ S, Near v q → xor t (g q) = xor (d v q) (d q v) := by
      by_cases ha : ∃ u ∈ S, Near v u
      · obtain ⟨u, hu, hne⟩ := ha
        refine ⟨xor (xor (d v u) (d u v)) (g u), ?_⟩
        intro q hq hn
        rw [hl q hq u hu hn hne]
        simp
      · exact ⟨false, fun q hq hn => (ha ⟨q, hq, hn⟩).elim⟩
    obtain ⟨t, tval⟩ := choose
    refine ⟨fun p => if p = v then t else g p, ?_⟩
    intro p hp q hq hn
    by_cases h : p = v
    · subst p
      have hqv : q ≠ v := by intro eq; subst q; simp [Near] at hn
      simpa [hqv] using tval q hq hn
    by_cases h' : q = v
    · subst q
      simpa [h, Bool.xor_comm] using tval p hp (near_symm hn)
    simpa [h, h'] using hg p (mem_erase.mpr ⟨h, hp⟩) q (mem_erase.mpr ⟨h', hq⟩) hn

private theorem integrable_of_forest {h w : ℕ} {b : Site → Bool} (hb : Framed h w b)
    (ht : Forest b) : Integrable b := by
  intro d
  let S := ((range (h + 1)) ×ˢ (range (w + 1))).filter (fun p => b p = true)
  have mem (p) (hp : b p = true) : p ∈ S := by
    have hi : Inner h w p := by by_contra hn; simp [hb p hn] at hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi.2.1),
      mem_range.mpr (Nat.lt_succ_of_le hi.2.2.2)⟩, hp⟩
  obtain ⟨f, hf⟩ := integrate ht d S (fun _ hp => (mem_filter.mp hp).2)
  exact ⟨f, fun p q hp hq => hf p (mem p hp) q (mem q hq)⟩

-- Follow a cut into a smaller set until its near end has no further neighbor there.
private theorem forest_of_integrable {b : Site → Bool} (ht : Integrable b) : Forest b := by
  intro S hs hb
  have shrink (T : Finset Site) (sub : T ⊆ S) (p q : Site) (hp : p ∈ T)
      (cut : ∀ x ∈ T, ∀ y ∈ S, Near x y → y ∉ T → x = p ∧ y = q) :
      ∃ x ∈ S, Leaf S x := by
    induction T using Finset.strongInductionOn generalizing p q with
    | _ T ih =>
      by_cases next : ∃ r ∈ S, Near p r ∧ r ≠ q
      · obtain ⟨r, hr, hn, hne⟩ := next
        have hrt : r ∈ T := by
          by_contra ha
          exact hne (cut p hp r hr hn ha).2
        have hrp : r ≠ p := by intro he; subst r; simp [Near] at hn
        obtain ⟨f, hf⟩ := ht (fun x y => decide (x = p ∧ y = r))
        have sep : f p ≠ f r := by
          have eq := hf p r (hb _ (sub hp)) (hb r hr) hn
          intro he
          simp [hrp, he] at eq
        let U := T.filter (fun x => f x = f r)
        have incl : U ⊆ T := filter_subset _ _
        have np : p ∉ U := fun h => sep (mem_filter.mp h).2
        have lt : U ⊂ T := ⟨incl, fun h => np (h hp)⟩
        refine ih U lt (incl.trans sub) r p (mem_filter.mpr ⟨hrt, rfl⟩) ?_
        intro x hx y hy adj outY
        have xp : x ≠ p := by rintro rfl; exact np hx
        have yt : y ∈ T := by
          by_contra ha
          exact xp (cut x (incl hx) y hy adj ha).1
        by_contra h
        have eq := hf x y (hb _ (sub (incl hx))) (hb _ hy) adj
        have hne : ¬(y = p ∧ x = r) := mt And.symm h
        have same : f y = f x := by
          simp [xp, hne] at eq
          exact eq.symm
        exact outY (mem_filter.mpr ⟨yt, same.trans (mem_filter.mp hx).2⟩)
      · push Not at next
        exact ⟨p, sub hp, fun x hx y hy nx ny => (next x hx nx).trans (next y hy ny).symm⟩
  obtain ⟨p, hp⟩ := hs
  exact shrink S (Subset.refl _) p p hp (fun _ _ _ hy _ h => (h hy).elim)

private def Uniform (b : Site → Bool) :=
  (∃ p, b p = true) ∧ ∀ f : Site → Bool,
    (∀ p q, b p = true → b q = true → Near p q → f p = f q) →
      ∀ p q, b p = true → b q = true → f p = f q

private theorem connected_iff_uniform {h w : ℕ} {b : Site → Bool} (hb : Framed h w b) :
    (network h w b true).Connected ↔ Uniform b := by
  classical
  have liftSite (p) (hp : b p = true) : ∃ u : Region h w b true, pos u.val = p := by
    have hi : Inner h w p := by by_contra hn; simp [hb p hn] at hp
    unfold Inner at hi
    exact ⟨⟨(⟨p.1, by omega⟩, ⟨p.2, by omega⟩), hp⟩, rfl⟩
  constructor
  · intro hc
    obtain ⟨r⟩ := hc.nonempty
    refine ⟨⟨pos r.val, r.property⟩, ?_⟩
    intro f hf p q hp hq
    obtain ⟨u, rfl⟩ := liftSite p hp
    obtain ⟨v, rfl⟩ := liftSite q hq
    clear hp hq
    have reach := (SimpleGraph.reachable_iff_reflTransGen u v).mp (hc.preconnected u v)
    induction reach with
    | refl => rfl
    | @tail y z _ adj ih =>
      exact ih.trans (hf _ _ y.property z.property (near_pos.mp adj))
  · rintro ⟨⟨p, hp⟩, hu⟩
    obtain ⟨u, rfl⟩ := liftSite p hp
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨u, ?_⟩
    let G := network h w b true
    let key : Region h w b true → Site := fun v => pos v.val
    have hinj : Function.Injective key := fun _ _ he => Subtype.ext (pos_injective h w he)
    let f := Function.extend key (fun v => decide (G.Reachable u v)) (fun _ => false)
    have value (v : Region h w b true) : f (pos v.val) = decide (G.Reachable u v) :=
      hinj.extend_apply _ _ _
    have eq (p q) (h₁ : b p = true) (h₂ : b q = true) (hn : Near p q) : f p = f q := by
      obtain ⟨v, rfl⟩ := liftSite p h₁
      obtain ⟨w, rfl⟩ := liftSite q h₂
      have e : G.Reachable v w := (near_pos.mpr hn).reachable
      rw [value, value, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨fun a => a.trans e, fun a => a.trans e.symm⟩
    intro v
    have e := hu f eq _ _ u.property v.property
    rw [value u, value v, decide_eq_true (SimpleGraph.Reachable.refl _)] at e
    exact of_decide_eq_true e.symm

/-! ### A polynomial list of columns for exact hitting set

Keep only elements actually used by some set. In particular, never tabulate the interval
specified by the first (binary) number in an instance.
-/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open ExactHittingSet (ExactHittingSetInstance ExactHittingSetFeasible exactHittingSetDec)

private def names (l : List ℕ) := l.reverse.dedup

private theorem raw_all {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : α → List β} {p : α → β → Bool} (ha : PolyRaw a)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun x => (a x).all (p x) := by
  have h := PolyRaw.listFlatMap (f := fun x y => if p x y then [] else [(0 : ℕ)]) ha
    (PolyRaw.ite hp PolyRaw.nil (PolyRaw.const [0]))
  refine ((h.comp PolyRaw.length).pair (PolyRaw.const 0) |>.comp PolyRaw.natEq).congr fun x => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff,
    List.all_eq_true]
  simp

private theorem raw_mem : PolyRaw (fun p : List ℕ × ℕ => decide (p.2 ∈ p.1)) := by
  have h := raw_all (a := fun p : List ℕ × ℕ => p.1) (p := fun p n => !(decide (p.2 = n)))
    PolyRaw.fst (PolyRaw.boolOp (fun a _ => !a)
      (((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp PolyRaw.natEq)
      (PolyRaw.const false))
  refine (PolyRaw.ite h (PolyRaw.const false) (PolyRaw.const true)).congr fun p => ?_
  rw [Bool.eq_iff_iff]
  simp [List.all_eq_true]

private def addName (s : List ℕ) (n : ℕ) := if decide (n ∈ s) then s else n :: s

private theorem raw_names : PolyRaw names := by
  have step : PolyRaw (fun p : List ℕ × ℕ => addName p.1 p.2) :=
    PolyRaw.ite raw_mem PolyRaw.fst (PolyRaw.cons PolyRaw.snd PolyRaw.fst)
  have bound (s l : List ℕ) : (bitEncode (l.foldl addName s)).length ≤
      (bitEncode s).length + (bitEncode l).length := by
    induction l generalizing s with
    | nil => simp [PolyRaw.encode_nil]
    | cons n l ih =>
      rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append]
      apply (ih (addName s n)).trans
      unfold addName
      split
      · omega
      · rw [PolyRaw.encode_cons, List.length_append]
        omega
  have fold := PolyRaw.foldl step Polynomial.X (fun s l => by
    rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
    exact (bound s l).trans (by omega))
  refine ((PolyRaw.nil.pair PolyRaw.id).comp fold).congr fun l => ?_
  change l.foldl addName [] = l.reverse.dedup
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    simp [List.foldl_append, ih, addName, List.dedup_cons]

private def legalInput (I : ExactHittingSetInstance) : Bool :=
  I.2.all fun l => decide ((names l).length = l.length) && l.all (fun n => decide (n < I.1))

private theorem legal_iff (I : ExactHittingSetInstance) :
    legalInput I = true ↔ ExactHittingSet.WellFormed I := by
  have nd (l : List ℕ) : (names l).length = l.length ↔ l.Nodup := by
    simpa [names] using (List.nodup_iff_length_dedup_eq (l := l.reverse)).symm
  simp only [legalInput, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, nd,
    ExactHittingSet.WellFormed]

private theorem raw_legal : PolyRaw legalInput := by
  refine raw_all (a := fun I : ExactHittingSetInstance => I.2)
    (p := fun I l => decide ((names l).length = l.length) && l.all (fun n => decide (n < I.1)))
    PolyRaw.snd (PolyRaw.boolOp (· && ·) ?_ ?_)
  · exact (((PolyRaw.snd.comp raw_names).comp PolyRaw.length).pair
      (PolyRaw.snd.comp PolyRaw.length)).comp PolyRaw.natEq
  · exact raw_all (a := fun p : ExactHittingSetInstance × List ℕ => p.2)
      (p := fun p n => decide (n < p.1.1)) PolyRaw.snd
      ((PolyRaw.snd.pair ((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.fst)).comp PolyRaw.natLt)

private abbrev Rows := List (List ℕ)

private def MatrixHits (rs : Rows) (cs : List ℕ) :=
  ∃ pick : ℕ → Bool, ∀ r ∈ rs, (cs.filter fun x => decide (x ∈ r) && pick x).length = 1

-- One extra singleton row, using a fresh number, makes both dimensions positive.
private def padded (I : ExactHittingSetInstance) : Rows × List ℕ :=
  ([I.1] :: I.2, I.1 :: names I.2.flatten)

private theorem raw_padded : PolyRaw padded :=
  PolyRaw.pair (PolyRaw.cons (PolyRaw.singleton PolyRaw.fst) PolyRaw.snd)
    (PolyRaw.cons PolyRaw.fst ((PolyRaw.snd.comp PolyRaw.flatten).comp raw_names))

private theorem columns (I : ExactHittingSetInstance) (hi : ExactHittingSet.WellFormed I) :
    (padded I).2.Nodup ∧ ∀ r ∈ (padded I).1, r.Nodup ∧ r ⊆ (padded I).2 := by
  have mem (x : ℕ) : x ∈ names I.2.flatten ↔ ∃ r ∈ I.2, x ∈ r := by
    simp [names, List.mem_flatten]
  constructor
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_dedup _⟩
    intro hx
    obtain ⟨r, hr, hx⟩ := (mem I.1).mp hx
    exact lt_irrefl _ ((hi r hr).2 _ hx)
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [padded]
    · exact ⟨(hi r hr).1, fun x hx => List.mem_cons.mpr (.inr ((mem x).mpr ⟨r, hr, hx⟩))⟩

private theorem padded_hits {I : ExactHittingSetInstance} (hi : ExactHittingSet.WellFormed I) :
    ExactHittingSetFeasible I ↔ MatrixHits (padded I).1 (padded I).2 := by
  obtain ⟨hc, hr⟩ := columns I hi
  have count (pick : ℕ → Bool) (r) (h : r ∈ (padded I).1) :
      ((padded I).2.filter fun x => decide (x ∈ r) && pick x).length = (r.filter pick).length := by
    rw [← List.toFinset_card_of_nodup (hc.filter _),
      ← List.toFinset_card_of_nodup ((hr _ h).1.filter _)]
    congr 1
    ext x
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun a => a.2, fun a => ⟨(hr _ h).2 a.1, a⟩⟩
  constructor
  · rintro ⟨W, _, hw⟩
    let pick (x : ℕ) := decide (x = I.1 ∨ x ∈ W)
    refine ⟨pick, ?_⟩
    intro r h
    rw [count pick r h]
    rcases List.mem_cons.mp h with rfl | h
    · simp [pick]
    · have e : r.filter pick = r.filter (· ∈ W) := by
        apply List.filter_congr
        intro x hx
        simp [pick, ((hi r h).2 x hx).ne]
      exact e ▸ hw r h
  · rintro ⟨pick, hp⟩
    refine ⟨(range I.1).filter (fun x => pick x), fun _ h => mem_range.mp (mem_filter.mp h).1, ?_⟩
    intro r h
    have hr' : r ∈ (padded I).1 := List.mem_cons.mpr (.inr h)
    rw [← hp r hr', count pick r hr']
    congr 1
    apply List.filter_congr
    intro x hx
    simp [((hi r h).2 x hx)]

/-! ### Emitting a matrix of constant-size tiles

Each tile emits its top and left edges, omitting the row and column shared with the next
tiles. The last row and column are white. The five flags are the incidence bit and the
presence of a neighbor above, below, to the left and to the right.
-/

private abbrev Tile := Bool → Bool → Bool → Bool → Bool → Rows

private def emitRow (tab : Tile) (m : ℕ) (cs : List ℕ) (r : List ℕ × ℕ) (y : ℕ) :=
  cs.zipIdx.flatMap (fun v =>
    (tab (decide (v.1 ∈ r.1)) (decide (0 < r.2)) (decide (r.2 + 1 < m))
      (decide (0 < v.2)) (decide (v.2 + 1 < cs.length))).getD y []) ++ [2]

private def emit (height width : ℕ) (tab : Tile) (I : Rows × List ℕ) : YinYangInstance :=
  (width * I.2.length + 1, I.1.zipIdx.flatMap (fun r => (List.range height).map
    (emitRow tab I.1.length I.2 r)) ++ [List.replicate (width * I.2.length + 1) 2])

private theorem raw_flag {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → Bool} {g : α → Bool → β} (hf : PolyRaw f)
    (hg : ∀ t, PolyRaw (fun a => g a t)) : PolyRaw (fun a => g a (f a)) :=
  (hf.ite (hg true) (hg false)).congr fun a => by cases f a <;> rfl

private theorem raw_lookup {α : Type} [BitstringEncoding α] (tab : Tile) {a b c d e : α → Bool}
    {y : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) (hc : PolyRaw c) (hd : PolyRaw d)
    (he : PolyRaw e) (hy : PolyRaw y) :
    PolyRaw (fun x => (tab (a x) (b x) (c x) (d x) (e x)).getD (y x) []) := by
  have h : PolyRaw fun x => tab (a x) (b x) (c x) (d x) (e x) := by
    refine raw_flag (g := fun x t => tab t (b x) (c x) (d x) (e x)) ha fun t => ?_
    refine raw_flag (g := fun x u => tab t u (c x) (d x) (e x)) hb fun u => ?_
    refine raw_flag (g := fun x v => tab t u v (d x) (e x)) hc fun v => ?_
    refine raw_flag (g := fun x w => tab t u v w (e x)) hd fun w => ?_
    exact raw_flag (g := fun _ z => tab t u v w z) he fun _ => PolyRaw.const _
  refine (((h.pair hy).comp PolyRaw.dropTakeOne).comp PolyRaw.flatten).congr fun x => ?_
  rw [List.getD, ← List.head?_drop]
  cases (tab (a x) (b x) (c x) (d x) (e x)).drop (y x) <;> simp

private theorem raw_emit (height width : ℕ) (tab : Tile) : PolyRaw (emit height width tab) := by
  have hw : PolyRaw fun I : Rows × List ℕ => width * I.2.length + 1 :=
    ((PolyRaw.const width).natMul (PolyRaw.snd.comp PolyRaw.length)).comp PolyRaw.succ
  have last : PolyRaw fun I : Rows × List ℕ => List.replicate (width * I.2.length + 1) 2 := by
    have h := PolyRaw.listFlatMap (h := fun I : Rows × List ℕ => I.2)
      (f := fun _ _ => List.replicate width (2 : ℕ)) PolyRaw.snd (PolyRaw.const _)
    refine (h.append (PolyRaw.const [2])).congr fun I => ?_
    have he (l : List ℕ) : (l.flatMap fun _ => List.replicate width (2 : ℕ)) =
        List.replicate (width * l.length) 2 := by
      induction l with
      | nil => simp
      | cons n l ih => simp [ih, Nat.mul_succ, Nat.add_comm]
    rw [he, List.replicate_add]
    rfl
  refine hw.pair (PolyRaw.append ?_ (PolyRaw.singleton last))
  refine PolyRaw.listFlatMapIdx (h := fun I : Rows × List ℕ => I.1)
    (f := fun I r => (List.range height).map (emitRow tab I.1.length I.2 r))
    PolyRaw.fst ?_
  refine PolyRaw.listMap (h := fun _ : (Rows × List ℕ) × List ℕ × ℕ => List.range height)
    (f := fun p => emitRow tab p.1.1.length p.1.2 p.2) (PolyRaw.const _) ?_
  refine PolyRaw.append ?_ (PolyRaw.const [2])
  let X := ((Rows × List ℕ) × List ℕ × ℕ) × ℕ
  refine PolyRaw.listFlatMapIdx (h := fun p : X => p.1.1.2)
    (f := fun p v => (tab (decide (v.1 ∈ p.1.2.1)) (decide (0 < p.1.2.2))
      (decide (p.1.2.2 + 1 < p.1.1.1.length)) (decide (0 < v.2))
      (decide (v.2 + 1 < p.1.1.2.length))).getD p.2 [])
    ((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.snd) ?_
  have row : PolyRaw fun p : X × ℕ × ℕ => p.1.1.2 :=
    (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.snd
  have inp : PolyRaw fun p : X × ℕ × ℕ => p.1.1.1 :=
    (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.fst
  have col : PolyRaw fun p : X × ℕ × ℕ => p.2 := PolyRaw.snd
  exact raw_lookup tab
    (((row.comp PolyRaw.fst).pair (col.comp PolyRaw.fst)).comp raw_mem)
    (((PolyRaw.const 0).pair (row.comp PolyRaw.snd)).comp PolyRaw.natLt)
    ((((row.comp PolyRaw.snd).comp PolyRaw.succ).pair
      ((inp.comp PolyRaw.fst).comp PolyRaw.length)).comp PolyRaw.natLt)
    (((PolyRaw.const 0).pair (col.comp PolyRaw.snd)).comp PolyRaw.natLt)
    ((((col.comp PolyRaw.snd).comp PolyRaw.succ).pair
      ((inp.comp PolyRaw.snd).comp PolyRaw.length)).comp PolyRaw.natLt)
    (PolyRaw.fst.comp PolyRaw.snd)

private theorem via_tiles (height width : ℕ) (tab : Tile)
    (correct : ∀ rs cs, rs ≠ [] → cs ≠ [] → cs.Nodup →
      WellFormed (emit height width tab (rs, cs)) ∧
      (YinYangFeasible (emit height width tab (rs, cs)) ↔ MatrixHits rs cs)) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec yinYangDec := by
  classical
  let reject : YinYangInstance := (0, [[1]])
  have reject_bad : ¬WellFormed reject := by simp [wellFormed_iff, reject]
  let build (I : ExactHittingSetInstance) :=
    if legalInput I then emit height width tab (padded I) else reject
  have raw : PolyRaw build :=
    raw_legal.ite (raw_padded.comp (raw_emit height width tab)) (PolyRaw.const reject)
  have canon := polyCanonical_prod polyCanonical_nat (polyCanonical_list
    (polyCanonical_list polyCanonical_nat))
  have decode := polyDecodable_prod polyDecodable_nat (polyDecodable_list
    (polyDecodable_list polyDecodable_nat))
  have poly := IsPolyTime.comp (PolyRaw.decodeElim canon decode raw reject)
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  refine ExactHittingSet.satDec_polyManyOneRed_exactHittingSet.trans ⟨_, poly, ?_⟩
  intro x
  rw [Bool.eq_iff_iff, yinYangDec_eq_true_iff]
  simp only [Function.comp_apply, bitDecode_bitEncode, Option.some.injEq, exists_eq_left']
  unfold exactHittingSetDec
  cases bitDecode (α := ExactHittingSetInstance) x with
  | none => simp [reject_bad]
  | some I =>
    by_cases hi : ExactHittingSet.WellFormed I
    · obtain ⟨wf, eq⟩ := correct (padded I).1 (padded I).2 (by simp [padded])
        (by simp [padded]) (columns I hi).1
      simp [build, (legal_iff I).mpr hi, hi, wf, eq, padded_hits hi]
    · simp [build, legal_iff, hi, reject_bad]

/-! ### A planar cell that adds one selected incidence to a row counter

Three exact-one tests on the edges of a triangle force even parity at its corners. Three
such triangles pass two independent signals across one another. The final test either passes
the horizontal signal unchanged or adds the vertical one, rejecting overflow.
-/

private def one (a b c : Bool) := a.toNat + b.toNat + c.toNat = 1

private def triangle (a b c : Bool) : Prop :=
  ∃ p q r : Bool, one (!a) q r ∧ one (!b) p r ∧ one (!c) p q

private theorem triangle_iff (a b c : Bool) : triangle a b c ↔ c = xor a b := by
  unfold triangle one
  revert a b c
  decide +kernel

private def gate (hit n w s r : Bool) : Prop :=
  ∃ o e : Bool, triangle n w o ∧ triangle n o e ∧ triangle w o s ∧ one (hit && s) e (!r)

private theorem gate_iff (hit n w s r : Bool) :
    gate hit n w s r ↔ s = n ∧ r.toNat = w.toNat + (hit && n).toNat := by
  simp only [gate, triangle_iff, one]
  revert hit n w s r
  decide +kernel

private def incident (rs : Rows) (cs : List ℕ) (i j : ℕ) :=
  decide (cs.getD j 0 ∈ rs.getD i [])

private def Circuit (rs : Rows) (cs : List ℕ) :=
  ∃ v a : ℕ → ℕ → Bool, ∀ i < rs.length, a i 0 = false ∧ a i cs.length = true ∧
    ∀ j < cs.length, gate (incident rs cs i j) (v i j) (a i j) (v (i + 1) j) (a i (j + 1))

private def counter (cs r : List ℕ) (pick : ℕ → Bool) (j : ℕ) :=
  ((cs.take j).filter fun x => decide (x ∈ r) && pick x).length

private theorem counter_step (rs : Rows) (cs : List ℕ) (pick : ℕ → Bool) (i j : ℕ)
    (hj : j < cs.length) :
    counter cs (rs.getD i []) pick (j + 1) = counter cs (rs.getD i []) pick j +
      (incident rs cs i j && pick (cs.getD j 0)).toNat := by
  unfold counter incident
  rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.length_append]
  rw [show cs.getD j 0 = cs[j] by simp [List.getD, hj], List.filter_cons]
  cases (decide (cs[j] ∈ rs.getD i []) && pick cs[j]) <;> simp

private theorem circuit_iff (rs : Rows) (cs : List ℕ) (nd : cs.Nodup) :
    Circuit rs cs ↔ MatrixHits rs cs := by
  constructor
  · rintro ⟨v, a, he⟩
    let pick (x : ℕ) := v 0 (cs.idxOf x)
    have pass (j) (hj : j < cs.length) (i) (hi : i ≤ rs.length) :
        v i j = pick (cs.getD j 0) := by
      induction i with
      | zero => simp [pick, List.getD, hj, nd.idxOf_getElem]
      | succ i ih =>
        rw [((gate_iff _ _ _ _ _).mp ((he i hi).2.2 j hj)).1, ih (by omega)]
    refine ⟨pick, ?_⟩
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have eq (j) (hj : j ≤ cs.length) : (a i j).toNat = counter cs (rs.getD i []) pick j := by
      induction j with
      | zero => simp [counter, (he i hi).1]
      | succ j ih =>
        rw [((gate_iff _ _ _ _ _).mp ((he i hi).2.2 j hj)).2, ih (by omega),
          pass j hj i hi.le, counter_step rs cs pick i j hj]
    simpa [counter, List.getD, hi, (he i hi).2.1] using (eq cs.length le_rfl).symm
  · rintro ⟨pick, hits⟩
    let n := fun i => counter cs (rs.getD i []) pick
    have final (i) (hi : i < rs.length) : n i cs.length = 1 := by
      simpa [n, counter, List.getD, hi] using hits _ (List.getElem_mem hi)
    have bound (i) (hi : i < rs.length) (j) : n i j ≤ 1 := by
      rw [← final i hi]
      simp only [n, counter, List.take_length]
      exact ((List.take_sublist j cs).filter _).length_le
    let a (i j : ℕ) := decide (n i j = 1)
    have value (i) (hi : i < rs.length) (j) : (a i j).toNat = n i j := by
      have h := bound i hi j
      unfold a
      by_cases hn : n i j = 1
      · simp [hn]
      · simp [show n i j = 0 by omega]
    refine ⟨fun _ j => pick (cs.getD j 0), a, ?_⟩
    intro i hi
    refine ⟨by simp [a, n, counter], by simp [a, final i hi], ?_⟩
    intro j hj
    rw [gate_iff, value i hi, value i hi]
    exact ⟨rfl, counter_step rs cs pick i j hj⟩

/-! ### A row of paired switches

The anchor immediately preceding a switch is joined to the next anchor and to each incident
test when the switch is on. Each pair has a test on each side. Thus a tree must use exactly
one switch at every position, and the remaining tests are pendant precisely when each has
exactly one hit.
-/

private structure Links (V E : Type) where
  src : E → V
  dst : E → V
  active : E → Prop

private def Linked {V E : Type} (L : Links V E) :=
  ∀ f : V → Bool, (∀ e, L.active e → f (L.src e) = f (L.dst e)) → ∀ v w, f v = f w

private def Independent {V E : Type} (L : Links V E) :=
  ∀ d : E → Bool, ∃ f : V → Bool, ∀ e, L.active e → xor (f (L.src e)) (f (L.dst e)) = d e

private def TreeLinks {V E : Type} (L : Links V E) := Linked L ∧ Independent L

private theorem labels_constant {V : Type} (level : V → ℕ) (f : V → Bool) (root : V)
    (step : ∀ v, v ≠ root → ∃ u, level u < level v ∧ f u = f v) (v : V) : f v = f root := by
  induction v using (measure level).wf.induction with
  | h v ih =>
    by_cases hv : v = root
    · rw [hv]
    obtain ⟨u, hu, eq⟩ := step v hv
    exact eq.symm.trans (ih u hu)

private theorem tree_of_unique_incoming {V E : Type} (L : Links V E) (level : V → ℕ) (root : V)
    (inc : ∀ e, L.active e → level (L.src e) < level (L.dst e))
    (nr : ∀ e, L.active e → L.dst e ≠ root)
    (oneIn : ∀ v, v ≠ root → ∃! e, L.active e ∧ L.dst e = v) : TreeLinks L := by
  classical
  constructor
  · intro f hf v w
    have h (a) (ha : a ≠ root) : ∃ u, level u < level a ∧ f u = f a := by
      obtain ⟨e, ⟨he, rfl⟩, _⟩ := oneIn a ha
      exact ⟨_, inc e he, hf e he⟩
    exact (labels_constant level f root h v).trans (labels_constant level f root h w).symm
  · intro d
    choose edge spec using fun v hv => (oneIn v hv).exists
    let F (v : V) (rec : ∀ u, (measure level).rel u v → Bool) :=
      if hv : v = root then false else
        let e := edge v hv
        xor (rec (L.src e) ((spec v hv).2 ▸ inc e (spec v hv).1 : level (L.src e) < level v)) (d e)
    let f := (measure level).wf.fix F
    refine ⟨f, ?_⟩
    intro e he
    have hx := nr e he
    have eq : edge (L.dst e) hx = e := (oneIn _ hx).unique (spec _ hx) ⟨he, rfl⟩
    have recEq : f (L.dst e) = xor (f (L.src e)) (d e) := by
      rw [show f (L.dst e) = F (L.dst e) (fun u _ => f u) from WellFounded.fix_eq _ _ _]
      simp [F, hx, eq]
    rw [recEq]
    simp

private abbrev Anchor (A T : Type) := Option A ⊕ T
private abbrev Contact (A T : Type) := A × Bool × Option T

private structure Spine (A T : Type) where
  before : A → Option A
  rank : Option A → ℕ
  earlier : ∀ a, rank (before a) < rank (some a)
  touches : T → A → Bool → Prop
  paired : ∀ a, ∃ b, ∀ s : Bool, ∃ t, ∀ x y, touches t x y ↔ (x = a ∨ x = b) ∧ y = s

private def wires {A T : Type} (P : Spine A T) (on : A → Bool → Bool) :
    Links (Anchor A T) (Contact A T) where
  src e := .inl (P.before e.1)
  dst e := match e.2.2 with
    | none => .inl (some e.1)
    | some t => .inr t
  active e := on e.1 e.2.1 = true ∧ ∀ t ∈ e.2.2, P.touches t e.1 e.2.1

private def EachOnce {A T : Type} (P : Spine A T) (on : A → Bool → Bool) :=
  (∀ a, ∃! s, on a s = true) ∧
    ∀ t, ∃! x : A × Bool, P.touches t x.1 x.2 ∧ on x.1 x.2 = true

private theorem active_contact {A T : Type} (P : Spine A T) (on : A → Bool → Bool)
    (a s t) : (wires P on).active (a, s, some t) ↔
      P.touches t a s ∧ on a s = true := by simp [wires, and_comm]

private theorem active_link {A T : Type} (P : Spine A T) (on : A → Bool → Bool)
    (a s) : (wires P on).active (a, s, none) ↔ on a s = true := by simp [wires]

private theorem wires_of_once {A T : Type} (P : Spine A T) (on : A → Bool → Bool)
    (hit : EachOnce P on) : TreeLinks (wires P on) := by
  classical
  let selected (t) := (hit.2 t).choose
  have which (t) : P.touches t (selected t).1 (selected t).2 ∧
      on (selected t).1 (selected t).2 = true := (hit.2 t).choose_spec.1
  let rank : Anchor A T → ℕ := Sum.elim P.rank (fun t => P.rank (some (selected t).1))
  apply tree_of_unique_incoming _ rank (.inl none)
  · rintro ⟨a, s, _ | t⟩ he
    · exact P.earlier a
    · have eq := (hit.2 t).unique (which t)
        (show P.touches t (a, s).1 (a, s).2 ∧ on (a, s).1 (a, s).2 = true from
          (active_contact P on a s t).mp he)
      change P.rank (P.before a) < P.rank (some (selected t).1)
      rw [eq]
      exact P.earlier a
  · rintro ⟨a, s, _ | t⟩ _ <;> simp [wires]
  · rintro ((_ | a) | t) hn
    · contradiction
    · obtain ⟨s, hs, hu⟩ := hit.1 a
      refine ⟨(a, s, none), ⟨(active_link P on a s).mpr hs, rfl⟩, ?_⟩
      rintro ⟨b, y, _ | u⟩ ⟨he, eq⟩
      · have hba : b = a := Option.some.inj (Sum.inl.inj eq)
        subst b
        rw [hu y ((active_link P on a y).mp he)]
      · contradiction
    · obtain ⟨⟨a, s⟩, hs, hu⟩ := hit.2 t
      refine ⟨(a, s, some t), ⟨(active_contact P on a s t).mpr hs, rfl⟩, ?_⟩
      rintro ⟨b, y, _ | u⟩ ⟨he, eq⟩
      · contradiction
      · have hut : u = t := Sum.inr.inj eq
        subst u
        have hy := hu (b, y) ((active_contact P on b y t).mp he)
        exact congrArg (fun x : A × Bool => (x.1, x.2, some t)) hy

private theorem once_of_wires {A T : Type} (P : Spine A T) (on : A → Bool → Bool)
    (tree : TreeLinks (wires P on)) : EachOnce P on := by
  classical
  have covered (t : T) : ∃ x : A × Bool, P.touches t x.1 x.2 ∧ on x.1 x.2 = true := by
    by_contra miss
    let f (v : Anchor A T) := decide (v = .inr t)
    have eq := tree.1 f (by
      rintro ⟨a, s, _ | u⟩ he
      · simp [f, wires]
      · have hne : u ≠ t := by
          rintro rfl
          exact miss ⟨(a, s), (active_contact P on _ _ _).mp he⟩
        simp [f, wires, hne]) (.inl none) (.inr t)
    simp [f] at eq
  have unique (a : A) (s r : Bool) (hs : on a s = true) (hr : on a r = true) : s = r := by
    obtain ⟨f, hf⟩ := tree.2 (fun e => e.2.1)
    exact (hf (a, s, none) ((active_link P on _ _).mpr hs)).symm.trans
      (hf (a, r, none) ((active_link P on _ _).mpr hr))
  have existsOn (a : A) : ∃ s, on a s = true := by
    obtain ⟨b, pair⟩ := P.paired a
    by_contra no
    have other (s) : on b s = true := by
      obtain ⟨t, ht⟩ := pair s
      obtain ⟨⟨x, y⟩, hx, hy⟩ := covered t
      obtain ⟨h | h, rfl⟩ := (ht x y).mp hx
      · exact (no ⟨y, h ▸ hy⟩).elim
      · exact h ▸ hy
    exact Bool.noConfusion (unique b true false (other true) (other false))
  constructor
  · intro a
    obtain ⟨s, hs⟩ := existsOn a
    exact ⟨s, hs, fun u hu => unique a u s hu hs⟩
  · intro t
    obtain ⟨⟨a, s⟩, ha⟩ := covered t
    refine ⟨(a, s), ha, ?_⟩
    rintro ⟨b, r⟩ hb
    let d (e : Contact A T) := decide (e = (a, s, some t))
    obtain ⟨f, hf⟩ := tree.2 d
    have sameLabel (q : Option A) : f (.inl q) = f (.inl none) := by
      refine labels_constant P.rank (fun u => f (.inl u)) none ?_ q
      rintro (_ | u) hu
      · contradiction
      obtain ⟨m, hm⟩ := existsOn u
      refine ⟨P.before u, P.earlier u, ?_⟩
      have eq := hf (u, m, none) ((active_link P on _ _).mpr hm)
      simpa [wires, d] using eq
    have eval (x y) (hy : P.touches t x y ∧ on x y = true) :
        xor (f (.inl none)) (f (.inr t)) = decide (x = a ∧ y = s) := by
      have eq := hf (x, y, some t) ((active_contact P on _ _ _).mpr hy)
      simpa [wires, d, sameLabel] using eq
    have ht := (eval b r hb).symm.trans (eval a s ha)
    simpa [Prod.ext_iff] using ht

/-! ### Replacing vertices by disjoint trees

A projection assigns each black cell to a vertex of a smaller network. The cells above one
vertex are a rooted tree. The edges between fibers correspond bijectively to active links.
-/

private structure Expansion {V E : Type} (L : Links V E) (b : Site → Bool) where
  proj : Site → V
  root : V → Site
  live : ∀ v, b (root v) = true
  sectionRoot : ∀ v, proj (root v) = v
  parent : Site → Site
  depth : Site → ℕ
  step : ∀ x, b x = true → x ≠ root (proj x) → b (parent x) = true ∧
    Near x (parent x) ∧ proj (parent x) = proj x ∧ depth (parent x) < depth x
  inside : ∀ x y, b x = true → b y = true → Near x y → proj x = proj y →
    (x ≠ root (proj x) ∧ parent x = y) ∨ (y ≠ root (proj y) ∧ parent y = x)
  start : E → Site
  stop : E → Site
  ends : ∀ e, L.active e → b (start e) = true ∧ b (stop e) = true ∧ Near (start e) (stop e) ∧
    proj (start e) = L.src e ∧ proj (stop e) = L.dst e
  outside : ∀ x y, b x = true → b y = true → Near x y → proj x ≠ proj y →
    ∃ e, L.active e ∧ ((start e = x ∧ stop e = y) ∨ (start e = y ∧ stop e = x))
  simple : ∀ e a, L.active e → L.active a → start e = start a → stop e = stop a → e = a

private theorem Expansion.spread {V E : Type} {L : Links V E} {b : Site → Bool}
    (D : Expansion L b) (f : Site → Bool)
    (hf : ∀ p q, b p = true → b q = true → Near p q → D.proj p = D.proj q → f p = f q)
    (x : Site) (hx : b x = true) : f x = f (D.root (D.proj x)) := by
  induction x using (measure D.depth).wf.induction with
  | h x ih =>
    by_cases he : x = D.root (D.proj x)
    · exact congrArg f he
    obtain ⟨hp, hn, hq, hd⟩ := D.step x hx he
    rw [hf x _ hx hp hn hq.symm, ih _ hd hp, hq]

private theorem Expansion.uniform {V E : Type} [Nonempty V] {L : Links V E} {b : Site → Bool}
    (D : Expansion L b) : Uniform b ↔ Linked L := by
  constructor
  · intro h f hf v w
    have hc (x y) (hx : b x = true) (hy : b y = true) (hn : Near x y) :
        f (D.proj x) = f (D.proj y) := by
      by_cases he : D.proj x = D.proj y
      · rw [he]
      obtain ⟨e, ha, hxy⟩ := D.outside x y hx hy hn he
      obtain ⟨_, _, _, hs, ht⟩ := D.ends e ha
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hs, ht, hf e ha]
      · rw [hs, ht, hf e ha]
    simpa [D.sectionRoot] using h.2 (fun x => f (D.proj x)) hc _ _ (D.live v) (D.live w)
  · intro h
    obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨⟨_, D.live v⟩, ?_⟩
    intro f hf p q hp hq
    have rule := D.spread f (fun p q h₁ h₂ h₃ _ => hf p q h₁ h₂ h₃)
    rw [rule p hp, rule q hq]
    refine h (fun v => f (D.root v)) ?_ _ _
    intro e he
    obtain ⟨hx, hy, hn, hs, ht⟩ := D.ends e he
    rw [← hs, ← ht, ← rule _ hx, ← rule _ hy]
    exact hf _ _ hx hy hn

private theorem Expansion.integrate_fibers {V E : Type} {L : Links V E} {b : Site → Bool}
    (D : Expansion L b) (d : Site → Site → Bool) :
    ∃ g : Site → Bool, ∀ x y, b x = true → b y = true → Near x y → D.proj x = D.proj y →
      xor (g x) (g y) = xor (d x y) (d y x) := by
  classical
  let F (x : Site) (rec : ∀ y, (measure D.depth).rel y x → Bool) :=
    if h : b x = true ∧ x ≠ D.root (D.proj x) then
      xor (rec (D.parent x) (D.step x h.1 h.2).2.2.2) (xor (d x (D.parent x)) (d (D.parent x) x))
    else false
  let g := (measure D.depth).wf.fix F
  have step (x) (hx : b x = true) (hn : x ≠ D.root (D.proj x)) :
      xor (g x) (g (D.parent x)) = xor (d x (D.parent x)) (d (D.parent x) x) := by
    rw [show g x = F x (fun y _ => g y) from WellFounded.fix_eq _ _ _]
    simp [F, hx, hn, Bool.xor_left_comm, Bool.xor_comm]
  refine ⟨g, ?_⟩
  intro x y hx hy hn eq
  rcases D.inside _ _ hx hy hn eq with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact step x hx h
  · simpa [Bool.xor_comm] using step y hy h

private theorem Expansion.complete {V E : Type} {L : Links V E} {b : Site → Bool}
    (D : Expansion L b) (h : Independent L) : Integrable b := by
  intro d
  obtain ⟨g, hg⟩ := D.integrate_fibers d
  let flip (x y : Site) := xor (xor (d x y) (d y x)) (xor (g x) (g y))
  obtain ⟨f, hf⟩ := h (fun e => flip (D.start e) (D.stop e))
  refine ⟨fun x => xor (f (D.proj x)) (g x), ?_⟩
  intro x y hx hy hn
  have eq : xor (f (D.proj x)) (f (D.proj y)) = flip x y := by
    by_cases he : D.proj x = D.proj y
    · unfold flip
      rw [he, hg x y hx hy hn he, Bool.xor_self, Bool.xor_self]
    obtain ⟨e, ha, hxy⟩ := D.outside x y hx hy hn he
    obtain ⟨_, _, _, hs, ht⟩ := D.ends e ha
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hs, ht, hf e ha]
    · rw [hs, ht, Bool.xor_comm, hf e ha]
      simp only [flip, Bool.xor_comm]
  have rearrange (a b c d u v : Bool) (e : xor a b = xor (xor u v) (xor c d)) :
      xor (xor a c) (xor b d) = xor u v := by
    revert a b c d u v
    decide
  exact rearrange _ _ _ _ _ _ eq

private theorem Expansion.sound {V E : Type} {L : Links V E} {b : Site → Bool}
    (D : Expansion L b) (h : Integrable b)
    (dir : ∀ e a, L.src e = L.dst a → L.dst e ≠ L.src a) : Independent L := by
  classical
  intro d
  let marks (x y : Site) := ∃ e, L.active e ∧ D.start e = x ∧ D.stop e = y ∧ d e = true
  obtain ⟨g, hg⟩ := h (fun x y => decide (marks x y))
  have different (x y) (m : marks x y) : D.proj x ≠ D.proj y := by
    obtain ⟨e, he, rfl, rfl, _⟩ := m
    obtain ⟨_, _, _, hs, ht⟩ := D.ends e he
    rw [hs, ht]
    exact fun heq => dir e e heq heq.symm
  have sameValue (x y) (hx : b x = true) (hy : b y = true) (hn : Near x y)
      (he : D.proj x = D.proj y) : g x = g y := by
    have m₁ : ¬marks x y := fun m => different _ _ m he
    have m₂ : ¬marks y x := fun m => different _ _ m he.symm
    simpa [m₁, m₂] using hg x y hx hy hn
  refine ⟨fun v => g (D.root v), ?_⟩
  intro e he
  obtain ⟨hx, hy, hn, hs, ht⟩ := D.ends e he
  have yes : marks (D.start e) (D.stop e) ↔ d e = true := by
    refine ⟨?_, fun hd => ⟨e, he, rfl, rfl, hd⟩⟩
    rintro ⟨a, ha, h₁, h₂, hd⟩
    exact D.simple a e ha he h₁ h₂ ▸ hd
  have no : ¬marks (D.stop e) (D.start e) := by
    rintro ⟨a, ha, h₁, h₂, _⟩
    obtain ⟨_, _, _, asrc, adst⟩ := D.ends a ha
    rw [h₁, ht] at asrc
    rw [h₂, hs] at adst
    exact dir e a adst asrc
  change xor (g (D.root (L.src e))) (g (D.root (L.dst e))) = d e
  rw [← hs, ← ht, ← D.spread g sameValue _ hx, ← D.spread g sameValue _ hy]
  simpa [yes, no] using hg _ _ hx hy hn

private theorem collapse_iff {A T : Type} (P : Spine A T) (on : A → Bool → Bool)
    {h w : ℕ} {b : Site → Bool} (hb : Framed h w b) (D : Expansion (wires P on) b) :
    ((network h w b true).Connected ∧ Forest b) ↔ EachOnce P on := by
  rw [connected_iff_uniform hb, D.uniform]
  constructor
  · rintro ⟨hc, hf⟩
    refine once_of_wires P on ⟨hc, D.sound (integrable_of_forest hb hf) ?_⟩
    rintro ⟨a, x, _ | r⟩ ⟨b, y, _ | s⟩ h₁ h₂ <;>
      simp only [wires, Sum.inl.injEq, reduceCtorEq] at h₁ h₂
    have ha := P.earlier a
    have hb := P.earlier b
    rw [h₁] at ha
    rw [← h₂] at hb
    omega
  · intro hit
    obtain ⟨conn, ind⟩ := wires_of_once P on hit
    exact ⟨conn, forest_of_integrable (D.complete ind)⟩

/-! ### Local order of the selectors

Each run represents one signal. The two sides alternate polarity within a run. Consecutive
selectors in the run are tested together on at least one side, so the signal is copied to
every occurrence. The order keeps the ten tests noncrossing on each side of the row.
-/

private abbrev Slot := Fin 106
private abbrev Signal := Fin 15

private def signal (x : Slot) : Signal :=
  ([0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5,
    6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12,
    13, 13, 13, 14, 14, 14] : List Signal).getD (x.val / 2) 0

private def firstSlot (x : Signal) : Slot :=
  ([0, 10, 16, 22, 28, 38, 48, 54, 60, 66, 76, 82, 88, 94, 100] : List Slot).getD x 0

private def positive (x : Slot) : Bool := decide (x.val % 2 = 0)

private def selected (f : Signal → Bool) (x : Slot) (s : Bool) : Bool :=
  decide (f (signal x) = decide (positive x = s))

private def tieSide (x : Slot) (s : Bool) := positive x = true ∨
  s = !([1, 11, 23, 29, 31, 33, 35, 39, 49, 61, 67, 83, 89, 91, 95, 101] : List ℕ).contains x.val

private def Copies (u : Slot → Bool → Bool) : Prop :=
  ∀ x y : Slot, x.val + 1 = y.val → signal x = signal y →
    ∀ s, tieSide x s → u x s ≠ u y s

private theorem copies_iff (u : Slot → Bool → Bool) (hu : ∀ x, ∃! s, u x s = true) :
    Copies u ↔ ∃ f, u = selected f := by
  have alt (x y : Slot) (h : x.val + 1 = y.val) : positive y = !positive x := by
    rw [Bool.eq_iff_iff]
    simp only [positive, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  constructor
  · intro hc
    let f (k) := u (firstSlot k) true
    have inv (x : Slot) : u x false = !u x true := by
      obtain ⟨s, hs, h⟩ := hu x
      have hne : u x false = true → u x true = true → False := fun a b =>
        Bool.noConfusion ((h _ a).trans (h _ b).symm)
      cases s <;> grind
    have value (x : Slot) : u x true = decide (f (signal x) = positive x) := by
      induction x using (measure (fun i : Slot => i.val)).wf.induction with
      | h x ih =>
        have next : ∀ i : Slot, (i = firstSlot (signal i) ∧ positive i = true) ∨
            (0 < i.val ∧ signal ⟨i.val - 1, by omega⟩ = signal i) := by decide +kernel
        rcases next x with ⟨he, hp⟩ | ⟨hlt, hsig⟩
        · rw [hp]
          simp only [f]
          simpa using congrArg (fun z => u z true) he
        · let y : Slot := ⟨x.val - 1, by omega⟩
          have hy : y.val + 1 = x.val := Nat.sub_add_cancel hlt
          have hs : signal y = signal x := hsig
          have hv := ih y (show y.val < x.val by omega)
          have ht := alt y x hy
          have flip : u y true ≠ u x true := by
            obtain ⟨s, h⟩ : ∃ s, tieSide y s := ⟨_, Or.inr rfl⟩
            have := hc y x hy hs s h
            cases s
            · intro e
              apply this
              rw [inv y, inv x, e]
            · exact this
          rw [hs] at hv
          cases e : f (signal x) <;> cases h : positive y <;> grind
    refine ⟨f, ?_⟩
    funext x s
    cases s <;> simp only [selected, inv, value] <;>
      cases f (signal x) <;> cases positive x <;> decide
  · rintro ⟨f, rfl⟩ x y h hs s _
    simp only [selected, hs, alt x y h]
    cases f (signal y) <;> cases positive x <;> cases s <;> decide

private def LocalTests (hit : Bool) (u : Slot → Bool → Bool) :=
  one (u 29 true) (u 22 true) (u 10 true) ∧
  one (u 8 false) (u 17 false) (u 15 false) ∧
  one (u 42 false) (u 21 false) (u 27 false) ∧
  one (u 37 true) (u 94 true) (u 92 true) ∧
  one (u 39 true) (u 82 true) (u 88 true) ∧
  one (u 80 false) (u 87 false) (u 99 false) ∧
  one (u 4 false) (u 65 false) (u 59 false) ∧
  one (u 46 false) (u 53 false) (u 55 false) ∧
  one (u 67 true) (u 48 true) (u 60 true) ∧
  one (hit && u 75 false) (u 77 false) (u 104 false)

private def Tests (hit : Bool) (f : Signal → Bool) :=
  one (!f 4) (f 3) (f 1) ∧ one (!f 0) (f 2) (f 1) ∧ one (!f 5) (f 2) (f 3) ∧
  one (!f 4) (f 13) (f 12) ∧ one (!f 5) (f 11) (f 12) ∧ one (!f 10) (f 11) (f 13) ∧
  one (!f 0) (f 8) (f 7) ∧ one (!f 5) (f 6) (f 7) ∧ one (!f 9) (f 6) (f 8) ∧
  one (hit && f 9) (f 10) (!f 14)

private theorem local_iff (hit : Bool) (f : Signal → Bool) : LocalTests hit (selected f) ↔
    Tests hit f := by
  simp +ground [LocalTests, Tests, selected, signal, positive]

private def GatesAt (hit n w s r : Bool) (u : Slot → Bool → Bool) :=
  (∀ x, ∃! t, u x t = true) ∧ Copies u ∧ LocalTests hit u ∧
  n = u 32 true ∧ (!w) = u 1 true ∧ (!s) = u 70 false ∧ r = u 100 true

private theorem local_ports (f : Signal → Bool) :
    selected f 32 true = f 4 ∧ selected f 1 true = !f 0 ∧
    selected f 70 false = !f 9 ∧ selected f 100 true = f 14 := by
  simp +ground [selected, signal, positive]

private theorem gate_slots (hit n w s r : Bool) :
    gate hit n w s r ↔ ∃ u, GatesAt hit n w s r u := by
  constructor
  · rintro ⟨o, e, ⟨p, q, a, ha⟩, ⟨u, v, b, hb⟩, ⟨x, y, c, hc⟩, hend⟩
    let f (k : Signal) := [w, a, p, q, n, o, x, c, y, s, e, u, b, v, r].getD k false
    have well (i : Slot) : ∃! t, selected f i t = true := by
      unfold selected
      cases f (signal i) <;> cases positive i <;> simp
    have checks : Tests hit f := by
      exact ⟨ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, hc.1, hc.2.1, hc.2.2, hend⟩
    obtain ⟨hn, hw, hs, hr⟩ := local_ports f
    exact ⟨selected f, well, (copies_iff _ well).mpr ⟨f, rfl⟩, (local_iff _ _).mpr checks,
      hn.symm, hw.symm, hs.symm, hr.symm⟩
  · rintro ⟨u, well, hc, htests, hn, hw, hs, hr⟩
    obtain ⟨f, rfl⟩ := (copies_iff _ well).mp hc
    obtain ⟨a, b, c, d, e, g, k, l, m, z⟩ := (local_iff _ f).mp htests
    obtain ⟨p, q, x, y⟩ := local_ports f
    have hw' : w = f 0 := by simpa using congrArg (!·) (hw.trans q)
    have hs' : s = f 9 := by simpa using congrArg (!·) (hs.trans x)
    rw [hn.trans p, hw', hs', hr.trans y]
    exact ⟨f 5, f 10, ⟨f 2, f 3, f 1, a, b, c⟩, ⟨f 11, f 13, f 12, d, e, g⟩,
      ⟨f 6, f 8, f 7, k, l, m⟩, z⟩

/-! ### Connecting the counter cells -/

private abbrev Loc (m n : ℕ) := Fin m × Fin n
private abbrev Position (m n : ℕ) := Loc m n × Slot
private abbrev Setting (m n : ℕ) := Position m n → Bool → Bool

private def place {m n : ℕ} (u : Setting m n) (p : Loc m n) (a : Slot) (s : Bool) :=
  u (p, a) s

private def Coherent (rs : Rows) (cs : List ℕ) (u : Setting rs.length cs.length) :=
  ∀ i : Fin rs.length, ∀ j : Fin cs.length,
    (∀ x, ∃! t, place u (i, j) x t = true) ∧ Copies (place u (i, j)) ∧
    LocalTests (incident rs cs i j) (place u (i, j)) ∧
    (j.val = 0 → place u (i, j) 1 true = true) ∧
    (j.val + 1 = cs.length → place u (i, j) 100 true = true) ∧
    (∀ k : Fin cs.length, j.val + 1 = k.val → place u (i, j) 100 true ≠ place u (i, k) 1 true) ∧
    (∀ l : Fin rs.length, i.val + 1 = l.val → place u (i, j) 70 false ≠ place u (l, j) 32 true)

private theorem coherent_of_circuit {rs : Rows} {cs : List ℕ} (hc : Circuit rs cs) :
    ∃ u, Coherent rs cs u := by
  obtain ⟨v, a, hc⟩ := hc
  have step (i : Fin rs.length) (j : Fin cs.length) :=
    (gate_slots _ _ _ _ _).mp ((hc i i.isLt).2.2 j j.isLt)
  choose u hu using step
  refine ⟨fun p => u p.1.1 p.1.2 p.2, ?_⟩
  intro i j
  obtain ⟨h₁, h₂, h₃, _, h₄, h₅, h₆⟩ := hu i j
  refine ⟨h₁, h₂, h₃, ?_, ?_, ?_, ?_⟩
  · intro hj
    rw [hj, (hc i i.isLt).1] at h₄
    exact h₄.symm
  · intro hj
    rw [hj, (hc i i.isLt).2.1] at h₆
    exact h₆.symm
  · intro k hk
    change u i j 100 true ≠ u i k 1 true
    rw [← h₆, ← (hu i k).2.2.2.2.1, hk]
    simp
  · intro l hl
    change u i j 70 false ≠ u l j 32 true
    rw [← h₅, ← (hu l j).2.2.2.1, hl]
    simp

private theorem circuit_of_coherent {rs : Rows} {cs : List ℕ} (hm : rs ≠ []) (hn : cs ≠ [])
    {u : Setting rs.length cs.length} (hu : Coherent rs cs u) : Circuit rs cs := by
  have hm' := List.length_pos_of_ne_nil hm
  have hn' := List.length_pos_of_ne_nil hn
  let v (i j : ℕ) := if hj : j < cs.length then
      if hi : i < rs.length then place u (⟨i, hi⟩, ⟨j, hj⟩) 32 true
      else !place u (⟨rs.length - 1, by omega⟩, ⟨j, hj⟩) 70 false
    else false
  let a (i j : ℕ) := if hi : i < rs.length then
      if hj : j < cs.length then !place u (⟨i, hi⟩, ⟨j, hj⟩) 1 true else true
    else false
  refine ⟨v, a, ?_⟩
  intro i hi
  let p : Fin rs.length := ⟨i, hi⟩
  have zero := (hu p ⟨0, hn'⟩).2.2.2.1 rfl
  refine ⟨by simpa [a, hi, hn', p] using zero, by simp [a, hi], ?_⟩
  intro j hj
  let q : Fin cs.length := ⟨j, hj⟩
  obtain ⟨first, copy, localTest, _, last, horizontal, vertical⟩ := hu p q
  refine (gate_slots _ _ _ _ _).mpr ⟨place u (p, q), first, copy, localTest, ?_, ?_, ?_, ?_⟩
  · simp [v, hi, hj, p, q]
  · simp [a, hi, hj, p, q]
  · by_cases ht : i + 1 < rs.length
    · have ne := vertical ⟨i + 1, ht⟩ rfl
      simp only [v, hj, ht, ↓reduceDIte]
      change (!place u (⟨i + 1, ht⟩, q) 32 true) = place u (p, q) 70 false
      grind
    · have eq : (⟨rs.length - 1, by omega⟩ : Fin rs.length) = p := Fin.ext (by simp [p]; omega)
      simp [v, hj, ht, eq, q]
  · by_cases ht : j + 1 < cs.length
    · have ne := horizontal ⟨j + 1, ht⟩ rfl
      simp only [a, hi, ht, ↓reduceDIte]
      change (!place u (p, ⟨j + 1, ht⟩) 1 true) = place u (p, q) 100 true
      grind
    · simpa [a, hi, ht] using (last (by simp [q]; omega)).symm

private inductive Probe (m n : ℕ) where
  | copy (p : Loc m n) (x y : Slot) (s : Bool) (step : x.val + 1 = y.val)
      (eq : signal x = signal y) (side : tieSide x s)
  | test (p : Loc m n) (k : Fin 10)
  | start (p : Loc m n) (first : p.2.val = 0)
  | stop (p : Loc m n) (last : p.2.val + 1 = n)
  | right (p : Loc m n) (j : Fin n) (next : p.2.val + 1 = j.val)
  | down (p : Loc m n) (i : Fin m) (next : p.1.val + 1 = i.val)

private def testSlots (hit : Bool) : Fin 10 → List Slot × Bool
  | 0 => ([29, 22, 10], true)
  | 1 => ([8, 17, 15], false)
  | 2 => ([42, 21, 27], false)
  | 3 => ([37, 94, 92], true)
  | 4 => ([39, 82, 88], true)
  | 5 => ([80, 87, 99], false)
  | 6 => ([4, 65, 59], false)
  | 7 => ([46, 53, 55], false)
  | 8 => ([67, 48, 60], true)
  | 9 => (if hit then [75, 77, 104] else [77, 104], false)

private def contacts {m n : ℕ} (hit : Loc m n → Bool) : Probe m n → List (Position m n) × Bool
  | .copy p x y s _ _ _ => ([(p, x), (p, y)], s)
  | .test p k => let pair := testSlots (hit p) k; (pair.1.map (p, ·), pair.2)
  | .start p _ => ([(p, 1)], true)
  | .stop p _ => ([(p, 100)], true)
  | .right p j _ => ([(p, 100), ((p.1, j), 1)], true)
  | .down p i _ => ([(p, 70), ((i, p.2), 32)], false)

private def reads {m n : ℕ} (hit : Loc m n → Bool) (t : Probe m n)
    (x : Position m n) (s : Bool) : Prop :=
  match t with
  | .down p i _ => (x = (p, 70) ∧ s = false) ∨ (x = ((i, p.2), 32) ∧ s = true)
  | _ => x ∈ (contacts hit t).1 ∧ s = (contacts hit t).2

private def previous {m n : ℕ} (a : Position m n) : Option (Position m n) :=
  if hx : a.2.val = 0 then
    if hj : a.1.2.val = 0 then none else some ((a.1.1, ⟨a.1.2.val - 1, by omega⟩), 105)
  else some (a.1, ⟨a.2.val - 1, by omega⟩)

private def distance {m n : ℕ} : Option (Position m n) → ℕ
  | none => 0
  | some a => 106 * a.1.2.val + a.2.val + 1

private def rowSpine {m n : ℕ} (hit : Loc m n → Bool) : Spine (Position m n) (Probe m n) where
  before := previous
  rank := distance
  earlier := by
    intro a
    unfold previous
    split_ifs <;> simp only [distance] <;> omega
  touches := reads hit
  paired := by
    rintro ⟨p, x⟩
    let a : Slot := ⟨2 * (x.val / 2), by omega⟩
    let b : Slot := ⟨2 * (x.val / 2) + 1, by omega⟩
    have ab : a.val + 1 = b.val := rfl
    have ha : positive a = true := by simp [positive, a]
    have he : signal a = signal b := by
      have h : a.val / 2 = b.val / 2 := by simp only [a, b]; omega
      unfold signal
      rw [h]
    have option : x = a ∨ x = b := by simp only [Fin.ext_iff, a, b]; omega
    rcases option with h | h
    · refine ⟨(p, b), fun s => ⟨.copy p a b s ab he (.inl ha), ?_⟩⟩
      intro z t
      simp [reads, contacts, h]
    · refine ⟨(p, a), fun s => ⟨.copy p a b s ab he (.inl ha), ?_⟩⟩
      intro z t
      simp [reads, contacts, h, or_comm]

private def weighs {A : Type} (u : A → Bool → Bool) (a : List A × Bool) :=
  ∃! x : A × Bool, (x.1 ∈ a.1 ∧ x.2 = a.2) ∧ u x.1 x.2 = true

private theorem weighs_single {A : Type} (u : A → Bool → Bool) (a : A) (s : Bool) :
    weighs u ([a], s) ↔ u a s = true := by
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hv⟩, _⟩
    have he : x = a := List.mem_singleton.mp hx
    change y = s at hy
    exact he ▸ hy ▸ hv
  · intro hu
    refine ⟨(a, s), ⟨⟨by simp, rfl⟩, hu⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, _⟩
    exact Prod.ext (List.mem_singleton.mp hx) hy

private theorem weighs_pair {A : Type} (u : A → Bool → Bool) (a b : A) (s : Bool) (h : a ≠ b) :
    weighs u ([a, b], s) ↔ u a s ≠ u b s := by
  simp only [weighs, ExistsUnique, Prod.forall, Prod.exists, Prod.mk.injEq, List.mem_cons,
    List.not_mem_nil, or_false]
  cases ha : u a s <;> cases hb : u b s <;> grind

private theorem weighs_three {A : Type} (u : A → Bool → Bool) (a b c : A) (s : Bool)
    (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : b ≠ c) :
    weighs u ([a, b, c], s) ↔ one (u a s) (u b s) (u c s) := by
  simp only [weighs, ExistsUnique, Prod.forall, Prod.exists, Prod.mk.injEq, List.mem_cons,
    List.not_mem_nil, or_false, one]
  cases ha : u a s <;> cases hb : u b s <;> cases hc : u c s <;> grind

private theorem weighs_local {m n : ℕ} (hit : Loc m n → Bool) (u : Setting m n) (p : Loc m n) :
    (∀ k : Fin 10, weighs u (contacts hit (.test p k))) ↔ LocalTests (hit p) (place u p) := by
  have two (x y : Slot) (s : Bool) (h : x ≠ y) :=
    weighs_pair u (p, x) (p, y) s (by simpa using h)
  have three (x y z : Slot) (s : Bool) (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :=
    weighs_three u (p, x) (p, y) (p, z) s (by simpa using a) (by simpa using b) (by simpa using c)
  have last (x y : Bool) : one false x y ↔ x ≠ y := by unfold one; cases x <;> cases y <;> decide
  simp only [contacts, Fin.forall_fin_succ, Fin.forall_fin_zero]
  cases hh : hit p <;>
    simp +ground [testSlots, place, LocalTests, two, three, last]

private def pass {m n : ℕ} (hit : Loc m n → Bool) (u : Setting m n) (t : Probe m n) :=
  ∃! x : Position m n × Bool, reads hit t x.1 x.2 ∧ u x.1 x.2 = true

private theorem vertical_pass {m n : ℕ} (hit : Loc m n → Bool) (u : Setting m n)
    (p : Loc m n) (i : Fin m) (h : p.1.val + 1 = i.val) :
    pass hit u (.down p i h) ↔ u (p, 70) false ≠ u ((i, p.2), 32) true := by
  simp only [pass, reads, ExistsUnique, Prod.forall, Prod.exists, Prod.mk.injEq]
  cases a : u (p, 70) false <;> cases b : u ((i, p.2), 32) true <;> grind

private def incidence (rs : Rows) (cs : List ℕ) (p : Loc rs.length cs.length) :=
  incident rs cs p.1 p.2

private theorem once_iff_coherent (rs : Rows) (cs : List ℕ) (u : Setting rs.length cs.length) :
    EachOnce (rowSpine (incidence rs cs)) u ↔ Coherent rs cs u := by
  let hit := incidence rs cs
  have copy (p : Loc rs.length cs.length) (x y : Slot) (s) (a : x.val + 1 = y.val)
      (b : signal x = signal y) (c : tieSide x s) :
      pass hit u (.copy p x y s a b c) ↔ place u p x s ≠ place u p y s :=
    weighs_pair u (p, x) (p, y) s (by
      intro eq
      have he : x = y := congrArg Prod.snd eq
      subst y
      omega)
  have right (p : Loc rs.length cs.length) (j : Fin cs.length) (h : p.2.val + 1 = j.val) :
      pass hit u (.right p j h) ↔ place u p 100 true ≠ place u (p.1, j) 1 true :=
    weighs_pair u (p, 100) ((p.1, j), 1) true (by simp)
  change ((∀ a, ∃! s, u a s = true) ∧ ∀ t, pass hit u t) ↔ _
  constructor
  · rintro ⟨all, valid⟩ i j
    refine ⟨fun x => all ((i, j), x), ?_, (weighs_local hit u (i, j)).mp
      (fun k => valid (.test (i, j) k)), ?_, ?_, ?_, ?_⟩
    · exact fun x y a b s c => (copy (i, j) x y s a b c).mp (valid _)
    · exact fun h => (weighs_single u ((i, j), 1) true).mp (valid (.start (i, j) h))
    · exact fun h => (weighs_single u ((i, j), 100) true).mp (valid (.stop (i, j) h))
    · exact fun k h => (right (i, j) k h).mp (valid _)
    · exact fun l h => (vertical_pass hit u (i, j) l h).mp (valid _)
  · intro h
    refine ⟨fun a => (h a.1.1 a.1.2).1 a.2, ?_⟩
    rintro (⟨p, x, y, s, a, b, c⟩ | ⟨p, k⟩ | ⟨p, a⟩ | ⟨p, a⟩ | ⟨p, j, a⟩ | ⟨p, i, a⟩)
    · exact (copy p x y s a b c).mpr ((h p.1 p.2).2.1 x y a b s c)
    · exact (weighs_local hit u p).mpr (h p.1 p.2).2.2.1 k
    · exact (weighs_single u (p, 1) true).mpr ((h p.1 p.2).2.2.2.1 a)
    · exact (weighs_single u (p, 100) true).mpr ((h p.1 p.2).2.2.2.2.1 a)
    · exact (right p j a).mpr ((h p.1 p.2).2.2.2.2.2.1 j a)
    · exact (vertical_pass hit u p i a).mpr ((h p.1 p.2).2.2.2.2.2.2 i a)

private theorem matrix_iff_once (rs : Rows) (cs : List ℕ) (hm : rs ≠ []) (hn : cs ≠ [])
    (nd : cs.Nodup) : MatrixHits rs cs ↔ ∃ u, EachOnce (rowSpine (incidence rs cs)) u := by
  rw [← circuit_iff rs cs nd]
  simp only [once_iff_coherent]
  exact ⟨coherent_of_circuit, fun ⟨_, h⟩ => circuit_of_coherent hm hn h⟩

private theorem grid_correct (rs : Rows) (cs : List ℕ) (hm : rs ≠ []) (hn : cs ≠ [])
    (nd : cs.Nodup) (h w : ℕ) (clue : Site → ℕ) (color : Setting rs.length cs.length → Site → Bool)
    (border : ∀ p, InBox h w p → ¬Inner h w p → clue p = 2)
    (bound : ∀ p, InBox h w p → clue p ≤ 2)
    (patterns : ∀ b, (Framed h w b ∧ Matches h w clue b ∧ Regular h w b) ↔ ∃ u, b = color u)
    (trees : ∀ u, Nonempty (Expansion (wires (rowSpine (incidence rs cs)) u) (color u))) :
    WellFormed (puzzle h w clue) ∧ (YinYangFeasible (puzzle h w clue) ↔ MatrixHits rs cs) := by
  refine ⟨puzzle_wellFormed bound, ?_⟩
  rw [puzzle_iff border, matrix_iff_once rs cs hm hn nd]
  constructor
  · rintro ⟨b, frameB, eq, reg, conn, forest⟩
    obtain ⟨u, rfl⟩ := (patterns b).mp ⟨frameB, eq, reg⟩
    obtain ⟨D⟩ := trees u
    exact ⟨u, (collapse_iff _ _ frameB D).mp ⟨conn, forest⟩⟩
  · rintro ⟨u, hit⟩
    obtain ⟨frameB, eq, reg⟩ := (patterns _).mpr ⟨u, rfl⟩
    obtain ⟨D⟩ := trees u
    exact ⟨color u, frameB, eq, reg, (collapse_iff _ _ frameB D).mpr hit⟩

/-! ### Coordinates of an emitted tile -/

private theorem indexed {α : Type} (xs : List α) (d : α) :
    xs.zipIdx = (List.range xs.length).map fun i => (xs.getD i d, i) := by
  apply List.ext_getElem
  · simp
  intro i hi _
  have h : i < xs.length := by simpa using hi
  simp [List.getElem_zipIdx, List.getD, h]

private theorem blocks {α : Type} (n k : ℕ) (hk : 0 < k) (f : ℕ → ℕ → α) :
    (List.range n).flatMap (fun i => (List.range k).map (f i)) =
      (List.range (k * n)).map (fun j => f (j / k) (j % k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add,
      List.map_append, List.map_map, List.flatMap_singleton]
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    have div : (k * n + j) / k = n := by
      rw [Nat.add_comm, Nat.add_mul_div_left j n hk, Nat.div_eq_of_lt hj', Nat.zero_add]
    simp [div, Nat.mod_eq_of_lt hj']

private abbrev Picture := Bool → Bool → Bool → Bool → Bool → Site → ℕ

private def cutTile (a b : ℕ) (t : Picture) : Tile := fun hit north south west east =>
  (List.range a).map fun i => (List.range b).map fun j => t hit north south west east (i, j)

private def cellClue (rs : Rows) (cs : List ℕ) (a b : ℕ) (t : Picture) (p : Site) : ℕ :=
  if p.1 < a * rs.length ∧ p.2 < b * cs.length then
    let i := p.1 / a
    let j := p.2 / b
    t (incident rs cs i j) (decide (0 < i)) (decide (i + 1 < rs.length)) (decide (0 < j))
      (decide (j + 1 < cs.length)) (p.1 % a, p.2 % b)
  else 2

private theorem emit_eq (rs : Rows) (cs : List ℕ) (a b : ℕ) (t : Picture)
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < rs.length) (hn : 0 < cs.length) :
    emit a b (cutTile a b t) (rs, cs) =
      puzzle (a * rs.length - 1) (b * cs.length - 1) (cellClue rs cs a b t) := by
  have ha' : a * rs.length - 1 + 2 = a * rs.length + 1 := by have := Nat.mul_pos ha hm; omega
  have hb' : b * cs.length - 1 + 2 = b * cs.length + 1 := by have := Nat.mul_pos hb hn; omega
  unfold puzzle emit
  simp only [ha', hb']
  rw [List.range_succ (n := a * rs.length), List.map_append, indexed rs [],
    List.flatMap_map, blocks _ a ha (fun i => emitRow (cutTile a b t) rs.length cs
      (rs.getD i [], i))]
  congr 2
  · apply List.map_congr_left
    intro i hi
    have h := List.mem_range.mp hi
    rw [List.range_succ, List.map_append]
    unfold emitRow
    rw [indexed cs 0, List.flatMap_map]
    simp only [cutTile, List.getD, List.getElem?_map, List.getElem?_range,
      Nat.mod_lt i ha, Option.map_some, Option.getD_some]
    rw [blocks _ b hb]
    congr 1
    · apply List.map_congr_left
      intro j hj
      simp [cellClue, h, List.mem_range.mp hj, incident, List.getD]
    · simp [cellClue]
  · simp [cellClue, List.map_const']

/-! ### Seven-by-seven tiles with centered ports

A fixed tile is a comb with a subset of its four boundary tips. A selector has an inner
port, an east port, and one or both of the two remaining ports. The lower row reflects the
upper row. Rotate the three-way mask when the omitted port is the outer one.
-/

private inductive Piece where
  | comb (n e s w : Bool)
  | fork (upper four turn : Bool)

private def comb (n e s w : Bool) (i j : ℕ) :=
  if i = 0 then decide (j = 3) && n else if i = 6 then decide (j = 3) && s else
  if j = 0 then decide (i = 3) && w else if j = 6 then decide (i = 3) && e else
  decide (i = 5 ∨ j % 2 = 1)

private def orient (upper turn : Bool) (f : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  let r := if upper then i else 6 - i
  if turn then f (6 - j) r else f r j

private def restore (upper turn : Bool) (f : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  let rev (x : ℕ) := if upper then x else 6 - x
  if turn then f (rev j) (6 - i) else f (rev i) j

private def paint : Piece → Bool → ℕ → ℕ → Bool
  | .comb n e s w, _ => comb n e s w
  | .fork up four turn, on => orient up turn (mask four on)

private def stripClue (piece : Piece) (i j : ℕ) :=
  if paint piece false i j = paint piece true i j then
    if paint piece true i j then 1 else 2
  else 0

private theorem valid_paint (piece : Piece) (on : Bool) (i j : ℕ) (hi : i < 6) (hj : j < 6) :
    validSquare (paint piece on) i j := by
  cases piece with
  | comb n e s w =>
    have h : ∀ n e s w : Bool, ∀ i j : Fin 6, validSquare (comb n e s w) i j := by
      unfold validSquare
      decide +kernel
    exact h n e s w ⟨i, hi⟩ ⟨j, hj⟩
  | fork up four turn =>
    have ir : 6 - i = 5 - i + 1 := by omega
    have jr : 6 - j = 5 - j + 1 := by omega
    have r (x y : ℕ) (h₁ : x < 6) (h₂ : y < 6) := mask_regular four on ⟨x, h₁⟩ ⟨y, h₂⟩
    cases up <;> cases turn
    · have e := r (5 - i) j (by omega) hj
      simp only [paint, orient, Bool.false_eq_true, ↓reduceIte, validSquare, ir,
        show 6 - (i + 1) = 5 - i by omega] at *
      grind
    · have e := r (5 - j) (5 - i) (by omega) (by omega)
      simp only [paint, orient, Bool.false_eq_true, ↓reduceIte, validSquare, ir, jr,
        show 6 - (i + 1) = 5 - i by omega, show 6 - (j + 1) = 5 - j by omega] at *
      grind
    · exact r i j hi hj
    · have e := r (5 - j) i (by omega) hi
      simp only [paint, orient, ↓reduceIte, validSquare, jr,
        show 6 - (j + 1) = 5 - j by omega] at *
      grind

private theorem restore_regular (up turn : Bool) {c : ℕ → ℕ → Bool}
    (reg : ∀ i < 6, ∀ j < 6, validSquare c i j) :
    ∀ i < 6, ∀ j < 6, validSquare (restore up turn c) i j := by
  intro i hi j hj
  have ir : 6 - i = 5 - i + 1 := by omega
  have jr : 6 - j = 5 - j + 1 := by omega
  have hr := reg (5 - i) (by omega) j hj
  have ht := reg (5 - j) (by omega) (5 - i) (by omega)
  have hu := reg j hj (5 - i) (by omega)
  have hv := reg i hi j hj
  cases up <;> cases turn <;>
    simp only [restore, validSquare, Bool.false_eq_true, ↓reduceIte, ir, jr,
      show 6 - (i + 1) = 5 - i by omega, show 6 - (j + 1) = 5 - j by omega] at hr ht hu hv ⊢ <;>
    grind

private theorem pin_iff (piece : Piece) (i j : ℕ) (x : Bool) :
    ((stripClue piece i j = 1 → x = true) ∧ (stripClue piece i j = 2 → x = false)) ↔
      (paint piece true i j = paint piece false i j → x = paint piece true i j) := by
  unfold stripClue
  cases paint piece false i j <;> cases paint piece true i j <;> cases x <;> decide

private theorem piece_states (piece : Piece) (c : ℕ → ℕ → Bool)
    (pin : ∀ i < 7, ∀ j < 7,
      paint piece true i j = paint piece false i j → c i j = paint piece true i j)
    (reg : ∀ i < 6, ∀ j < 6, validSquare c i j) :
    ∃ on, ∀ i < 7, ∀ j < 7, c i j = paint piece on i j := by
  cases piece with
  | comb n e s w => exact ⟨true, fun i hi j hj => pin i hi j hj rfl⟩
  | fork up four turn =>
    have agree : Pinned four (restore up turn c) := by
      intro i hi j hj h
      have act (a b) (ha : a < 7) (hb : b < 7) := pin a ha b hb
      have h₁ := act i j hi hj
      have h₂ := act (6 - i) j (by omega) hj
      have h₃ := act j (6 - i) hj (by omega)
      have h₄ := act (6 - j) (6 - i) (by omega) (by omega)
      cases up <;> cases turn <;>
        simp only [restore, paint, orient, ↓reduceIte, Bool.false_eq_true,
          show 6 - (6 - i) = i by omega, show 6 - (6 - j) = j by omega] at h₁ h₂ h₃ h₄ ⊢ <;>
        grind
    obtain ⟨on, hon⟩ := switch_states _ _ agree (restore_regular _ _ reg)
    refine ⟨on, ?_⟩
    intro i hi j hj
    have h₁ := hon i hi j hj
    have h₂ := hon (6 - i) (by omega) j hj
    have h₃ := hon (6 - j) (by omega) i hi
    have h₄ := hon (6 - j) (by omega) (6 - i) (by omega)
    cases up <;> cases turn <;>
      simp only [restore, paint, orient, ↓reduceIte, Bool.false_eq_true,
        show 6 - (6 - i) = i by omega, show 6 - (6 - j) = j by omega] at h₁ h₂ h₃ h₄ ⊢ <;>
      assumption

/-! ### Shared seams -/

private def north (t : Piece) := paint t true 0 3
private def south (t : Piece) := paint t true 6 3
private def west (t : Piece) := paint t true 3 0
private def east (t : Piece) := paint t true 3 6

private theorem edge_paint (t : Piece) (on : Bool) (i : ℕ) (hi : i ≤ 6) :
    paint t on 0 i = (decide (i = 3) && north t) ∧
    paint t on 6 i = (decide (i = 3) && south t) ∧
    paint t on i 0 = (decide (i = 3) && west t) ∧
    paint t on i 6 = (decide (i = 3) && east t) := by
  have h (piece : Piece) : ∀ b : Bool, ∀ k : Fin 7,
      paint piece b 0 k = (decide (k.val = 3) && north piece) ∧
      paint piece b 6 k = (decide (k.val = 3) && south piece) ∧
      paint piece b k 0 = (decide (k.val = 3) && west piece) ∧
      paint piece b k 6 = (decide (k.val = 3) && east piece) := by
    cases piece with
    | comb n e s w => revert n e s w; decide +kernel
    | fork u f t => revert u f t; decide +kernel
  exact h t on ⟨i, by omega⟩

private structure Mosaic (K : Type) (m n : ℕ) where
  rows : 0 < m
  cols : 0 < n
  atCell : Site → Piece
  key : Site → Option K
  fixed : ∀ p, p.1 < m → p.2 < n → key p = none → paint (atCell p) false = paint (atCell p) true
  inj : ∀ p q, p.1 < m → p.2 < n → q.1 < m → q.2 < n →
    ∀ k, key p = some k → key q = some k → p = q
  vertical : ∀ i < m, ∀ j < n, south (atCell (i, j)) =
    if i + 1 < m then north (atCell (i + 1, j)) else false
  horizontal : ∀ i < m, ∀ j < n, east (atCell (i, j)) =
    if j + 1 < n then west (atCell (i, j + 1)) else false
  top : ∀ j < n, north (atCell (0, j)) = false
  left : ∀ i < m, west (atCell (i, 0)) = false

private def render {K : Type} {m n} (M : Mosaic K m n) (on : K → Bool) (p : Site) : Bool :=
  if p.1 < 6 * m ∧ p.2 < 6 * n then
    let q := (p.1 / 6, p.2 / 6)
    paint (M.atCell q) ((M.key q).elim false on) (p.1 % 6) (p.2 % 6)
  else false

private def clues {K : Type} {m n} (M : Mosaic K m n) (p : Site) : ℕ :=
  if p.1 < 6 * m ∧ p.2 < 6 * n then
    stripClue (M.atCell (p.1 / 6, p.2 / 6)) (p.1 % 6) (p.2 % 6)
  else 2

private def atOffset (i j x y : ℕ) : Site := (6 * i + x, 6 * j + y)

private theorem render_at {K : Type} {m n} (M : Mosaic K m n) (on : K → Bool)
    (i) (hi : i < m) (j) (hj : j < n) (x) (hx : x ≤ 6) (y) (hy : y ≤ 6) :
    render M on (atOffset i j x y) =
      paint (M.atCell (i, j)) ((M.key (i, j)).elim false on) x y := by
  let v (p : Site) := (M.key p).elim false on
  have base (r c a b : ℕ) (hr : r < m) (hc : c < n) (ha : a < 6) (hb : b < 6) :
      render M on (atOffset r c a b) = paint (M.atCell (r, c)) (v (r, c)) a b := by
    simp only [render, atOffset, v, show 6 * r + a < 6 * m by omega,
      show 6 * c + b < 6 * n by omega, true_and, ↓reduceIte,
      show (6 * r + a) / 6 = r by omega, show (6 * c + b) / 6 = c by omega,
      show (6 * r + a) % 6 = a by omega, show (6 * c + b) % 6 = b by omega]
  have across (r : ℕ) (hr : r < m) (a : ℕ) (ha : a < 6) :
      render M on (atOffset r j a y) = paint (M.atCell (r, j)) (v (r, j)) a y := by
    rcases hy.eq_or_lt with rfl | hy
    · rw [(edge_paint _ _ _ ha.le).2.2.2, M.horizontal r hr j hj]
      by_cases h : j + 1 < n
      · rw [show atOffset r j a 6 = atOffset r (j + 1) a 0 by simp [atOffset, Nat.mul_succ],
          base _ _ _ _ hr h ha (by decide), (edge_paint _ _ _ ha.le).2.2.1, ite_eq_left h]
      · simp [render, atOffset, h, show ¬6 * j + 6 < 6 * n by omega]
    · exact base _ _ _ _ hr hj ha hy
  rcases hx.eq_or_lt with rfl | hx
  · rw [(edge_paint _ _ _ hy).2.1, M.vertical i hi j hj]
    by_cases h : i + 1 < m
    · rw [show atOffset i j 6 y = atOffset (i + 1) j 0 y by simp [atOffset, Nat.mul_succ],
        across _ h _ (by decide), (edge_paint _ _ _ hy).1, ite_eq_left h]
    · simp [render, atOffset, h, show ¬6 * i + 6 < 6 * m by omega]
  · exact across _ hi _ hx

private theorem clues_eq {K : Type} {m n} (M : Mosaic K m n) (p : Site) :
    clues M p = if render M (fun _ => false) p = render M (fun _ => true) p then
      if render M (fun _ => true) p then 1 else 2 else 0 := by
  unfold clues render
  split
  · rename_i h
    let q := (p.1 / 6, p.2 / 6)
    have hi : q.1 < m := by simp only [q]; omega
    have hj : q.2 < n := by simp only [q]; omega
    have states (z : Bool) :
        paint (M.atCell q) ((M.key q).elim false fun _ => z) = paint (M.atCell q) z := by
      cases he : M.key q with
      | none => cases z <;> simp [M.fixed _ hi hj he]
      | some => rfl
    dsimp only [q] at states
    simp only [stripClue, states]
  · rfl

private theorem render_frame {K : Type} {m n} (M : Mosaic K m n) (on : K → Bool) :
    Framed (6 * m - 1) (6 * n - 1) (render M on) := by
  rintro ⟨i, j⟩ h
  simp only [render]
  split
  · rename_i v
    simp only [Inner] at h
    rcases (show i = 0 ∨ j = 0 by omega) with rfl | rfl
    · simp only [Nat.zero_div, Nat.zero_mod]
      rw [(edge_paint _ _ _ (show j % 6 ≤ 6 by omega)).1, M.top _ (by omega), Bool.and_false]
    · simp only [Nat.zero_div, Nat.zero_mod]
      rw [(edge_paint _ _ _ (show i % 6 ≤ 6 by omega)).2.2.1, M.left _ (by omega), Bool.and_false]
  · rfl

private theorem clues_at {K : Type} {m n} (M : Mosaic K m n)
    (i) (hi : i < m) (j) (hj : j < n) (x) (hx : x ≤ 6) (y) (hy : y ≤ 6) :
    clues M (atOffset i j x y) = stripClue (M.atCell (i, j)) x y := by
  rw [clues_eq, render_at M _ i hi j hj x hx y hy, render_at M _ i hi j hj x hx y hy]
  have states (z : Bool) : paint (M.atCell (i, j)) ((M.key (i, j)).elim false fun _ => z) =
      paint (M.atCell (i, j)) z := by
    cases he : M.key (i, j) with
    | none => cases z <;> simp [M.fixed _ hi hj he]
    | some => rfl
  simp only [stripClue, states]

private theorem offset_square {h w : ℕ} {b : Site → Bool} (x) (hx : x < h) (y) (hy : y < w)
    (reg : Regular (6 * h - 1) (6 * w - 1) b) :
    ∀ i < 6, ∀ j < 6, validSquare (fun i j => b (atOffset x y i j)) i j := by
  intro i hi j hj
  exact reg (6 * x + i) (by omega) (6 * y + j) (by omega)

private theorem patterns {K : Type} {m n} (M : Mosaic K m n) (b : Site → Bool) :
    (Framed (6 * m - 1) (6 * n - 1) b ∧ Matches (6 * m - 1) (6 * n - 1) (clues M) b ∧
      Regular (6 * m - 1) (6 * n - 1) b) ↔ ∃ on, b = render M on := by
  classical
  have hm := M.rows
  have hn := M.cols
  constructor
  · rintro ⟨frameB, eq, reg⟩
    have localState (p : Site) (hi : p.1 < m) (hj : p.2 < n) :
        ∃ z, ∀ x < 7, ∀ y < 7, b (atOffset p.1 p.2 x y) = paint (M.atCell p) z x y := by
      apply piece_states (M.atCell p) (fun x y => b (atOffset p.1 p.2 x y)) _
        (offset_square _ hi _ hj reg)
      intro x hx y hy
      apply (pin_iff _ _ _ _).mp
      rw [← show clues M (atOffset p.1 p.2 x y) = stripClue (M.atCell p) x y from
        clues_at M _ hi _ hj x (by omega) y (by omega)]
      exact eq _ (by simp only [atOffset, InBox]; omega)
    let on (k : K) := decide (∃ p : Site, ∃ hi : p.1 < m, ∃ hj : p.2 < n,
      M.key p = some k ∧ (localState p hi hj).choose = true)
    have val (p : Site) (hi : p.1 < m) (hj : p.2 < n) :
        paint (M.atCell p) ((M.key p).elim false on) =
          paint (M.atCell p) (localState p hi hj).choose := by
      cases hk : M.key p with
      | none => cases (localState p hi hj).choose <;> simp [M.fixed _ hi hj hk]
      | some k =>
        have e : on k = (localState p hi hj).choose := by
          rw [Bool.eq_iff_iff]
          unfold on
          rw [decide_eq_true_eq]
          refine ⟨?_, fun h => ⟨p, hi, hj, hk, h⟩⟩
          rintro ⟨q, hi', hj', hq, ht⟩
          obtain rfl := M.inj _ _ hi hj hi' hj' k hk hq
          exact ht
        exact congrArg (paint (M.atCell p)) e
    refine ⟨on, ?_⟩
    funext p
    by_cases h : p.1 < 6 * m ∧ p.2 < 6 * n
    · let q := (p.1 / 6, p.2 / 6)
      have hi : q.1 < m := by simp only [q]; omega
      have hj : q.2 < n := by simp only [q]; omega
      have he := (localState q hi hj).choose_spec (p.1 % 6) (by omega) (p.2 % 6) (by omega)
      rw [show atOffset q.1 q.2 (p.1 % 6) (p.2 % 6) = p by
        simp [q, atOffset, Nat.div_add_mod]] at he
      rw [render, ite_eq_left h]
      exact he.trans (congrFun (congrFun (val q hi hj).symm _) _)
    · rw [frameB p (by unfold Inner; omega), render, ite_eq_right h]
  · rintro ⟨on, rfl⟩
    refine ⟨render_frame M on, ?_, ?_⟩
    · intro p _
      unfold clues render
      split
      · apply (pin_iff _ _ _ _).mpr
        intro he
        dsimp only
        cases (M.key (p.1 / 6, p.2 / 6)).elim false on
        · exact he.symm
        · rfl
      · simp
    · intro i hi j hj
      have hm' : i / 6 < m := by omega
      have hn' : j / 6 < n := by omega
      have block (x y : ℕ) (hx : x ≤ 6) (hy : y ≤ 6) :=
        render_at M on (i / 6) hm' (j / 6) hn' x hx y hy
      have good := valid_paint (M.atCell (i / 6, j / 6))
        ((M.key (i / 6, j / 6)).elim false on) (i % 6) (j % 6) (by omega) (by omega)
      unfold validSquare at good
      rw [← block _ _ (by omega) (by omega), ← block _ _ (by omega) (by omega),
        ← block _ _ (by omega) (by omega), ← block _ _ (by omega) (by omega)] at good
      simpa only [atOffset, ← Nat.add_assoc, Nat.div_add_mod] using good

private abbrev Drawing := Bool → Bool → Bool → Bool → Bool → Site → Piece

private def diagram (d : Drawing) : Picture := fun hit up down l r p =>
  stripClue (d hit up down l r (p.1 / 6, p.2 / 6)) (p.1 % 6) (p.2 % 6)

private def sheet (d : Drawing) (rs : Rows) (cs : List ℕ) (q : Site) : Piece :=
  let i := q.1 / 23
  let j := q.2 / 530
  d (incident rs cs i j) (decide (0 < i)) (decide (i + 1 < rs.length)) (decide (0 < j))
    (decide (j + 1 < cs.length)) (q.1 % 23, q.2 % 530)

private abbrev Tiling (rs : Rows) (cs : List ℕ) :=
  Mosaic (Position rs.length cs.length × Bool) (23 * rs.length) (530 * cs.length)

private theorem clues_diagram {rs : Rows} {cs : List ℕ} (M : Tiling rs cs) (d : Drawing)
    (shape : M.atCell = sheet d rs cs) :
    clues M = cellClue rs cs 138 3180 (diagram d) := by
  funext p
  have a : p.1 / 6 / 23 = p.1 / 138 := by omega
  have b : p.2 / 6 / 530 = p.2 / 3180 := by omega
  have c : p.1 % 138 / 6 = p.1 / 6 % 23 := by omega
  have e : p.2 % 3180 / 6 = p.2 / 6 % 530 := by omega
  have i : p.1 % 138 % 6 = p.1 % 6 := by omega
  have j : p.2 % 3180 % 6 = p.2 % 6 := by omega
  simp only [clues, cellClue, shape, sheet, diagram, a, b, c, e, i, j, ← Nat.mul_assoc]

private theorem reduction_of_drawing (d : Drawing)
    (realize : ∀ (rs : Rows) (cs : List ℕ), rs ≠ [] → cs ≠ [] → ∃ M : Tiling rs cs,
      M.atCell = sheet d rs cs ∧ ∀ u : Setting rs.length cs.length,
        Nonempty (Expansion (wires (rowSpine (incidence rs cs)) u)
          (render M (fun x => u x.1 x.2)))) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec yinYangDec := by
  apply via_tiles 138 3180 (cutTile 138 3180 (diagram d))
  intro rs cs hr hc nd
  obtain ⟨M, shape, trees⟩ := realize rs cs hr hc
  rw [emit_eq _ _ _ _ _ (by decide) (by decide) (List.length_pos_of_ne_nil hr)
    (List.length_pos_of_ne_nil hc), ← clues_diagram M d shape,
    show 138 * rs.length = 6 * (23 * rs.length) by omega,
    show 3180 * cs.length = 6 * (530 * cs.length) by omega]
  refine grid_correct rs cs hr hc nd _ _ (clues M) (fun u => render M fun x => u x.1 x.2)
    ?_ ?_ ?_ trees
  · intro p _ hp
    rw [clues_eq, render_frame M _ p hp, render_frame M _ p hp]
    rfl
  · intro p _
    rw [clues_eq]
    split_ifs <;> decide
  · intro b
    rw [patterns]
    exact ⟨fun ⟨f, h⟩ => ⟨fun a s => f (a, s), h⟩,
      fun ⟨u, h⟩ => ⟨fun x => u x.1 x.2, h⟩⟩

/-! ### Certificates for contracting a drawing

It suffices to give each black cell a label and a height. Each label has one cell of height
zero. Every other cell has exactly one lower neighbor with the same label. Only the marked
edges change labels; these go from an active fork to its contacts.
-/

private structure Marks {V E : Type} (L : Links V E) (b : Site → Bool) where
  label : Site → V
  height : Site → ℕ
  zero : ∀ v, ∃! p, b p = true ∧ label p = v ∧ height p = 0
  lower : ∀ p, b p = true → 0 < height p →
    ∃! q, b q = true ∧ Near p q ∧ label q = label p ∧ height q < height p
  strict : ∀ p q, b p = true → b q = true → Near p q → label p = label q → height p ≠ height q
  edge : E → Site × Site
  ends : ∀ e, L.active e → b (edge e).1 = true ∧ b (edge e).2 = true ∧
    Near (edge e).1 (edge e).2 ∧ label (edge e).1 = L.src e ∧ label (edge e).2 = L.dst e
  outside : ∀ x y, b x = true → b y = true → Near x y → label x ≠ label y →
    ∃ e, L.active e ∧ (edge e = (x, y) ∨ edge e = (y, x))
  simple : ∀ e a, L.active e → L.active a → edge e = edge a → e = a

private theorem Marks.expands {V E : Type} {L : Links V E} {b : Site → Bool}
    (D : Marks L b) : Nonempty (Expansion L b) := by
  classical
  let root (v) := (D.zero v).choose
  have live (v) : b (root v) = true ∧ D.label (root v) = v ∧ D.height (root v) = 0 :=
    (D.zero v).choose_spec.1
  have pos (p) (hp : b p = true) (hn : p ≠ root (D.label p)) : 0 < D.height p := by
    by_contra! h
    exact hn ((D.zero _).unique ⟨hp, rfl, Nat.eq_zero_of_le_zero h⟩ (live _))
  let parent (p) := if h : b p = true ∧ 0 < D.height p then (D.lower p h.1 h.2).choose else p
  have step (p) (hp : b p = true) (hn : 0 < D.height p) :
      b (parent p) = true ∧ Near p (parent p) ∧ D.label (parent p) = D.label p ∧
        D.height (parent p) < D.height p := by
    rw [show parent p = (D.lower p hp hn).choose by simp [parent, hp, hn]]
    exact (D.lower p hp hn).choose_spec.1
  have down (p q) (hp : b p = true) (hq : b q = true) (hn : Near p q)
      (eq : D.label p = D.label q) (lt : D.height q < D.height p) :
      p ≠ root (D.label p) ∧ parent p = q := by
    have h : 0 < D.height p := by omega
    refine ⟨fun he => ?_, (D.lower p hp h).unique (step p hp h) ⟨hq, hn, eq.symm, lt⟩⟩
    exact h.ne' ((congrArg D.height he).trans (live _).2.2)
  refine ⟨⟨D.label, root, fun v => (live v).1, fun v => (live v).2.1, parent, D.height,
    fun p hp hn => step p hp (pos p hp hn), ?_, fun e => (D.edge e).1, fun e => (D.edge e).2,
    D.ends, ?_, fun e a he ha hx hy => D.simple e a he ha (Prod.ext hx hy)⟩⟩
  · intro p q hp hq hn he
    rcases (D.strict p q hp hq hn he).lt_or_gt with h | h
    · exact .inr (down q p hq hp (near_symm hn) he.symm h)
    · exact .inl (down p q hp hq hn he h)
  · intro p q hp hq hn he
    obtain ⟨e, ha, eq⟩ := D.outside _ _ hp hq hn he
    exact ⟨e, ha, eq.imp (fun h => Prod.ext_iff.mp h) (fun h => Prod.ext_iff.mp h)⟩

/-! ### Local height certificates

Directions are numbered clockwise from north. The fifth index denotes the center of a comb.
A cell in a fork belongs to the tree of one of its contacting combs. The table entry for
such a cell is sixteen times the port number plus distance to the port, before orienting the
fork. Only black interior cells use the entries. In the on state the inner port is the root;
in the off state every component runs to its own port.
-/

private abbrev Side := Fin 4
private abbrev Root := Fin 5

private def tip (d : Side) : Site :=
  match d with
  | 0 => (0, 3)
  | 1 => (3, 6)
  | 2 => (6, 3)
  | 3 => (3, 0)

private def lip (d : Side) : Site :=
  match d with
  | 0 => (1, 3)
  | 1 => (3, 5)
  | 2 => (5, 3)
  | 3 => (3, 1)

private def opposite (d : Side) : Side := d + 2

private def move (p : Site) (d : Side) : Site :=
  match d with
  | 0 => (p.1 - 1, p.2)
  | 1 => (p.1, p.2 + 1)
  | 2 => (p.1 + 1, p.2)
  | 3 => (p.1, p.2 - 1)

private def forkData : Bool → Bool → Bool → List ℕ
  | false, true, false =>
    [39, 0, 39, 0, 41, 38, 0, 38, 39, 40, 37, 36, 37, 0, 41, 0, 35, 0, 0, 0, 35, 34, 33, 34, 35]
  | false, true, true =>
    [25, 0, 21, 0, 19, 24, 0, 20, 19, 18, 23, 22, 21, 0, 17, 0, 23, 0, 0, 0, 25, 24, 25, 26, 27]
  | true, true, _ =>
    [43, 0, 41, 0, 39, 42, 41, 40, 39, 38, 43, 0, 0, 0, 37, 0, 0, 34, 35, 36, 35, 34, 33, 0, 37]
  | false, false, _ =>
    [39, 0, 1, 2, 3, 38, 0, 0, 3, 0, 37, 36, 0, 0, 0, 0, 35, 0, 35, 0, 35, 34, 33, 34, 35]
  | true, false, _ =>
    [3, 2, 1, 2, 3, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 35, 0, 35, 0, 35, 34, 33, 34, 35]

private def forkMark (upper four turn on : Bool) (p : Site) : Side × ℕ :=
  let y := if upper then p.1 else 6 - p.1
  let i := if turn then 6 - p.2 else y
  let j := if turn then y else p.2
  let k := (forkData four on turn).getD ((i - 1) * 5 + (j - 1)) 0
  let d : Side := ⟨(k / 16 + turn.toNat) % 4, by omega⟩
  (if upper then d else 2 - d, k % 16)

private def combLevel (a : Root) (p : Site) : ℕ :=
  let q := if a = 4 then (5, 3) else lip ⟨a.val % 4, by omega⟩
  let dx := (p.2 - q.2) + (q.2 - p.2)
  let dy := if p.2 = q.2 then (p.1 - q.1) + (q.1 - p.1) else (5 - p.1) + (5 - q.1)
  dx + dy + if a = 4 then 0 else 1

private def port (p : Site) : Option Side :=
  if p = (0, 3) then some 0 else if p = (3, 6) then some 1 else
  if p = (6, 3) then some 2 else if p = (3, 0) then some 3 else none

private def mark (t : Piece) (a : Root) (on : Bool) (p : Site) : Root × ℕ :=
  match t, port p with
  | .comb .., some d => (4, if d.val = a.val then 0 else 20)
  | .comb .., none => (4, combLevel a p)
  | .fork .., some d => (d.castSucc, 20)
  | .fork u f r, none =>
    let x := forkMark u f r on p
    (x.1.castSucc, 20 + x.2)

private def insideB (p : Site) : Bool :=
  decide (0 < p.1 ∧ p.1 < 6 ∧ 0 < p.2 ∧ p.2 < 6)

private def ink (t : Piece) (on : Bool) (p : Site) := paint t on p.1 p.2

private def pointsTo (t : Piece) (a : Root) (on : Bool) (p : Site) (d : Side) : Bool :=
  let x := mark t a on p
  let q := move p d
  let y := mark t a on q
  ink t on q && decide (y.1 = x.1 ∧ y.2 < x.2)

private def home (t : Piece) (a : Root) (p : Site) : Bool :=
  match t with
  | .comb .. => decide (a = 4 ∧ p = (5, 3))
  | .fork .. => false

private def checked (t : Piece) (a : Root) (on : Bool) (p : Site) : Bool :=
  let x := mark t a on p
  let dirs : List Side := [0, 1, 2, 3]
  !ink t on p ||
    (decide (x.2 < 40) && (decide (x.2 = 0) == home t a p) &&
    decide ((dirs.filter (pointsTo t a on p)).length = if home t a p then 0 else 1) &&
    dirs.all fun d =>
      let q := move p d
      let y := mark t a on q
      !ink t on q || (decide (x.2 ≠ y.2) && (!insideB q || decide (x.1 = y.1))))

private def CorrectPiece (t : Piece) (a : Root) : Prop :=
  match t with
  | .comb .. => a = 4 ∨ ∃ d : Side, a = d.castSucc ∧ ink t true (tip d) = true
  | .fork _ four turn => (four → turn = false) ∧ a = 4

private instance instDecidableCorrectPiece (t : Piece) (a : Root) :
    Decidable (CorrectPiece t a) := by
  cases t <;> unfold CorrectPiece <;> simp only <;> infer_instance

set_option maxHeartbeats 4000000 in
-- Check every parent direction and all 25 interior cells for every subset of comb ports.
private theorem checked_comb (n e s w on : Bool) (a : Root) (i j : Fin 5)
    (ha : CorrectPiece (.comb n e s w) a) :
    checked (.comb n e s w) a on (i.val + 1, j.val + 1) = true := by
  revert n e s w on a i j
  decide +kernel

set_option maxHeartbeats 4000000 in
-- Check both states of every fork orientation against the distance tables.
private theorem checked_fork (u f r on : Bool) (i j : Fin 5)
    (ha : CorrectPiece (.fork u f r) 4) :
    checked (.fork u f r) 4 on (i.val + 1, j.val + 1) = true := by
  revert u f r on i j
  decide +kernel

private def donor (t : Piece) (a : Root) (d : Side) : Bool :=
  match t with
  | .comb .. => decide (d.castSucc ≠ a)
  | .fork .. => false

private def branch (t : Piece) (on : Bool) (d : Side) : Bool :=
  match t with
  | .comb .. => false
  | .fork u _ _ => on && decide (d ≠ if u then 2 else 0)

private def checkTip (t : Piece) (a : Root) (on : Bool) (d : Side) :=
  let x := mark t a on (lip d)
  let y := mark t a on (tip d)
  !ink t on (tip d) ||
    ((!branch t on d || ink t on (lip d)) &&
    ((ink t on (lip d) && decide (x.1 = y.1 ∧ x.2 < y.2)) == donor t a d) &&
    (!ink t on (lip d) || (decide (x.1 ≠ y.1) == branch t on d)))

private theorem tip_checked (t : Piece) (a : Root) (on : Bool) (d : Side)
    (ha : CorrectPiece t a) : checkTip t a on d = true := by
  cases t with
  | comb n e s w =>
    have h : ∀ n e s w on : Bool, ∀ a : Root, ∀ d : Side, CorrectPiece (.comb n e s w) a →
        checkTip (.comb n e s w) a on d = true := by decide +kernel
    exact h n e s w on a d ha
  | fork u f r =>
    have h : ∀ u f r on : Bool, ∀ d : Side, CorrectPiece (.fork u f r) 4 →
        checkTip (.fork u f r) 4 on d = true := by decide +kernel
    obtain ⟨hf, rfl⟩ := ha
    exact h u f r on d ⟨hf, rfl⟩

private theorem checked_inside (t : Piece) (a : Root) (on : Bool) (p : Site)
    (ha : CorrectPiece t a) (hp : insideB p = true) : checked t a on p = true := by
  obtain ⟨i, hi, j, hj, rfl⟩ := to_interior (h := 5) (w := 5) (p := p) (by
    simp only [insideB, decide_eq_true_eq] at hp
    unfold Inner
    omega)
  cases t with
  | comb n e s w => exact checked_comb n e s w on a ⟨i, hi⟩ ⟨j, hj⟩ ha
  | fork u f r =>
    obtain ⟨hf, rfl⟩ := ha
    exact checked_fork u f r on ⟨i, hi⟩ ⟨j, hj⟩ ⟨hf, rfl⟩

private theorem lower_direction {t : Piece} {a : Root} {on : Bool} {p : Site}
    (ha : CorrectPiece t a) (hp : insideB p = true) (hc : ink t on p = true)
    (hn : home t a p = false) : ∃! d, pointsTo t a on p d = true := by
  have h := checked_inside t a on p ha hp
  simp only [checked, hc, hn, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] at h
  have len : ([0, 1, 2, 3].filter (pointsTo t a on p)).length = 1 := h.1.2
  obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp len
  have all (i : Side) : i ∈ ([0, 1, 2, 3] : List Side) := by revert i; decide
  have eq (i : Side) : pointsTo t a on p i = true ↔ i = d := by
    simpa [List.mem_filter, all] using
      (show i ∈ [0, 1, 2, 3].filter (pointsTo t a on p) ↔ i ∈ [d] by rw [hd])
  exact ⟨d, (eq _).mpr rfl, fun i => (eq i).mp⟩

private theorem local_edge {t : Piece} {a : Root} {on : Bool} {p : Site} (d : Side)
    (ha : CorrectPiece t a) (hp : insideB p = true) (hc : ink t on p = true)
    (hq : ink t on (move p d) = true) :
    (mark t a on p).2 ≠ (mark t a on (move p d)).2 ∧
      (insideB (move p d) = true → (mark t a on p).1 = (mark t a on (move p d)).1) := by
  have h := checked_inside t a on p ha hp
  simp only [checked, hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  have mem : d ∈ ([0, 1, 2, 3] : List Side) :=
    (by decide : ∀ i : Side, i ∈ ([0, 1, 2, 3] : List Side)) d
  have he := List.all_eq_true.mp h.2 d mem
  simpa [hq, or_iff_not_imp_left] using he

/-! ### Passing local certificates through shared ports -/

private def Valid (m n : ℕ) (q : Site) := q.1 < m ∧ q.2 < n

private def globalPos (q p : Site) : Site := (6 * q.1 + p.1, 6 * q.2 + p.2)

private def switchAt {K : Type} {m n} (M : Mosaic K m n) (on : K → Bool) (q : Site) :=
  (M.key q).elim false on

private def BlackAt {K : Type} {m n} (M : Mosaic K m n) (on : K → Bool) (q p : Site) :=
  ink (M.atCell q) (switchAt M on q) p = true

private theorem render_here {K : Type} {m n} {M : Mosaic K m n} {on : K → Bool}
    {q p : Site} (hq : Valid m n q) (hp : Valid 7 7 p) :
    render M on (globalPos q p) = true ↔ BlackAt M on q p := by
  unfold BlackAt ink switchAt
  rw [show globalPos q p = atOffset q.1 q.2 p.1 p.2 from rfl,
    render_at M on _ hq.1 _ hq.2 _ (Nat.le_of_lt_succ hp.1) _ (Nat.le_of_lt_succ hp.2)]

private theorem tip_valid (d : Side) : Valid 7 7 (tip d) := by
  unfold Valid
  revert d
  decide

private theorem lip_inside (d : Side) : insideB (lip d) = true := by revert d; decide

private theorem within {p : Site} (hp : insideB p = true) : Valid 7 7 p := by
  simp only [insideB, decide_eq_true_eq] at hp
  unfold Valid
  omega

private theorem step_offset {p : Site} (hp : insideB p = true) (q : Site) (d : Side) :
    Valid 7 7 (move p d) ∧ Near (globalPos q p) (globalPos q (move p d)) := by
  simp only [insideB, decide_eq_true_eq] at hp
  have ds : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := (by decide : ∀ x : Side,
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) d
  rcases ds with rfl | rfl | rfl | rfl <;> simp +ground [Near, Valid, globalPos, move] <;>
    omega

private theorem port_step (d : Side) : ∃ k, move (lip d) k = tip d := by revert d; decide

private theorem lip_adj (q : Site) (d : Side) :
    Near (globalPos q (lip d)) (globalPos q (tip d)) := by
  obtain ⟨k, hk⟩ := port_step d
  rw [← hk]
  exact (step_offset (lip_inside d) q k).2

private theorem neighbors {q p y : Site} (hp : insideB p = true)
    (hn : Near (globalPos q p) y) : ∃ d, y = globalPos q (move p d) := by
  simp only [insideB, decide_eq_true_eq] at hp
  simp only [Near, globalPos] at hn
  rcases hn with ⟨h | h, e⟩ | ⟨h | h, e⟩
  · exact ⟨2, by simp only [globalPos, move, Prod.ext_iff]; omega⟩
  · exact ⟨0, by simp only [globalPos, move, Prod.ext_iff]; omega⟩
  · exact ⟨1, by simp only [globalPos, move, Prod.ext_iff]; omega⟩
  · exact ⟨3, by simp only [globalPos, move, Prod.ext_iff]; omega⟩

private theorem inside_unique {q p r x : Site} (hp : insideB p = true) (hx : Valid 7 7 x)
    (he : globalPos q p = globalPos r x) : q = r ∧ p = x := by
  simp only [insideB, decide_eq_true_eq] at hp
  simp only [globalPos, Prod.ext_iff] at he
  unfold Valid at hx
  simp only [Prod.ext_iff]
  omega

private theorem edge_point {K : Type} {m n} {M : Mosaic K m n} {on : K → Bool}
    {q p : Site} (hp : Valid 7 7 p) (hc : BlackAt M on q p) :
    insideB p = true ∨ ∃ d, p = tip d := by
  obtain ⟨i, j⟩ := p
  simp only [Valid] at hp
  unfold BlackAt ink at hc
  have horiz := edge_paint (M.atCell q) (switchAt M on q) i (by omega)
  have vert := edge_paint (M.atCell q) (switchAt M on q) j (by omega)
  by_cases a : i = 0
  · subst i
    rw [vert.1, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact .inr ⟨0, by rw [hc.1]; rfl⟩
  by_cases b : i = 6
  · subst i
    rw [vert.2.1, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact .inr ⟨2, by rw [hc.1]; rfl⟩
  by_cases c : j = 0
  · subst j
    rw [horiz.2.2.1, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact .inr ⟨3, by rw [hc.1]; rfl⟩
  by_cases d : j = 6
  · subst j
    rw [horiz.2.2.2, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact .inr ⟨1, by rw [hc.1]; rfl⟩
  left
  simp only [insideB, decide_eq_true_eq]
  omega

private theorem locate {K : Type} {m n} {M : Mosaic K m n} {on : K → Bool} (x : Site)
    (hc : render M on x = true) : ∃ q p, Valid m n q ∧ Valid 7 7 p ∧
      BlackAt M on q p ∧ globalPos q p = x := by
  have hi : x.1 < 6 * m ∧ x.2 < 6 * n := by
    by_contra h
    simp [render, h] at hc
  refine ⟨(x.1 / 6, x.2 / 6), (x.1 % 6, x.2 % 6), by simp only [Valid]; omega,
    by simp only [Valid]; omega, ?_, by simp [globalPos, Nat.div_add_mod]⟩
  rw [render, ite_eq_left hi] at hc
  exact hc

private theorem port_relation (q r : Site) (d e : Side)
    (eq : globalPos q (tip d) = globalPos r (tip e)) :
    (q = r ∧ d = e) ∨ (r = move q d ∧ e = opposite d) := by
  have casesD (s : Side) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by revert s; decide
  rcases casesD d with rfl | rfl | rfl | rfl <;>
    rcases casesD e with rfl | rfl | rfl | rfl <;>
    simp +ground [globalPos, tip, opposite, move, Prod.ext_iff] at eq ⊢ <;>
    omega

private def attachPoint (q : Site) (d : Side) := (globalPos q (lip d), globalPos q (tip d))

private def localHeight {V : Type} (base : Site → Root → V × ℕ) (q : Site) (x : Root × ℕ) :=
  ((base q x.1).1, 20 * (base q x.1).2 + x.2)

private def stamp {K V : Type} {m n} (M : Mosaic K m n) (on : K → Bool) (a : Site → Root)
    (base : Site → Root → V × ℕ) (q p : Site) :=
  localHeight base q (mark (M.atCell q) (a q) (switchAt M on q) p)

private def BranchAt {K : Type} {m n} (M : Mosaic K m n) (on : K → Bool) (q : Site) (d : Side) :=
  BlackAt M on q (tip d) ∧ branch (M.atCell q) (switchAt M on q) d = true

private structure Chart {K V E : Type} {m n} (M : Mosaic K m n) (on : K → Bool)
    (L : Links V E) where
  parent : Site → Root
  base : Site → Root → V × ℕ
  valid : ∀ q, Valid m n q → CorrectPiece (M.atCell q) (parent q)
  root : ∀ v, ∃! q, Valid m n q ∧ home (M.atCell q) (parent q) (5, 3) = true ∧ (base q 4).1 = v
  ground : ∀ q, Valid m n q → home (M.atCell q) (parent q) (5, 3) = true → (base q 4).2 = 0
  shared : ∀ q d, Valid m n q → BlackAt M on q (tip d) →
    let r := move q d
    Valid m n r ∧ globalPos q (tip d) = globalPos r (tip (opposite d)) ∧
    stamp M on parent base q (tip d) = stamp M on parent base r (tip (opposite d)) ∧
    donor (M.atCell q) (parent q) d ≠ donor (M.atCell r) (parent r) (opposite d)
  pin : E → Site × Side
  external : ∀ q d, Valid m n q → BranchAt M on q d →
    ∃! e, L.active e ∧ pin e = (q, d)
  endpoints : ∀ e, L.active e → let q := (pin e).1; let d := (pin e).2
    Valid m n q ∧ BranchAt M on q d ∧
    (stamp M on parent base q (lip d)).1 = L.src e ∧
    (stamp M on parent base q (tip d)).1 = L.dst e ∧ L.src e ≠ L.dst e

namespace Chart

variable {K V E : Type} {m n : ℕ} {M : Mosaic K m n} {on : K → Bool} {L : Links V E}

private def tag (D : Chart M on L) := stamp M on D.parent D.base

private theorem compatible (D : Chart M on L) {q p r x : Site}
    (hq : Valid m n q) (hp : Valid 7 7 p) (hx : Valid 7 7 x)
    (hc : BlackAt M on q p) (hd : BlackAt M on r x)
    (he : globalPos q p = globalPos r x) : D.tag q p = D.tag r x := by
  rcases edge_point hp hc with hi | ⟨d, rfl⟩
  · obtain ⟨rfl, rfl⟩ := inside_unique hi hx he
    rfl
  rcases edge_point hx hd with hi | ⟨e, rfl⟩
  · obtain ⟨h₁, h₂⟩ := inside_unique hi hp he.symm
    rw [h₁, h₂]
  rcases port_relation q r d e he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (D.shared q d hq hc).2.2.1

private theorem globalTag (D : Chart M on L) [Nonempty V] :
    ∃ f : Site → V × ℕ, ∀ q p, Valid m n q → Valid 7 7 p → BlackAt M on q p →
      f (globalPos q p) = D.tag q p := by
  classical
  have atPoint (x : Site) : ∃ z, ∀ q p, Valid m n q → Valid 7 7 p → BlackAt M on q p →
      globalPos q p = x → z = D.tag q p := by
    by_cases hx : render M on x = true
    · obtain ⟨r, y, hr, hy, hc, rfl⟩ := locate x hx
      exact ⟨D.tag r y, fun q p _ hp hd he => D.compatible hr hy hp hc hd he.symm⟩
    · refine ⟨Classical.arbitrary _, ?_⟩
      intro q p hq hp hd he
      exact (hx (he ▸ (render_here hq hp).mpr hd)).elim
  choose f hf using atPoint
  exact ⟨f, fun q p hq hp hc => hf _ q p hq hp hc rfl⟩

private theorem lip_unique {p : Site} {d : Side} (hi : insideB p = true)
    (hn : Near p (tip d)) : p = lip d := by
  simp only [insideB, decide_eq_true_eq] at hi
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 :=
    (by decide : ∀ k : Side, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) d
  rcases hd with rfl | rfl | rfl | rfl <;>
    simp +ground [tip, lip, Near, Prod.ext_iff] at hn ⊢ <;> omega

private theorem near_local (q p x : Site) : Near (globalPos q p) (globalPos q x) ↔ Near p x := by
  simp only [Near, globalPos]
  omega

private theorem tips_apart (q r : Site) (d e : Side) :
    ¬Near (globalPos q (tip d)) (globalPos r (tip e)) := by
  have ds (k : Side) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
  rcases ds d with rfl | rfl | rfl | rfl <;> rcases ds e with rfl | rfl | rfl | rfl <;>
    simp +ground [Near, globalPos, tip] <;> omega

private theorem tag_compare (D : Chart M on L) {q p r : Site} (hq : Valid m n q)
    (hp : insideB p = true) (hc : BlackAt M on q p) (hr : BlackAt M on q r)
    (h : Near p r) (hv : Valid 7 7 r) :
    ((D.tag q p).1 = (D.tag q r).1 ↔
        (mark (M.atCell q) (D.parent q) (switchAt M on q) p).1 =
          (mark (M.atCell q) (D.parent q) (switchAt M on q) r).1) ∧
    ((D.tag q p).1 ≠ (D.tag q r).1 → ∃ e, L.active e ∧
      attachPoint (D.pin e).1 (D.pin e).2 = (globalPos q p, globalPos q r)) := by
  let t := M.atCell q
  let z := switchAt M on q
  let which := fun x => (mark t (D.parent q) z x).1
  have same (he : which p = which r) : (D.tag q p).1 = (D.tag q r).1 :=
    congrArg (fun i => (D.base q i).1) he
  by_cases he : which p = which r
  · exact ⟨iff_of_true (same he) he, fun h => (h (same he)).elim⟩
  obtain ⟨d, hd⟩ := neighbors hp ((near_local q p r).mpr h)
  have eq : r = move p d := by simpa [globalPos, Prod.ext_iff] using hd
  rcases edge_point hv hr with hi | ⟨s, rfl⟩
  · subst r
    exact (he ((local_edge d (D.valid _ hq) hp hc hr).2 hi)).elim
  obtain rfl := lip_unique hp h
  have ok := tip_checked t (D.parent q) z s (D.valid q hq)
  have bh : ink t z (tip s) = true := hr
  have bl : ink t z (lip s) = true := hc
  simp only [checkTip, bh, bl, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at ok
  have act : BranchAt M on q s := ⟨hr, ok.2.symm.trans (decide_eq_true he)⟩
  obtain ⟨e, ⟨ha, hp'⟩, _⟩ := D.external q s hq act
  have edges := D.endpoints e ha
  simp only [hp'] at edges
  have different : (D.tag q (lip s)).1 ≠ (D.tag q (tip s)).1 := by
    unfold tag
    rw [edges.2.2.1, edges.2.2.2.1]
    exact edges.2.2.2.2
  exact ⟨iff_of_false different he, fun _ => ⟨e, ha, by rw [hp']; rfl⟩⟩

private theorem tip_choice (D : Chart M on L) {q : Site} (d : Side) (hq : Valid m n q)
    (ht : BlackAt M on q (tip d)) :
    (BlackAt M on q (lip d) ∧ (D.tag q (lip d)).1 = (D.tag q (tip d)).1 ∧
      (D.tag q (lip d)).2 < (D.tag q (tip d)).2) ↔
      donor (M.atCell q) (D.parent q) d = true := by
  let z := switchAt M on q
  let t := M.atCell q
  have h := tip_checked t (D.parent q) z d (D.valid _ hq)
  have good : ink t z (tip d) = true := ht
  simp only [checkTip, good, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  have e := h.1.2
  rw [← e, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun hc => ?_
  have eq := (D.tag_compare hq (lip_inside d) hc ht
    ((near_local _ _ _).mp (lip_adj q d)) (tip_valid d)).1
  rw [eq]
  apply and_congr_right
  intro he
  simp only [tag, stamp, localHeight, he, Nat.add_lt_add_iff_left, t, z]

private def Tags (D : Chart M on L) (f : Site → V × ℕ) :=
  ∀ q p, Valid m n q → Valid 7 7 p → BlackAt M on q p → f (globalPos q p) = D.tag q p

private def Below (M : Mosaic K m n) (on : K → Bool) (f : Site → V × ℕ) (x y : Site) :=
  render M on y = true ∧ Near x y ∧ (f y).1 = (f x).1 ∧ (f y).2 < (f x).2

private theorem lower_inside (D : Chart M on L) {f : Site → V × ℕ} (hf : D.Tags f)
    {q p : Site} (hq : Valid m n q) (hp : insideB p = true) (hc : BlackAt M on q p)
    (hn : home (M.atCell q) (D.parent q) p = false) :
    ∃! y, Below M on f (globalPos q p) y := by
  have check (d : Side) : Below M on f (globalPos q p) (globalPos q (move p d)) ↔
      pointsTo (M.atCell q) (D.parent q) (switchAt M on q) p d = true := by
    obtain ⟨hv, he⟩ := step_offset hp q d
    unfold Below pointsTo
    rw [render_here hq hv, and_iff_right he, Bool.and_eq_true, decide_eq_true_eq]
    refine and_congr_right fun h => ?_
    have e := (D.tag_compare hq hp hc h ((near_local q _ _).mp he) hv).1
    rw [hf _ _ hq hv h, hf _ _ hq (within hp) hc, eq_comm, e, eq_comm]
    apply and_congr_right
    intro eq
    simp only [tag, stamp, localHeight, eq, Nat.add_lt_add_iff_left]
  obtain ⟨d, hd, hu⟩ := lower_direction (D.valid q hq) hp hc hn
  refine ⟨_, (check d).mpr hd, ?_⟩
  intro y hy
  obtain ⟨e, rfl⟩ := neighbors hp hy.2.1
  rw [hu e ((check e).mp hy)]

private theorem lower_tip (D : Chart M on L) {f : Site → V × ℕ} (hf : D.Tags f)
    {q : Site} (d : Side) (hq : Valid m n q) (hc : BlackAt M on q (tip d)) :
    ∃! y, Below M on f (globalPos q (tip d)) y := by
  let x := globalPos q (tip d)
  let r := move q d
  let e := opposite d
  obtain ⟨hr, he, _, hd⟩ := D.shared q d hq hc
  have blue : render M on x = true := (render_here hq (tip_valid d)).mpr hc
  have other : BlackAt M on r (tip e) := (render_here hr (tip_valid e)).mp (he ▸ blue)
  have check (a : Site) (s : Side) (ha : Valid m n a) (hs : BlackAt M on a (tip s))
      (hx : x = globalPos a (tip s)) : Below M on f x (globalPos a (lip s)) ↔
      donor (M.atCell a) (D.parent a) s = true := by
    rw [← D.tip_choice s ha hs, hx]
    unfold Below
    rw [render_here ha (within (lip_inside s)), and_iff_right (near_symm (lip_adj a s))]
    exact and_congr_right fun h => by
      rw [hf _ _ ha (within (lip_inside s)) h, hf _ _ ha (tip_valid s) hs]
  have ca := check q d hq hc rfl
  have cb := check r e hr other he
  have which (y) (hy : Below M on f x y) :
      y = globalPos q (lip d) ∨ y = globalPos r (lip e) := by
    obtain ⟨t, p, ht, hp, hc', rfl⟩ := locate y hy.1
    rcases edge_point hp hc' with hi | ⟨k, rfl⟩
    · obtain ⟨k, hpos⟩ := neighbors hi (near_symm hy.2.1)
      have hstep := step_offset hi t k
      have color : BlackAt M on t (move p k) :=
        (render_here ht hstep.1).mp (hpos ▸ blue)
      rcases edge_point hstep.1 color with hi' | ⟨d', h'⟩
      · obtain ⟨_, hbad⟩ := inside_unique hi' (tip_valid d) hpos.symm
        rw [hbad] at hi'
        have impossible (s : Side) : insideB (tip s) = false := by revert s; decide
        rw [impossible] at hi'
        contradiction
      rw [h'] at hpos
      have hnear := (near_local t p _).mp (show Near (globalPos t p) (globalPos t (tip d')) by
        rw [← hpos]; exact near_symm hy.2.1)
      obtain rfl := lip_unique hi hnear
      rcases port_relation q t d d' hpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl rfl
      · exact .inr rfl
    · exact (tips_apart q t d k hy.2.1).elim
  change donor (M.atCell q) (D.parent q) d ≠ donor (M.atCell r) (D.parent r) e at hd
  by_cases h : donor (M.atCell q) (D.parent q) d = true
  · refine ⟨_, ca.mpr h, ?_⟩
    intro y hy
    rcases which y hy with eq | eq
    · exact eq
    · exact (hd (h.trans (cb.mp (eq ▸ hy)).symm)).elim
  · have h' : donor (M.atCell r) (D.parent r) e = true := by grind
    refine ⟨_, cb.mpr h', ?_⟩
    intro y hy
    rcases which y hy with eq | eq
    · exact (h (ca.mp (eq ▸ hy))).elim
    · exact eq

private theorem interior_edge (D : Chart M on L) {f : Site → V × ℕ} (hf : D.Tags f)
    {q p y : Site} (hq : Valid m n q) (hp : insideB p = true) (hc : BlackAt M on q p)
    (hy : render M on y = true) (hn : Near (globalPos q p) y) :
    ((f (globalPos q p)).1 = (f y).1 → (f (globalPos q p)).2 ≠ (f y).2) ∧
    ((f (globalPos q p)).1 ≠ (f y).1 → ∃ e, L.active e ∧
      attachPoint (D.pin e).1 (D.pin e).2 = (globalPos q p, y)) := by
  obtain ⟨d, rfl⟩ := neighbors hp hn
  have hv := (step_offset hp q d).1
  have hr := (render_here hq hv).mp hy
  rw [hf _ _ hq (within hp) hc, hf _ _ hq hv hr]
  obtain ⟨eq, ext⟩ := D.tag_compare hq hp hc hr ((near_local _ _ _).mp hn) hv
  refine ⟨fun h => ?_, ext⟩
  have he := eq.mp h
  simp only [tag, stamp, localHeight, he, ne_eq, Nat.add_left_cancel_iff]
  exact (local_edge d (D.valid _ hq) hp hc hr).1

private theorem adjacent (D : Chart M on L) {f : Site → V × ℕ} (hf : D.Tags f)
    {x y : Site} (hx : render M on x = true) (hy : render M on y = true) (hn : Near x y) :
    ((f x).1 = (f y).1 → (f x).2 ≠ (f y).2) ∧
    ((f x).1 ≠ (f y).1 → ∃ e, L.active e ∧
      (attachPoint (D.pin e).1 (D.pin e).2 = (x, y) ∨
        attachPoint (D.pin e).1 (D.pin e).2 = (y, x))) := by
  obtain ⟨q, p, hq, hp, hc, rfl⟩ := locate x hx
  rcases edge_point hp hc with hi | ⟨d, rfl⟩
  · obtain ⟨strict, edge⟩ := D.interior_edge hf hq hi hc hy hn
    refine ⟨strict, fun h => ?_⟩
    obtain ⟨e, he, eq⟩ := edge h
    exact ⟨e, he, Or.inl eq⟩
  obtain ⟨r, u, hr, hu, hd, rfl⟩ := locate y hy
  rcases edge_point hu hd with hi | ⟨s, rfl⟩
  · obtain ⟨strict, edge⟩ := D.interior_edge hf hr hi hd hx (near_symm hn)
    refine ⟨fun h => (strict h.symm).symm, fun h => ?_⟩
    obtain ⟨e, he, eq⟩ := edge h.symm
    exact ⟨e, he, Or.inr eq⟩
  · exact (tips_apart q r d s hn).elim

private theorem atHome (D : Chart M on L) {q p : Site} (hq : Valid m n q)
    (hp : insideB p = true) (hc : BlackAt M on q p) :
    (D.tag q p).2 = 0 ↔ home (M.atCell q) (D.parent q) p = true := by
  have h := checked_inside (M.atCell q) (D.parent q) (switchAt M on q) p (D.valid _ hq) hp
  unfold BlackAt at hc
  simp only [checked, hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.1.1.2, decide_eq_true_eq]
  simp only [tag, stamp, localHeight, Nat.add_eq_zero_iff]
  refine and_iff_right_of_imp fun he => ?_
  have hh := h.1.1.2.symm.trans (decide_eq_true he)
  cases ht : M.atCell q with
  | fork => simp [ht, home] at hh
  | comb n e s w =>
    have hbase : home (M.atCell q) (D.parent q) (5, 3) = true := by
      have ha : D.parent q = 4 ∧ p = (5, 3) := by simpa [ht, home] using hh
      simp [ht, home, ha.1]
    have eqMark : (mark (.comb n e s w) (D.parent q) (switchAt M on q) p).1 = 4 := by
      unfold mark
      cases port p <;> rfl
    rw [eqMark, D.ground q hq hbase, Nat.mul_zero]

private theorem tag_root (D : Chart M on L) {f : Site → V × ℕ} (hf : D.Tags f) (v : V) :
    ∃! x, render M on x = true ∧ (f x).1 = v ∧ (f x).2 = 0 := by
  have center (q) (hq : Valid m n q) (h : home (M.atCell q) (D.parent q) (5, 3) = true) :
      render M on (globalPos q (5, 3)) = true ∧ f (globalPos q (5, 3)) = ((D.base q 4).1, 0) := by
    have inked : BlackAt M on q (5, 3) := by
      unfold BlackAt ink
      cases ht : M.atCell q with
      | fork => simp [ht, home] at h
      | comb => rfl
    have box := within (p := (5, 3)) (by decide)
    refine ⟨(render_here hq box).mpr inked, ?_⟩
    rw [hf q _ hq box inked]
    apply Prod.ext _ ((D.atHome hq (by decide) inked).mpr h)
    simp only [tag, stamp, localHeight]
    cases ht : M.atCell q with
    | fork => simp [ht, home] at h
    | comb => rfl
  obtain ⟨q, ⟨hq, hh, hlabel⟩, unique⟩ := D.root v
  obtain ⟨hc, eq⟩ := center q hq hh
  refine ⟨_, ⟨hc, by rw [eq]; exact hlabel, by rw [eq]⟩, ?_⟩
  rintro x ⟨hx, hv, hz⟩
  obtain ⟨r, p, hr, hp, hb, rfl⟩ := locate x hx
  rcases edge_point hp hb with hi | ⟨d, rfl⟩
  · have hom := (D.atHome hr hi hb).mp (by simpa only [hf _ _ hr hp hb] using hz)
    have ep : p = (5, 3) := by
      unfold home at hom
      split at hom
      · exact (of_decide_eq_true hom).2
      · contradiction
    subst p
    rw [(center _ hr hom).2] at hv
    rw [unique r ⟨hr, hom, hv⟩]
  · obtain ⟨y, hy, _⟩ := D.lower_tip hf d hr hb
    exact (Nat.not_lt_zero _ (hz ▸ hy.2.2.2)).elim

private theorem injective_attach {q r : Site} {d e : Side}
    (he : attachPoint q d = attachPoint r e) : (q, d) = (r, e) := by
  have h := congrArg Prod.fst he
  obtain ⟨h₁, h₂⟩ := inside_unique (lip_inside d) (within (lip_inside e)) h
  have inj : Function.Injective lip := by
    intro a b
    revert a b
    decide
  exact Prod.ext h₁ (inj h₂)

private theorem toExpansion [Nonempty V] (D : Chart M on L) :
    Nonempty (Expansion L (render M on)) := by
  obtain ⟨f, hf⟩ := D.globalTag
  change D.Tags f at hf
  let endpoints (e) := attachPoint (D.pin e).1 (D.pin e).2
  refine Marks.expands ⟨fun p => (f p).1, fun p => (f p).2, D.tag_root hf, ?_, ?_,
    endpoints, ?_, ?_, ?_⟩
  · intro x hx hpos
    obtain ⟨q, p, hq, hp, hc, rfl⟩ := locate x hx
    rcases edge_point hp hc with hi | ⟨d, rfl⟩
    · refine D.lower_inside hf hq hi hc ?_
      apply Bool.eq_false_iff.mpr
      intro h
      have hz := (D.atHome hq hi hc).mpr h
      exact (Nat.ne_of_gt hpos) (by rw [hf _ _ hq hp hc]; exact hz)
    · exact D.lower_tip hf d hq hc
  · exact fun _ _ hx hy hn => (D.adjacent hf hx hy hn).1
  · intro e he
    obtain ⟨hq, ⟨hc, act⟩, hs, ht, _⟩ := D.endpoints e he
    let q := (D.pin e).1
    let d := (D.pin e).2
    have black : BlackAt M on q (lip d) := by
      have h := tip_checked (M.atCell q) (D.parent q) (switchAt M on q) d (D.valid q hq)
      change ink (M.atCell q) (switchAt M on q) (tip d) = true at hc
      change branch (M.atCell q) (switchAt M on q) d = true at act
      simp only [checkTip, hc, act, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
      exact h.1.1
    have h₁ := (render_here hq (within (lip_inside d))).mpr black
    have h₂ := (render_here hq (tip_valid d)).mpr hc
    refine ⟨h₁, h₂, lip_adj q d, ?_, ?_⟩
    · exact (congrArg Prod.fst (hf _ _ hq (within (lip_inside d)) black)).trans hs
    · exact (congrArg Prod.fst (hf _ _ hq (tip_valid d) hc)).trans ht
  · exact fun _ _ hx hy hn => (D.adjacent hf hx hy hn).2
  · intro e a he ha eq
    obtain ⟨hq, hc, _⟩ := D.endpoints e he
    have hp : D.pin e = D.pin a := injective_attach eq
    exact (D.external _ _ hq hc).unique ⟨he, rfl⟩ ⟨ha, hp.symm⟩

end Chart

/-! ### Drawing a counter cell

In the lattice of small tiles, a cell occupies 530 columns and 23 rows. Number the rows from
north to south, with the backbone on row 10. Each slot occupies five columns. A contact on
the outside reaches the corresponding horizontal bar; filler branches point back toward the
backbone. The two sides share no vertices except the anchors themselves.

Wire numbers 0 through 106 name the anchors, 110 + 2i and 111 + 2i the upper and lower ties
starting at slot i, 400 through 409 the ten tests, and 410 through 413 the four terminals.
The distance stored for an incoming anchor on the left boundary is relative to the top of
this row; the preceding rows contribute an additional 23 steps each.
-/

private structure Flags where
  hit : Bool
  up : Bool
  down : Bool
  left : Bool
  right : Bool
  deriving DecidableEq

private structure Track where
  wire : ℕ
  dist : ℕ
  prev : Root
  deriving DecidableEq

private def Track.extend (t : Track) (d : Root) : Track := ⟨t.wire, t.dist + 1, d⟩

private def inward (up : Bool) : Root := if up then 2 else 0
private def outward (up : Bool) : Root := if up then 0 else 2

private def tieNumber (up : Bool) (i : ℕ) := 110 + 2 * i + (!up).toNat

private def tieAt (up : Bool) (k : ℕ) : Bool :=
  if h : k + 1 < 106 then
    let x : Slot := ⟨k, by omega⟩
    let y : Slot := ⟨k + 1, h⟩
    decide (signal x = signal y) && (positive x ||
      decide (up = !([1, 11, 23, 29, 31, 33, 35, 39, 49, 61, 67, 83, 89, 91, 95, 101] :
        List ℕ).contains k))
  else false

private def groundLine (g : Flags) (x : ℕ) : Track :=
  if x % 5 = 4 then ⟨x / 5 + 1, 0, 4⟩
  else if x < 4 && !g.left then ⟨0, 10 + x, if x = 0 then 0 else 3⟩
  else ⟨x / 5, x % 5 + 1, 3⟩

private def innerLine (g : Flags) (up : Bool) (x : ℕ) : Track :=
  if x % 5 < 3 then
    if x < 3 && !g.left then
      ⟨0, (if up then 9 else 11) + x, if x = 0 then 0 else 3⟩
    else ⟨x / 5, x % 5 + 2, if x % 5 = 0 then inward up else 3⟩
  else ⟨x / 5 + 1, 5 - x % 5, if x % 5 = 4 then inward up else 1⟩

private def outerLine (g : Flags) (up : Bool) (x : ℕ) : Track :=
  if x % 5 = 3 then ⟨x / 5 + 1, 3, 1⟩ else
    (innerLine g up x).extend (inward up)

private def bar (up : Bool) (x y name h l k r : ℕ) : Option Track :=
  if y = h ∧ l ≤ x ∧ x ≤ r then some ⟨name, x - l, if x = l then 4 else 3⟩
  else if y < h ∧ (x = l ∨ x = k ∨ x = r) then some ⟨name, x - l + (h - y), outward up⟩
  else none

private def copyBar (up : Bool) (x y : ℕ) : Option Track :=
  let i := (x - 2) / 5
  let l := 5 * i + 2
  if tieAt up i then bar up x y (tieNumber up i) 4 l l (l + 4) else none

private def testBar (g : Flags) (up : Bool) (x y : ℕ) : Option Track :=
  let arm := bar up x y
  if up then
    arm 400 5 51 111 147 <|> arm 403 7 187 461 471 <|>
    arm 404 6 197 411 441 <|> arm 408 5 241 301 337
  else
    arm 401 5 41 77 87 <|> arm 402 5 107 137 211 <|> arm 405 5 401 437 497 <|>
    arm 406 6 21 297 327 <|> arm 407 5 231 267 277 <|>
    arm 409 6 (if g.hit then 377 else 387) 387 521

private def terminal (g : Flags) (up : Bool) (x y : ℕ) : Option Track :=
  if up then
    if g.up && x == 161 then some ⟨410, 11 - y, 0⟩
    else if y ≤ 8 ∧ (x = 7 ∨ (g.left ∧ y = 8 ∧ x < 7)) then
      if g.left then some ⟨412, 29 + x + (8 - y), if y = 8 then 3 else 0⟩
      else some ⟨412, 8 - y, if y = 8 then 4 else 0⟩
    else if y ≤ 8 ∧ (x = 501 ∨ (g.right ∧ y = 8 ∧ 501 < x)) then
      some ⟨413, x - 501 + (8 - y), if y < 8 then 0 else if x = 501 then 4 else 3⟩
    else none
  else if g.down then
    if x = 161 ∧ 10 ≤ y then some ⟨411, 12 - y, if y = 12 then 4 else 2⟩
    else if y = 10 ∧ 161 < x ∧ x ≤ 351 then some ⟨411, x - 161 + 2, 3⟩
    else if x = 351 ∧ y < 10 then some ⟨411, 202 - y, 2⟩
    else none
  else none

private def runAt (g : Flags) (up : Bool) (x y : ℕ) : Option Track :=
  copyBar up x y <|> testBar g up x y <|> terminal g up x y

private def column (g : Flags) (up : Bool) (x : ℕ) : ℕ → Track
  | 0 => groundLine g x
  | 1 => innerLine g up x
  | 2 => if x % 5 = 1 then (runAt g up x 2).getD (outerLine g up x) else outerLine g up x
  | y + 3 =>
    (runAt g up x (y + 3)).getD (if y = 0 ∧ x % 5 = 2 then ⟨x / 5 + 1, 5, 1⟩
      else (column g up x (y + 2)).extend (inward up))

-- Keep parameters local to the branches they change, so the common portions of the
-- drawing need only be checked once. The radius-one mask also covers the parent of a cell.
private def affected (k : ℕ) (p : Site) : Flags :=
  ⟨decide (12 ≤ p.1 + k ∧ 377 ≤ p.2 + k ∧ p.2 ≤ 521 + k),
    decide ((p.2 ≤ k ∧ p.1 ≤ k) ∨ (161 ≤ p.2 + k ∧ p.2 ≤ 161 + k ∧ p.1 ≤ 8 + k)),
    decide (12 ≤ p.1 + k ∧ 161 ≤ p.2 + k ∧ p.2 ≤ 351 + k),
    decide (p.2 ≤ 7 + k), decide (501 ≤ p.2 + k ∧ p.1 ≤ 2 + k)⟩

private def limitFlags (b g : Flags) : Flags :=
  ⟨b.hit && g.hit, b.up && g.up, b.down && g.down, b.left && g.left, b.right && g.right⟩

private def track (g : Flags) (p : Site) : Track :=
  let g := limitFlags (affected 0 p) g
  if p.2 = 0 ∧ !g.left then
    ⟨0, p.1, if p.1 = 0 ∧ !g.up then 4 else 0⟩
  else if p.1 ≤ 10 then column g true p.2 (10 - p.1)
  else column g false p.2 (p.1 - 10)

private def selector (q : Site) : Bool :=
  decide ((q.1 = 8 ∨ q.1 = 12) ∧ q.2 % 5 = 2)

private def localParent (g : Flags) (q : Site) : Root :=
  if selector q then 4 else (track g q).prev

private def prong (g : Flags) (q : Site) : Piece :=
  let up := decide (q.1 = 8)
  let l := (runAt g up (q.2 - 1) 2).isSome
  let r := (runAt g up q.2 3).isSome
  .fork up (l && r) (!r)

private def crossing (q : Site) (d : Side) : Bool :=
  decide ((d = 0 ∧ q.1 = 0) ∨ (d = 1 ∧ q.2 = 529) ∨
    (d = 2 ∧ q.1 = 22) ∨ (d = 3 ∧ q.2 = 0))

private def joint (g : Flags) (q : Site) (d : Side) : Bool :=
  match d with
  | 0 => g.up && decide (q.2 = 161 ∨ (q.2 = 0 ∧ g.left = false))
  | 1 => g.right && decide (q.1 = 2 ∨ q.1 = 10)
  | 2 => g.down && decide (q.2 = 161 ∨ (q.2 = 0 ∧ g.left = false))
  | 3 => g.left && decide (q.1 = 2 ∨ q.1 = 10)

private def arm (g : Flags) (q : Site) (d : Side) : Bool :=
  if crossing q d then joint g q d else
    let r := move q d
    if selector r then ink (prong g r) true (tip (opposite d))
    else decide (localParent g q = d.castSucc ∨ localParent g r = (opposite d).castSucc)

private def patternAt (g : Flags) (q : Site) : Piece :=
  if selector q then prong g q else .comb (arm g q 0) (arm g q 1) (arm g q 2) (arm g q 3)

private def plan : Drawing := fun h u d l r => patternAt ⟨h, u, d, l, r⟩

private def flagsAt (rs : Rows) (cs : List ℕ) (p : Site) : Flags :=
  ⟨incident rs cs p.1 p.2, decide (0 < p.1), decide (p.1 + 1 < rs.length),
    decide (0 < p.2), decide (p.2 + 1 < cs.length)⟩

private def blockOf (q : Site) := (q.1 / 23, q.2 / 530)
private def remOf (q : Site) := (q.1 % 23, q.2 % 530)
private def embed (p q : Site) : Site := (p.1 * 23 + q.1, p.2 * 530 + q.2)

private theorem rem_valid (q : Site) : Valid 23 530 (remOf q) := by
  simp only [remOf, Valid]
  omega

private theorem sheet_eq (rs : Rows) (cs : List ℕ) (q : Site) :
    sheet plan rs cs q = patternAt (flagsAt rs cs (blockOf q)) (remOf q) := rfl

private def asSite {m n} (p : Loc m n) : Site := (p.1, p.2)

private def forkSpot {m n} (a : Position m n) (s : Bool) : Site :=
  embed (asSite a.1) (if s then 8 else 12, 5 * a.2.val + 2)

private instance instDecidableValid (m n : ℕ) (p : Site) : Decidable (Valid m n p) :=
  inferInstanceAs (Decidable (p.1 < m ∧ p.2 < n))

private def keyAt (m n : ℕ) (q : Site) : Option (Position m n × Bool) :=
  if h : Valid m n (blockOf q) ∧ selector (remOf q) = true then
    let p : Loc m n := (⟨q.1 / 23, h.1.1⟩, ⟨q.2 / 530, h.1.2⟩)
    some ((p, ⟨q.2 % 530 / 5, by omega⟩), decide (q.1 % 23 = 8))
  else none

private theorem fork_valid {m n} (a : Position m n) (s : Bool) :
    Valid (23 * m) (530 * n) (forkSpot a s) := by
  cases s <;> simp only [Valid, forkSpot, embed, asSite, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem key_fork {m n} (a : Position m n) (s : Bool) :
    keyAt m n (forkSpot a s) = some (a, s) := by
  have hm := a.1.1.isLt
  have hn := a.1.2.isLt
  have hx := a.2.isLt
  cases s <;>
    simp only [keyAt, Valid, forkSpot, embed, asSite, blockOf, selector, remOf, Bool.false_eq_true,
      ↓reduceIte, decide_eq_true_eq] <;>
    split <;> simp [Prod.ext_iff, Fin.ext_iff] <;> omega

private theorem fork_key {m n} {q : Site} {k : Position m n × Bool} (he : keyAt m n q = some k) :
    q = forkSpot k.1 k.2 := by
  unfold keyAt at he
  split at he
  · rename_i h
    obtain rfl := Option.some.inj he
    have hs : (q.1 % 23 = 8 ∨ q.1 % 23 = 12) ∧ q.2 % 530 % 5 = 2 := of_decide_eq_true h.2
    simp only [forkSpot, asSite, embed, Prod.ext_iff, decide_eq_true_eq]
    split <;> omega
  · contradiction

private theorem comb_arm (g : Flags) (p : Site) (d : Side) (h : selector p = false) :
    ink (patternAt g p) true (tip d) = arm g p d := by
  rw [patternAt, ite_eq_right (by simp [h])]
  have hh : ∀ n e s w : Bool, ∀ d : Side,
      ink (.comb n e s w) true (tip d) = ([n, e, s, w].getD d.val false) := by decide
  rw [hh]
  have ds : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := (by decide : ∀ x : Side,
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) d
  rcases ds with rfl | rfl | rfl | rfl <;> rfl

private theorem internal_arm (g : Flags) (p : Site) (d : Side) (hp : Valid 23 530 p)
    (h : crossing p d = false) :
    ink (patternAt g p) true (tip d) = ink (patternAt g (move p d)) true (tip (opposite d)) := by
  have facts : crossing (move p d) (opposite d) = false ∧
      move (move p d) (opposite d) = p ∧ (selector p = false ∨ selector (move p d) = false) := by
    unfold Valid at hp
    have ds : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := (by decide : ∀ x : Side,
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) d
    have apart : selector p = false ∨ selector (move p d) = false := by
      by_cases u : selector p = true
      · right
        have h₁ : (p.1 = 8 ∨ p.1 = 12) ∧ p.2 % 5 = 2 := of_decide_eq_true u
        apply Bool.eq_false_iff.mpr
        intro v
        have h₂ : ((move p d).1 = 8 ∨ (move p d).1 = 12) ∧ (move p d).2 % 5 = 2 :=
          of_decide_eq_true v
        rcases ds with rfl | rfl | rfl | rfl <;> simp +ground [move] at h₂ <;> omega
      · exact .inl (Bool.eq_false_iff.mpr u)
    refine ⟨?_, ?_, apart⟩ <;> rcases ds with rfl | rfl | rfl | rfl <;>
      simp +ground [crossing, opposite, move, Prod.ext_iff] at h ⊢ <;> omega
  obtain ⟨hn, back, notBoth⟩ := facts
  have op : opposite (opposite d) = d := (by decide : ∀ k, opposite (opposite k) = k) d
  cases a : selector p <;> cases b : selector (move p d)
  · rw [comb_arm _ _ _ a, comb_arm _ _ _ b]
    simp [arm, h, hn, a, b, op, back, or_comm]
  · rw [comb_arm _ _ _ a]
    simp [arm, h, b, patternAt]
  · rw [comb_arm _ _ _ b]
    simp [arm, hn, op, back, a, patternAt]
  · simp [a, b] at notBoth

private theorem crossing_arm (g : Flags) (p : Site) (d : Side) (_hp : Valid 23 530 p)
    (h : crossing p d = true) : ink (patternAt g p) true (tip d) = joint g p d := by
  have hs : selector p = false := by
    simp only [selector, decide_eq_false_iff_not]
    simp only [crossing, decide_eq_true_eq] at h
    omega
  rw [comb_arm _ _ _ hs, arm, ite_eq_left h]

private theorem south_north (rs : Rows) (cs : List ℕ) (i j : ℕ)
    (hi : i < 23 * rs.length) (_hj : j < 530 * cs.length) :
    south (sheet plan rs cs (i, j)) =
      if i + 1 < 23 * rs.length then north (sheet plan rs cs (i + 1, j)) else false := by
  rw [sheet_eq, sheet_eq]
  change ink _ true (tip 2) = if _ then ink _ true (tip 0) else false
  by_cases h : i % 23 = 22
  · rw [crossing_arm _ _ _ (rem_valid _) (by simp [crossing, remOf, h]),
      crossing_arm _ _ _ (rem_valid _) (by simp [crossing, remOf]; omega)]
    simp only [flagsAt, blockOf, joint, remOf, show (i + 1) / 23 = i / 23 + 1 by omega,
      show (i / 23 + 1 < rs.length) = (i + 1 < 23 * rs.length) by apply propext; omega]
    split <;> simp_all
  · have he : blockOf (i, j) = blockOf (i + 1, j) := by simp [blockOf]; omega
    have e : move (remOf (i, j)) 2 = remOf (i + 1, j) := by simp [remOf, move]; omega
    rw [internal_arm _ _ _ (rem_valid _) (by simp [crossing, remOf, h]), he, e,
      ite_eq_left (by omega), show opposite 2 = 0 by decide]

private theorem east_west (rs : Rows) (cs : List ℕ) (i j : ℕ)
    (_hi : i < 23 * rs.length) (hj : j < 530 * cs.length) :
    east (sheet plan rs cs (i, j)) =
      if j + 1 < 530 * cs.length then west (sheet plan rs cs (i, j + 1)) else false := by
  rw [sheet_eq, sheet_eq]
  change ink _ true (tip 1) = if _ then ink _ true (tip 3) else false
  by_cases h : j % 530 = 529
  · rw [crossing_arm _ _ _ (rem_valid _) (by simp [crossing, remOf, h]),
      crossing_arm _ _ _ (rem_valid _) (by simp [crossing, remOf]; omega)]
    simp only [flagsAt, blockOf, joint, remOf, show (j + 1) / 530 = j / 530 + 1 by omega,
      show (j / 530 + 1 < cs.length) = (j + 1 < 530 * cs.length) by apply propext; omega]
    split <;> simp_all
    rfl
  · have he : blockOf (i, j) = blockOf (i, j + 1) := by simp [blockOf]; omega
    have e : move (remOf (i, j)) 1 = remOf (i, j + 1) := by simp [remOf, move]; omega
    rw [internal_arm _ _ _ (rem_valid _) (by simp [crossing, remOf, h]), he, e,
      ite_eq_left (by omega), show opposite 1 = 3 by decide]

private def drawing (rs : Rows) (cs : List ℕ) (hr : rs ≠ []) (hc : cs ≠ []) : Tiling rs cs where
  rows := Nat.mul_pos (by decide) (List.length_pos_of_ne_nil hr)
  cols := Nat.mul_pos (by decide) (List.length_pos_of_ne_nil hc)
  atCell := sheet plan rs cs
  key := keyAt rs.length cs.length
  fixed := by
    intro q hi hj hk
    rw [sheet_eq]
    have hv : Valid rs.length cs.length (blockOf q) := by simp only [Valid, blockOf]; omega
    by_cases h : selector (remOf q) = true
    · simp [keyAt, h, hv] at hk
    · rw [patternAt, ite_eq_right h]
      rfl
  inj := fun _ _ _ _ _ _ _ h₁ h₂ => (fork_key h₁).trans (fork_key h₂).symm
  vertical := fun i hi j hj => south_north rs cs i j hi hj
  horizontal := fun i hi j hj => east_west rs cs i j hi hj
  top := by
    intro j _
    rw [sheet_eq]
    change ink _ true (tip 0) = false
    rw [crossing_arm _ _ _ (rem_valid _) (by simp [crossing, remOf])]
    simp [joint, flagsAt, blockOf]
  left := by
    intro i _
    rw [sheet_eq]
    change ink _ true (tip 3) = false
    rw [crossing_arm _ _ _ (rem_valid _) (by simp [crossing, remOf])]
    simp [joint, flagsAt, blockOf]

/-! ### Canonical addresses of the passive trees -/

private abbrev Node (m n : ℕ) := Anchor (Position m n) (Probe m n)

private def address {m n} : Node m n → Site × ℕ
  | .inl none => ((0, 0), 0)
  | .inl (some (p, x)) => (asSite p, x.val + 1)
  | .inr (.copy p x _ s _ _ _) => (asSite p, tieNumber s x.val)
  | .inr (.test p k) => (asSite p, 400 + k.val)
  | .inr (.start p _) => (asSite p, 412)
  | .inr (.stop p _) => (asSite p, 413)
  | .inr (.right p _ _) => (asSite p, 413)
  | .inr (.down p _ _) => (asSite p, 411)

private def resolve (p : Site) (w : ℕ) : Site × ℕ :=
  if w = 0 then if p.2 = 0 then ((0, 0), 0) else ((p.1, p.2 - 1), 106)
  else if w = 410 then ((p.1 - 1, p.2), 411)
  else if w = 412 ∧ p.2 ≠ 0 then ((p.1, p.2 - 1), 413)
  else (p, w)

private def rootAt (g : Flags) (w : ℕ) : Bool :=
  if w = 0 then !g.left && !g.up
  else if w ≤ 106 then true
  else if 110 ≤ w ∧ w < 322 then tieAt (decide (w % 2 = 0)) ((w - 110) / 2)
  else decide (400 ≤ w ∧ w < 410) || (w == 411 && g.down) ||
    (w == 412 && !g.left) || w == 413

private def hub (g : Flags) (w : ℕ) : Site :=
  if w = 0 then (0, 0)
  else if w ≤ 106 then (10, 5 * w - 1)
  else if w < 400 then (if w % 2 = 0 then 6 else 14, 5 * ((w - 110) / 2) + 2)
  else ([(5, 51), (15, 41), (15, 107), (3, 187), (4, 197), (15, 401), (16, 21),
    (15, 231), (5, 241), (16, if g.hit then 377 else 387), (0, 0), (22, 161),
    (2, 7), (2, 501)] : List Site).getD (w - 400) (0, 0)

private theorem asSite_inj {m n} {p q : Loc m n} : asSite p = asSite q ↔ p = q := by
  simp [asSite, Prod.ext_iff, Fin.ext_iff]

private theorem address_inj (m n) : Function.Injective (@address m n) := by
  intro a b
  rcases a with (_ | ⟨p, x⟩) | t <;> rcases b with (_ | ⟨q, y⟩) | s
  · exact fun _ => rfl
  · simp [address]
  · cases s <;> simp [address, tieNumber] <;> omega
  · simp [address]
  · simp [address, Prod.ext_iff, Fin.ext_iff, asSite]
  · cases s <;> simp only [address, Prod.mk.injEq, tieNumber] <;> intro h <;> exfalso <;> omega
  · cases t <;> simp [address, tieNumber]
  · cases t <;> simp only [address, Prod.mk.injEq, tieNumber] <;> intro h <;> exfalso <;> omega
  have small (s : Bool) (x : Slot) : tieNumber s x.val < 400 := by
    cases s <;> simp [tieNumber] <;> omega
  have same (s t : Bool) (x y : Slot) : tieNumber s x.val = tieNumber t y.val ↔ x = y ∧ s = t := by
    cases s <;> cases t <;> simp [tieNumber, Fin.ext_iff] <;> omega
  cases t <;> cases s <;> simp only [address, Prod.mk.injEq, asSite_inj, Sum.inr.injEq] <;>
    rintro ⟨rfl, he⟩
  all_goals
    first
    | rfl
    | (rw [same] at he; obtain ⟨rfl, rfl⟩ := he; congr 1; omega)
    | (congr 1 <;> omega)
    | (exfalso; exact (Nat.not_le_of_gt (small _ _)) (le_trans (by omega) (le_of_eq he)))
    | (exfalso; exact (Nat.not_le_of_gt (small _ _)) (le_trans (by omega) (le_of_eq he.symm)))
    | grind [Fin.ext]

private theorem tieAt_iff {x y : Slot} (s : Bool) (h : x.val + 1 = y.val) :
    tieAt s x.val = true ↔ signal x = signal y ∧ tieSide x s := by
  have hy : x.val + 1 < 106 := h ▸ y.isLt
  unfold tieAt
  rw [dite_eq_left hy]
  have eq : (⟨x.val + 1, hy⟩ : Slot) = y := Fin.ext h
  simp only [eq, tieSide, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

private theorem addr_root {rs : Rows} {cs : List ℕ} (hr : 0 < rs.length) (hc : 0 < cs.length)
    (v : Node rs.length cs.length) :
    Valid rs.length cs.length (address v).1 ∧ (address v).2 < 414 ∧
    rootAt (flagsAt rs cs (address v).1) (address v).2 = true ∧
    resolve (address v).1 (address v).2 = address v := by
  rcases v with (_ | ⟨p, x⟩) | t
  · simp [address, Valid, hr, hc, rootAt, flagsAt, resolve]
  · simp [address, rootAt, resolve, asSite, Valid, p.1.isLt, p.2.isLt,
      show x.val + 1 ≤ 106 by omega, show x.val + 1 < 414 by omega, show x.val + 1 ≠ 410 by omega,
      show x.val + 1 ≠ 412 by omega]
  cases t with
  | copy p x y s h eq side =>
    have tied := (tieAt_iff s h).mpr ⟨eq, side⟩
    let w := tieNumber s x.val
    have bounds : 110 ≤ w ∧ w < 322 := by cases s <;> simp [w, tieNumber] <;> omega
    have parity : decide (w % 2 = 0) = s := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      cases s <;> simp [w, tieNumber]
      omega
    have half : (w - 110) / 2 = x.val := by
      cases s <;> simp [w, tieNumber]
      omega
    change Valid _ _ (asSite p) ∧ w < 414 ∧ rootAt _ w = true ∧ resolve (asSite p) w = _
    refine ⟨⟨p.1.isLt, p.2.isLt⟩, by omega, ?_, ?_⟩
    · rw [rootAt, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left bounds,
        parity, half, tied]
    · unfold resolve
      split_ifs <;> first | rfl | omega
  | test p k =>
    refine ⟨⟨p.1.isLt, p.2.isLt⟩, ?_, ?_, ?_⟩
    · simp only [address]; omega
    · have ok : ∀ (k : Fin 10) (h a b c d : Bool), rootAt ⟨h, a, b, c, d⟩ (400 + k.val) = true := by
        decide +kernel
      exact ok k _ _ _ _ _
    · change resolve (asSite p) (400 + k.val) = (asSite p, 400 + k.val)
      rw [resolve, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  | start p h => simp [address, Valid, asSite, rootAt, flagsAt, resolve, p.1.isLt, h, hc]
  | stop p _ => simp [address, Valid, asSite, rootAt, flagsAt, resolve, p.1.isLt, p.2.isLt]
  | right p _ _ => simp [address, Valid, asSite, rootAt, flagsAt, resolve, p.1.isLt, p.2.isLt]
  | down p i h => simp [address, Valid, asSite, rootAt, flagsAt, resolve, p.1.isLt, p.2.isLt, h]

/-! ### Finite check of the passive tracks

Check an interior parent step against the recorded distance, leaving the few links across a
cell boundary to the seam calculation below. At a root we check both its address and its
location. It suffices to vary just the flags used in the closed neighborhood of the position.
-/

private def varying (b : Bool) (f : Bool → Bool) : Bool := f false && (!b || f true)

private def scenarios (p : Site) (f : Flags → Bool) : Bool :=
  let b := affected 1 p
  varying b.hit fun h => varying b.up fun u => varying b.down fun d =>
    varying b.left fun l => varying b.right fun r => f ⟨h, u, d, l, r⟩

private theorem varying_true {b : Bool} {f : Bool → Bool} (h : varying b f = true) (t : Bool) :
    f (b && t) = true := by cases b <;> cases t <;> simp_all [varying]

private theorem scenarios_true {p : Site} {f : Flags → Bool} (h : scenarios p f = true)
    (g : Flags) :
    f (limitFlags (affected 1 p) g) = true := by
  unfold scenarios at h
  dsimp only at h
  have a := varying_true h g.hit
  have b := varying_true a g.up
  have c := varying_true b g.down
  have d := varying_true c g.left
  exact varying_true d g.right

private def localCheck (g : Flags) (p : Site) :=
  let a := track g p
  let f := limitFlags (affected 0 p) g
  if selector p then true
  else if a.prev = 4 then
    decide (a.wire < 414 ∧ a.dist = 0) && rootAt f a.wire && decide (hub f a.wire = p)
  else
    let d : Side := ⟨a.prev.val % 4, by omega⟩
    if crossing p d then joint f p d
    else
      let r := move p d
      let b := track g r
      !selector r && decide (a.wire = b.wire ∧ a.dist = b.dist + 1)

private def stripCheck (x count : ℕ) : Bool :=
  (List.range count).all fun i => (List.range 23).all fun j =>
    scenarios (j, x + i) fun g => localCheck g (j, x + i)

private theorem limits_mono (p q : Site) (h : p = q ∨ Near p q) (g : Flags) :
    limitFlags (affected 0 q) (limitFlags (affected 1 p) g) = limitFlags (affected 0 q) g := by
  have eq (b c a : Bool) (hc : b = true → c = true) : (b && (c && a)) = (b && a) := by
    cases b <;> simp_all
  unfold Near at h
  rcases h with rfl | h
  · simp only [limitFlags, affected, Flags.mk.injEq]
    refine ⟨eq _ _ _ ?_, eq _ _ _ ?_, eq _ _ _ ?_, eq _ _ _ ?_, eq _ _ _ ?_⟩ <;>
      simp only [decide_eq_true_eq] <;> omega
  · simp only [limitFlags, affected, Flags.mk.injEq]
    refine ⟨eq _ _ _ ?_, eq _ _ _ ?_, eq _ _ _ ?_, eq _ _ _ ?_, eq _ _ _ ?_⟩ <;>
      simp only [decide_eq_true_eq] <;> omega

private theorem check_all (passive : stripCheck 0 530 = true) {p : Site} (hp : Valid 23 530 p)
    (g : Flags) : localCheck g p = true := by
  have h := List.all_eq_true.mp passive _ (List.mem_range.mpr hp.2)
  have hc := List.all_eq_true.mp h _ (List.mem_range.mpr hp.1)
  simp only [Nat.zero_add, Prod.mk.eta] at hc
  have ok := scenarios_true hc g
  have eq (q) (h : p = q ∨ Near p q) : track (limitFlags (affected 1 p) g) q = track g q := by
    unfold track
    rw [limits_mono _ _ h]
  unfold localCheck at ok ⊢
  simp only [eq p (.inl rfl), limits_mono p p (.inl rfl)] at ok
  by_cases he : selector p = true
  · simp [he]
  by_cases hr : (track g p).prev = 4
  · simpa only [he, hr, Bool.false_eq_true, ↓reduceIte] using ok
  let d : Side := ⟨(track g p).prev.val % 4, by omega⟩
  by_cases edge : crossing p d = true
  · simpa only [d, he, hr, edge, ↓reduceIte] using ok
  have hn : Near p (move p d) := by
    have ds : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := (by decide : ∀ x : Side,
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) d
    rcases ds with h | h | h | h <;> rw [h] at edge ⊢ <;>
      simp +ground [Near, crossing, move] at edge ⊢ <;> omega
  have ep := eq _ (.inr hn)
  unfold d at ep
  simpa only [ep] using ok

private theorem root_canonical (rs : Rows) (cs : List ℕ) {p : Site}
    (hp : Valid rs.length cs.length p)
    {w : ℕ} (hw : rootAt (flagsAt rs cs p) w = true) :
    ∃ v : Node rs.length cs.length, address v = (p, w) := by
  let c : Loc rs.length cs.length := (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  unfold rootAt at hw
  split at hw
  · subst w
    simp [flagsAt] at hw
    exact ⟨.inl none, by simp [address, Prod.ext_iff]; omega⟩
  split at hw
  · exact ⟨.inl (some (c, ⟨w - 1, by omega⟩)), by
      simp only [address, Prod.mk.injEq]; exact ⟨rfl, by omega⟩⟩
  split at hw
  · let x : Slot := ⟨(w - 110) / 2, by omega⟩
    let s := decide (w % 2 = 0)
    have hv : x.val + 1 < 106 := by
      by_contra h
      change tieAt s x.val = true at hw
      simp [tieAt, h] at hw
    let y : Slot := ⟨x.val + 1, hv⟩
    obtain ⟨eq, side⟩ := (tieAt_iff (x := x) (y := y) s rfl).mp hw
    refine ⟨.inr (.copy c x y s rfl eq side), Prod.ext rfl ?_⟩
    change tieNumber s x.val = w
    by_cases he : w % 2 = 0 <;> simp [tieNumber, s, x, he] <;> omega
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    flagsAt, Bool.not_eq_true', decide_eq_false_iff_not] at hw
  rcases hw with ((h | ⟨rfl, h⟩) | ⟨rfl, h⟩) | rfl
  · refine ⟨.inr (.test c ⟨w - 400, by omega⟩), ?_⟩
    change (p, 400 + (w - 400)) = (p, w)
    rw [Nat.add_sub_of_le h.1]
  · exact ⟨.inr (.down c ⟨p.1 + 1, h⟩ rfl), rfl⟩
  · exact ⟨.inr (.start c (show p.2 = 0 by omega)), rfl⟩
  · by_cases h : p.2 + 1 < cs.length
    · exact ⟨.inr (.right c ⟨p.2 + 1, h⟩ rfl), rfl⟩
    · exact ⟨.inr (.stop c (show p.2 + 1 = cs.length from le_antisymm hp.2 (le_of_not_gt h))), rfl⟩

private noncomputable def decodeWire (m n : ℕ) (p : Site) (w : ℕ) : Node m n :=
  Function.invFun (@address m n) (resolve p w)

private theorem decode_addr {m n} (p : Site) (w : ℕ) (v : Node m n) (he : resolve p w = address v) :
    decodeWire m n p w = v := by
  unfold decodeWire
  rw [he]
  exact Function.leftInverse_invFun (address_inj m n) v

private def testHub (g : Flags) (w : ℕ) :=
  let p := hub g w
  !rootAt g w || (decide (p.1 < 23 ∧ p.2 < 530) && !selector p &&
    decide ((track g p).prev = 4 ∧ (track g p).wire = w))

private def hubCheck : Bool :=
  (List.range 414).all fun w =>
    varying (w == 409) fun h =>
      scenarios (hub ⟨h, false, false, false, false⟩ w) fun g => testHub g w

private theorem hub_stable (w : ℕ) (hw : w < 414) (a b : Flags) (h : w = 409 → a.hit = b.hit) :
    hub a w = hub b w := by
  have e : ∀ w : Fin 414, ∀ x y : Bool, (w.val = 409 → x = y) →
      hub ⟨x, false, false, false, false⟩ w = hub ⟨y, false, false, false, false⟩ w := by
    decide +kernel
  exact e ⟨w, hw⟩ a.hit b.hit h

private theorem local_hub (g : Flags) (w : ℕ) (hw : w < 414) (p : Site) (radius : ℕ)
    (h : hub g w = p ∨ hub (limitFlags (affected radius p) g) w = p) :
    hub (limitFlags (affected radius p) g) w = hub g w ∧
      rootAt (limitFlags (affected radius p) g) w = rootAt g w := by
  have eq := hub_stable w hw (limitFlags (affected radius p) g) g (by
    intro he
    subst w
    have hs : p.1 = 16 ∧ (p.2 = 377 ∨ p.2 = 387) := by
      rcases h with h | h
      · rw [← h]
        cases g.hit <;> simp +ground [hub, List.getD]
      · rw [← h]
        generalize limitFlags (affected radius p) g = k
        cases k.hit <;> simp +ground [hub, List.getD]
    simp [limitFlags, affected, show 12 ≤ p.1 + radius by omega,
      show 377 ≤ p.2 + radius by omega, show p.2 ≤ 521 + radius by omega])
  refine ⟨eq, ?_⟩
  rw [eq] at h
  have he := h.elim id id
  subst p
  by_cases hz : w = 0
  · subst w
    simp +ground [rootAt, hub, limitFlags, affected]
  by_cases hs : w = 411
  · subst w
    simp +ground [rootAt, hub, limitFlags, affected, List.getD]
    omega
  by_cases hl : w = 412
  · subst w
    simp +ground [rootAt, hub, limitFlags, affected, List.getD]
  have h₁ : (w == 411) = false := by simp [hs]
  have h₂ : (w == 412) = false := by simp [hl]
  simp [rootAt, hz, h₁, h₂]

private theorem at_hub (check : hubCheck = true) (g : Flags) (w : ℕ) (hw : w < 414)
    (ha : rootAt g w = true) : Valid 23 530 (hub g w) ∧ selector (hub g w) = false ∧
      (track g (hub g w)).prev = 4 ∧ (track g (hub g w)).wire = w := by
  have c := varying_true (List.all_eq_true.mp check _ (List.mem_range.mpr hw)) g.hit
  have e := hub_stable w hw ⟨(w == 409) && g.hit, false, false, false, false⟩ g (by
    intro eq; simp [eq])
  rw [e] at c
  have h := scenarios_true c g
  obtain ⟨he, hr⟩ := local_hub g w hw (hub g w) 1 (.inl rfl)
  have eq : track (limitFlags (affected 1 (hub g w)) g) (hub g w) = track g (hub g w) := by
    unfold track
    rw [limits_mono _ _ (.inl rfl)]
  simpa only [testHub, he, hr, eq, ha, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, and_assoc, Valid] using h

private theorem at_root (passive : stripCheck 0 530 = true) (g : Flags) (q : Site)
    (hq : Valid 23 530 q) (ordinary : selector q = false) (zero : (track g q).prev = 4) :
    (track g q).wire < 414 ∧ (track g q).dist = 0 ∧ rootAt g (track g q).wire = true ∧
      hub g (track g q).wire = q := by
  have h := check_all passive hq g
  simp only [localCheck, ordinary, Bool.false_eq_true, zero, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hw, hd⟩, hr⟩, he⟩ := h
  obtain ⟨eq, hroot⟩ := local_hub g _ hw q 0 (.inr he)
  exact ⟨hw, hd, hroot.symm.trans hr, eq.symm.trans he⟩

private theorem unpack (p q : Site) (hq : Valid 23 530 q) :
    blockOf (embed p q) = p ∧ remOf (embed p q) = q := by
  unfold Valid at hq
  simp only [blockOf, remOf, embed, Prod.ext_iff]
  omega

private theorem repack (q : Site) : embed (blockOf q) (remOf q) = q := by
  simp only [blockOf, remOf, embed, Prod.ext_iff]
  omega

private theorem block_valid {m n : ℕ} {q : Site} (h : Valid (23 * m) (530 * n) q) :
    Valid m n (blockOf q) := by
  simp only [Valid, blockOf] at h ⊢
  omega

private theorem embed_valid {m n : ℕ} {p q : Site} (hp : Valid m n p) (hq : Valid 23 530 q) :
    Valid (23 * m) (530 * n) (embed p q) := by
  simp only [Valid, embed] at hp hq ⊢
  omega

private def pathAt (rs : Rows) (cs : List ℕ) (q : Site) :=
  track (flagsAt rs cs (blockOf q)) (remOf q)

private def backAt (rs : Rows) (cs : List ℕ) (q : Site) :=
  localParent (flagsAt rs cs (blockOf q)) (remOf q)

private def rise (p : Site) (a : Track) : ℕ :=
  a.dist + if a.wire = 0 ∧ p.2 = 0 then 23 * p.1 else 0

private noncomputable def coarse (rs : Rows) (cs : List ℕ) (q : Site) :=
  (decodeWire rs.length cs.length (blockOf q) (pathAt rs cs q).wire,
    rise (blockOf q) (pathAt rs cs q))

private noncomputable def basis (rs : Rows) (cs : List ℕ) (q : Site) (a : Root) :=
  if a = 4 then coarse rs cs q else coarse rs cs (move q ⟨a.val % 4, by omega⟩)

private theorem is_home (rs : Rows) (cs : List ℕ) (q : Site) :
    home (sheet plan rs cs q) (backAt rs cs q) (5, 3) = true ↔
      selector (remOf q) = false ∧ (pathAt rs cs q).prev = 4 := by
  rw [sheet_eq]
  cases h : selector (remOf q) <;> simp [patternAt, h, prong, home, backAt, pathAt, localParent]

private theorem drawing_ground (passive : stripCheck 0 530 = true) (rs : Rows) (cs : List ℕ)
    (q : Site) (hh : home (sheet plan rs cs q) (backAt rs cs q) (5, 3) = true) :
    (basis rs cs q 4).2 = 0 := by
  obtain ⟨hs, hp⟩ := (is_home rs cs q).mp hh
  have hr := at_root passive (flagsAt rs cs (blockOf q)) _ (rem_valid q) hs hp
  change (pathAt rs cs q).wire < 414 ∧ (pathAt rs cs q).dist = 0 ∧
    rootAt (flagsAt rs cs (blockOf q)) (pathAt rs cs q).wire = true ∧ _ at hr
  simp only [basis, ↓reduceIte, coarse, rise, hr.2.1, Nat.zero_add]
  split
  · rename_i h
    have he := hr.2.2.1
    rw [h.1] at he
    simp [rootAt, flagsAt] at he
    omega
  · rfl

private theorem drawing_root (passive : stripCheck 0 530 = true) (check : hubCheck = true)
    (rs : Rows) (cs : List ℕ) (hm : 0 < rs.length) (hn : 0 < cs.length)
    (v : Node rs.length cs.length) : ∃! q, Valid (23 * rs.length) (530 * cs.length) q ∧
      home (sheet plan rs cs q) (backAt rs cs q) (5, 3) = true ∧ (basis rs cs q 4).1 = v := by
  let p := (address v).1
  let w := (address v).2
  let a := hub (flagsAt rs cs p) w
  obtain ⟨hp, hw, hr, he⟩ := addr_root hm hn v
  obtain ⟨ha, h₁, h₂, h₃⟩ := at_hub check (flagsAt rs cs p) w hw hr
  obtain ⟨hbp, hra⟩ := unpack p a ha
  refine ⟨embed p a, ⟨embed_valid hp ha, ?_, ?_⟩, ?_⟩
  · rw [is_home, pathAt, hbp, hra]
    exact ⟨h₁, h₂⟩
  · simp only [basis, ↓reduceIte, coarse, pathAt, hbp, hra]
    apply decode_addr
    rw [h₃]
    exact he
  · rintro q ⟨hq, hh, hb⟩
    obtain ⟨hs, hprev⟩ := (is_home rs cs q).mp hh
    obtain ⟨_, _, rh, loc⟩ := at_root passive (flagsAt rs cs (blockOf q)) _ (rem_valid q) hs hprev
    obtain ⟨u, hu⟩ := root_canonical rs cs (block_valid hq) rh
    have hw' := (addr_root hm hn u).2.2.2
    rw [hu] at hw'
    have eq : resolve (blockOf q) (pathAt rs cs q).wire = address u := hw'.trans hu.symm
    change decodeWire rs.length cs.length (blockOf q) (pathAt rs cs q).wire = v at hb
    rw [decode_addr _ _ u eq] at hb
    subst u
    unfold a p w
    rw [hu]
    exact (congrArg (embed (blockOf q)) loc).trans (repack q) |>.symm

/-! ### Edges of the passive trees, including the edges between cells -/

private def margin (g : Flags) :=
  (g.up && !g.left → track g (0, 0) = ⟨0, 0, 0⟩) ∧
  (g.down && !g.left → track g (22, 0) = ⟨0, 22, 0⟩) ∧
  (g.up → track g (0, 161) = ⟨410, 1, 0⟩) ∧
  (g.down → track g (22, 161) = ⟨411, 0, 4⟩) ∧
  (g.left → track g (2, 0) = ⟨412, 29, 3⟩) ∧
  (g.right → track g (2, 529) = ⟨413, 28, 3⟩) ∧
  (g.left → track g (10, 0) = ⟨0, 1, 3⟩) ∧
  (g.right → track g (10, 529) = ⟨106, 0, 4⟩)

set_option maxHeartbeats 4000000 in
-- Reduce the eight boundary track conditions for all 32 combinations of cell flags.
private theorem margin_ok (g : Flags) : margin g := by
  rcases g with ⟨h, u, d, l, r⟩
  unfold margin
  revert h u d l r
  decide +kernel

private def PointsIn (rs : Rows) (cs : List ℕ) (q : Site) (d : Side) :=
  let t := move q d
  Valid (23 * rs.length) (530 * cs.length) t ∧ selector (remOf t) = false ∧
    (coarse rs cs q).1 = (coarse rs cs t).1 ∧ (coarse rs cs q).2 = (coarse rs cs t).2 + 1

private theorem crosses_at (g : Flags) (p : Site) (d : Side) (he : crossing p d = true)
    (hj : joint (limitFlags (affected 0 p) g) p d = true) (hd : (track g p).prev = d.castSucc) :
    (d = 0 ∧ g.up = true ∧ p.1 = 0 ∧ ((p.2 = 0 ∧ g.left = false) ∨ p.2 = 161)) ∨
    (d = 3 ∧ g.left = true ∧ p.2 = 0 ∧ (p.1 = 2 ∨ p.1 = 10)) := by
  have ds : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
    exact (by decide : ∀ k : Side, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) d
  obtain ⟨_, a, _, b, _, c, _, e⟩ := margin_ok g
  rcases ds with rfl | rfl | rfl | rfl
  · left
    have hp : p.1 = 0 := by simpa [crossing] using he
    simp only [joint, limitFlags, Bool.and_eq_true] at hj
    refine ⟨rfl, hj.1.2, hp, ?_⟩
    have hh : ((p.2 = 161 ∨ p.2 = 0 ∧ (limitFlags (affected 0 p) g).left = false)) :=
      of_decide_eq_true hj.2
    rcases hh with h | ⟨h, eq⟩
    · exact Or.inr h
    · exact Or.inl ⟨h, by simpa [limitFlags, affected, h] using eq⟩
  · have hp : p.2 = 529 := by simpa [crossing] using he
    simp only [joint, limitFlags, Bool.and_eq_true, decide_eq_true_eq] at hj
    have hh : g.right = true ∧ (p.1 = 2 ∨ p.1 = 10) := ⟨hj.1.2, hj.2⟩
    rcases hh with ⟨h, h₁ | h₁⟩
    · rw [show p = (2, 529) from Prod.ext h₁ hp, c h] at hd
      contradiction
    · rw [show p = (10, 529) from Prod.ext h₁ hp, e h] at hd
      contradiction
  · have hp : p.1 = 22 := by simpa [crossing] using he
    simp only [joint, limitFlags, Bool.and_eq_true] at hj
    have hd' := hj.1.2
    have hh : ((p.2 = 161 ∨ p.2 = 0 ∧ (limitFlags (affected 0 p) g).left = false)) :=
      of_decide_eq_true hj.2
    rcases hh with h | ⟨h, eq⟩
    · rw [show p = (22, 161) from Prod.ext hp h, b hd'] at hd
      contradiction
    · have hl : g.left = false := by simpa [limitFlags, affected, h] using eq
      rw [show p = (22, 0) from Prod.ext hp h, a (by simp [hd', hl])] at hd
      contradiction
  · have hp : p.2 = 0 := by simpa [crossing] using he
    right
    simp only [joint, limitFlags, Bool.and_eq_true, decide_eq_true_eq] at hj
    exact ⟨rfl, hj.1.2, hp, hj.2⟩

private theorem moving_block (q : Site) (d : Side) (h : crossing (remOf q) d = false) :
    blockOf (move q d) = blockOf q ∧ remOf (move q d) = move (remOf q) d := by
  have ds : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := (by decide : ∀ x : Side,
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) d
  rcases ds with rfl | rfl | rfl | rfl <;>
    simp +ground [crossing, remOf, blockOf, move, Prod.ext_iff] at h ⊢ <;> omega

private theorem incoming {rs : Rows} {cs : List ℕ} {q : Site} {d : Side}
    (hq : Valid (23 * rs.length) (530 * cs.length) q)
    (hx : crossing (remOf q) d = true)
    (hj : joint (limitFlags (affected 0 (remOf q)) (flagsAt rs cs (blockOf q))) (remOf q) d = true)
    (hd : (pathAt rs cs q).prev = d.castSucc) : PointsIn rs cs q d := by
  let p := blockOf q
  let g := flagsAt rs cs p
  have hp : Valid rs.length cs.length p := block_valid hq
  have hp' : p.1 < rs.length ∧ p.2 < cs.length := hp
  unfold Valid at hq
  obtain ⟨_, _, a, _, b, _, c, _⟩ := margin_ok g
  rcases crosses_at g (remOf q) d hx hj hd with ⟨rfl, hu, hy, he⟩ | ⟨rfl, hl, hx, he⟩
  · have pos : 0 < p.1 := of_decide_eq_true hu
    let v : Site := (p.1 - 1, p.2)
    let gv := flagsAt rs cs v
    have down : gv.down = true := by simp [gv, flagsAt, v]; omega
    have hmove : blockOf (move q 0) = v ∧ remOf (move q 0) = (22, (remOf q).2) := by
      have pred (k : ℕ) (h : k % 23 = 0) (hp : 0 < k / 23) :
          (k - 1) / 23 = k / 23 - 1 ∧ (k - 1) % 23 = 22 := by omega
      exact ⟨Prod.ext (pred q.1 hy pos).1 rfl, Prod.ext (pred q.1 hy pos).2 rfl⟩
    have hv : Valid (23 * rs.length) (530 * cs.length) (move q 0) := by
      simp only [move, Valid]; omega
    refine ⟨hv, by simp [hmove.2, selector], ?_⟩
    simp only [coarse, pathAt, hmove.1, hmove.2]
    rcases he with ⟨hx, hl⟩ | hx
    · have e : p.2 = 0 := by simp [g, flagsAt] at hl; omega
      have u := (margin_ok g).1 (by simp [hu, hl])
      have gl : gv.left = false := by simp [gv, flagsAt, v, e]
      have z := (margin_ok gv).2.1 (by simp [down, gl])
      rw [show remOf q = (0, 0) from Prod.ext hy hx]
      change decodeWire _ _ p (track g (0, 0)).wire = decodeWire _ _ v (track gv (22, 0)).wire ∧
        rise p (track g (0, 0)) = rise v (track gv (22, 0)) + 1
      rw [u, z]
      simp [v, decodeWire, resolve, rise, e]
      omega
    · have z := (margin_ok gv).2.2.2.1 down
      have u := a hu
      have eq : remOf q = (0, 161) := Prod.ext hy hx
      rw [eq]
      simp [← show p = blockOf q from rfl, u, z, g, gv, v, decodeWire, resolve, rise]
  · have pos : 0 < p.2 := of_decide_eq_true hl
    let v : Site := (p.1, p.2 - 1)
    let gv := flagsAt rs cs v
    have right : gv.right = true := by simp [gv, flagsAt, v]; omega
    have hmove : blockOf (move q 3) = v ∧ remOf (move q 3) = ((remOf q).1, 529) := by
      have pred (k : ℕ) (h : k % 530 = 0) (hp : 0 < k / 530) :
          (k - 1) / 530 = k / 530 - 1 ∧ (k - 1) % 530 = 529 := by omega
      exact ⟨Prod.ext rfl (pred q.2 hx pos).1, Prod.ext rfl (pred q.2 hx pos).2⟩
    refine ⟨by simp only [Valid, move]; omega, by simp [hmove.2, selector], ?_⟩
    simp only [coarse, pathAt, hmove.1, hmove.2]
    rcases he with hy | hy
    · have z := (margin_ok gv).2.2.2.2.2.1 right
      have u := b hl
      rw [show remOf q = (2, 0) from Prod.ext hy hx]
      simp [← show p = blockOf q from rfl, u, z, g, gv, v, decodeWire, resolve, rise, pos.ne']
    · have z := (margin_ok gv).2.2.2.2.2.2.2 right
      have u := c hl
      rw [show remOf q = (10, 0) from Prod.ext hy hx]
      simp [← show p = blockOf q from rfl, u, z, g, gv, v, decodeWire, resolve, rise, pos.ne']

private theorem parent_step (passive : stripCheck 0 530 = true) (rs : Rows) (cs : List ℕ)
    (q : Site) (d : Side) (hq : Valid (23 * rs.length) (530 * cs.length) q)
    (hd : backAt rs cs q = d.castSucc) : PointsIn rs cs q d := by
  let g := flagsAt rs cs (blockOf q)
  have ordinary : selector (remOf q) = false := by
    by_contra! h
    simp only [backAt, localParent, h, ↓reduceIte] at hd
    have := congrArg Fin.val hd
    simp at this
    omega
  have val : (pathAt rs cs q).prev = d.castSucc := by
    simpa [pathAt, backAt, localParent, ordinary] using hd
  have neq : (pathAt rs cs q).prev ≠ 4 := by rw [val]; simp [Fin.ext_iff]; omega
  have ok := check_all passive (rem_valid q) g
  have cast : (⟨(pathAt rs cs q).prev.val % 4, by omega⟩ : Side) = d := by
    apply Fin.ext
    change (pathAt rs cs q).prev.val % 4 = d.val
    rw [val]
    exact Nat.mod_eq_of_lt d.isLt
  change (track g (remOf q)).prev ≠ 4 at neq
  change (⟨(track g (remOf q)).prev.val % 4, by omega⟩ : Side) = d at cast
  simp only [localCheck, ordinary, Bool.false_eq_true, neq, ↓reduceIte, cast] at ok
  cases h : crossing (remOf q) d
  · rw [ite_eq_right (by simp [h]), Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ok
    obtain ⟨he, hr⟩ := moving_block q d h
    have hv := block_valid hq
    have hm : Valid (23 * rs.length) (530 * cs.length) (move q d) := by
      have h' := embed_valid hv (rem_valid (move q d))
      rwa [← he, repack] at h'
    refine ⟨hm, hr.symm ▸ ok.1, ?_⟩
    obtain ⟨hw, ht⟩ := ok.2
    unfold g at hw ht
    simp only [coarse, pathAt, rise, he, hr, hw, ht, true_and]
    omega
  · apply incoming hq h _ val
    simpa only [h, ↓reduceIte] using ok

private theorem travel {K m n} (M : Mosaic K m n) (on : K → Bool) (q : Site) (d : Side)
    (hq : Valid m n q) (ht : BlackAt M on q (tip d)) :
    Valid m n (move q d) ∧ globalPos q (tip d) = globalPos (move q d) (tip (opposite d)) ∧
      move (move q d) (opposite d) = q ∧ BlackAt M on (move q d) (tip (opposite d)) := by
  have h := (render_here hq (tip_valid d)).mpr ht
  have inner : Inner (6 * m - 1) (6 * n - 1) (globalPos q (tip d)) := by
    by_contra hn
    exact Bool.noConfusion ((render_frame M on _ hn).symm.trans h)
  have facts : Valid m n (move q d) ∧
      globalPos q (tip d) = globalPos (move q d) (tip (opposite d)) ∧
      move (move q d) (opposite d) = q := by
    have ds : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := (by decide : ∀ x : Side,
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) d
    rcases ds with rfl | rfl | rfl | rfl <;>
      simp +ground [Valid, Inner, globalPos, tip, move, opposite, Prod.ext_iff] at hq inner ⊢ <;>
      omega
  rw [facts.2.1] at h
  exact ⟨facts.1, facts.2.1, facts.2.2, (render_here facts.1 (tip_valid _)).mp h⟩

private theorem arm_present {rs : Rows} {cs : List ℕ} {hr hc} {on} {q : Site} {d : Side}
    (hp : selector (remOf q) = false) :
    BlackAt (drawing rs cs hr hc) on q (tip d) ↔
      arm (flagsAt rs cs (blockOf q)) (remOf q) d = true := by
  have pin (p : Piece) (s : Bool) (a : Side) : ink p s (tip a) = ink p true (tip a) := by
    cases p with
    | comb => rfl
    | fork u f t => revert u f t s a; decide +kernel
  unfold BlackAt
  rw [pin]
  change ink (sheet plan rs cs q) true (tip d) = true ↔ _
  rw [sheet_eq, comb_arm _ _ _ hp]

private theorem prev_port (rs : Rows) (cs : List ℕ) (q : Site) (d : Side)
    (hq : Valid (23 * rs.length) (530 * cs.length) q) (h : backAt rs cs q = d.castSucc)
    (passive : stripCheck 0 530 = true) :
    arm (flagsAt rs cs (blockOf q)) (remOf q) d = true := by
  let g := flagsAt rs cs (blockOf q)
  obtain ⟨_, ordinary, _⟩ := parent_step passive rs cs q d hq h
  change localParent g (remOf q) = d.castSucc at h
  rw [arm]
  split
  · rename_i he
    have hd : (pathAt rs cs q).prev = d.castSucc := by
      unfold localParent at h
      split at h
      · have hx := congrArg Fin.val h
        simp at hx
        omega
      · exact h
    have ok := check_all passive (rem_valid q) g
    have hn : selector (remOf q) = false := by
      cases hs : selector (remOf q)
      · rfl
      · simp only [localParent, hs, ↓reduceIte] at h
        have := congrArg Fin.val h
        simp at this
        omega
    have e : (track g (remOf q)).prev = d.castSucc := hd
    have dn : d.castSucc ≠ 4 := by simp [Fin.ext_iff]; omega
    have cast : (⟨d.castSucc.val % 4, by omega⟩ : Side) = d := Fin.ext (Nat.mod_eq_of_lt d.isLt)
    simp only [localCheck, hn, Bool.false_eq_true, e, dn, cast, he, ↓reduceIte] at ok
    change joint g (remOf q) d = true
    rcases crosses_at g _ d he ok e with ⟨rfl, hu, hy, hxy | hx⟩ | ⟨rfl, hl, hx, hxy⟩
    · simp [joint, hu, hxy.1, hxy.2]
    · simp [joint, hu, hx]
    · simp [joint, hl, hxy]
  · rename_i he
    have hb := (moving_block q d (Bool.eq_false_iff.mpr he)).2
    rw [hb] at ordinary
    simp [ordinary, h, g] at *

private def station {m n : ℕ} (u : Setting m n) : Position m n × Bool → Bool :=
  fun t => u t.1 t.2

private def raised {V : Type} (x : V × ℕ) (k : ℕ) : V × ℕ := (x.1, 20 * x.2 + k)

private def sender (rs : Rows) (cs : List ℕ) (q : Site) (d : Side) :=
  donor (sheet plan rs cs q) (backAt rs cs q) d

private noncomputable def tipMark {rs : Rows} {cs : List ℕ} (hr : rs ≠ []) (hc : cs ≠ [])
    (u : Setting rs.length cs.length) (q : Site) (d : Side) :=
  stamp (drawing rs cs hr hc) (station u) (backAt rs cs) (basis rs cs) q (tip d)

private theorem tip_data {rs : Rows} {cs : List ℕ} (hr : rs ≠ []) (hc : cs ≠ [])
    (u : Setting rs.length cs.length) (q : Site) (d : Side) :
    (tipMark hr hc u q d, sender rs cs q d) =
      if selector (remOf q) then (raised (coarse rs cs (move q d)) 20, false)
      else if backAt rs cs q = d.castSucc then (raised (coarse rs cs q) 0, false)
      else (raised (coarse rs cs q) 20, true) := by
  have htip : port (tip d) = some d := (by decide : ∀ k, port (tip k) = some k) d
  have nd : d.castSucc ≠ 4 := by simp [Fin.ext_iff]; omega
  have hcast : (⟨d.val % 4, by omega⟩ : Side) = d := Fin.ext (Nat.mod_eq_of_lt d.isLt)
  unfold tipMark stamp localHeight sender
  simp only [drawing, sheet_eq, patternAt]
  cases he : selector (remOf q)
  · by_cases e : backAt rs cs q = d.castSucc
    · simp [mark, htip, donor, e, raised, basis]
    · have hv : d.val ≠ (backAt rs cs q).val := fun h => e (Fin.ext h.symm)
      simp [mark, htip, donor, e, hv, raised, basis, Ne.symm e]
  · simp [prong, mark, htip, donor, basis, nd, hcast, raised]

private theorem incoming_port {rs : Rows} {cs : List ℕ} {q : Site} {d : Side}
    (he : crossing (remOf q) d = true) (h : joint (flagsAt rs cs (blockOf q)) (remOf q) d = true)
    (side : d = 0 ∨ d = 3) : backAt rs cs q = d.castSucc := by
  let g := flagsAt rs cs (blockOf q)
  let p := remOf q
  have ord : selector p = false := by
    simp only [crossing, decide_eq_true_eq] at he
    simp only [p, selector, decide_eq_false_iff_not]
    omega
  change joint g p d = true at h
  change localParent g p = d.castSucc
  rw [localParent, ite_eq_right (by simp [ord])]
  obtain ⟨a, _, b, _, c, _, e, _⟩ := margin_ok g
  change crossing p d = true at he
  rcases side with rfl | rfl
  · have hp : p.1 = 0 := by simpa [crossing] using he
    change (g.up && decide (p.2 = 161 ∨ (p.2 = 0 ∧ g.left = false))) = true at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hu, hx | ⟨hx, hl⟩⟩
    · rw [show p = (0, 161) from Prod.ext hp hx, b hu]; rfl
    · rw [show p = (0, 0) from Prod.ext hp hx, a (by simp [hu, hl])]; rfl
  · have hp : p.2 = 0 := by simpa [crossing] using he
    change (g.left && decide (p.1 = 2 ∨ p.1 = 10)) = true at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hl, hx | hx⟩
    · rw [show p = (2, 0) from Prod.ext hx hp, c hl]; rfl
    · rw [show p = (10, 0) from Prod.ext hx hp, e hl]; rfl

private theorem shared_parent {rs : Rows} {cs : List ℕ} {hr hc} {on} {q : Site} {d : Side}
    (a : selector (remOf q) = false) (b : selector (remOf (move q d)) = false)
    (x : BlackAt (drawing rs cs hr hc) on q (tip d))
    (y : BlackAt (drawing rs cs hr hc) on (move q d) (tip (opposite d))) :
    backAt rs cs q = d.castSucc ∨ backAt rs cs (move q d) = (opposite d).castSucc := by
  have l := (arm_present a).mp x
  have r := (arm_present b).mp y
  cases he : crossing (remOf q) d
  · obtain ⟨h₁, h₂⟩ := moving_block q d he
    rw [arm, ite_eq_right (by simp [he]), ← h₂, ite_eq_right (by simp [b]), decide_eq_true_eq] at l
    unfold backAt
    rw [h₁]
    exact l
  · rw [arm, ite_eq_left he] at l
    by_cases h : d = 0 ∨ d = 3
    · exact .inl (incoming_port he l h)
    have side : d = 1 ∨ d = 2 :=
      (by decide : ∀ k : Side, ¬(k = 0 ∨ k = 3) → k = 1 ∨ k = 2) d h
    have crossed : crossing (remOf (move q d)) (opposite d) = true := by
      rcases side with rfl | rfl <;>
        simp +ground [crossing, remOf, opposite, move] at he ⊢ <;> omega
    rw [arm, ite_eq_left crossed] at r
    exact .inr (incoming_port crossed r (by rcases side with rfl | rfl <;> decide))

private theorem adjacent_passive (q : Site) (d : Side) (h : selector (remOf q) = true) :
    selector (remOf (move q d)) = false := by
  have hq : (q.1 % 23 = 8 ∨ q.1 % 23 = 12) ∧ q.2 % 530 % 5 = 2 := of_decide_eq_true h
  have ds : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := (by decide : ∀ x : Side,
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) d
  rcases ds with rfl | rfl | rfl | rfl <;> simp +ground [selector, remOf, move] <;> omega

private theorem drawing_shared (passive : stripCheck 0 530 = true) {rs : Rows} {cs : List ℕ}
    (hr : rs ≠ []) (hc : cs ≠ []) (u : Setting rs.length cs.length)
    (q : Site) (d : Side) (hq : Valid (23 * rs.length) (530 * cs.length) q)
    (ht : BlackAt (drawing rs cs hr hc) (station u) q (tip d)) :
    let r := move q d
    Valid (23 * rs.length) (530 * cs.length) r ∧
    globalPos q (tip d) = globalPos r (tip (opposite d)) ∧
    tipMark hr hc u q d = tipMark hr hc u r (opposite d) ∧
    sender rs cs q d ≠ sender rs cs r (opposite d) := by
  obtain ⟨hv, he, hb, hu⟩ := travel _ _ _ _ hq ht
  refine ⟨hv, he, ?_⟩
  let r := move q d
  let e := opposite d
  have h₁ := tip_data hr hc u q d
  have h₂ := tip_data hr hc u r e
  have f := congrArg Prod.fst h₁
  have g := congrArg Prod.snd h₁
  have i := congrArg Prod.fst h₂
  have j := congrArg Prod.snd h₂
  change move r e = q at hb
  change tipMark hr hc u q d = tipMark hr hc u r e ∧ sender rs cs q d ≠ sender rs cs r e
  rw [show tipMark hr hc u q d = _ from f, show tipMark hr hc u r e = _ from i,
    show sender rs cs q d = _ from g, show sender rs cs r e = _ from j]
  by_cases a : selector (remOf q) = true
  · have b : selector (remOf r) = false := adjacent_passive q d a
    have hn : backAt rs cs r ≠ e.castSucc := by
      intro h
      have hy := (parent_step passive rs cs r e hv h).2.1
      rw [hb, a] at hy
      exact Bool.noConfusion hy
    simp only [a, b, hn, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, by decide⟩
  have na := Bool.eq_false_iff.mpr a
  by_cases b : selector (remOf r) = true
  · have hn : backAt rs cs q ≠ d.castSucc := by
      intro h
      have hy := (parent_step passive rs cs q d hq h).2.1
      exact Bool.noConfusion (b.symm.trans hy)
    simp [a, b, hn, hb]
  have nb := Bool.eq_false_iff.mpr b
  rcases shared_parent na nb ht hu with h | h
  · obtain ⟨_, _, eq, dist⟩ := parent_step passive rs cs q d hq h
    have hn : backAt rs cs r ≠ e.castSucc := by
      intro z
      have back := (parent_step passive rs cs r e hv z).2.2.2
      rw [hb] at back
      change (coarse rs cs q).2 = (coarse rs cs r).2 + 1 at dist
      omega
    change (coarse rs cs q).1 = (coarse rs cs r).1 at eq
    change (coarse rs cs q).2 = (coarse rs cs r).2 + 1 at dist
    simp [a, b, h, hn, raised, eq, dist, Nat.mul_succ]
  · change backAt rs cs r = e.castSucc at h
    obtain ⟨_, _, eq, dist⟩ := parent_step passive rs cs r e hv h
    rw [hb] at eq dist
    have hn : backAt rs cs q ≠ d.castSucc := by
      intro z
      have back := (parent_step passive rs cs q d hq z).2.2.2
      change (coarse rs cs q).2 = (coarse rs cs r).2 + 1 at back
      omega
    simp [a, b, h, hn, raised, eq, dist, Nat.mul_succ]

private theorem chart_valid (passive : stripCheck 0 530 = true) (rs : Rows) (cs : List ℕ)
    (q : Site) (hq : Valid (23 * rs.length) (530 * cs.length) q) :
    CorrectPiece (sheet plan rs cs q) (backAt rs cs q) := by
  by_cases h : selector (remOf q) = true
  · rw [sheet_eq, patternAt, ite_eq_left h]
    simp [prong, CorrectPiece, backAt, localParent, h]
  have ord := Bool.eq_false_iff.mpr h
  have mode : ∃ a b c d, sheet plan rs cs q = .comb a b c d := by
    rw [sheet_eq, patternAt, ite_eq_right h]
    exact ⟨_, _, _, _, rfl⟩
  obtain ⟨a, b, c, e, eq⟩ := mode
  rw [eq]
  by_cases hr : backAt rs cs q = 4
  · exact Or.inl hr
  have lo : (backAt rs cs q).val < 4 := by
    have : (backAt rs cs q).val ≠ 4 := fun he => hr (Fin.ext he)
    omega
  let d : Side := ⟨(backAt rs cs q).val, lo⟩
  have hd : backAt rs cs q = d.castSucc := Fin.ext rfl
  refine Or.inr ⟨d, hd, ?_⟩
  rw [← eq, sheet_eq, comb_arm _ _ _ ord]
  exact prev_port rs cs q d hq hd passive

/-! ### The three outgoing directions of an active switch

The east contact always advances one anchor. The two other contacts, when present, point
west and outward. The former serves the left endpoint of a pair of adjacent columns, the
latter the right. For a copy constraint the right arm of the first slot meets the left arm
of the second. The ten tests and four terminals use the remaining arms.
-/

private def slotAt (x : Slot) (s : Bool) : Site := (if s then 8 else 12, 5 * x.val + 2)
private def innerSide (s : Bool) : Side := if s then 2 else 0
private def outerSide (s : Bool) : Side := if s then 0 else 2

private def lead (x : Slot) (s : Bool) (w : ℕ) : Side :=
  if w ≤ 106 then 1 else if w < 400 then
    if w = tieNumber s x.val then outerSide s else 3
  else if positive x then 3 else outerSide s

private def advertised (g : Flags) (x : Slot) (s : Bool) (w : ℕ) :=
  w = x.val + 1 ∨
  (tieAt s x.val = true ∧ w = tieNumber s x.val) ∨
  (0 < x.val ∧ tieAt s (x.val - 1) = true ∧ w = tieNumber s (x.val - 1)) ∨
  (∃ k : Fin 10, w = 400 + k.val ∧ x ∈ (testSlots g.hit k).1 ∧ s = (testSlots g.hit k).2) ∨
  (x = 32 ∧ s = true ∧ g.up = true ∧ w = 410) ∨
  (x = 70 ∧ s = false ∧ g.down = true ∧ w = 411) ∨
  (x = 1 ∧ s = true ∧ w = 412) ∨
  (x = 100 ∧ s = true ∧ w = 413)

private instance instAdvertised (g : Flags) (x : Slot) (s : Bool) (w : ℕ) :
    Decidable (advertised g x s w) := by unfold advertised; infer_instance

private def liveArm (g : Flags) (x : Slot) (s : Bool) (d : Side) :=
  let t := prong g (slotAt x s)
  ink t true (tip d) && branch t true d

private def terminalCode (g : Flags) (x : Slot) (s : Bool) (d : Side) :=
  (track g (move (slotAt x s) d)).wire

private def returnsTo (g : Flags) (x : Slot) (s : Bool) (w : ℕ) :=
  liveArm g x s (lead x s w) && decide (terminalCode g x s (lead x s w) = w)

private def slotCheck (g : Flags) (x : Slot) (s : Bool) : Bool :=
  let ret := returnsTo g x s
  let t := prong g (slotAt x s)
  decide (terminalCode g x s (innerSide s) = x.val) &&
    (let f := mark t 4 true
     decide ((f (lip 1)).1 = (innerSide s).castSucc)) &&
    ret (x.val + 1) && (!tieAt s x.val || ret (tieNumber s x.val)) &&
    (!(decide (0 < x.val) && tieAt s (x.val - 1)) || ret (tieNumber s (x.val - 1))) &&
    (List.finRange 10).all (fun k =>
      !decide (x ∈ (testSlots g.hit k).1 ∧ s = (testSlots g.hit k).2) || ret (400 + k.val)) &&
    (!decide (x = 32 ∧ s = true ∧ g.up = true) || ret 410) &&
    (!decide (x = 70 ∧ s = false ∧ g.down = true) || ret 411) &&
    (!decide (x = 1 ∧ s = true) || ret 412) &&
    (!decide (x = 100 ∧ s = true) || ret 413) &&
    ([0, 1, 2, 3] : List Side).all fun d =>
      let w := terminalCode g x s d
      !liveArm g x s d || decide (advertised g x s w ∧ lead x s w = d ∧
        (mark t 4 true (lip d)).1 = (innerSide s).castSucc)

private def slotSummary := ∀ (g : Flags) (x : Slot) (s : Bool), slotCheck g x s = true

private theorem outgoing (cert : slotSummary) (g : Flags) (x : Slot) (s : Bool) (d : Side)
    (hd : liveArm g x s d = true) :
    let w := terminalCode g x s d
    advertised g x s w ∧ lead x s w = d ∧
      (mark (prong g (slotAt x s)) 4 true (lip d)).1 = (innerSide s).castSucc := by
  have h := cert g x s
  unfold slotCheck at h
  rw [Bool.and_eq_true] at h
  have mem : d ∈ ([0, 1, 2, 3] : List Side) :=
    (by decide : ∀ i : Side, i ∈ ([0, 1, 2, 3] : List Side)) d
  have he := List.all_eq_true.mp h.2 d mem
  simpa only [hd, Bool.not_true, Bool.false_or, decide_eq_true_eq] using he

private theorem returning (cert : slotSummary) (g : Flags) (x : Slot) (s : Bool) (w : ℕ)
    (hw : advertised g x s w) :
    liveArm g x s (lead x s w) = true ∧ terminalCode g x s (lead x s w) = w := by
  have h := cert g x s
  simp only [slotCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, a⟩, b⟩, c⟩, k⟩, l⟩, r⟩, t⟩, u⟩, _⟩ := h
  have good : returnsTo g x s w = true := by
    rcases hw with rfl | ⟨he, rfl⟩ | ⟨hp, he, rfl⟩ | ⟨j, rfl, hm, hs⟩ |
      ⟨hx, hs, hg, rfl⟩ | ⟨hx, hs, hg, rfl⟩ | ⟨hx, hs, rfl⟩ | ⟨hx, hs, rfl⟩
    · exact a
    · exact b.resolve_left (by simp [he])
    · exact c.resolve_left (by simp [he, hp])
    · have f := List.all_eq_true.mp k j (List.mem_finRange j)
      simpa [hm, hs] using f
    · exact l.resolve_left (not_not_intro ⟨hx, hs, hg⟩)
    · exact r.resolve_left (not_not_intro ⟨hx, hs, hg⟩)
    · exact t.resolve_left (not_not_intro ⟨hx, hs⟩)
    · exact u.resolve_left (not_not_intro ⟨hx, hs⟩)
  simpa only [returnsTo, Bool.and_eq_true, decide_eq_true_eq] using good

private theorem inner_code (cert : slotSummary) (g : Flags) (x : Slot) (s : Bool) :
    terminalCode g x s (innerSide s) = x.val := by
  have h := cert g x s
  simp only [slotCheck, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1

private abbrev Plug (m n : ℕ) := Contact (Position m n) (Probe m n)

private def numberAt {m n} (a : Position m n) : Option (Probe m n) → ℕ
  | none => a.2.val + 1
  | some (.copy _ x _ s _ _ _) => tieNumber s x.val
  | some (.test _ k) => 400 + k.val
  | some (.start ..) => 412
  | some (.stop ..) => 413
  | some (.right p _ _) => if a.1 = p then 413 else 412
  | some (.down p _ _) => if a.1 = p then 411 else 410

private def outlet {m n} (e : Plug m n) : Site × Side :=
  (forkSpot e.1 e.2.1, lead e.1.2 e.2.1 (numberAt e.1 e.2.2))

private def target {m n} (a : Position m n) : Option (Probe m n) → Node m n
  | none => .inl (some a)
  | some t => .inr t

private theorem resolve_inner (p : Site) (w : ℕ) (ha : 0 < w) (hb : w < 410) :
    resolve p w = (p, w) := by
  rw [resolve, ite_eq_right ha.ne', ite_eq_right hb.ne, ite_eq_right (by omega)]

private theorem advert_of_contact {rs : Rows} {cs : List ℕ} (a : Position rs.length cs.length)
    (s : Bool) (o : Option (Probe rs.length cs.length))
    (h : ∀ t ∈ o, reads (incidence rs cs) t a s) :
    advertised (flagsAt rs cs (asSite a.1)) a.2 s (numberAt a o) ∧
      resolve (asSite a.1) (numberAt a o) = address (target a o) := by
  cases o with
  | none =>
    refine ⟨Or.inl rfl, ?_⟩
    exact resolve_inner _ (a.2.val + 1) (by omega) (by omega)
  | some t =>
    specialize h t (by simp)
    cases t with
    | copy p x y t step eq side =>
      have tied := (tieAt_iff t step).mpr ⟨eq, side⟩
      have range : 110 ≤ tieNumber t x.val ∧ tieNumber t x.val < 400 := by
        cases t <;> simp [tieNumber] <;> omega
      simp only [reads, contacts, List.mem_cons, List.not_mem_nil, or_false] at h
      obtain ⟨rfl | rfl, rfl⟩ := h
      · refine ⟨Or.inr (Or.inl ⟨tied, rfl⟩), ?_⟩
        exact resolve_inner _ (tieNumber s x.val) (by omega) (by omega)
      · refine ⟨Or.inr (Or.inr (Or.inl ⟨by simp only; omega, ?_, ?_⟩)), ?_⟩
        · simpa only [show y.val - 1 = x.val by omega] using tied
        · simp only [numberAt, show y.val - 1 = x.val by omega]
        · exact resolve_inner _ (tieNumber s x.val) (by omega) (by omega)
    | test p k =>
      simp only [reads, contacts, List.mem_map] at h
      obtain ⟨⟨x, hx, rfl⟩, hs⟩ := h
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl, hx, hs⟩))), ?_⟩
      exact resolve_inner _ (400 + k.val) (by omega) (by omega)
    | start p h₀ =>
      simp only [reads, contacts, List.mem_singleton] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [advertised, numberAt],
        by simp [numberAt, resolve, asSite, h₀, address, target]⟩
    | stop p _ =>
      simp only [reads, contacts, List.mem_singleton] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [advertised, numberAt], rfl⟩
    | right p j hj =>
      simp only [reads, contacts, List.mem_cons, List.not_mem_nil, or_false] at h
      obtain ⟨rfl | rfl, rfl⟩ := h
      · simp [numberAt, advertised, target, resolve, address]
      · have ne : (p.1, j) ≠ p := fun e => by have := congrArg Prod.snd e; simp at this; omega
        have hj' : j.val ≠ 0 := by omega
        simp [numberAt, ne, advertised, target, resolve, address, asSite, hj',
          show j.val - 1 = p.2.val by omega]
    | down p i hi =>
      simp only [reads] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hn := i.isLt
        simp [numberAt, advertised, target, resolve, address, flagsAt, asSite, hi, hn]
      · have ne : (i, p.2) ≠ p := fun e => by have := congrArg Prod.fst e; simp at this; omega
        simp [numberAt, ne, advertised, target, resolve, address, flagsAt, asSite,
          show i.val - 1 = p.1.val by omega, show 0 < i.val by omega]

private theorem contact_of_advert {rs : Rows} {cs : List ℕ}
    (a : Position rs.length cs.length) (s : Bool) (w : ℕ)
    (h : advertised (flagsAt rs cs (asSite a.1)) a.2 s w) :
    ∃ o : Option (Probe rs.length cs.length), numberAt a o = w ∧
      ∀ t ∈ o, reads (incidence rs cs) t a s := by
  obtain ⟨p, x⟩ := a
  change advertised (flagsAt rs cs (asSite p)) x s w at h
  rcases h with rfl | ⟨tie, rfl⟩ | ⟨pos, tie, rfl⟩ | ⟨k, rfl, hm, hs⟩ |
    ⟨rfl, rfl, h, rfl⟩ | ⟨rfl, rfl, h, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨none, rfl, by simp⟩
  · have hx : x.val + 1 < 106 := by
      by_contra he
      simp [tieAt, he] at tie
    let y : Slot := ⟨x.val + 1, hx⟩
    obtain ⟨eq, side⟩ := (tieAt_iff (x := x) (y := y) s rfl).mp tie
    exact ⟨some (.copy p x y s rfl eq side), rfl, by simp [reads, contacts]⟩
  · let y : Slot := ⟨x.val - 1, by omega⟩
    have hxy : y.val + 1 = x.val := Nat.sub_add_cancel pos
    obtain ⟨eq, side⟩ := (tieAt_iff (x := y) (y := x) s hxy).mp tie
    exact ⟨some (.copy p y x s hxy eq side), rfl, by simp [reads, contacts]⟩
  · refine ⟨some (.test p k), rfl, ?_⟩
    intro t ht
    obtain rfl := Option.mem_some_iff.mp ht
    exact ⟨List.mem_map.mpr ⟨x, hm, rfl⟩, hs⟩
  · have pos : 0 < p.1.val := of_decide_eq_true h
    let q : Loc rs.length cs.length := (⟨p.1.val - 1, by omega⟩, p.2)
    have hn : q.1.val + 1 = p.1.val := Nat.sub_add_cancel pos
    have ne : p ≠ q := by intro e; have := congrArg (fun z => z.1.val) e; omega
    exact ⟨some (.down q p.1 hn), by simp [numberAt, ne], by simp [reads, q]⟩
  · have hnext : p.1.val + 1 < rs.length := of_decide_eq_true h
    exact ⟨some (.down p ⟨p.1.val + 1, hnext⟩ rfl), by simp [numberAt], by simp [reads]⟩
  · by_cases hj : p.2.val = 0
    · exact ⟨some (.start p hj), rfl, by simp [reads, contacts]⟩
    let q : Loc rs.length cs.length := (p.1, ⟨p.2.val - 1, by omega⟩)
    have hn : q.2.val + 1 = p.2.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)
    have ne : p ≠ q := by intro e; have := congrArg (fun z => z.2.val) e; omega
    exact ⟨some (.right q p.2 hn), by simp [numberAt, ne], by simp [reads, contacts, q]⟩
  · by_cases hj : p.2.val + 1 < cs.length
    · exact ⟨some (.right p ⟨p.2.val + 1, hj⟩ rfl), by simp [numberAt], by simp [reads, contacts]⟩
    · exact ⟨some (.stop p (by omega)), rfl, by simp [reads, contacts]⟩

private theorem prior_addr {m n} (a : Position m n) :
    resolve (asSite a.1) a.2.val = address (Sum.inl (previous a) : Node m n) := by
  unfold previous
  split_ifs with hx hj
  · simp [address, resolve, asSite, hx, hj]
  · simp [address, resolve, asSite, hx, hj]
  · simp [address, resolve, asSite, hx, Nat.sub_add_cancel (Nat.pos_of_ne_zero hx),
      show a.2.val ≠ 410 by omega, show a.2.val ≠ 412 by omega]

private theorem prior_ne {m n} (a : Position m n) (o : Option (Probe m n)) :
    (Sum.inl (previous a) : Node m n) ≠ target a o := by
  cases o with
  | none =>
    intro h
    have eq : previous a = some a := Sum.inl.inj h
    have earlier : distance (previous a) < distance (some a) :=
      (rowSpine (m := m) (n := n) (fun _ => false)).earlier a
    rw [eq] at earlier
    exact lt_irrefl _ earlier
  | some => simp [target]

private theorem spot_parts {m n} (a : Position m n) (s : Bool) :
    blockOf (forkSpot a s) = asSite a.1 ∧ remOf (forkSpot a s) = slotAt a.2 s :=
  unpack _ _ (by cases s <;> simp only [Valid, Bool.false_eq_true, ↓reduceIte] <;> omega)

private theorem spot_selector {m n} (a : Position m n) (s : Bool) :
    selector (remOf (forkSpot a s)) = true := by
  rw [(spot_parts a s).2]
  cases s <;> simp [slotAt, selector]

private theorem spot_coarse (rs : Rows) (cs : List ℕ) (a : Position rs.length cs.length)
    (s : Bool) (d : Side) : (coarse rs cs (move (forkSpot a s) d)).1 =
    decodeWire rs.length cs.length (asSite a.1)
      (terminalCode (flagsAt rs cs (asSite a.1)) a.2 s d) := by
  obtain ⟨u, v⟩ := spot_parts a s
  have h : crossing (remOf (forkSpot a s)) d = false := by
    have hn := spot_selector a s
    rw [v] at hn ⊢
    cases s <;> simp [slotAt, crossing, selector] at hn ⊢ <;> omega
  obtain ⟨hb, hr⟩ := moving_block (forkSpot a s) d h
  simp only [coarse, pathAt, hb, hr, u, v, terminalCode]

private theorem branch_at {rs : Rows} {cs : List ℕ} {hr hc} (u : Setting rs.length cs.length)
    (a : Position rs.length cs.length) (s : Bool) (d : Side) :
    BranchAt (drawing rs cs hr hc) (station u) (forkSpot a s) d ↔
      u a s = true ∧ liveArm (flagsAt rs cs (asSite a.1)) a.2 s d = true := by
  obtain ⟨bp, rp⟩ := spot_parts a s
  have hs := spot_selector a s
  rw [rp] at hs
  unfold BranchAt BlackAt switchAt
  simp only [drawing, sheet_eq, patternAt, hs, ↓reduceIte, key_fork, Option.elim_some, station,
    bp, rp, liveArm]
  cases u a s <;> simp [prong, branch]

private theorem branches_only {rs : Rows} {cs : List ℕ} {hr hc} (u : Setting rs.length cs.length)
    (q : Site) (d : Side) (hq : Valid (23 * rs.length) (530 * cs.length) q)
    (hb : BranchAt (drawing rs cs hr hc) (station u) q d) :
    ∃ a s, q = forkSpot (m := rs.length) (n := cs.length) a s := by
  have flag : selector (remOf q) = true := by
    by_contra h
    have bad := hb.2
    simp [drawing, sheet_eq, patternAt, h, branch] at bad
  have key : ∃ k, keyAt rs.length cs.length q = some k := by
    simp [keyAt, block_valid hq, flag]
  obtain ⟨k, hk⟩ := key
  exact ⟨k.1, k.2, fork_key hk⟩

private theorem outlet_read {rs : Rows} {cs : List ℕ} (u : Setting rs.length cs.length)
    {a : Position rs.length cs.length} {s : Bool} {o : Option (Probe rs.length cs.length)}
    (he : (wires (rowSpine (incidence rs cs)) u).active (a, s, o)) :
    advertised (flagsAt rs cs (asSite a.1)) a.2 s (numberAt a o) ∧
      resolve (asSite a.1) (numberAt a o) = address (target a o) :=
  advert_of_contact a s o he.2

private theorem destination {m n} (P : Spine (Position m n) (Probe m n)) (u : Setting m n)
    (a : Position m n) (s : Bool) (o : Option (Probe m n)) :
    (wires P u).dst (a, s, o) = target a o := by cases o <;> rfl

private theorem outlet_ends (cert : slotSummary) {rs : Rows} {cs : List ℕ}
    (hr : rs ≠ []) (hc : cs ≠ [])
    (u : Setting rs.length cs.length) (e : Plug rs.length cs.length)
    (he : (wires (rowSpine (incidence rs cs)) u).active e) :
    let L := wires (rowSpine (incidence rs cs)) u
    let q := (outlet e).1
    let d := (outlet e).2
    Valid (23 * rs.length) (530 * cs.length) q ∧
    BranchAt (drawing rs cs hr hc) (station u) q d ∧
    (stamp (drawing rs cs hr hc) (station u) (backAt rs cs) (basis rs cs) q (lip d)).1 = L.src e ∧
    (tipMark hr hc u q d).1 = L.dst e ∧ L.src e ≠ L.dst e := by
  obtain ⟨a, s, o⟩ := e
  let g := flagsAt rs cs (asSite a.1)
  let d := lead a.2 s (numberAt a o)
  let q := forkSpot a s
  have sel := spot_selector a s
  obtain ⟨hp, hcode⟩ := outlet_read u he
  obtain ⟨live, get⟩ := returning cert g a.2 s _ hp
  obtain ⟨_, _, id⟩ := outgoing cert g a.2 s d live
  refine ⟨fork_valid a s, (branch_at _ _ _ _).mpr ⟨he.1, live⟩, ?_, ?_, ?_⟩
  · have p := spot_parts a s
    have ht : (drawing rs cs hr hc).atCell q = prong g (slotAt a.2 s) := by
      change sheet plan rs cs (forkSpot a s) = _
      rw [sheet_eq, patternAt, ite_eq_left sel, p.1, p.2]
    have back : backAt rs cs q = 4 := by
      change localParent _ (remOf (forkSpot a s)) = 4
      rw [localParent, ite_eq_left sel]
    have hu : switchAt (drawing rs cs hr hc) (station u) q = true := by
      change (keyAt rs.length cs.length (forkSpot a s)).elim false (station u) = true
      rw [key_fork]
      exact he.1
    change (stamp _ _ _ _ q (lip d)).1 = Sum.inl (previous a)
    simp only [stamp, localHeight, ht, back, hu, id]
    have comp (i : Side) : basis rs cs q i.castSucc = coarse rs cs (move q i) := by
      have hn : i.castSucc ≠ 4 := by simp [Fin.ext_iff]; omega
      rw [basis, ite_eq_right hn]
      congr 2
      exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [comp, spot_coarse rs cs a s, inner_code cert]
    exact decode_addr _ _ _ (prior_addr a)
  · have ht := congrArg Prod.fst (tip_data hr hc u (forkSpot a s) d)
    rw [ite_eq_left sel] at ht
    rw [destination]
    change (tipMark hr hc u (forkSpot a s) d).1 = target a o
    change tipMark hr hc u (forkSpot a s) d = raised (coarse rs cs (move (forkSpot a s) d)) 20 at ht
    rw [ht]
    change (coarse rs cs (move (forkSpot a s) d)).1 = _
    rw [spot_coarse rs cs a s]
    change decodeWire _ _ _ (terminalCode g a.2 s (lead a.2 s (numberAt a o))) = _
    rw [get]
    exact decode_addr _ _ _ hcode
  · rw [destination]
    exact prior_ne a o

private theorem outlet_unique (cert : slotSummary) {rs : Rows} {cs : List ℕ} (hr : rs ≠ [])
    (hc : cs ≠ []) (u : Setting rs.length cs.length) (q : Site) (d : Side)
    (hq : Valid (23 * rs.length) (530 * cs.length) q)
    (hb : BranchAt (drawing rs cs hr hc) (station u) q d) :
    ∃! e, (wires (rowSpine (incidence rs cs)) u).active e ∧ outlet e = (q, d) := by
  obtain ⟨a, s, rfl⟩ := branches_only u q d hq hb
  obtain ⟨on, arm⟩ := (branch_at u a s d).mp hb
  let g := flagsAt rs cs (asSite a.1)
  let w := terminalCode g a.2 s d
  obtain ⟨ad, ray, _⟩ := outgoing cert g a.2 s d arm
  obtain ⟨o, he, ho⟩ := contact_of_advert (rs := rs) (cs := cs) a s w ad
  have towards : outlet (a, s, o) = (forkSpot a s, d) := by
    change (_, lead a.2 s (numberAt a o)) = _
    rw [he]
    exact Prod.ext rfl ray
  have active : (wires (rowSpine (incidence rs cs)) u).active (a, s, o) := ⟨on, ho⟩
  refine ⟨(a, s, o), ⟨active, towards⟩, ?_⟩
  rintro ⟨b, t, v⟩ ⟨hv, eq⟩
  have spots : forkSpot b t = forkSpot a s := congrArg Prod.fst eq
  have e := congrArg (keyAt rs.length cs.length) spots
  rw [key_fork, key_fork, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨ha, hs⟩ := e
  subst b
  subst t
  have first := (outlet_ends cert hr hc u _ active).2.2.2.1
  have second := (outlet_ends cert hr hc u _ hv).2.2.2.1
  rw [towards, destination] at first
  rw [eq, destination] at second
  have same : target a v = target a o := second.symm.trans first
  have vo : v = o := by
    cases v <;> cases o
    · rfl
    · simp [target] at same
    · simp [target] at same
    · exact congrArg some (Sum.inr.inj same)
  rw [vo]

private theorem assembled (passive : stripCheck 0 530 = true) (check : hubCheck = true)
    (cert : slotSummary) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec yinYangDec := by
  apply reduction_of_drawing plan
  intro rs cs hr hc
  refine ⟨drawing rs cs hr hc, rfl, ?_⟩
  intro u
  let chart : Chart (drawing rs cs hr hc) (station u) (wires (rowSpine (incidence rs cs)) u) := {
    parent := backAt rs cs
    base := basis rs cs
    valid := chart_valid passive rs cs
    root := drawing_root passive check rs cs (List.length_pos_of_ne_nil hr)
      (List.length_pos_of_ne_nil hc)
    ground := fun q _ => drawing_ground passive rs cs q
    shared := drawing_shared passive hr hc u
    pin := outlet
    external := outlet_unique cert hr hc u
    endpoints := outlet_ends cert hr hc u
  }
  exact chart.toExpansion

-- Check small strips separately so kernel reduction never holds the entire drawing in memory.
private theorem strips_join (i a b : ℕ) (ha : stripCheck i a = true)
    (hb : stripCheck (i + a) b = true) : stripCheck i (a + b) = true := by
  simp only [stripCheck, List.range_add, List.all_append, List.all_map, Function.comp_def,
    ← Nat.add_assoc, Bool.and_eq_true] at ha hb ⊢
  exact ⟨ha, hb⟩

set_option maxHeartbeats 12000000 in
-- Check each block of 53 columns, varying only the flags that affect that block.
private theorem certifiedTracks : stripCheck 0 530 = true := by
  apply strips_join 0 265 265
  all_goals
    refine strips_join _ 53 212 ?_ (strips_join _ 53 159 ?_
      (strips_join _ 53 106 ?_ (strips_join _ 53 53 ?_ ?_)))
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
-- Locate every root in the 414 possible addresses of one cell.
private theorem certifiedHubs : hubCheck = true := by decide +kernel

set_option maxHeartbeats 15000000 in
-- Enumerate both sides of all 106 slots for the 32 possible cell types in small batches.
private theorem certifiedSlots : slotSummary := by
  rintro ⟨h, u, d, l, r⟩ x s
  revert l r s x
  cases h <;> cases u <;> cases d <;> decide +kernel

/-- **SAT reduces to YIN-YANG.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Demaine, Lynch, Rudoy and Uno (2021). -/
public theorem satDec_polyManyOneRed_yinYang :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec yinYangDec :=
  assembled certifiedTracks certifiedHubs certifiedSlots

end MetaMathlibExt.Complexity.NPComplete.YinYang
