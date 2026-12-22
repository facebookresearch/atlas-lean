/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountZeroOfOdd
import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountZeroOfEven
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Number of 1-saturated 2-regular simple stacks on an odd number of vertices

For every odd natural number `n` with $n \ge 3$, the number of 1-saturated 2-regular simple stacks
on $[n]$ is $LO_1(n) = \frac{(n-1)(n-3)}{192}(n^2 + 8n + 31)$. This is the statement
`kSaturatedCount_one_of_odd` recorded in
`WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted`, proved here under
the same name.

Write $n = 2c + 3$. The largest number of arcs of a 2-regular simple stack on $[n]$ is $c + 1$,
so $LO_1(n)$ counts the saturated stacks on $[n]$ with $c$ arcs (`kSaturatedCount_eq`), which
have three free vertices. Saturation is restated as: any two free vertices at distance at least
$2$ are separated by a crossing arc (`noAdd_iff`). The count goes by the status of the first
vertex.

* A stack that pairs the first vertex with a later one splits into the stack inside that arc and
  the stack after it, and it is saturated exactly when both parts are (`noAdd_glue`).
* A stack in which the first vertex is free is saturated exactly when the rest is saturated and
  no free vertex of the rest other than its first lies outside every arc (`noAdd_up`). Counting
  those needs two more classes: saturated stacks whose free vertices outside every arc are at
  most the first vertex, and saturated stacks with no such free vertex (`noExt_glue`,
  `extZ_glue`, `extZ_up`).

Together with $LO_0(2m + 1) = 1$ and $LO_0(2m + 2) = (m + 1)(m + 2)/2$
(`kSaturatedCount_zero_of_odd`, `kSaturatedCount_zero_of_even`), this gives, for $c \ge 1$ and
$S(c) = LO_1(2c + 3)$,

$$S(c) = S(c - 1) + c + \frac{c(c + 1)}{2} + \frac{c(c + 1)(c + 2)}{3}, \qquad S(0) = 0,$$

and the closed form follows by induction on $c$ (`cS_formula`). With $m = c + 1$ this recurrence
is $LO_1(2m + 1) = LO_1(2m - 1) + m^3/3 + m^2/2 + m/6 - 1$, the form in which Guo, Jin, Sun and
Weng restate Clote's recurrence (Clote 2006, Corollary 15); its derivation by the first vertex
is derived here.

## References

* Q. Guo, Y. Jin, L. H. Sun and M. Weng, *A semi-bijective algorithm for saturated extended
  2-regular simple stacks*, arXiv:2112.13087v2 (2023), Section 3, Corollary 2, equation (3.7),
  and the recurrence after it, p. 16.
* P. Clote, *Combinatorics of saturated secondary structures of RNA*, J. Comput. Biol. 13(9)
  (2006), 1640–1657, Corollary 13.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountOneOfOdd

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
open Cslib.Bioinformatics.RNA.Nussinov Cslib.Bioinformatics.RNA.PartitionFunction

/-! ### Stacks, free positions and saturation -/

/-- `P` is a noncrossing matching on positions `0` through `n - 1` with at least `d`
positions strictly inside each pair. -/
def IsStack (d n : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ P, p.1 + d < p.2 ∧ p.2 < n) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
  ∀ p ∈ P, ∀ q ∈ P, ¬(p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)

/-- The explicit stack conditions are precisely the uniform secondary structure conditions. -/
theorem isStack_iff_isStructure {d : ℕ} (n : ℕ) (P : Finset (ℕ × ℕ)) :
    IsStack d n P ↔ IsStructure (fun _ _ : Unit => True) d (List.replicate n ()) P :=
  Iff.symm (isStructure_unit_iff d n P)

/-- Position `v` is an endpoint of no pair of `P`. -/
def Free (P : Finset (ℕ × ℕ)) (v : ℕ) : Prop := ∀ p ∈ P, p.1 ≠ v ∧ p.2 ≠ v

/-- The pair `p` crosses the arc from `x` to `y`. -/
def Cross (x y : ℕ) (p : ℕ × ℕ) : Prop :=
  (x < p.1 ∧ p.1 < y ∧ y < p.2) ∨ (p.1 < x ∧ x < p.2 ∧ p.2 < y)

/-- The saturation criterion: a pair of free positions in the diagram at distance greater
than `d` must be crossed by some existing pair. -/
def NoAdd (d n : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ x y, x + d < y → y < n → Free P x → Free P y → ∃ p ∈ P, Cross x y p

/-- `v` is a free position that no pair of `P` encloses. -/
def Ext (P : Finset (ℕ × ℕ)) (v : ℕ) : Prop :=
  Free P v ∧ ∀ p ∈ P, ¬(p.1 < v ∧ v < p.2)

/-- No free position of `P` lies outside every pair. -/
def NoExt (n : ℕ) (P : Finset (ℕ × ℕ)) : Prop := ∀ v < n, ¬Ext P v

/-- Every free position outside all pairs belongs to the first `r` positions. -/
def ExtZ (r n : ℕ) (P : Finset (ℕ × ℕ)) : Prop := ∀ v < n, r ≤ v → ¬Ext P v

/-- On a stack, the crossing criterion is equivalent to maximality under inserting one pair. -/
theorem noAdd_iff {d : ℕ} (n : ℕ) (P : Finset (ℕ × ℕ)) (hP : IsStack d n P) :
    NoAdd d n P ↔ ∀ a ∈ Finset.range n ×ˢ Finset.range n, a ∉ P →
      ¬IsStructure (fun _ _ : Unit => True) d (List.replicate n ()) (insert a P) := by
  constructor
  · intro h a _ haP hins
    rw [← isStack_iff_isStructure] at hins
    obtain ⟨hb, hd, hn⟩ := hins
    have ha := hb a (Finset.mem_insert_self a P)
    have hfr : ∀ p ∈ P, a.1 ≠ p.1 ∧ a.1 ≠ p.2 ∧ a.2 ≠ p.1 ∧ a.2 ≠ p.2 := fun p hp =>
      hd a (Finset.mem_insert_self a P) p (Finset.mem_insert_of_mem hp)
        (fun hap => haP (hap ▸ hp))
    obtain ⟨p, hp, hcr⟩ := h a.1 a.2 ha.1 ha.2
      (fun q hq => ⟨(hfr q hq).1.symm, (hfr q hq).2.1.symm⟩)
      (fun q hq => ⟨(hfr q hq).2.2.1.symm, (hfr q hq).2.2.2.symm⟩)
    rcases hcr with hcr | hcr
    · exact hn a (Finset.mem_insert_self a P) p (Finset.mem_insert_of_mem hp) hcr
    · exact hn p (Finset.mem_insert_of_mem hp) a (Finset.mem_insert_self a P) hcr
  · intro h x y hxy hyn hfx hfy
    by_contra hno
    have hno' : ∀ p ∈ P, ¬Cross x y p := fun p hp hc => hno ⟨p, hp, hc⟩
    have hxP : (x, y) ∉ P := fun hm => (hfx _ hm).1 rfl
    refine h (x, y) ?_ hxP ?_
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · rw [← isStack_iff_isStructure]
      obtain ⟨hb, hd, hn⟩ := hP
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ⟨hxy, hyn⟩
        · exact hb p hp
      · intro p hp q hq hpq
        rcases Finset.mem_insert.mp hp with rfl | hp <;>
          rcases Finset.mem_insert.mp hq with rfl | hq
        · exact absurd rfl hpq
        · have h1 := hfx q hq
          have h2 := hfy q hq
          exact ⟨h1.1.symm, h1.2.symm, h2.1.symm, h2.2.symm⟩
        · have h1 := hfx p hp
          have h2 := hfy p hp
          exact ⟨h1.1, h2.1, h1.2, h2.2⟩
        · exact hd p hp q hq hpq
      · intro p hp q hq
        rcases Finset.mem_insert.mp hp with rfl | hp <;>
          rcases Finset.mem_insert.mp hq with rfl | hq
        · dsimp only
          omega
        · exact fun hc => hno' q hq (Or.inl hc)
        · exact fun hc => hno' p hp (Or.inr hc)
        · exact hn p hp q hq

/-! ### Shifting pairs -/

/-- Shift a pair up by `c`. -/
def up (c : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + c, p.2 + c)

/-- Shift a pair down by `c`. -/
private def down (c : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 - c, p.2 - c)

private theorem up_injective (c : ℕ) : Function.Injective (up c) := by
  intro a b h
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [up] at e1 e2
  exact Prod.ext (by omega) (by omega)

private theorem card_image_up (c : ℕ) (Q : Finset (ℕ × ℕ)) : (Q.image (up c)).card = Q.card :=
  Finset.card_image_of_injective _ (up_injective c)

private theorem image_down_up (c : ℕ) (Q : Finset (ℕ × ℕ)) :
    (Q.image (up c)).image (down c) = Q := by
  rw [Finset.image_image]
  have h : down c ∘ up c = id := by
    funext p
    simp only [Function.comp_apply, up, down, id_eq, Nat.add_sub_cancel]
  rw [h, Finset.image_id]

private theorem image_up_down (c : ℕ) (P : Finset (ℕ × ℕ)) (h : ∀ p ∈ P, c ≤ p.1 ∧ c ≤ p.2) :
    (P.image (down c)).image (up c) = P := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := P)]
  apply Finset.image_congr
  intro p hp
  have hb := h p (Finset.mem_coe.mp hp)
  simp only [Function.comp_apply, up, down, id_eq]
  exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

private theorem card_image_down (c : ℕ) (P : Finset (ℕ × ℕ)) (h : ∀ p ∈ P, c ≤ p.1 ∧ c ≤ p.2) :
    (P.image (down c)).card = P.card := by
  conv_rhs => rw [← image_up_down c P h]
  rw [card_image_up]

private theorem isStack_up {d : ℕ} (c s : ℕ) {Q : Finset (ℕ × ℕ)} (hQ : IsStack d s Q) :
    IsStack d (s + c) (Q.image (up c)) := by
  obtain ⟨hb, hd, hn⟩ := hQ
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    have := hb q hq
    simp only [up]
    omega
  · intro r hr t ht hne
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp ht
    have := hd q hq q' hq' (fun h => hne (by rw [h]))
    simp only [up]
    omega
  · intro r hr t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp ht
    have := hn q hq q' hq'
    simp only [up]
    omega

private theorem isStack_down {d : ℕ} (c s : ℕ) {N : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsStack d N P)
    (hb : ∀ p ∈ P, c ≤ p.1 ∧ p.2 < c + s) : IsStack d s (P.image (down c)) := by
  obtain ⟨hl, hd, hn⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    have := hl q hq
    have := hb q hq
    simp only [down]
    omega
  · intro r hr t ht hne
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp ht
    have := hd q hq q' hq' (fun h => hne (by rw [h]))
    have := hl q hq
    have := hl q' hq'
    have := hb q hq
    have := hb q' hq'
    simp only [down]
    omega
  · intro r hr t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp ht
    have := hn q hq q' hq'
    have := hl q hq
    have := hl q' hq'
    have := hb q hq
    have := hb q' hq'
    simp only [down]
    omega

/-! ### Gluing an outer pair `(0, j)` with an inside and an outside stack -/

/-- The pair `(0, j)` with the stack `A` shifted inside it and the stack `B` shifted after it. -/
def glue (j : ℕ) (A B : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  insert (0, j) (A.image (up 1) ∪ B.image (up (j + 1)))

private theorem mem_glue {j : ℕ} {A B : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ glue j A B ↔ p = (0, j) ∨ (∃ q ∈ A, up 1 q = p) ∨ ∃ q ∈ B, up (j + 1) q = p := by
  simp only [glue, Finset.mem_insert, Finset.mem_union, Finset.mem_image]

private theorem zero_mem_glue {j : ℕ} {A B : Finset (ℕ × ℕ)} : (0, j) ∈ glue j A B :=
  Finset.mem_insert_self _ _

private theorem isStack_glue {d : ℕ} {j t N : ℕ} {A B : Finset (ℕ × ℕ)} (hj : d + 1 ≤ j)
    (hN : N = j + 1 + t) (hA : IsStack d (j - 1) A) (hB : IsStack d t B) :
    IsStack d N (glue j A B) := by
  subst hN
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rcases mem_glue.1 hr with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · dsimp only
      omega
    · have := hA.1 q hq
      simp only [up]
      omega
    · have := hB.1 q hq
      simp only [up]
      omega
  · intro r hr r' hr' hne
    rcases mem_glue.1 hr with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;>
      rcases mem_glue.1 hr' with rfl | ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · exact absurd rfl hne
    · have := hA.1 q' hq'
      simp only [up]
      omega
    · simp only [up]
      omega
    · have := hA.1 q hq
      simp only [up]
      omega
    · have := hA.2.1 q hq q' hq' (fun h => hne (by rw [h]))
      simp only [up]
      omega
    · have := hA.1 q hq
      simp only [up]
      omega
    · simp only [up]
      omega
    · have := hA.1 q' hq'
      simp only [up]
      omega
    · have := hB.2.1 q hq q' hq' (fun h => hne (by rw [h]))
      simp only [up]
      omega
  · intro r hr r' hr'
    rcases mem_glue.1 hr with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;>
      rcases mem_glue.1 hr' with rfl | ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · dsimp only
      omega
    · have := hA.1 q' hq'
      simp only [up]
      omega
    · simp only [up]
      omega
    · simp only [up]
      omega
    · have := hA.2.2 q hq q' hq'
      simp only [up]
      omega
    · have := hA.1 q hq
      simp only [up]
      omega
    · simp only [up]
      omega
    · have := hA.1 q' hq'
      simp only [up]
      omega
    · have := hB.2.2 q hq q' hq'
      simp only [up]
      omega

private theorem card_glue {d : ℕ} {j : ℕ} {A B : Finset (ℕ × ℕ)} (hA : IsStack d (j - 1) A) :
    (glue j A B).card = A.card + B.card + 1 := by
  have hdisj : Disjoint (A.image (up 1)) (B.image (up (j + 1))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨q', -, heq⟩ := Finset.mem_image.mp hp2
    have e1 := congrArg Prod.fst heq
    have := hA.1 q hq
    simp only [up] at e1
    omega
  have hmem : (0, j) ∉ A.image (up 1) ∪ B.image (up (j + 1)) := by
    simp only [Finset.mem_union, Finset.mem_image, not_or]
    constructor
    · rintro ⟨q, -, heq⟩
      have e1 := congrArg Prod.fst heq
      simp only [up] at e1
      omega
    · rintro ⟨q, -, heq⟩
      have e1 := congrArg Prod.fst heq
      simp only [up] at e1
      omega
  rw [glue, Finset.card_insert_of_notMem hmem, Finset.card_union_of_disjoint hdisj,
    card_image_up, card_image_up]

private theorem not_free_glue_zero (j : ℕ) (A B : Finset (ℕ × ℕ)) : ¬Free (glue j A B) 0 :=
  fun h => (h (0, j) zero_mem_glue).1 rfl

private theorem not_free_glue_j (j : ℕ) (A B : Finset (ℕ × ℕ)) : ¬Free (glue j A B) j :=
  fun h => (h (0, j) zero_mem_glue).2 rfl

private theorem free_glue_left {j : ℕ} {A B : Finset (ℕ × ℕ)} {v : ℕ} (hv : v + 1 < j) :
    Free (glue j A B) (v + 1) ↔ Free A v := by
  constructor
  · intro h q hq
    have := h (up 1 q) (mem_glue.2 (Or.inr (Or.inl ⟨q, hq, rfl⟩)))
    simp only [up] at this
    omega
  · intro h p hp
    rcases mem_glue.1 hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · dsimp only
      omega
    · have := h q hq
      simp only [up]
      omega
    · simp only [up]
      omega

private theorem free_glue_right {d : ℕ} {j : ℕ} {A B : Finset (ℕ × ℕ)} (hA : IsStack d (j - 1) A)
    (v : ℕ) : Free (glue j A B) (v + j + 1) ↔ Free B v := by
  constructor
  · intro h q hq
    have := h (up (j + 1) q) (mem_glue.2 (Or.inr (Or.inr ⟨q, hq, rfl⟩)))
    simp only [up] at this
    omega
  · intro h p hp
    rcases mem_glue.1 hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · dsimp only
      omega
    · have := hA.1 q hq
      simp only [up]
      omega
    · have := h q hq
      simp only [up]
      omega

/-- Saturation splits over a glued stack: no arc can be added to it exactly when none can be
added inside or outside the outer pair. -/
theorem noAdd_glue {d : ℕ} {j t N : ℕ} {A B : Finset (ℕ × ℕ)}
    (hN : N = j + 1 + t) (hA : IsStack d (j - 1) A) :
    NoAdd d N (glue j A B) ↔ NoAdd d (j - 1) A ∧ NoAdd d t B := by
  subst hN
  constructor
  · intro h
    refine ⟨fun x y hxy hy hfx hfy => ?_, fun x y hxy hy hfx hfy => ?_⟩
    · obtain ⟨p, hp, hcr⟩ := h (x + 1) (y + 1) (by omega) (by omega)
        ((free_glue_left (by omega)).2 hfx) ((free_glue_left (by omega)).2 hfy)
      rcases mem_glue.1 hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · unfold Cross at hcr
        dsimp only at hcr
        omega
      · refine ⟨q, hq, ?_⟩
        unfold Cross at hcr ⊢
        simp only [up] at hcr
        omega
      · unfold Cross at hcr
        simp only [up] at hcr
        omega
    · obtain ⟨p, hp, hcr⟩ := h (x + j + 1) (y + j + 1) (by omega) (by omega)
        ((free_glue_right hA x).2 hfx) ((free_glue_right hA y).2 hfy)
      rcases mem_glue.1 hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · unfold Cross at hcr
        dsimp only at hcr
        omega
      · have := hA.1 q hq
        unfold Cross at hcr
        simp only [up] at hcr
        omega
      · refine ⟨q, hq, ?_⟩
        unfold Cross at hcr ⊢
        simp only [up] at hcr
        omega
  · rintro ⟨hA', hB'⟩ x y hxy hy hfx hfy
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact not_free_glue_zero j A B hfx
    have hxj : x ≠ j := by
      rintro rfl
      exact not_free_glue_j x A B hfx
    have hyj : y ≠ j := by
      rintro rfl
      exact not_free_glue_j y A B hfy
    rcases Nat.lt_or_gt_of_ne hxj with hxj' | hxj'
    · rcases Nat.lt_or_gt_of_ne hyj with hyj' | hyj'
      · obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
        obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
        obtain ⟨q, hq, hcr⟩ := hA' x' y' (by omega) (by omega)
          ((free_glue_left hxj').1 hfx) ((free_glue_left hyj').1 hfy)
        refine ⟨up 1 q, mem_glue.2 (Or.inr (Or.inl ⟨q, hq, rfl⟩)), ?_⟩
        unfold Cross at hcr ⊢
        simp only [up]
        omega
      · refine ⟨(0, j), zero_mem_glue, ?_⟩
        unfold Cross
        dsimp only
        omega
    · obtain ⟨x', rfl⟩ : ∃ x', x = x' + j + 1 := ⟨x - j - 1, by omega⟩
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + j + 1 := ⟨y - j - 1, by omega⟩
      obtain ⟨q, hq, hcr⟩ := hB' x' y' (by omega) (by omega)
        ((free_glue_right hA x').1 hfx) ((free_glue_right hA y').1 hfy)
      refine ⟨up (j + 1) q, mem_glue.2 (Or.inr (Or.inr ⟨q, hq, rfl⟩)), ?_⟩
      unfold Cross at hcr ⊢
      simp only [up]
      omega

private theorem ext_glue_ge {j : ℕ} {A B : Finset (ℕ × ℕ)} {v : ℕ} (h : Ext (glue j A B) v) :
    j + 1 ≤ v := by
  by_contra hlt
  obtain ⟨hf, he⟩ := h
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · exact not_free_glue_zero j A B hf
  · by_cases hvj : v = j
    · subst hvj
      exact not_free_glue_j v A B hf
    · exact he (0, j) zero_mem_glue ⟨hv, by omega⟩

private theorem ext_glue_right {d : ℕ} {j : ℕ} {A B : Finset (ℕ × ℕ)} (hA : IsStack d (j - 1) A)
    (v : ℕ) : Ext (glue j A B) (v + j + 1) ↔ Ext B v := by
  unfold Ext
  rw [free_glue_right hA v]
  constructor
  · rintro ⟨hf, he⟩
    refine ⟨hf, fun q hq hlt => he (up (j + 1) q) (mem_glue.2 (Or.inr (Or.inr ⟨q, hq, rfl⟩))) ?_⟩
    simp only [up]
    omega
  · rintro ⟨hf, he⟩
    refine ⟨hf, fun p hp hlt => ?_⟩
    rcases mem_glue.1 hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · dsimp only at hlt
      omega
    · have := hA.1 q hq
      simp only [up] at hlt
      omega
    · simp only [up] at hlt
      exact he q hq ⟨by omega, by omega⟩

private theorem noExt_glue {d : ℕ} {j t N : ℕ} {A B : Finset (ℕ × ℕ)} (hN : N = j + 1 + t)
    (hA : IsStack d (j - 1) A) : NoExt N (glue j A B) ↔ NoExt t B := by
  constructor
  · intro h v hv hext
    exact h (v + j + 1) (by omega) ((ext_glue_right hA v).2 hext)
  · intro h v hv hext
    have hge := ext_glue_ge hext
    obtain ⟨w, rfl⟩ : ∃ w, v = w + j + 1 := ⟨v - j - 1, by omega⟩
    exact h w (by omega) ((ext_glue_right hA w).1 hext)

/-- If the first pair covers the first `r` positions, exterior free positions must all lie
in the suffix, so bounding them to these `r` positions excludes them entirely. -/
theorem extZ_glue {d : ℕ} {r j t N : ℕ} (hr : r ≤ j + 1) {A B : Finset (ℕ × ℕ)} (hN : N = j + 1 + t)
    (hA : IsStack d (j - 1) A) : ExtZ r N (glue j A B) ↔ NoExt t B := by
  constructor
  · intro h v hv hext
    exact h (v + j + 1) (by omega) (by omega) ((ext_glue_right hA v).2 hext)
  · intro h v hv _ hext
    have hge := ext_glue_ge hext
    obtain ⟨w, rfl⟩ : ∃ w, v = w + j + 1 := ⟨v - j - 1, by omega⟩
    exact h w (by omega) ((ext_glue_right hA w).1 hext)

/-! ### Stacks whose position `0` is free -/

private theorem free_up_zero (Q : Finset (ℕ × ℕ)) : Free (Q.image (up 1)) 0 := by
  intro p hp
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
  simp only [up]
  omega

private theorem free_up_succ (Q : Finset (ℕ × ℕ)) (v : ℕ) :
    Free (Q.image (up 1)) (v + 1) ↔ Free Q v := by
  constructor
  · intro h q hq
    have := h (up 1 q) (Finset.mem_image_of_mem _ hq)
    simp only [up] at this
    omega
  · intro h p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have := h q hq
    simp only [up]
    omega

/-- Prepending a free position makes it exterior. -/
theorem ext_up_zero (Q : Finset (ℕ × ℕ)) : Ext (Q.image (up 1)) 0 :=
  ⟨free_up_zero Q, fun _ _ h => by omega⟩

private theorem ext_up_succ (Q : Finset (ℕ × ℕ)) (v : ℕ) :
    Ext (Q.image (up 1)) (v + 1) ↔ Ext Q v := by
  unfold Ext
  rw [free_up_succ]
  constructor
  · rintro ⟨hf, he⟩
    refine ⟨hf, fun q hq hlt => he (up 1 q) (Finset.mem_image_of_mem _ hq) ?_⟩
    simp only [up]
    omega
  · rintro ⟨hf, he⟩
    refine ⟨hf, fun p hp hlt => ?_⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    simp only [up] at hlt
    exact he q hq ⟨by omega, by omega⟩

/-- A stack with position `0` free is saturated exactly when the rest is saturated and has no
free position outside every pair beyond its first `d` positions. -/
theorem noAdd_up {d : ℕ} {n : ℕ} (Q : Finset (ℕ × ℕ)) :
    NoAdd d (n + 1) (Q.image (up 1)) ↔ NoAdd d n Q ∧ ExtZ d n Q := by
  constructor
  · intro h
    refine ⟨fun x y hxy hy hfx hfy => ?_, fun v hv hv1 hext => ?_⟩
    · obtain ⟨p, hp, hcr⟩ := h (x + 1) (y + 1) (by omega) (by omega)
        ((free_up_succ Q x).2 hfx) ((free_up_succ Q y).2 hfy)
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      refine ⟨q, hq, ?_⟩
      unfold Cross at hcr ⊢
      simp only [up] at hcr
      omega
    · obtain ⟨p, hp, hcr⟩ := h 0 (v + 1) (by omega) (by omega) (free_up_zero Q)
        ((free_up_succ Q v).2 hext.1)
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      unfold Cross at hcr
      simp only [up] at hcr
      exact hext.2 q hq ⟨by omega, by omega⟩
  · rintro ⟨hQ, hZ⟩ x y hxy hy hfx hfy
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · obtain ⟨v, rfl⟩ : ∃ v, y = v + 1 := ⟨y - 1, by omega⟩
      have hfv := (free_up_succ Q v).1 hfy
      have hne : ¬Ext Q v := hZ v (by omega) (by omega)
      have : ∃ q ∈ Q, q.1 < v ∧ v < q.2 := by
        by_contra hno
        exact hne ⟨hfv, fun q hq hlt => hno ⟨q, hq, hlt⟩⟩
      obtain ⟨q, hq, hlt⟩ := this
      refine ⟨up 1 q, Finset.mem_image_of_mem _ hq, ?_⟩
      unfold Cross
      simp only [up]
      omega
    · obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      obtain ⟨q, hq, hcr⟩ := hQ x' y' (by omega) (by omega) ((free_up_succ Q x').1 hfx)
        ((free_up_succ Q y').1 hfy)
      refine ⟨up 1 q, Finset.mem_image_of_mem _ hq, ?_⟩
      unfold Cross at hcr ⊢
      simp only [up]
      omega

/-- Prepending a free position increases the bound on exterior free positions by one. -/
theorem extZ_up {r n : ℕ} (Q : Finset (ℕ × ℕ)) :
    ExtZ (r + 1) (n + 1) (Q.image (up 1)) ↔ ExtZ r n Q := by
  constructor
  · intro h v hv hr hext
    exact h (v + 1) (by omega) (by omega) ((ext_up_succ Q v).2 hext)
  · intro h v hv hr hext
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    exact h w (by omega) (by omega) ((ext_up_succ Q w).1 hext)

private theorem not_noExt_up {n : ℕ} (Q : Finset (ℕ × ℕ)) : ¬NoExt (n + 1) (Q.image (up 1)) :=
  fun h => h 0 (by omega) (ext_up_zero Q)

/-! ### Splitting a stack that contains `(0, j)` -/

/-- The pairs inside `(0, j)`, shifted down to start at `0`. -/
private def ins (j : ℕ) (P : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (P.filter fun p => p.2 < j).image (down 1)

/-- The pairs after `(0, j)`, shifted down to start at `0`. -/
private def outs (j : ℕ) (P : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (P.filter fun p => j < p.1).image (down (j + 1))

private theorem split_mem {d n j : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsStack d n P) (hj : (0, j) ∈ P)
    {p : ℕ × ℕ} (hp : p ∈ P) (hne : p ≠ (0, j)) : 1 ≤ p.1 ∧ (p.2 < j ∨ j < p.1) := by
  have hbj := hP.1 (0, j) hj
  have hd := hP.2.1 p hp (0, j) hj hne
  have hnc := hP.2.2 (0, j) hj p hp
  have hl := hP.1 p hp
  dsimp only at hbj hd hnc
  omega

private theorem isStack_ins {d : ℕ} {n j : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsStack d n P)
    (hj : (0, j) ∈ P) : IsStack d (j - 1) (ins j P) := by
  have hF : IsStack d n (P.filter fun p => p.2 < j) :=
    ⟨fun p hp => hP.1 p (Finset.filter_subset _ _ hp),
      fun p hp q hq => hP.2.1 p (Finset.filter_subset _ _ hp) q (Finset.filter_subset _ _ hq),
      fun p hp q hq => hP.2.2 p (Finset.filter_subset _ _ hp) q (Finset.filter_subset _ _ hq)⟩
  apply isStack_down 1 (j - 1) hF
  intro p hp
  rw [Finset.mem_filter] at hp
  have hne : p ≠ (0, j) := by
    rintro rfl
    simp at hp
  have := split_mem hP hj hp.1 hne
  omega

private theorem isStack_outs {d : ℕ} {n j : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsStack d n P)
    (hj : (0, j) ∈ P) : IsStack d (n - j - 1) (outs j P) := by
  have hF : IsStack d n (P.filter fun p => j < p.1) :=
    ⟨fun p hp => hP.1 p (Finset.filter_subset _ _ hp),
      fun p hp q hq => hP.2.1 p (Finset.filter_subset _ _ hp) q (Finset.filter_subset _ _ hq),
      fun p hp q hq => hP.2.2 p (Finset.filter_subset _ _ hp) q (Finset.filter_subset _ _ hq)⟩
  have hbj := hP.1 (0, j) hj
  apply isStack_down (j + 1) (n - j - 1) hF
  intro p hp
  rw [Finset.mem_filter] at hp
  have := hP.1 p hp.1
  dsimp only at hbj
  omega

private theorem glue_ins_outs {d : ℕ} {n j : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsStack d n P)
    (hj : (0, j) ∈ P) : glue j (ins j P) (outs j P) = P := by
  have h1 : (ins j P).image (up 1) = P.filter fun p => p.2 < j := by
    apply image_up_down
    intro p hp
    rw [Finset.mem_filter] at hp
    have hne : p ≠ (0, j) := by
      rintro rfl
      simp at hp
    have := split_mem hP hj hp.1 hne
    have := hP.1 p hp.1
    omega
  have h2 : (outs j P).image (up (j + 1)) = P.filter fun p => j < p.1 := by
    apply image_up_down
    intro p hp
    rw [Finset.mem_filter] at hp
    have := hP.1 p hp.1
    omega
  rw [glue, h1, h2]
  ext p
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨hp, -⟩ | ⟨hp, -⟩)
    · exact hj
    · exact hp
    · exact hp
  · intro hp
    by_cases hne : p = (0, j)
    · exact Or.inl hne
    · rcases (split_mem hP hj hp hne).2 with h | h
      · exact Or.inr (Or.inl ⟨hp, h⟩)
      · exact Or.inr (Or.inr ⟨hp, h⟩)

private theorem ins_glue {d : ℕ} {j : ℕ} {A B : Finset (ℕ × ℕ)} (hA : IsStack d (j - 1) A) :
    ins j (glue j A B) = A := by
  have h : (glue j A B).filter (fun p => p.2 < j) = A.image (up 1) := by
    ext p
    rw [Finset.mem_filter, mem_glue]
    constructor
    · rintro ⟨rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, hlt⟩
      · simp at hlt
      · exact Finset.mem_image_of_mem _ hq
      · simp only [up] at hlt
        omega
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have := hA.1 q hq
      exact ⟨Or.inr (Or.inl ⟨q, hq, rfl⟩), by simp only [up]; omega⟩
  rw [ins, h, image_down_up]

private theorem outs_glue {d : ℕ} {j : ℕ} {A B : Finset (ℕ × ℕ)} (hA : IsStack d (j - 1) A) :
    outs j (glue j A B) = B := by
  have h : (glue j A B).filter (fun p => j < p.1) = B.image (up (j + 1)) := by
    ext p
    rw [Finset.mem_filter, mem_glue]
    constructor
    · rintro ⟨rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, hlt⟩
      · simp at hlt
      · have := hA.1 q hq
        simp only [up] at hlt
        omega
      · exact Finset.mem_image_of_mem _ hq
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨Or.inr (Or.inr ⟨q, hq, rfl⟩), by simp only [up]; omega⟩
  rw [outs, h, image_down_up]

/-! ### Counting stacks by the status of position `0` -/

/-- The pairs `(i, j)` with `i + d < j < n`. -/
def cands (d n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter fun p => p.1 + d < p.2

open Classical in
/-- Simple stacks on `n` positions with `c` pairs, minimum hairpin `d`, satisfying `Φ`. -/
noncomputable def stackSet (d : ℕ) (Φ : ℕ → Finset (ℕ × ℕ) → Prop) (n c : ℕ) :
    Finset (Finset (ℕ × ℕ)) :=
  (cands d n).powerset.filter fun P => IsStack d n P ∧ Φ n P ∧ P.card = c

/-- Membership means being a stack of the prescribed size satisfying the given predicate. -/
theorem mem_stacks {d : ℕ} {Φ : ℕ → Finset (ℕ × ℕ) → Prop} {n c : ℕ} {P : Finset (ℕ × ℕ)} :
    P ∈ stackSet d Φ n c ↔ IsStack d n P ∧ Φ n P ∧ P.card = c := by
  unfold stackSet
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨fun p hp => ?_, h⟩⟩
  have := h.1.1 p hp
  simp only [cands, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- A nonempty stack on `n` positions with `c` pairs has $2c + 1 \le n$. -/
private theorem stacks_eq_empty (Φ : ℕ → Finset (ℕ × ℕ) → Prop) {n c : ℕ} (hc : 1 ≤ c)
    (hn : n < 2 * c + 1) : stackSet 1 Φ n c = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  rw [mem_stacks] at hP
  obtain ⟨hS, -, hcard⟩ := hP
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  have h := card_le_of_isStructure (m := 2) ((isStack_iff_isStructure n P).mp hS) hne
  omega

/-- The empty stack is the only stack on no positions with no pairs, if allowed by `Φ`. -/
theorem card_stacks_zero_zero (d : ℕ) (Φ : ℕ → Finset (ℕ × ℕ) → Prop) (h : Φ 0 ∅) :
    (stackSet d Φ 0 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨∅, ?_⟩
  ext P
  rw [mem_stacks, Finset.mem_singleton]
  constructor
  · rintro ⟨-, -, hc⟩
    exact Finset.card_eq_zero.mp hc
  · rintro rfl
    exact ⟨⟨by simp, by simp, by simp⟩, h, rfl⟩

private theorem card_mul_eq_zero {Φ₁ Φ₂ : ℕ → Finset (ℕ × ℕ) → Prop} {a c₁ b c₂ : ℕ}
    (h : ¬((c₁ = 0 ∨ 2 * c₁ + 1 ≤ a) ∧ (c₂ = 0 ∨ 2 * c₂ + 1 ≤ b))) :
    (stackSet 1 Φ₁ a c₁).card * (stackSet 1 Φ₂ b c₂).card = 0 := by
  rcases not_and_or.mp h with h1 | h1
  · rw [stacks_eq_empty Φ₁ (by omega) (by omega), Finset.card_empty, zero_mul]
  · rw [stacks_eq_empty Φ₂ (by omega) (by omega), Finset.card_empty, mul_zero]

open Classical in
/-- Partition stacks by whether `0` is free or paired with a unique `j`, `d < j < n`.
The empty diagram on no positions is included in the free term. -/
theorem card_stacks_eq (d : ℕ) (Φ : ℕ → Finset (ℕ × ℕ) → Prop) (n c : ℕ) :
    (stackSet d Φ n c).card = ((stackSet d Φ n c).filter fun P => Free P 0).card +
      ∑ j ∈ Finset.Ico (d + 1) n, ((stackSet d Φ n c).filter fun P => (0, j) ∈ P).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := stackSet d Φ n c) (fun P => Free P 0)]
  congr 1
  rw [← Finset.card_biUnion]
  · congr 1
    ext P
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨hP, hnf⟩
      have hS := (mem_stacks.mp hP).1
      have hex : ∃ p ∈ P, p.1 = 0 := by
        by_contra hno
        exact hnf fun p hp => ⟨fun h => hno ⟨p, hp, h⟩, by have := (hS.1 p hp).1; omega⟩
      obtain ⟨p, hp, hp0⟩ := hex
      have hb := hS.1 p hp
      refine ⟨p.2, ⟨by omega, hb.2⟩, hP, ?_⟩
      have hpe : p = (0, p.2) := Prod.ext hp0 rfl
      rwa [← hpe]
    · rintro ⟨j, -, hP, hj⟩
      exact ⟨hP, fun hf => (hf _ hj).1 rfl⟩
  · intro j _ j' _ hjj'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P hP hP'
    simp only [Finset.mem_filter] at hP hP'
    have hS := (mem_stacks.mp hP.1).1
    have := hS.2.1 (0, j) hP.2 (0, j') hP'.2 (fun h => hjj' (congrArg Prod.snd h))
    exact this.1 rfl

open Classical in
/-- When prepending a free position converts the condition `Φ` on the result to `Ψ` on
the remainder, `Φ`-stacks with first position free count `Ψ`-stacks on one fewer position
with the same number of pairs. -/
theorem card_free (d : ℕ) (Φ Ψ : ℕ → Finset (ℕ × ℕ) → Prop)
    (h : ∀ n (Q : Finset (ℕ × ℕ)), Φ (n + 1) (Q.image (up 1)) ↔ Ψ n Q)
    (n c : ℕ) :
    ((stackSet d Φ (n + 1) c).filter fun P => Free P 0).card = (stackSet d Ψ n c).card := by
  refine Finset.card_nbij' (fun P => P.image (down 1)) (fun Q => Q.image (up 1)) ?_ ?_ ?_ ?_
  · intro P hP
    rw [Finset.mem_coe, Finset.mem_filter, mem_stacks] at hP
    obtain ⟨⟨hS, hΦ, hc⟩, hf⟩ := hP
    have hb : ∀ p ∈ P, 1 ≤ p.1 ∧ 1 ≤ p.2 := fun p hp => by
      have := hf p hp
      have := (hS.1 p hp).1
      omega
    have hS' : IsStack d n (P.image (down 1)) := isStack_down 1 n hS (fun p hp => by
      have := hb p hp
      have := hS.1 p hp
      omega)
    rw [Finset.mem_coe, mem_stacks]
    refine ⟨hS', (h n _).1 (by rwa [image_up_down 1 P hb]), ?_⟩
    rw [card_image_down 1 P hb, hc]
  · intro Q hQ
    rw [Finset.mem_coe, mem_stacks] at hQ
    obtain ⟨hS, hΨ, hc⟩ := hQ
    rw [Finset.mem_coe, Finset.mem_filter, mem_stacks]
    exact ⟨⟨isStack_up 1 n hS, (h n Q).2 hΨ, by rw [card_image_up, hc]⟩, free_up_zero Q⟩
  · intro P hP
    rw [Finset.mem_coe, Finset.mem_filter, mem_stacks] at hP
    obtain ⟨⟨hS, -, -⟩, hf⟩ := hP
    exact image_up_down 1 P fun p hp => by
      have := hf p hp
      have := (hS.1 p hp).1
      omega
  · intro Q _
    exact image_down_up 1 Q

/-- For `d < j < n`, if `Φ` factors as `Φ₁` inside `(0, j)` and `Φ₂` after it, the
number of `Φ`-stacks with `c` pairs including `(0, j)` is the convolution of the two counts
over all splits of the remaining `c - 1` pairs (an empty sum for `c = 0`). -/
theorem card_pair (d : ℕ) (Φ Φ₁ Φ₂ : ℕ → Finset (ℕ × ℕ) → Prop)
    (h : ∀ (j t N : ℕ) (A B : Finset (ℕ × ℕ)), N = j + 1 + t → d + 1 ≤ j → IsStack d (j - 1) A →
      (Φ N (glue j A B) ↔ Φ₁ (j - 1) A ∧ Φ₂ t B))
    (n c j : ℕ) (hj : d + 1 ≤ j) (hjn : j < n) :
    ((stackSet d Φ n c).filter fun P => (0, j) ∈ P).card =
      ∑ c₁ ∈ Finset.range c,
        (stackSet d Φ₁ (j - 1) c₁).card * (stackSet d Φ₂ (n - j - 1) (c - 1 - c₁)).card := by
  have hN : n = j + 1 + (n - j - 1) := by omega
  have hsum : (∑ c₁ ∈ Finset.range c,
      (stackSet d Φ₁ (j - 1) c₁).card * (stackSet d Φ₂ (n - j - 1) (c - 1 - c₁)).card) =
      ((Finset.range c).sigma fun c₁ =>
        stackSet d Φ₁ (j - 1) c₁ ×ˢ stackSet d Φ₂ (n - j - 1) (c - 1 - c₁)).card := by
    rw [Finset.card_sigma]
    simp only [Finset.card_product]
  rw [hsum]
  refine Finset.card_nbij' (fun P => ⟨(ins j P).card, (ins j P, outs j P)⟩)
    (fun x => glue j x.2.1 x.2.2) ?_ ?_ ?_ ?_
  · intro P hP
    rw [Finset.mem_coe, Finset.mem_filter, mem_stacks] at hP
    obtain ⟨⟨hS, hΦ, hc⟩, hjP⟩ := hP
    have hA := isStack_ins hS hjP
    have hB := isStack_outs hS hjP
    have hrec := glue_ins_outs hS hjP
    have hcard := card_glue (B := outs j P) hA
    rw [hrec] at hcard
    have hΦ' : Φ n (glue j (ins j P) (outs j P)) := by
      rw [hrec]
      exact hΦ
    obtain ⟨h1, h2⟩ := (h j (n - j - 1) n _ _ hN hj hA).1 hΦ'
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_stacks,
      mem_stacks]
    dsimp only
    exact ⟨by omega, ⟨hA, h1, rfl⟩, hB, h2, by omega⟩
  · rintro ⟨c₁, A, B⟩ hx
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_stacks,
      mem_stacks] at hx
    dsimp only at hx
    obtain ⟨hc₁, ⟨hA, h1, hcA⟩, hB, h2, hcB⟩ := hx
    rw [Finset.mem_coe, Finset.mem_filter, mem_stacks]
    dsimp only
    refine ⟨⟨isStack_glue hj hN hA hB, (h j (n - j - 1) n _ _ hN hj hA).2 ⟨h1, h2⟩, ?_⟩,
      zero_mem_glue⟩
    rw [card_glue hA]
    omega
  · intro P hP
    rw [Finset.mem_coe, Finset.mem_filter, mem_stacks] at hP
    exact glue_ins_outs hP.1.1 hP.2
  · rintro ⟨c₁, A, B⟩ hx
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_stacks,
      mem_stacks] at hx
    dsimp only at hx
    obtain ⟨-, ⟨hA, -, hcA⟩, -⟩ := hx
    dsimp only
    rw [ins_glue hA, outs_glue hA, hcA]

/-! ### Three classes of saturated stacks -/

/-- Saturated stacks. -/
private def PS (n : ℕ) (P : Finset (ℕ × ℕ)) : Prop := NoAdd 1 n P

/-- Saturated stacks whose only free position outside every pair can be `0`. -/
private def PE (n : ℕ) (P : Finset (ℕ × ℕ)) : Prop := NoAdd 1 n P ∧ ExtZ 1 n P

/-- Saturated stacks with no free position outside every pair. -/
private def PZ (n : ℕ) (P : Finset (ℕ × ℕ)) : Prop := NoAdd 1 n P ∧ NoExt n P

/-- The empty class. -/
private def PF (_n : ℕ) (_P : Finset (ℕ × ℕ)) : Prop := False

private theorem glue_PS : ∀ (j t N : ℕ) (A B : Finset (ℕ × ℕ)), N = j + 1 + t →
    2 ≤ j → IsStack 1 (j - 1) A → (PS N (glue j A B) ↔ PS (j - 1) A ∧ PS t B) :=
  fun _ _ _ _ _ hN _ hA => noAdd_glue hN hA

private theorem glue_PE : ∀ (j t N : ℕ) (A B : Finset (ℕ × ℕ)), N = j + 1 + t →
    2 ≤ j → IsStack 1 (j - 1) A → (PE N (glue j A B) ↔ PS (j - 1) A ∧ PZ t B) := by
  intro j t N A B hN _ hA
  unfold PE PS PZ
  rw [noAdd_glue hN hA, extZ_glue (by omega) hN hA]
  tauto

private theorem glue_PZ : ∀ (j t N : ℕ) (A B : Finset (ℕ × ℕ)), N = j + 1 + t →
    2 ≤ j → IsStack 1 (j - 1) A → (PZ N (glue j A B) ↔ PS (j - 1) A ∧ PZ t B) := by
  intro j t N A B hN _ hA
  unfold PZ PS
  rw [noAdd_glue hN hA, noExt_glue hN hA]
  tauto

private theorem up_PS : ∀ n (Q : Finset (ℕ × ℕ)), PS (n + 1) (Q.image (up 1)) ↔ PE n Q :=
  fun _ Q => noAdd_up Q

private theorem up_PE : ∀ n (Q : Finset (ℕ × ℕ)), PE (n + 1) (Q.image (up 1)) ↔ PZ n Q := by
  intro n Q
  unfold PE PZ
  rw [noAdd_up, extZ_up (r := 0)]
  exact ⟨fun h => ⟨h.1.1, fun v hv => h.2 v hv (Nat.zero_le v)⟩,
    fun h => ⟨⟨h.1, fun v hv _ => h.2 v hv⟩, fun v hv _ => h.2 v hv⟩⟩

private theorem up_PZ : ∀ n (Q : Finset (ℕ × ℕ)), PZ (n + 1) (Q.image (up 1)) ↔ PF n Q :=
  fun _ Q => ⟨fun h => not_noExt_up Q h.2, fun h => (h : False).elim⟩

/-- Number of saturated stacks on `n` positions with `c` pairs. -/
private noncomputable def cS (n c : ℕ) : ℕ := (stackSet 1 PS n c).card

/-- Number of stacks of the class `PE` on `n` positions with `c` pairs. -/
private noncomputable def cE (n c : ℕ) : ℕ := (stackSet 1 PE n c).card

/-- Number of stacks of the class `PZ` on `n` positions with `c` pairs. -/
private noncomputable def cZ (n c : ℕ) : ℕ := (stackSet 1 PZ n c).card

/-- Counting stacks of minimum hairpin `d` with the crossing criterion gives exactly the
saturated `(d + 1)`-regular stack count. -/
theorem card_stackSet_noAdd (d n c : ℕ) :
    (stackSet d (NoAdd d) n c).card = saturatedCount (d + 1) n c := by
  unfold saturatedCount
  congr 1
  ext P
  rw [mem_stacks]
  simp only [Finset.mem_filter, mem_structures, Nat.add_sub_cancel]
  constructor
  · rintro ⟨hS, hA, hc⟩
    exact ⟨(isStack_iff_isStructure n P).1 hS, (noAdd_iff n P hS).1 hA, hc⟩
  · rintro ⟨hS, hA, hc⟩
    have hS' := (isStack_iff_isStructure n P).2 hS
    exact ⟨hS', (noAdd_iff n P hS').2 hA, hc⟩

private theorem cS_eq (n c : ℕ) : cS n c = saturatedCount 2 n c :=
  card_stackSet_noAdd 1 n c

/-! ### Known values -/

private theorem cS_odd (c : ℕ) : cS (2 * c + 1) c = 1 := by
  rw [cS_eq]
  have h := kSaturatedCount_eq 0 (2 * c + 1) (by omega)
  have e : (2 * c + 1 - 1) / 2 - 0 = c := by omega
  rw [e, SaturatedRegularSimpleStacksKSaturatedCountZeroOfOdd.kSaturatedCount_zero_of_odd _
    ⟨c, rfl⟩] at h
  exact h.symm

private theorem cS_even (c : ℕ) : 2 * cS (2 * c + 2) c = (c + 1) * (c + 2) := by
  rw [cS_eq]
  have h := kSaturatedCount_eq 0 (2 * c + 2) (by omega)
  have e : (2 * c + 2 - 1) / 2 - 0 = c := by omega
  rw [e] at h
  have hq := SaturatedRegularSimpleStacksKSaturatedCountZeroOfEven.kSaturatedCount_zero_of_even
    (2 * c + 2) ⟨c + 1, by ring⟩ (by omega)
  rw [h] at hq
  have hc : ((2 * saturatedCount 2 (2 * c + 2) c : ℕ) : ℚ) = (((c + 1) * (c + 2) : ℕ) : ℚ) := by
    push_cast
    rw [hq]
    push_cast
    ring
  exact_mod_cast hc

private theorem cS_zero_zero : cS 0 0 = 1 :=
  card_stacks_zero_zero 1 PS fun _ _ _ hy => absurd hy (Nat.not_lt_zero _)

private theorem cZ_zero_zero : cZ 0 0 = 1 :=
  card_stacks_zero_zero 1 PZ
    ⟨fun _ _ _ hy => absurd hy (Nat.not_lt_zero _), fun _ hv => absurd hv (Nat.not_lt_zero _)⟩

private theorem cZ_one_zero : cZ 1 0 = 0 := by
  unfold cZ
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP
  rw [mem_stacks] at hP
  obtain ⟨-, ⟨-, hne⟩, hc⟩ := hP
  rw [Finset.card_eq_zero.mp hc] at hne
  exact hne 0 (by omega) ⟨fun p hp => absurd hp (Finset.notMem_empty p),
    fun p hp => absurd hp (Finset.notMem_empty p)⟩

private theorem cS_three_zero : cS 3 0 = 0 := by
  unfold cS
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP
  rw [mem_stacks] at hP
  obtain ⟨-, hA, hc⟩ := hP
  rw [Finset.card_eq_zero.mp hc] at hA
  obtain ⟨p, hp, -⟩ := hA 0 2 (by omega) (by omega)
    (fun p hp => absurd hp (Finset.notMem_empty p)) (fun p hp => absurd hp (Finset.notMem_empty p))
  exact Finset.notMem_empty p hp

/-! ### The recurrences -/

/-- A saturated stack on `2c + 1` positions with `c ≥ 1` pairs and no free position outside every
pair is the nested stack. -/
private theorem cZ_odd {c : ℕ} (hc : 1 ≤ c) : cZ (2 * c + 1) c = 1 := by
  have hsplit := card_stacks_eq 1 PZ (2 * c + 1) c
  rw [card_free 1 PZ PF up_PZ (2 * c) c] at hsplit
  have hF : stackSet 1 PF (2 * c) c = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro P hP
    exact (mem_stacks.mp hP).2.1
  rw [hF, Finset.card_empty, zero_add,
    Finset.sum_congr rfl fun j hj => card_pair 1 PZ PS PZ glue_PZ (2 * c + 1) c j
      (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2, Finset.sum_comm] at hsplit
  have hinner : ∀ c₁ ∈ Finset.range c, (∑ j ∈ Finset.Ico 2 (2 * c + 1),
      (stackSet 1 PS (j - 1) c₁).card * (stackSet 1 PZ (2 * c + 1 - j - 1) (c - 1 - c₁)).card) =
      (stackSet 1 PZ (2 * (c - 1 - c₁)) (c - 1 - c₁)).card := by
    intro c₁ hc₁
    rw [Finset.mem_range] at hc₁
    have hsub : ({2 * c₁ + 2} : Finset ℕ) ⊆ Finset.Ico 2 (2 * c + 1) := by
      intro j hj
      rw [Finset.mem_singleton] at hj
      rw [Finset.mem_Ico]
      omega
    rw [← Finset.sum_subset hsub, Finset.sum_singleton]
    · have e1 : 2 * c₁ + 2 - 1 = 2 * c₁ + 1 := by omega
      have e2 : 2 * c + 1 - (2 * c₁ + 2) - 1 = 2 * (c - 1 - c₁) := by omega
      rw [e1, e2]
      have h1 := cS_odd c₁
      unfold cS at h1
      rw [h1, one_mul]
    · intro j hj hjS
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_singleton] at hjS
      apply card_mul_eq_zero
      omega
  rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single (c - 1)] at hsplit
  · have e : c - 1 - (c - 1) = 0 := by omega
    rw [e, mul_zero] at hsplit
    have h0 := cZ_zero_zero
    unfold cZ at h0 ⊢
    rw [hsplit, h0]
  · intro b hb hne
    rw [Finset.mem_range] at hb
    rw [stacks_eq_empty PZ (by omega) (by omega), Finset.card_empty]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

private theorem sum_cZ_odd (c : ℕ) : ∑ m ∈ Finset.range c, cZ (2 * m + 1) m = c - 1 := by
  induction c with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num [cZ_one_zero]
    · rw [cZ_odd hk]
      omega

/-- The recurrence for stacks whose only free position outside every pair can be `0`. -/
private theorem cE_even {c : ℕ} (hc : 1 ≤ c) :
    cE (2 * c + 2) c = c + cS (2 * (c - 1) + 2) (c - 1) := by
  have hsplit := card_stacks_eq 1 PE (2 * c + 1 + 1) c
  rw [card_free 1 PE PZ up_PE (2 * c + 1) c,
    Finset.sum_congr rfl fun j hj => card_pair 1 PE PS PZ glue_PE (2 * c + 1 + 1) c j
      (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2, Finset.sum_comm] at hsplit
  have hinner : ∀ c₁ ∈ Finset.range c, (∑ j ∈ Finset.Ico 2 (2 * c + 1 + 1),
      (stackSet 1 PS (j - 1) c₁).card * (stackSet 1 PZ (2 * c + 1 + 1 - j - 1) (c - 1 - c₁)).card) =
      cZ (2 * (c - 1 - c₁) + 1) (c - 1 - c₁) +
        cS (2 * c₁ + 2) c₁ * (stackSet 1 PZ (2 * (c - 1 - c₁)) (c - 1 - c₁)).card := by
    intro c₁ hc₁
    rw [Finset.mem_range] at hc₁
    have hsub : ({2 * c₁ + 2, 2 * c₁ + 3} : Finset ℕ) ⊆ Finset.Ico 2 (2 * c + 1 + 1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_Ico]
      omega
    rw [← Finset.sum_subset hsub, Finset.sum_pair (by omega)]
    · have e1 : 2 * c₁ + 2 - 1 = 2 * c₁ + 1 := by omega
      have e2 : 2 * c + 1 + 1 - (2 * c₁ + 2) - 1 = 2 * (c - 1 - c₁) + 1 := by omega
      have e3 : 2 * c₁ + 3 - 1 = 2 * c₁ + 2 := by omega
      have e4 : 2 * c + 1 + 1 - (2 * c₁ + 3) - 1 = 2 * (c - 1 - c₁) := by omega
      rw [e1, e2, e3, e4]
      have h1 := cS_odd c₁
      unfold cS at h1 ⊢
      unfold cZ
      rw [h1, one_mul]
    · intro j hj hjS
      rw [Finset.mem_Ico] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjS
      apply card_mul_eq_zero
      omega
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib,
    Finset.sum_range_reflect (fun m => cZ (2 * m + 1) m) c, sum_cZ_odd,
    Finset.sum_eq_single (c - 1)] at hsplit
  · have e : c - 1 - (c - 1) = 0 := by omega
    rw [e, mul_zero] at hsplit
    have h0 := cZ_zero_zero
    have h1 := cZ_odd hc
    unfold cZ at h0 h1
    unfold cE
    rw [show 2 * c + 2 = 2 * c + 1 + 1 from rfl, hsplit, h0, h1, mul_one]
    omega
  · intro b hb hne
    rw [Finset.mem_range] at hb
    rw [stacks_eq_empty PZ (by omega) (by omega), Finset.card_empty, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- The recurrence for saturated stacks with three free positions. -/
private theorem cS_odd_three {c : ℕ} (hc : 1 ≤ c) :
    cS (2 * c + 2 + 1) c = cE (2 * c + 2) c +
      (∑ m ∈ Finset.range c, cS (2 * m + 2) m + ∑ m ∈ Finset.range c, cS (2 * m + 2) m) +
      cS (2 * (c - 1) + 3) (c - 1) := by
  have hsplit := card_stacks_eq 1 PS (2 * c + 2 + 1) c
  rw [card_free 1 PS PE up_PS (2 * c + 2) c,
    Finset.sum_congr rfl fun j hj => card_pair 1 PS PS PS glue_PS (2 * c + 2 + 1) c j
      (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2, Finset.sum_comm] at hsplit
  have hinner : ∀ c₁ ∈ Finset.range c, (∑ j ∈ Finset.Ico 2 (2 * c + 2 + 1),
      (stackSet 1 PS (j - 1) c₁).card * (stackSet 1 PS (2 * c + 2 + 1 - j - 1) (c - 1 - c₁)).card) =
      cS (2 * (c - 1 - c₁) + 2) (c - 1 - c₁) + cS (2 * c₁ + 2) c₁ +
        cS (2 * c₁ + 3) c₁ * cS (2 * (c - 1 - c₁)) (c - 1 - c₁) := by
    intro c₁ hc₁
    rw [Finset.mem_range] at hc₁
    have hsub : ({2 * c₁ + 2, 2 * c₁ + 3, 2 * c₁ + 4} : Finset ℕ) ⊆
        Finset.Ico 2 (2 * c + 2 + 1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_Ico]
      omega
    rw [← Finset.sum_subset hsub, Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
    · have e1 : 2 * c₁ + 2 - 1 = 2 * c₁ + 1 := by omega
      have e2 : 2 * c + 2 + 1 - (2 * c₁ + 2) - 1 = 2 * (c - 1 - c₁) + 2 := by omega
      have e3 : 2 * c₁ + 3 - 1 = 2 * c₁ + 2 := by omega
      have e4 : 2 * c + 2 + 1 - (2 * c₁ + 3) - 1 = 2 * (c - 1 - c₁) + 1 := by omega
      have e5 : 2 * c₁ + 4 - 1 = 2 * c₁ + 3 := by omega
      have e6 : 2 * c + 2 + 1 - (2 * c₁ + 4) - 1 = 2 * (c - 1 - c₁) := by omega
      rw [e1, e2, e3, e4, e5, e6]
      have h1 := cS_odd c₁
      have h2 := cS_odd (c - 1 - c₁)
      unfold cS at h1 h2 ⊢
      rw [h1, h2, one_mul, mul_one, add_assoc]
    · intro j hj hjS
      rw [Finset.mem_Ico] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjS
      apply card_mul_eq_zero
      omega
  have hthird : ∑ x ∈ Finset.range c, cS (2 * x + 3) x * cS (2 * (c - 1 - x)) (c - 1 - x) =
      cS (2 * (c - 1) + 3) (c - 1) := by
    rw [Finset.sum_eq_single (c - 1)]
    · have e : c - 1 - (c - 1) = 0 := by omega
      rw [e, mul_zero, cS_zero_zero, mul_one]
    · intro b hb hne
      rw [Finset.mem_range] at hb
      unfold cS
      rw [stacks_eq_empty PS (n := 2 * (c - 1 - b)) (c := c - 1 - b) (by omega) (by omega),
        Finset.card_empty, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_reflect (fun m => cS (2 * m + 2) m) c, hthird] at hsplit
  unfold cE
  unfold cS at hsplit ⊢
  rw [hsplit]
  omega

/-! ### The closed form -/

private theorem sum_cS_even (k : ℕ) :
    (∑ m ∈ Finset.range k, (cS (2 * m + 2) m : ℚ)) = k * (k + 1) * (k + 2) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h := cS_even k
    have hq : (cS (2 * k + 2) k : ℚ) = (k + 1) * (k + 2) / 2 := by
      have hc : ((2 * cS (2 * k + 2) k : ℕ) : ℚ) = (((k + 1) * (k + 2) : ℕ) : ℚ) := by rw [h]
      push_cast at hc
      linarith
    rw [hq]
    push_cast
    ring

private theorem cS_formula (c : ℕ) :
    (cS (2 * c + 3) c : ℚ) = c * (c + 1) * (c ^ 2 + 7 * c + 16) / 12 := by
  induction c with
  | zero =>
    rw [show 2 * 0 + 3 = 3 from rfl, cS_three_zero]
    simp
  | succ k ih =>
    have hrec := cS_odd_three (c := k + 1) (by omega)
    rw [cE_even (c := k + 1) (by omega)] at hrec
    have e1 : 2 * (k + 1) + 2 + 1 = 2 * (k + 1) + 3 := by ring
    have e2 : k + 1 - 1 = k := by omega
    rw [e1, e2] at hrec
    have h := cS_even k
    have hq : (cS (2 * k + 2) k : ℚ) = (k + 1) * (k + 2) / 2 := by
      have hc : ((2 * cS (2 * k + 2) k : ℕ) : ℚ) = (((k + 1) * (k + 2) : ℕ) : ℚ) := by rw [h]
      push_cast at hc
      linarith
    have hcast := congrArg (Nat.cast : ℕ → ℚ) hrec
    push_cast at hcast
    rw [hcast, sum_cS_even, ih, hq]
    push_cast
    ring

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountOneOfOdd

namespace WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountOneOfOdd

/-- **Number of 1-saturated 2-regular simple stacks on an odd number of vertices.** For every odd
natural number `n` with $n \ge 3$, the number of 1-saturated 2-regular simple stacks on $[n]$ is

$$LO_1(n) = \frac{(n-1)(n-3)}{192}\,(n^2 + 8n + 31).$$

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Corollary 2, equation (3.7). -/
public theorem kSaturatedCount_one_of_odd (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) :
    (kSaturatedCount 1 n : ℚ) =
      ((n : ℚ) - 1) * ((n : ℚ) - 3) / 192 * ((n : ℚ) ^ 2 + 8 * n + 31) := by
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
  have hk := kSaturatedCount_eq 1 (2 * (c + 1) + 1) (by omega)
  have e : (2 * (c + 1) + 1 - 1) / 2 - 1 = c := by omega
  have e' : 2 * (c + 1) + 1 = 2 * c + 3 := by ring
  rw [e] at hk
  rw [e'] at hk ⊢
  rw [hk, ← cS_eq, cS_formula c]
  push_cast
  ring

end WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted
