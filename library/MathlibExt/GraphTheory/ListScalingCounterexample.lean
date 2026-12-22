/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# Failure of scaling for list colorings

Dvořák, Hu and Sereni construct a finite graph that can be properly colored from arbitrary
four-color lists but cannot be assigned disjoint pairs across edges for some eight-color lists.
The proof first colors pieces with unequal list sizes, then uses a clique to equalize the sizes.
The final theorem retains the statement from UnsolvedMath record UM-30006960 (`EP-632`),
`ulamai/UnsolvedMath` v1.8.0, CC BY 4.0.

Source: [Dvořák, Hu and Sereni, arXiv:1806.03880v2](https://arxiv.org/pdf/1806.03880v2),
[Advances in Combinatorics 2019, Paper No. 5](https://doi.org/10.19086/aic.10811),
Theorem 2, Lemma 3, Corollary 4, Lemmas 5–8 and the final construction, pp. 2–8.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ChoosabilityScalingErdosProblem632Wanted

/-- `G` is `(a, b)`-choosable: for every assignment of a list of `a` colours (natural numbers) to
each vertex, one can choose `b` colours from each list so that adjacent vertices receive disjoint
sets of colours. -/
def IsChoosable {V : Type*} (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = a) →
    ∃ S : V → Finset ℕ, (∀ v, S v ⊆ L v ∧ (S v).card = b) ∧
      ∀ u v, G.Adj u v → Disjoint (S u) (S v)

/-- Erdős Problem 632 (Erdős, Rubin and Taylor): for all positive integers `a, b, m`, every finite
`(a, b)`-choosable graph is `(am, bm)`-choosable. -/
def choosabilityScales : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (a b m : ℕ), 1 ≤ a → 1 ≤ b → 1 ≤ m →
    IsChoosable G a b → IsChoosable G (a * m) (b * m)

end MathlibExt.GraphTheory.ChoosabilityScalingErdosProblem632Wanted

namespace MathlibExt.GraphTheory.ListScaling

open MathlibExt.GraphTheory.ChoosabilityScalingErdosProblem632Wanted

namespace Gadget

open Finset

/-! ### The variable-list gadget

We follow the vertex names in Figures 1–5 of the paper. In the 37-vertex numbering,
0 and 1 are the shared vertices $v_1,v_3$; 0–8 form the wheel and its attached triangle,
9–15 and 16–22 are the two seven-vertex arms, and 23–31 are the three closing triangles.
The other five vertices of the final five-cycle-and-path piece occupy 32–36. The maps
`rim`, `arm₁`, `arm₂`, `cap`, and `shell` make the identifications explicit.
-/

private abbrev V := Fin 37

private def sizes : V → ℕ := ![3, 3, 3, 3, 3, 4, 3, 2, 3, 2, 2, 3, 4, 3, 2, 3,
  2, 2, 3, 4, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 3, 2, 3, 2]

-- Ordinary list coloring of a cycle: if each list has at least two colors, a failed
-- coloring forces all five lists to be the same pair. Precolor one vertex with a color
-- missing at the next vertex and go around the cycle in the opposite direction.
private def ringOK (L : Fin 5 → Finset ℕ) (f : Fin 5 → ℕ) : Prop :=
  (∀ i, f i ∈ L i) ∧ ∀ i, f i ≠ f (i + 1)

private theorem twoAway (s : Finset ℕ) (hs : 3 ≤ s.card) (a b : ℕ) :
    ∃ c ∈ s, c ≠ a ∧ c ≠ b := by
  have h : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  obtain ⟨c, hc, hn⟩ :=
    exists_mem_notMem_of_card_lt_card (t := s) (s := {a, b}) (by omega)
  exact ⟨c, hc, by simpa using hn⟩

private theorem bad_ring (L : Fin 5 → Finset ℕ) (hs : ∀ i, 2 ≤ (L i).card)
    (fail : ¬ ∃ f, ringOK L f) : (∀ i, L i = L 0) ∧ (L 0).card = 2 := by
  classical
  have sub (j : Fin 5) : L j ⊆ L (j + 1) := by
    intro a ha; by_contra no
    obtain ⟨b, hb, ba⟩ := Finset.exists_mem_ne (hs (j + 4)) a
    obtain ⟨c, hc, cb⟩ := Finset.exists_mem_ne (hs (j + 3)) b
    obtain ⟨d, hd, dc⟩ := Finset.exists_mem_ne (hs (j + 2)) c
    obtain ⟨e, he, ed⟩ := Finset.exists_mem_ne (hs (j + 1)) d
    have ea : e ≠ a := fun eq ↦ no (eq ▸ he)
    let v : Fin 5 → ℕ := ![a, e, d, c, b]
    apply fail; refine ⟨fun i ↦ v (i - j), ?_, ?_⟩
    · intro i; fin_cases j <;> fin_cases i <;> assumption
    · intro i; fin_cases j <;> fin_cases i <;>
        first | exact ea.symm | exact ed | exact dc | exact cb | exact ba
  have incl (i j : Fin 5) : L i ⊆ L j := by
    have s01 : L 0 ⊆ L 1 := sub 0
    have s12 : L 1 ⊆ L 2 := sub 1
    have s23 : L 2 ⊆ L 3 := sub 2
    have s34 : L 3 ⊆ L 4 := sub 3
    have s40 : L 4 ⊆ L 0 := sub 4
    have h01 := Finset.card_le_card s01
    have h12 := Finset.card_le_card s12
    have h23 := Finset.card_le_card s23
    have h34 := Finset.card_le_card s34
    have h40 := Finset.card_le_card s40
    have e01 := Finset.eq_of_subset_of_card_le s01 (by omega)
    have e12 := Finset.eq_of_subset_of_card_le s12 (by omega)
    have e23 := Finset.eq_of_subset_of_card_le s23 (by omega)
    have e34 := Finset.eq_of_subset_of_card_le s34 (by omega)
    have all (i : Fin 5) : L i = L 4 := by
      fin_cases i
      · exact e01.trans (e12.trans (e23.trans e34))
      · exact e12.trans (e23.trans e34)
      · exact e23.trans e34
      · exact e34
      · rfl
    rw [all i, all j]
  have eq (i : Fin 5) : L i = L 0 := Finset.Subset.antisymm (incl i 0) (incl 0 i)
  refine ⟨eq, ?_⟩; by_contra! ne
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by have := hs 0; omega : 1 ≤ (L 0).card)
  obtain ⟨b, hb, ba⟩ := Finset.exists_mem_ne (hs 0) a
  obtain ⟨c, hc, ca, cb⟩ := twoAway (L 0) (by have := hs 0; omega) a b
  apply fail; refine ⟨![a, b, a, b, c], ?_, ?_⟩
  · intro i; rw [eq i]; fin_cases i <;> first | exact ha | exact hb | exact hc
  · intro i; fin_cases i <;> first | exact ba | exact ba.symm | exact cb.symm | exact ca

-- For a triangle with lists of sizes 3,2,3, deleting one color at the first vertex
-- cannot prevent extension from the third unless the first two residual lists coincide.
private theorem triangleExtend (A B : Finset ℕ) (ha : A.card ≥ 2) (hb : B.card ≥ 2)
    (safe : A ≠ B ∨ 3 ≤ A.card ∨ 3 ≤ B.card) (c : ℕ) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha', ac⟩ := Finset.exists_mem_ne (s := A) ha c
  obtain ⟨b, hb', bc⟩ := Finset.exists_mem_ne (s := B) hb c
  by_cases ab : a = b
  · subst b
    by_contra fail
    have force (S : Finset ℕ) (small : ∀ x ∈ S, x ≠ c → x = a) : S ⊆ {a, c} := by
      intro x hx; by_cases h : x = c
      · simp [h]
      · simp [small x hx h]
    have aa : A ⊆ {a, c} := force A (by
      intro x hx xc; by_contra xa; exact fail ⟨x, hx, a, hb', xa, xc, ac⟩)
    have bb : B ⊆ {a, c} := force B (by
      intro x hx xc; by_contra xa; exact fail ⟨a, ha', x, hx, Ne.symm xa, ac, xc⟩)
    have card : ({a, c} : Finset ℕ).card = 2 := by simp [ac]
    have aeq := Finset.eq_of_subset_of_card_le aa (card ▸ ha)
    have beq := Finset.eq_of_subset_of_card_le bb (card ▸ hb)
    rcases safe with h | h | h
    · exact h (aeq.trans beq.symm)
    · have := Finset.card_le_card aa; omega
    · have := Finset.card_le_card bb; omega
  · exact ⟨a, ha', b, hb', ab, ac, bc⟩

-- Only one choice of the deleted color could make a three-list equal a given two-list.
private theorem safeErase (A B : Finset ℕ) (ha : A.card = 3) (hb : B.card = 2) :
    ∃ t : ℕ, ∀ c ≠ t, A.erase c ≠ B := by
  obtain ⟨t, ht, notB⟩ :=
    exists_mem_notMem_of_card_lt_card (t := A) (s := B) (by omega)
  exact ⟨t, fun c ct eq ↦ notB (eq ▸ Finset.mem_erase.mpr ⟨ct.symm, ht⟩)⟩

private def edgeOK {α : Type*} (es : List (α × α)) (f : α → ℕ) : Prop :=
  ∀ e ∈ es, f e.1 ≠ f e.2

private def wheelEdges : List (Fin 9 × Fin 9) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4),
    (5, 6), (6, 7), (7, 8), (8, 6)]
private def wheelSizes : Fin 9 → ℕ := ![3, 3, 3, 3, 3, 4, 3, 2, 3]
private def fits {n : ℕ} (L : Fin n → Finset ℕ) (es : List (Fin n × Fin n)) (f : Fin n → ℕ) :=
  (∀ i, f i ∈ L i) ∧ edgeOK es f

private theorem wheel_assemble (L : Fin 9 → Finset ℕ) (z t u p : ℕ) (r : Fin 5 → ℕ)
    (hr : ringOK (fun j ↦ (L (Fin.castLE (by decide : 5 ≤ 9) j)).erase z) r)
    (hz : z ∈ L 5) (ht : t ∈ L 6) (hu : u ∈ L 7) (hp : p ∈ L 8)
    (zt : z ≠ t) (tu : t ≠ u) (up : u ≠ p) (pt : p ≠ t) :
    ∃ f, fits L wheelEdges f ∧ f 0 = r 0 ∧ f 2 = r 2 ∧ f 8 = p := by
  let f : Fin 9 → ℕ := ![r 0, r 1, r 2, r 3, r 4, z, t, u, p]
  have hm (i : Fin 5) := Finset.mem_erase.mp (hr.1 i)
  refine ⟨f, ⟨?_, ?_⟩, rfl, rfl, rfl⟩
  · intro i; fin_cases i <;> first
    | assumption
    | exact (hm 0).2
    | exact (hm 1).2
    | exact (hm 2).2
    | exact (hm 3).2
    | exact (hm 4).2
  · simp only [edgeOK, wheelEdges, List.forall_mem_cons, List.not_mem_nil, false_implies,
      forall_const]
    exact ⟨hr.2 0, hr.2 1, hr.2 2, hr.2 3, hr.2 4, (hm 0).1.symm, (hm 1).1.symm,
      (hm 2).1.symm, (hm 3).1.symm, (hm 4).1.symm, zt, tu, up, pt, trivial⟩

-- A wheel coloring can be extended from opposite ports in one of two orders. If all
-- five rim lists agree, fix the output first; otherwise fix the two rim vertices first.
private theorem wheel_relaxed (L : Fin 9 → Finset ℕ) (hs : ∀ i, (L i).card = wheelSizes i) :
    let good := fun a b p ↦ ∃ f, fits L wheelEdges f ∧ f 0 = a ∧ f 2 = b ∧ f 8 = p
    (∃ a ∈ L 0, ∃ b ∈ L 2, ∀ p ∈ L 8, good a b p) ∨
    (L 0 = L 2 ∧ ∃ p ∈ L 8, ∀ a ∈ L 0, ∀ b ∈ L 2, good a b p) := by
  intro good
  let R := fun i : Fin 5 ↦ L (Fin.castLE (by decide : 5 ≤ 9) i)
  have hR (i : Fin 5) : (R i).card = 3 := by fin_cases i <;> exact hs _
  have h5 : (L 5).card = 4 := hs 5
  have h6 : (L 6).card = 3 := hs 6
  have h7 : (L 7).card = 2 := hs 7
  have h8 : (L 8).card = 3 := hs 8
  by_cases equal : ∀ i, R i = R 0
  · right
    obtain ⟨z, hz, zout⟩ :=
      exists_mem_notMem_of_card_lt_card (t := (L 5)) (s := (R 0)) (by rw [h5, hR]; decide)
    obtain ⟨t, ht, tz⟩ := Finset.exists_mem_ne (by omega : 2 ≤ (L 6).card) z
    obtain ⟨u, hu, ut⟩ := Finset.exists_mem_ne (by omega : 2 ≤ (L 7).card) t
    obtain ⟨p, hp, pt, pu⟩ := twoAway _ h8.ge t u
    refine ⟨(equal 2).symm, p, hp, ?_⟩; intro a ha b hb
    obtain ⟨s, h₁, sa, sb⟩ := twoAway (R 1) (hR 1).ge a b
    obtain ⟨v, h₃, vb⟩ := Finset.exists_mem_ne (s := R 3) (by rw [hR]; decide) b
    obtain ⟨w, h₄, wv, wa⟩ := twoAway (R 4) (hR 4).ge v a
    let r : Fin 5 → ℕ := ![a, s, b, v, w]
    have mem (i : Fin 5) : r i ∈ R i := by
      fin_cases i <;> assumption
    have ring : ringOK (fun i ↦ (R i).erase z) r := by
      refine ⟨fun i ↦ Finset.mem_erase.mpr ⟨fun eq ↦ zout (equal i ▸ eq ▸ mem i), mem i⟩, ?_⟩
      intro i; fin_cases i <;>
        first | exact sa.symm | exact sb | exact vb.symm | exact wv.symm | exact wa
    exact wheel_assemble L z t u p r ring hz ht hu hp tz.symm ut.symm pu.symm pt
  · left
    obtain ⟨z, hz, zout⟩ :=
      exists_mem_notMem_of_card_lt_card (t := (L 5)) (s := L 6) (by omega)
    have existsRing : ∃ r, ringOK (fun i ↦ (R i).erase z) r := by
      by_contra bad
      have low (i) : 2 ≤ ((R i).erase z).card := by
        simpa [hR] using (pred_card_le_card_erase (s := R i) (a := z))
      obtain ⟨same, card⟩ := bad_ring _ low bad
      apply equal; intro i
      have hzmem (j) : z ∈ R j := by
        by_contra hn; have h := same j; have hc := congrArg Finset.card h
        rw [Finset.erase_eq_of_notMem hn, hR] at hc; omega
      have ins := congrArg (insert z) (same i)
      simpa only [Finset.insert_erase (hzmem _)] using ins
    obtain ⟨r, hr⟩ := existsRing
    refine ⟨r 0, (Finset.mem_erase.mp (hr.1 0)).2, r 2, (Finset.mem_erase.mp (hr.1 2)).2, ?_⟩
    intro p hp
    obtain ⟨u, hu, up⟩ := Finset.exists_mem_ne h7.ge p
    obtain ⟨t, ht, tu, tp⟩ := twoAway _ h6.ge u p
    exact wheel_assemble L z t u p r hr hz ht hu hp (fun eq ↦ zout (eq ▸ ht)) tu up tp.symm

private theorem threeAway (s : Finset ℕ) (hs : 4 ≤ s.card) (a b c : ℕ) :
    ∃ k ∈ s, k ≠ a ∧ k ≠ b ∧ k ≠ c := by
  have h : ({a, b, c} : Finset ℕ).card ≤ 3 := Finset.card_le_three
  obtain ⟨k, hk, no⟩ :=
    exists_mem_notMem_of_card_lt_card (t := s) (s := {a, b, c}) (by omega)
  exact ⟨k, hk, by simpa [not_or] using no⟩

private def armEdges : List (Fin 7 × Fin 7) :=
  [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6), (6, 4)]
private def armSizes : Fin 7 → ℕ := ![2, 2, 3, 4, 3, 2, 3]
private def armGood (L : Fin 7 → Finset ℕ) (c p : ℕ) :=
  ∃ f, fits L armEdges f ∧ f 0 ≠ c ∧ f 1 ≠ c ∧ f 6 = p

-- Choose one protected color in either of the two entry lists. Once the incoming color
-- avoids it, both entries can be colored at a cost of at most one color to the third list.
private theorem protectEntry (A B C : Finset ℕ) (ha : A.card = 2) (hb : B.card = 2)
    (hc : C.card = 3) : ∃ t, ∀ c ≠ t, ∃ a ∈ A, ∃ b ∈ B,
      a ≠ c ∧ b ≠ c ∧ 2 ≤ ((C.erase a).erase b).card := by
  by_cases common : ∃ x ∈ A, x ∈ B
  · obtain ⟨t, at', bt⟩ := common
    refine ⟨t, fun c h ↦ ⟨t, at', t, bt, h.symm, h.symm, ?_⟩⟩
    simpa [hc] using (pred_card_le_card_erase (s := C) (a := t))
  · have dis : Disjoint A B := Finset.disjoint_left.mpr (fun i hi hj ↦ common ⟨i, hi, hj⟩)
    obtain ⟨t, ht, notC⟩ :=
      exists_mem_notMem_of_card_lt_card (t := (A ∪ B)) (s := C)
        (by rw [hc, Finset.card_union_of_disjoint dis, ha, hb]; decide)
    refine ⟨t, ?_⟩; intro c ct; rcases Finset.mem_union.mp ht with at'|bt
    · obtain ⟨b, hb', bc⟩ := Finset.exists_mem_ne (s := B) hb.ge c
      refine ⟨t, at', b, hb', ct.symm, bc, ?_⟩; rw [Finset.erase_eq_of_notMem notC]
      simpa [hc] using (pred_card_le_card_erase (s := C) (a := b))
    · obtain ⟨a, ha', ac⟩ := Finset.exists_mem_ne (s := A) ha.ge c
      refine ⟨a, ha', t, bt, ac, ct.symm, ?_⟩
      rw [Finset.erase_eq_of_notMem (fun h ↦ notC (Finset.mem_of_mem_erase h))]
      simpa [hc] using (pred_card_le_card_erase (s := C) (a := a))

private theorem arm_assemble (L : Fin 7 → Finset ℕ) (c a b d k t u p : ℕ)
    (ha : a ∈ L 0) (hb : b ∈ L 1) (hd : d ∈ L 2) (hk : k ∈ L 3) (ht : t ∈ L 4)
    (hu : u ∈ L 5) (hp : p ∈ L 6) (ac : a ≠ c) (bc : b ≠ c) (da : d ≠ a)
    (db : d ≠ b) (ka : k ≠ a) (kb : k ≠ b) (dk : d ≠ k) (tk : t ≠ k)
    (tu : t ≠ u) (up : u ≠ p) (tp : t ≠ p) : armGood L c p := by
  refine ⟨![a, b, d, k, t, u, p], ⟨?_, ?_⟩, ac, bc, rfl⟩
  · intro i; fin_cases i <;> assumption
  · simp only [edgeOK, armEdges, List.forall_mem_cons, List.not_mem_nil, false_implies,
      forall_const]
    exact ⟨da.symm, ka.symm, db.symm, kb.symm, dk, tk.symm, tu, up, tp.symm, trivial⟩

private theorem arm_forward (L : Fin 7 → Finset ℕ) (hs : ∀ i, (L i).card = armSizes i) :
    ∃ spare, ∀ c ≠ spare, ∀ p ∈ L 6, armGood L c p := by
  obtain ⟨spare, entries⟩ := protectEntry _ _ _ (hs 0) (hs 1) (hs 2)
  refine ⟨spare, ?_⟩; intro c cs p hp
  obtain ⟨a, ha, b, hb, ac, bc, remain⟩ := entries c cs
  obtain ⟨trap, safe⟩ := safeErase _ _ (hs 4) (hs 5)
  obtain ⟨k, hk, ka, kb, kt⟩ := threeAway _ (hs 3).ge a b trap
  obtain ⟨d, hd, dk⟩ := Finset.exists_mem_ne remain k
  obtain ⟨db, da, hd'⟩ := (show d ≠ b ∧ d ≠ a ∧ d ∈ L 2 by simpa using hd)
  have low : 2 ≤ ((L 4).erase k).card := by
    simpa [hs 4, armSizes] using (pred_card_le_card_erase (s := L 4) (a := k))
  obtain ⟨t, ht, u, hu, tu, tp, up⟩ := triangleExtend _ _ low (hs 5).ge (.inl (safe k kt)) p
  exact arm_assemble L c a b d k t u p ha hb hd' hk (Finset.mem_of_mem_erase ht) hu hp ac bc
    da db ka kb dk (Finset.mem_erase.mp ht).1 tu up tp

private theorem arm_backward (L : Fin 7 → Finset ℕ) (hs : ∀ i, (L i).card = armSizes i) (c : ℕ) :
    ∃ p ∈ L 6, armGood L c p := by
  obtain ⟨a, ha, ac⟩ := Finset.exists_mem_ne (hs 0).ge c
  obtain ⟨b, hb, bc⟩ := Finset.exists_mem_ne (hs 1).ge c
  obtain ⟨d, hd, da, db⟩ := twoAway _ (hs 2).ge a b
  obtain ⟨k, hk, ka, kb, kd⟩ := threeAway _ (hs 3).ge a b d
  obtain ⟨t, ht, tk⟩ := Finset.exists_mem_ne (s := L 4) (by rw [hs 4]; decide) k
  obtain ⟨u, hu, ut⟩ := Finset.exists_mem_ne (hs 5).ge t
  obtain ⟨p, hp, pt, pu⟩ := twoAway _ (hs 6).ge t u
  exact ⟨p, hp, arm_assemble L c a b d k t u p ha hb hd hk ht hu hp ac bc da db ka kb kd.symm tk
    ut.symm pu.symm pt.symm⟩

private def capEdges : List (Fin 9 × Fin 9) :=
  [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 5), (5, 3), (2, 6), (6, 7), (7, 8), (8, 6)]
private def capSizes : Fin 9 → ℕ := ![3, 2, 3, 3, 2, 3, 3, 2, 3]
private def capGood (L : Fin 9 → Finset ℕ) (p q last₁ last₂ : ℕ) :=
  ∃ f, fits L capEdges f ∧ f 0 ≠ p ∧ f 0 ≠ q ∧ f 5 = last₁ ∧ f 8 = last₂

private theorem cap_assemble (L : Fin 9 → Finset ℕ) (p q a b c d e r t u s : ℕ)
    (ha : a ∈ L 0) (hb : b ∈ L 1) (hc : c ∈ L 2) (hd : d ∈ L 3) (he : e ∈ L 4)
    (hr : r ∈ L 5) (ht : t ∈ L 6) (hu : u ∈ L 7) (hs : s ∈ L 8)
    (ap : a ≠ p) (aq : a ≠ q) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (dc : d ≠ c) (de : d ≠ e) (dr : d ≠ r) (er : e ≠ r)
    (tc : t ≠ c) (tu : t ≠ u) (ts : t ≠ s) (us : u ≠ s) : capGood L p q r s := by
  refine ⟨![a, b, c, d, e, r, t, u, s], ⟨?_, ?_⟩, ap, aq, rfl, rfl⟩
  · intro i; fin_cases i <;> assumption
  · simp only [edgeOK, capEdges, List.forall_mem_cons, List.not_mem_nil, false_implies,
      forall_const]
    exact ⟨ab, bc, ac.symm, dc.symm, de, er, dr.symm, tc.symm, tu, us, ts.symm, trivial⟩

-- Two independent choices at the arm outputs must leave the first cap triangle extendable.
-- Protect one exception in its first list, then choose the second input outside its remainder.
private theorem cap_forward (L : Fin 9 → Finset ℕ) (hs : ∀ i, (L i).card = capSizes i)
    (P Q : Finset ℕ) (hP : P.card = 3) (hQ : Q.card = 3) :
    ∃ p ∈ P, ∃ q ∈ Q, ∀ r ∈ L 5, ∀ s ∈ L 8, capGood L p q r s := by
  obtain ⟨trap, safe⟩ := safeErase _ _ (hs 0) (hs 1)
  obtain ⟨p, hp, pt⟩ := Finset.exists_mem_ne (s := P) (by omega) trap
  have first : ∃ q ∈ Q, let A := ((L 0).erase p).erase q; 2 ≤ A.card ∧ A ≠ L 1 := by
    by_cases mem : p ∈ L 0
    · have hc : ((L 0).erase p).card = 2 := by rw [Finset.card_erase_of_mem mem, hs]; rfl
      obtain ⟨q, hq, out⟩ :=
        exists_mem_notMem_of_card_lt_card (t := Q) (s := ((L 0).erase p)) (by omega)
      refine ⟨q, hq, ?_⟩; simp [Finset.erase_eq_of_notMem out, hc, safe p pt]
    · obtain ⟨q, hq, qt⟩ := Finset.exists_mem_ne (s := Q) (by omega) trap
      refine ⟨q, hq, ?_⟩; dsimp only; rw [Finset.erase_eq_of_notMem mem]
      refine ⟨?_, safe q qt⟩
      simpa [hs 0, capSizes] using (pred_card_le_card_erase (s := L 0) (a := q))
  obtain ⟨q, hq, low, diff⟩ := first
  obtain ⟨bad₁, safe₁⟩ := safeErase _ _ (hs 3) (hs 4)
  obtain ⟨bad₂, safe₂⟩ := safeErase _ _ (hs 6) (hs 7)
  obtain ⟨c, hc, cs₁, cs₂⟩ := twoAway _ (hs 2).ge bad₁ bad₂
  obtain ⟨a, ha, b, hb, ab, ac, bc⟩ := triangleExtend _ _ low (hs 1).ge (.inl diff) c
  obtain ⟨aq, ap, ha'⟩ := (show a ≠ q ∧ a ≠ p ∧ a ∈ L 0 by simpa using ha)
  refine ⟨p, hp, q, hq, ?_⟩; intro r hr s hS
  have low₁ : 2 ≤ ((L 3).erase c).card := by
    simpa [hs 3, capSizes] using (pred_card_le_card_erase (s := L 3) (a := c))
  have low₂ : 2 ≤ ((L 6).erase c).card := by
    simpa [hs 6, capSizes] using (pred_card_le_card_erase (s := L 6) (a := c))
  obtain ⟨d, hd, e, he, de, dr, er⟩ := triangleExtend _ _ low₁ (hs 4).ge (.inl (safe₁ c cs₁)) r
  obtain ⟨t, ht, u, hu, tu, ts, us⟩ := triangleExtend _ _ low₂ (hs 7).ge (.inl (safe₂ c cs₂)) s
  exact cap_assemble L p q a b c d e r t u s ha' hb hc (Finset.mem_of_mem_erase hd) he hr
    (Finset.mem_of_mem_erase ht) hu hS ap aq ab bc ac (Finset.mem_erase.mp hd).1 de dr er
    (Finset.mem_erase.mp ht).1 tu ts us

private theorem cap_backward (L : Fin 9 → Finset ℕ) (hs : ∀ i, (L i).card = capSizes i)
    (p q : ℕ) : ∃ r ∈ L 5, ∃ s ∈ L 8, capGood L p q r s := by
  obtain ⟨a, ha, ap, aq⟩ := twoAway _ (hs 0).ge p q
  obtain ⟨b, hb, ba⟩ := Finset.exists_mem_ne (hs 1).ge a
  obtain ⟨c, hc, ca, cb⟩ := twoAway _ (hs 2).ge a b
  obtain ⟨d, hd, dc⟩ := Finset.exists_mem_ne (s := L 3) (by rw [hs]; decide) c
  obtain ⟨e, he, ed⟩ := Finset.exists_mem_ne (hs 4).ge d
  obtain ⟨r, hr, rd, re⟩ := twoAway _ (hs 5).ge d e
  obtain ⟨t, ht, tc⟩ := Finset.exists_mem_ne (s := L 6) (by rw [hs]; decide) c
  obtain ⟨u, hu, ut⟩ := Finset.exists_mem_ne (hs 7).ge t
  obtain ⟨s, hS, st, su⟩ := twoAway _ (hs 8).ge t u
  exact ⟨r, hr, s, hS, cap_assemble L p q a b c d e r t u s ha hb hc hd he hr ht hu hS ap aq
    ba.symm cb.symm ca.symm dc ed.symm rd.symm re.symm tc ut.symm st.symm su.symm⟩

private def rim : Fin 9 → V := ![0, 2, 1, 3, 4, 5, 6, 7, 8]
private def arm₁ (i : Fin 7) : V := ⟨9 + i.val, by omega⟩
private def arm₂ (i : Fin 7) : V := ⟨16 + i.val, by omega⟩
private def cap (i : Fin 9) : V := ⟨23 + i.val, by omega⟩
private def shell : Fin 7 → V := ![0, 32, 1, 33, 34, 35, 36]

private def core (L : V → Finset ℕ) (a b r s : ℕ) :=
  ∃ y p q, (∃ w, fits (L ∘ rim) wheelEdges w ∧ w 0 = a ∧ w 2 = b ∧ w 8 = y) ∧
    armGood (L ∘ arm₁) y p ∧ armGood (L ∘ arm₂) y q ∧ capGood (L ∘ cap) p q r s

-- Compose the wheel, the two arms, and the cap in the order selected at the wheel.
private theorem core_relaxed (L : V → Finset ℕ) (hs : ∀ i, (L i).card = sizes i) :
    (∃ a ∈ L 0, ∃ b ∈ L 1, ∀ r ∈ L 28, ∀ s ∈ L 31, core L a b r s) ∨
    (L 0 = L 1 ∧ ∃ r ∈ L 28, ∃ s ∈ L 31, ∀ a ∈ L 0, ∀ b ∈ L 1, core L a b r s) := by
  have hw (i) : ((L ∘ rim) i).card = wheelSizes i := by fin_cases i <;> exact hs _
  have h₁ (i) : ((L ∘ arm₁) i).card = armSizes i := by fin_cases i <;> exact hs _
  have h₂ (i) : ((L ∘ arm₂) i).card = armSizes i := by fin_cases i <;> exact hs _
  have hc (i) : ((L ∘ cap) i).card = capSizes i := by fin_cases i <;> exact hs _
  rcases wheel_relaxed _ hw with ⟨a, ha, b, hb, extend⟩ | ⟨eq, y, hy, extend⟩
  · left; refine ⟨a, ha, b, hb, ?_⟩
    obtain ⟨t₁, arm1⟩ := arm_forward _ h₁
    obtain ⟨t₂, arm2⟩ := arm_forward _ h₂
    obtain ⟨y, hy, yt₁, yt₂⟩ := twoAway _ (hs 8).ge t₁ t₂
    obtain ⟨p, hp, q, hq, join⟩ := cap_forward _ hc _ _ (hs 15) (hs 22)
    intro r hr s hS
    exact ⟨y, p, q, extend y hy, arm1 y yt₁ p hp, arm2 y yt₂ q hq, join r hr s hS⟩
  · obtain ⟨p, hp, one⟩ := arm_backward _ h₁ y
    obtain ⟨q, hq, two⟩ := arm_backward _ h₂ y
    obtain ⟨r, hr, s, hS, join⟩ := cap_backward _ hc p q
    exact Or.inr ⟨eq, r, hr, s, hS, fun a ha b hb ↦ ⟨y, p, q, extend a ha b hb, one, two, join⟩⟩

private def shellEdges : List (Fin 7 × Fin 7) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6), (6, 2)]
private def shellSizes : Fin 7 → ℕ := ![3, 3, 3, 3, 2, 3, 2]
private def shellGood (L : Fin 7 → Finset ℕ) (a b r s : ℕ) :=
  ∃ f, fits L shellEdges f ∧ f 0 = a ∧ f 2 = b ∧ f 1 ≠ r ∧ f 3 ≠ r ∧ f 5 ≠ s ∧ f 6 ≠ s

private theorem shell_assemble (L : Fin 7 → Finset ℕ) (a t b u v x y r s : ℕ)
    (ha : a ∈ L 0) (ht : t ∈ L 1) (hb : b ∈ L 2) (hu : u ∈ L 3) (hv : v ∈ L 4)
    (hx : x ∈ L 5) (hy : y ∈ L 6) (ta : t ≠ a) (tb : t ≠ b) (ub : u ≠ b) (uv : u ≠ v)
    (va : v ≠ a) (xa : x ≠ a) (xy : x ≠ y) (yb : y ≠ b) (tr : t ≠ r) (ur : u ≠ r)
    (xs : x ≠ s) (ys : y ≠ s) : shellGood L a b r s := by
  refine ⟨![a, t, b, u, v, x, y], ⟨?_, ?_⟩, rfl, rfl, tr, ur, xs, ys⟩
  · intro i; fin_cases i <;> assumption
  · simp only [edgeOK, shellEdges, List.forall_mem_cons, List.not_mem_nil, false_implies,
      forall_const]
    exact ⟨ta.symm, tb, ub.symm, uv, va, xa.symm, xy, yb, trivial⟩

private theorem shell_forward (L : Fin 7 → Finset ℕ) (hs : ∀ i, (L i).card = shellSizes i)
    (R S : Finset ℕ) (hR : R.card = 3) (hS : S.card = 3)
    {a b : ℕ} (ha : a ∈ L 0) (hb : b ∈ L 2) : ∃ r ∈ R, ∃ s ∈ S, shellGood L a b r s := by
  obtain ⟨t, ht, ta, tb⟩ := twoAway _ (hs 1).ge a b
  obtain ⟨v, hv, va⟩ := Finset.exists_mem_ne (hs 4).ge a
  obtain ⟨u, hu, ub, uv⟩ := twoAway _ (hs 3).ge b v
  obtain ⟨y, hy, yb⟩ := Finset.exists_mem_ne (hs 6).ge b
  obtain ⟨x, hx, xa, xy⟩ := twoAway _ (hs 5).ge a y
  obtain ⟨r, hr, rt, ru⟩ := twoAway _ hR.ge t u
  obtain ⟨s, hS', sx, sy⟩ := twoAway _ hS.ge x y
  exact ⟨r, hr, s, hS', shell_assemble L a t b u v x y r s ha ht hb hu hv hx hy ta tb ub uv va xa xy
    yb rt.symm ru.symm sx.symm sy.symm⟩

private theorem shell_backward (L : Fin 7 → Finset ℕ) (hs : ∀ i, (L i).card = shellSizes i)
    (same : L 0 = L 2) (r s : ℕ) : ∃ a ∈ L 0, ∃ b ∈ L 2, shellGood L a b r s := by
  obtain ⟨y, hy, ys⟩ := Finset.exists_mem_ne (hs 6).ge s
  obtain ⟨x, hx, xs, xy⟩ := twoAway _ (hs 5).ge s y
  let R : Fin 5 → Finset ℕ := ![(L 0).erase x, (L 1).erase r, (L 2).erase y, (L 3).erase r, L 4]
  have low (v : Fin 5) : 2 ≤ (R v).card := by
    fin_cases v
    · simpa [R, hs, shellSizes] using (pred_card_le_card_erase (s := L 0) (a := x))
    · simpa [R, hs, shellSizes] using (pred_card_le_card_erase (s := L 1) (a := r))
    · simpa [R, hs, shellSizes] using (pred_card_le_card_erase (s := L 2) (a := y))
    · simpa [R, hs, shellSizes] using (pred_card_le_card_erase (s := L 3) (a := r))
    · exact (hs 4).ge
  obtain ⟨f, mem, adj⟩ : ∃ f, ringOK R f := by
    by_contra bad; obtain ⟨eq, card⟩ := bad_ring R low bad
    have ex : (L 0).erase y = (L 0).erase x := by
      simpa only [← same] using (show (L 2).erase y = (L 0).erase x from eq 2)
    have xm : x ∈ L 0 := by
      by_contra out; change ((L 0).erase x).card = 2 at card
      rw [Finset.erase_eq_of_notMem out, hs 0] at card; contradiction
    exact Finset.notMem_erase x _ (ex ▸ Finset.mem_erase.mpr ⟨xy, xm⟩)
  have h0 : f 0 ≠ x ∧ f 0 ∈ L 0 := Finset.mem_erase.mp (mem 0)
  have h1 : f 1 ≠ r ∧ f 1 ∈ L 1 := Finset.mem_erase.mp (mem 1)
  have h2 : f 2 ≠ y ∧ f 2 ∈ L 2 := Finset.mem_erase.mp (mem 2)
  have h3 : f 3 ≠ r ∧ f 3 ∈ L 3 := Finset.mem_erase.mp (mem 3)
  exact ⟨_, h0.2, _, h2.2, shell_assemble L _ _ _ _ _ x y r s h0.2 h1.2 h2.2 h3.2 (mem 4) hx hy
    (adj 0).symm (adj 1) (adj 2).symm (adj 3) (adj 4) h0.1.symm xy h2.1.symm h1.1 h3.1 xs ys⟩

private def relabelEdges {α β : Type*} (g : α → β) (es : List (α × α)) : List (β × β) :=
  es.map (Prod.map g g)

private def bridges : List (V × V) :=
  [(8, 9), (8, 10), (8, 16), (8, 17), (15, 23), (22, 23), (28, 32), (28, 33), (31, 35), (31, 36)]

private def edgePairs : List (V × V) :=
  relabelEdges rim wheelEdges ++ relabelEdges arm₁ armEdges ++ relabelEdges arm₂ armEdges ++
    relabelEdges cap capEdges ++ relabelEdges shell shellEdges ++ bridges

private lemma mappedOK {α β : Type*} (g : α → β) (es : List (α × α)) (f : β → ℕ)
    (h : edgeOK es (f ∘ g)) : edgeOK (relabelEdges g es) f := by
  rintro e he; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he; exact h d hd

private lemma appendOK {α : Type*} {es ts : List (α × α)} {f : α → ℕ}
    (h : edgeOK es f) (k : edgeOK ts f) : edgeOK (es ++ ts) f := by
  intro e he; exact (List.mem_append.mp he).elim (h e) (k e)

private def pack (w : Fin 9 → ℕ) (f g : Fin 7 → ℕ) (t : Fin 9 → ℕ) (z : Fin 7 → ℕ) : V → ℕ :=
  ![w 0, w 2, w 1, w 3, w 4, w 5, w 6, w 7, w 8, f 0, f 1, f 2, f 3, f 4, f 5, f 6,
    g 0, g 1, g 2, g 3, g 4, g 5, g 6, t 0, t 1, t 2, t 3, t 4, t 5, t 6, t 7, t 8,
    z 1, z 3, z 4, z 5, z 6]

private theorem glue (L : V → Finset ℕ) {a b r s : ℕ} (h : core L a b r s)
    (k : shellGood (L ∘ shell) a b r s) : ∃ F, fits L edgePairs F := by
  obtain ⟨y, p, q, ⟨w, hw, wa, wb, wy⟩, ⟨f, hf, fy, fy', fp⟩,
    ⟨g, hg, gy, gy', gq⟩, t, ht, tp, tq, tr, ts⟩ := h
  obtain ⟨z, hz, za, zb, zr, zr', zs, zs'⟩ := k
  let F := pack w f g t z
  have restW : F ∘ rim = w := by funext i; fin_cases i <;> rfl
  have restF : F ∘ arm₁ = f := by funext i; fin_cases i <;> rfl
  have restG : F ∘ arm₂ = g := by funext i; fin_cases i <;> rfl
  have restT : F ∘ cap = t := by funext i; fin_cases i <;> rfl
  have restZ : F ∘ shell = z := by
    funext i; fin_cases i <;> first | rfl | exact wa.trans za.symm | exact wb.trans zb.symm
  refine ⟨F, ?_, ?_⟩
  · intro i
    have cover : ∀ v : V, (∃ j, rim j = v) ∨ (∃ j, arm₁ j = v) ∨ (∃ j, arm₂ j = v) ∨
        (∃ j, cap j = v) ∨ ∃ j, shell j = v := by decide
    rcases cover i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · change (F ∘ rim) j ∈ _; rw [restW]; exact hw.1 j
    · change (F ∘ arm₁) j ∈ _; rw [restF]; exact hf.1 j
    · change (F ∘ arm₂) j ∈ _; rw [restG]; exact hg.1 j
    · change (F ∘ cap) j ∈ _; rw [restT]; exact ht.1 j
    · change (F ∘ shell) j ∈ _; rw [restZ]; exact hz.1 j
  · have join : edgeOK bridges F := by
      simp only [edgeOK, bridges, List.forall_mem_cons, List.not_mem_nil, false_implies,
      forall_const]
      change w 8 ≠ f 0 ∧ w 8 ≠ f 1 ∧ w 8 ≠ g 0 ∧ w 8 ≠ g 1 ∧ f 6 ≠ t 0 ∧ g 6 ≠ t 0 ∧
        t 5 ≠ z 1 ∧ t 5 ≠ z 3 ∧ t 8 ≠ z 5 ∧ t 8 ≠ z 6 ∧ True
      rw [wy, fp, gq, tr, ts]; exact ⟨fy.symm, fy'.symm, gy.symm, gy'.symm, tp.symm, tq.symm,
        zr.symm, zr'.symm, zs.symm, zs'.symm, trivial⟩
    exact appendOK (appendOK (appendOK (appendOK (appendOK
      (mappedOK _ _ _ (restW ▸ hw.2)) (mappedOK _ _ _ (restF ▸ hf.2)))
      (mappedOK _ _ _ (restG ▸ hg.2))) (mappedOK _ _ _ (restT ▸ ht.2)))
      (mappedOK _ _ _ (restZ ▸ hz.2))) join

private theorem gadget_single (L : V → Finset ℕ) (hs : ∀ i, (L i).card = sizes i) :
    ∃ F, fits L edgePairs F := by
  have hS (i) : ((L ∘ shell) i).card = shellSizes i := by fin_cases i <;> exact hs _
  rcases core_relaxed L hs with ⟨a, ha, b, hb, ext⟩ | ⟨same, r, hr, s, hS', ext⟩
  · obtain ⟨r, hr, s, hS', k⟩ := shell_forward _ hS _ _ (hs 28) (hs 31) ha hb
    exact glue L (ext r hr s hS') k
  · obtain ⟨a, ha, b, hb, k⟩ := shell_backward _ hS same r s
    exact glue L (ext a ha b hb) k

/-! ### Obstruction to a two-fold coloring

Colors are numbered as in the paper; 7 and 8 form the forced output pair.
-/
private def lo : Finset ℕ := {1, 2, 3, 4}
private def six : Finset ℕ := {1, 2, 3, 4, 5, 6}
private def high : Finset ℕ := {7, 8}
private def mixed : Finset ℕ := lo ∪ high
private def eight : Finset ℕ := six ∪ high
private def armBad (z : ℕ) : Fin 7 → Finset ℕ :=
  ![insert z {1, 2, 3}, insert z {4, 5, 6}, six, eight, mixed, lo, mixed]
private def badLists : V → Finset ℕ :=
  ![six, six, six, six, six, eight, mixed, lo, mixed,
    {1, 2, 3, 7}, {4, 5, 6, 7}, six, eight, mixed, lo, mixed,
    {1, 2, 3, 8}, {4, 5, 6, 8}, six, eight, mixed, lo, mixed,
    mixed, lo, mixed, mixed, lo, mixed, mixed, lo, mixed,
    {1, 4, 5, 6, 7, 8}, {3, 4, 5, 6, 7, 8}, {2, 4, 5, 6}, mixed, {1, 2, 7, 8}]

private theorem bad_sizes : ∀ v, (badLists v).card = 2 * sizes v := by decide
private theorem bad_small : ∀ v, ∀ a ∈ badLists v, a ≤ 8 := by decide

private def doubleOK {α : Type*} (es : List (α × α)) (f : α → Finset ℕ) :=
  ∀ e ∈ es, Disjoint (f e.1) (f e.2)

private theorem two_fill {A B P : Finset ℕ} (ha : A ⊆ P) (hb : B ⊆ P) (dis : Disjoint A B)
    (n : A.card + B.card = P.card) : A ∪ B = P := by
  exact Finset.eq_of_subset_of_card_le (Finset.union_subset ha hb)
    (by rw [Finset.card_union_of_disjoint dis, n])

private theorem drop_forced {A B C : Finset ℕ} (sub : A ⊆ B ∪ C) (dis : Disjoint A C) : A ⊆ B := by
  intro x hx; exact (Finset.mem_union.mp (sub hx)).resolve_right (Finset.disjoint_left.mp dis hx)

private theorem forced_high {A : Finset ℕ} (sub : A ⊆ high) (n : A.card = 2) : A = high :=
  Finset.eq_of_subset_of_card_le sub (by rw [n]; decide)

-- In a triangle with the middle two-list palette confined to the low four colors, exclusion
-- of the high pair at one end forces the high pair at the opposite end.
private theorem push_triangle {A B C : Finset ℕ} (ha : A ⊆ lo) (hb : B ⊆ lo) (hc : C ⊆ mixed)
    (na : A.card = 2) (nb : B.card = 2) (nc : C.card = 2)
    (ab : Disjoint A B) (bc : Disjoint B C) (ac : Disjoint A C) : C = high := by
  have fill : A ∪ B = lo := two_fill ha hb ab (by rw [na, nb]; decide)
  apply forced_high _ nc
  apply drop_forced (B := high) (C := lo) (by simpa only [mixed, Finset.union_comm lo] using hc)
  rw [← fill, Finset.disjoint_union_right]; exact ⟨ac.symm, bc.symm⟩

private def indepOnRing (s : Finset (Fin 5)) : Prop := ∀ i : Fin 5, i ∈ s → i + 1 ∉ s
private instance (s) : Decidable (indepOnRing s) :=
  inferInstanceAs (Decidable (∀ i : Fin 5, i ∈ s → i + 1 ∉ s))
private theorem ring_alpha : ∀ s : Finset (Fin 5), indepOnRing s → s.card ≤ 2 := by decide

private theorem ring_count (f : Fin 5 → Finset ℕ) (p : Finset ℕ) (h : ∀ i, f i ⊆ p) :
    ∑ i, (f i).card = ∑ c ∈ p, (Finset.univ.filter (fun i ↦ c ∈ f i)).card := by
  simpa only [bipartiteAbove, bipartiteBelow, filter_mem_eq_of_subset (h _)] using
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := p) (fun i c ↦ c ∈ f i))

private theorem ring_ind (f : Fin 5 → Finset ℕ) (adj : ∀ i, Disjoint (f i) (f (i + 1))) (c : ℕ) :
    indepOnRing (Finset.univ.filter (fun i ↦ c ∈ f i)) := by
  intro i hi hj
  exact Finset.disjoint_left.mp (adj i) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

private theorem no_four_ring (f : Fin 5 → Finset ℕ) (p : Finset ℕ) (hp : p.card ≤ 4)
    (h : ∀ i, f i ⊆ p) (sz : ∀ i, (f i).card = 2)
    (adj : ∀ i, Disjoint (f i) (f (i + 1))) : False := by
  have bound := Finset.sum_le_sum (s := p) (fun c _ ↦ ring_alpha _ (ring_ind f adj c))
  rw [← ring_count f p h] at bound; simp [sz] at bound; omega

private def lastRing : Fin 5 → Finset ℕ :=
  ![{1, 2, 5, 6}, {1, 4, 5, 6}, {3, 4, 5, 6}, {3, 4, 5, 6}, {2, 4, 5, 6}]

-- The first three colors each occur only on two consecutive vertices. Together all six
-- colors can therefore supply at most nine incidences, fewer than the ten requested.
private theorem no_last_ring (f : Fin 5 → Finset ℕ) (sub : ∀ i, f i ⊆ lastRing i)
    (sz : ∀ i, (f i).card = 2)
    (adj : ∀ i, Disjoint (f i) (f (i + 1))) : False := by
  have tally := ring_count f six (fun i ↦ (sub i).trans ((by decide : ∀ j, lastRing j ⊆ six) i))
  have small : ∀ c ∈ six, ∀ S : Finset (Fin 5), indepOnRing S → (∀ i ∈ S, c ∈ lastRing i) →
      S.card ≤ if c ≤ 3 then 1 else 2 := by decide
  have bound := Finset.sum_le_sum (s := six) (fun c hc ↦ small c hc _ (ring_ind f adj c)
    (fun i hi ↦ sub i (Finset.mem_filter.mp hi).2))
  rw [← tally] at bound
  simp only [sz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at bound
  exact (by decide : ¬ 5 * 2 ≤ ∑ c ∈ six, if c ≤ 3 then 1 else 2) bound

private theorem restrict_dis {A B P Q : Finset ℕ} (sub : A ⊆ P) (dis : Disjoint A B)
    (eq : B = Q) : A ⊆ P \ Q := fun _ hx ↦
  Finset.mem_sdiff.mpr ⟨sub hx, eq ▸ Finset.disjoint_left.mp dis hx⟩

private theorem gadget_no_double (f : V → Finset ℕ)
    (hf : ∀ v, f v ⊆ badLists v ∧ (f v).card = 2) (he : doubleOK edgePairs f) : False := by
  have dis {u v : V} (h : (u, v) ∈ edgePairs ∨ (v, u) ∈ edgePairs) : Disjoint (f u) (f v) :=
    h.elim (he _) (fun hv ↦ (he _ hv).symm)
  -- The two extra colors cannot both be absent at the port below the wheel.
  have port : 7 ∈ f 8 ∨ 8 ∈ f 8 := by
    by_contra! no
    have low : f 8 ⊆ lo := by
      apply drop_forced ((hf 8).1 : f 8 ⊆ lo ∪ high)
      exact Finset.disjoint_left.mpr fun x hx hh ↦ by
        rcases (show x = 7 ∨ x = 8 by simpa [high] using hh) with rfl | rfl
        · exact no.1 hx
        · exact no.2 hx
    have force6 : f 6 = high := push_triangle low (hf 7).1 (hf 6).1 (hf 8).2 (hf 7).2 (hf 6).2
      (dis (by decide)) (dis (by decide)) (dis (by decide))
    have hub : f 5 ⊆ six := drop_forced (hf 5).1 (force6 ▸ dis (u := 5) (v := 6) (by decide))
    let ring := fun i : Fin 5 ↦ rim (Fin.castLE (by decide : 5 ≤ 9) i)
    have sub (i) : f (ring i) ⊆ six \ f 5 := by
      apply restrict_dis (Q := f 5) _ _ rfl
      · apply ((hf _).1).trans; fin_cases i <;> exact Finset.Subset.rfl
      · apply dis; fin_cases i <;> decide
    apply no_four_ring (fun i ↦ f (ring i)) (six \ f 5) _ sub (fun i ↦ (hf _).2)
    · intro i; apply dis; fin_cases i <;> decide
    · rw [Finset.card_sdiff_of_subset hub, (hf 5).2]; decide
  -- One arm has a forbidden common entry color. Its two entry pairs and its third pair
  -- then partition the six low colors, so its fourth vertex must spend both high colors.
  have arm (e : Fin 7 → V) (z : ℕ) (hz : z ∈ f 8)
      (lists : ∀ i, badLists (e i) = armBad z i)
      (edges : ∀ p ∈ armEdges, (e p.1, e p.2) ∈ edgePairs)
      (first : (8, e 0) ∈ edgePairs) (second : (8, e 1) ∈ edgePairs) : f (e 6) = high := by
    let g := f ∘ e
    have sub (i : Fin 7) : g i ⊆ armBad z i := (lists i) ▸ (hf (e i)).1
    have n (i : Fin 7) : (g i).card = 2 := (hf _).2
    have d {u v : Fin 7} (h : (u, v) ∈ armEdges ∨ (v, u) ∈ armEdges) : Disjoint (g u) (g v) :=
      h.elim (fun h ↦ he _ (edges _ h)) (fun h ↦ (he _ (edges _ h)).symm)
    have omitZ {A P : Finset ℕ} (sub : A ⊆ insert z P) (dd : Disjoint (f 8) A) : A ⊆ P := by
      intro i hi; rcases Finset.mem_insert.mp (sub hi) with rfl | hp
      · exact (Finset.disjoint_left.mp dd hz hi).elim
      · exact hp
    have a : g 0 ⊆ {1, 2, 3} := omitZ (sub 0) (he _ first)
    have b : g 1 ⊆ {4, 5, 6} := omitZ (sub 1) (he _ second)
    have ab : Disjoint (g 0) (g 1) :=
      (show Disjoint ({1, 2, 3} : Finset ℕ) {4, 5, 6} by decide).mono a b
    have ab6 : g 0 ∪ g 1 ⊆ six := Finset.union_subset (a.trans (by decide)) (b.trans (by decide))
    have d2 : Disjoint (g 0 ∪ g 1) (g 2) :=
      Finset.disjoint_union_left.mpr ⟨d (by decide), d (by decide)⟩
    have fill := two_fill ab6 (sub 2 : g 2 ⊆ six) d2
      (by rw [Finset.card_union_of_disjoint ab, n, n, n]; decide)
    have d3 : Disjoint (g 3) six := by
      rw [← fill, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨d (by decide), d (by decide)⟩, d (by decide)⟩
    have h3 : g 3 = high :=
      forced_high (drop_forced (by rw [Finset.union_comm]; exact sub 3) d3) (n 3)
    have low4 : g 4 ⊆ lo := drop_forced (sub 4) (h3 ▸ d (u := 4) (v := 3) (by decide))
    exact push_triangle low4 (sub 5) (sub 6) (n 4) (n 5) (n 6)
      (d (by decide)) (d (by decide)) (d (by decide))
  have low23 : f 23 ⊆ lo := by
    apply drop_forced (hf 23).1; rcases port with hz | hz
    · have h := arm arm₁ 7 hz (by decide) (by decide) (by decide) (by decide)
      exact h ▸ dis (u := 23) (v := arm₁ 6) (by decide)
    · have h := arm arm₂ 8 hz (by decide) (by decide) (by decide) (by decide)
      exact h ▸ dis (u := 23) (v := arm₂ 6) (by decide)
  have next {a b c : V} (ha : f a ⊆ lo) (hb : badLists b = lo) (hc : badLists c = mixed)
      (ab : (a, b) ∈ edgePairs) (bc : (b, c) ∈ edgePairs) (ca : (c, a) ∈ edgePairs) : f c = high :=
    push_triangle ha (hb ▸ (hf b).1) (hc ▸ (hf c).1) (hf a).2 (hf b).2 (hf c).2
      (he _ ab) (he _ bc) (he _ ca).symm
  have center := next (b := 24) (c := 25) low23 rfl rfl (by decide) (by decide) (by decide)
  have low26 : f 26 ⊆ lo := drop_forced (hf 26).1 (center ▸ dis (u := 26) (v := 25) (by decide))
  have low29 : f 29 ⊆ lo := drop_forced (hf 29).1 (center ▸ dis (u := 29) (v := 25) (by decide))
  have left := next (b := 27) (c := 28) low26 rfl rfl (by decide) (by decide) (by decide)
  have right := next (b := 30) (c := 31) low29 rfl rfl (by decide) (by decide) (by decide)
  have low36 : f 36 ⊆ {1, 2} :=
    (restrict_dis (hf 36).1 (dis (u := 36) (v := 31) (by decide)) right).trans (by decide)
  have f36 : f 36 = {1, 2} := Finset.eq_of_subset_of_card_le low36 (by rw [(hf 36).2]; decide)
  have low35 : f 35 ⊆ {3, 4} := by
    have low : f 35 ⊆ lo := drop_forced (hf 35).1 (right ▸ dis (u := 35) (v := 31) (by decide))
    exact (restrict_dis low (dis (u := 35) (v := 36) (by decide)) f36).trans (by decide)
  have f35 : f 35 = {3, 4} := Finset.eq_of_subset_of_card_le low35 (by rw [(hf 35).2]; decide)
  let last := fun i : Fin 5 ↦ shell (Fin.castLE (by decide : 5 ≤ 7) i)
  apply no_last_ring (fun i ↦ f (last i)) _ (fun i ↦ (hf _).2)
  · intro i; apply dis; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact (restrict_dis (hf 0).1 (dis (u := 0) (v := 35) (by decide)) f35).trans (by decide)
    · exact (restrict_dis (hf 32).1 (dis (u := 32) (v := 28) (by decide)) left).trans (by decide)
    · exact (restrict_dis (hf 1).1 (dis (u := 1) (v := 36) (by decide)) f36).trans (by decide)
    · exact (restrict_dis (hf 33).1 (dis (u := 33) (v := 28) (by decide)) left).trans (by decide)
    · exact (hf 34).1

/-! ### Equalizing all list lengths -/

private def palette (a : ℕ) := Finset.Ico 9 (9 + 2 * a)
private abbrev PairChoice (a : ℕ) := ↥((palette a).powersetCard 2)
private abbrev Pattern (a : ℕ) := {p : Fin a → PairChoice a //
  Pairwise fun i j ↦ Disjoint (p i).val (p j).val}
private abbrev Vertices (a : ℕ) := Fin a ⊕ (Pattern a × V)

private def rootNeighbors (a : ℕ) (v : V) : Finset (Fin a) :=
  univ.map (Fin.castLEEmb (Nat.sub_le a (sizes v)))

private def uniformGraph (a : ℕ) : SimpleGraph (Vertices a) where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr (_, v) | .inr (_, v), .inl i => i ∈ rootNeighbors a v
    | .inr (p, v), .inr (q, w) => p = q ∧ ((v, w) ∈ edgePairs ∨ (w, v) ∈ edgePairs)
  symm := ⟨by
    rintro (i | ⟨p, v⟩) (j | ⟨q, w⟩) h
    · exact Ne.symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (i | ⟨p, v⟩) h
    · exact h rfl
    · exact (by decide : ∀ u : V, (u, u) ∉ edgePairs) v (h.2.elim id id)⟩

private theorem rootNeighbors_card (a : ℕ) (v : V) : (rootNeighbors a v).card = a - sizes v := by
  simp [rootNeighbors]

private theorem lists_fit {a : ℕ} (ha : 4 ≤ a) (v : V) : sizes v ≤ a :=
  ((by decide : ∀ u : V, sizes u ≤ 4) v).trans ha

-- A clique with a vertices and a-list assignments admits a system of distinct representatives.
private theorem root_colors {a : ℕ} (L : Fin a → Finset ℕ) (h : ∀ i, (L i).card = a) :
    ∃ c : Fin a → ℕ, Function.Injective c ∧ ∀ i, c i ∈ L i := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp
  intro s; rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · calc s.card ≤ a := (s.card_le_univ.trans_eq (Fintype.card_fin a))
         _ = (L i).card := (h i).symm
         _ ≤ _ := card_le_card (subset_biUnion_of_mem L hi)

private theorem uniform_single (a : ℕ) (ha : 4 ≤ a) : IsChoosable (uniformGraph a) a 1 := by
  classical
  intro L hL
  obtain ⟨c, hc, root⟩ := root_colors (L ∘ Sum.inl) (fun i ↦ hL (.inl i))
  let drop := fun v ↦ (rootNeighbors a v).image c
  have enough (p : Pattern a) (v : V) : sizes v ≤ (L (.inr (p, v)) \ drop v).card := by
    have bound : (drop v).card ≤ a - sizes v := card_image_le.trans_eq (rootNeighbors_card a v)
    have le := le_card_sdiff (drop v) (L (.inr (p, v)))
    rw [hL] at le; have := lists_fit ha v; omega
  choose short sub size using fun p v ↦ exists_subset_card_eq (enough p v)
  choose F good using fun p ↦ gadget_single (short p) (size p)
  let color : Vertices a → ℕ := Sum.elim c (fun ⟨p, v⟩ ↦ F p v)
  have fresh {p : Pattern a} {v : V} {i : Fin a} (hi : i ∈ rootNeighbors a v) : F p v ≠ c i := by
    have h := (mem_sdiff.mp (sub p v ((good p).1 v))).2
    exact fun eq ↦ h (eq ▸ mem_image_of_mem c hi)
  refine ⟨fun v ↦ {color v}, ?_, ?_⟩
  · rintro (i | ⟨p, v⟩)
    · exact ⟨singleton_subset_iff.mpr (root i), card_singleton _⟩
    · exact ⟨singleton_subset_iff.mpr ((mem_sdiff.mp (sub p v ((good p).1 v))).1), card_singleton _⟩
  · rintro (i | ⟨p, v⟩) (j | ⟨q, w⟩) h <;> apply disjoint_singleton.mpr
    · exact hc.ne h
    · exact (fresh h).symm
    · exact fresh h
    · obtain ⟨rfl, edge⟩ := h
      exact edge.elim ((good p).2 (v, w)) (fun e ↦ ((good p).2 (w, v) e).symm)

private def pads {a : ℕ} (p : Pattern a) (v : V) : Finset ℕ :=
  (rootNeighbors a v).biUnion fun i ↦ (p.1 i).1

private theorem pad_card {a : ℕ} (p : Pattern a) (v : V) : (pads p v).card = 2*(a - sizes v) := by
  rw [pads, card_biUnion (fun _ _ _ _ h ↦ p.2 h)]
  have pair (i) : (p.1 i).val.card = 2 := (mem_powersetCard.mp (p.1 i).property).2
  simp [pair, rootNeighbors_card, mul_comm]

private def largeLists (a : ℕ) : Vertices a → Finset ℕ :=
  Sum.elim (fun _ ↦ palette a) (fun ⟨p, v⟩ ↦ badLists v ∪ pads p v)

private theorem large_card (a : ℕ) (ha : 4 ≤ a) (u : Vertices a) :
    (largeLists a u).card = 2 * a := by
  cases u with
  | inl i => simp [largeLists, palette, Nat.card_Ico]
  | inr z =>
    obtain ⟨p, v⟩ := z
    have dis : Disjoint (badLists v) (pads p v) := by
      apply (disjoint_biUnion_right ..).mpr
      intro i _; apply disjoint_left.mpr; intro x hx hi
      have lower := (mem_Ico.mp ((mem_powersetCard.mp (p.1 i).property).1 hi)).1
      have := bad_small v x hx; omega
    change (badLists v ∪ pads p v).card = _
    rw [card_union_of_disjoint dis, bad_sizes, pad_card]; have := lists_fit ha v; omega

private theorem uniform_not_double (a : ℕ) (ha : 4 ≤ a) :
    ¬ IsChoosable (uniformGraph a) (2 * a) 2 := by
  intro would
  obtain ⟨S, hS, adj⟩ := would (largeLists a) (large_card a ha)
  -- Look in the unique copy indexed by the pairs actually chosen on the root clique.
  let p : Pattern a := ⟨fun i ↦ ⟨S (.inl i), mem_powersetCard.mpr (hS (.inl i))⟩,
    fun _ _ h ↦ adj _ _ (show (uniformGraph a).Adj (.inl _) (.inl _) from h)⟩
  let f := fun v ↦ S (.inr (p, v))
  apply gadget_no_double f
  · intro v; refine ⟨?_, (hS (.inr (p, v))).2⟩
    apply drop_forced (hS (.inr (p, v))).1
    exact (disjoint_biUnion_right ..).mpr fun i hi ↦ adj _ _
      (show (uniformGraph a).Adj (.inr (p, v)) (.inl i) from hi)
  · intro e he; exact adj _ _
      (show (uniformGraph a).Adj (.inr (p, e.1)) (.inr (p, e.2)) from ⟨rfl, Or.inl he⟩)

private theorem rename {α β : Type*} (g : SimpleGraph α) (e : β ≃ α) (a b : ℕ) :
    IsChoosable (g.comap e) a b ↔ IsChoosable g a b := by
  constructor
  · intro cho L hL
    obtain ⟨S, hS, adj⟩ := cho (L ∘ e) (fun v ↦ hL (e v))
    exact ⟨S ∘ e.symm, fun v ↦ by simpa [Function.comp_def] using hS (e.symm v),
      fun u v huv ↦ adj _ _ (by simpa only [SimpleGraph.comap_adj, e.apply_symm_apply] using huv)⟩
  · intro cho L hL
    obtain ⟨S, hS, adj⟩ := cho (L ∘ e.symm) (fun v ↦ hL (e.symm v))
    exact ⟨S ∘ e, fun v ↦ by simpa [Function.comp_def] using hS (e v), fun u v huv ↦ adj _ _ huv⟩

end Gadget

open Gadget in
/-- **List-coloring counterexamples to doubling at every list size from four on.**
For each $a\ge4$, there is a finite graph that is colorable from every assignment
of $a$ colors per vertex, yet has an assignment of $2a$ colors per vertex that admits
no choice of two colors per vertex disjoint across every edge.

Source: Z. Dvořák, X. Hu and J.-S. Sereni, *A 4-choosable Graph that is Not (8:2)-choosable*,
[Advances in Combinatorics 2019, Paper No. 5](https://doi.org/10.19086/aic.10811),
[Theorem 2, p. 2](https://arxiv.org/pdf/1806.03880v2#page=2) and the
[concluding remarks, p. 8](https://arxiv.org/pdf/1806.03880v2#page=8). The authors explicitly
state the conclusion for every $a\ge4$. -/
theorem exists_choosable_not_double (a : ℕ) (ha : 4 ≤ a) :
    ∃ n, ∃ G : SimpleGraph (Fin n), IsChoosable G a 1 ∧ ¬ IsChoosable G (2 * a) 2 := by
  classical
  let e := (Fintype.equivFin (Vertices a)).symm
  exact ⟨_, (uniformGraph a).comap e, (rename _ e _ _).mpr (uniform_single a ha),
    fun h ↦ uniform_not_double a ha ((rename _ e _ _).mp h)⟩

end MathlibExt.GraphTheory.ListScaling

namespace MathlibExt.GraphTheory.ChoosabilityScalingErdosProblem632Wanted

/-- **Doubling can fail for list choosability.** It is false that every finite
$(a,b)$-choosable graph is $(am,bm)$-choosable for all positive integers $a,b,m$.

Sources:
- Z. Dvořák, X. Hu and J.-S. Sereni, *A 4-choosable Graph that is Not (8:2)-choosable*,
  [Advances in Combinatorics 2019, Paper No. 5](https://doi.org/10.19086/aic.10811),
  [Theorem 2, p. 2](https://arxiv.org/pdf/1806.03880v2#page=2), states the counterexample;
  [p. 8](https://arxiv.org/pdf/1806.03880v2#page=8) completes its proof and gives the
  concluding remarks.
- T. F. Bloom, [Erdős Problem 632](https://www.erdosproblems.com/632), records the question
  of Erdős, Rubin and Taylor and its resolution. -/
theorem choosabilityScales_refuted : ¬ choosabilityScales := by
  obtain ⟨n, G, one, two⟩ := ListScaling.exists_choosable_not_double 4 le_rfl
  exact fun scales ↦ two (scales n G 4 1 2 (by decide) le_rfl (by decide) one)

end MathlibExt.GraphTheory.ChoosabilityScalingErdosProblem632Wanted
