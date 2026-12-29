/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.HighTempSources

/-!
# Symmetric differences and first exits of high-temperature edge sets

Combinatorics of the high-temperature switching: boundaries of symmetric differences, the source
pair `{a} ∆ {b}`, and the first-exit decomposition of an edge set with boundary `{o, z}`.

## i. Overview

Boundaries add under symmetric difference: `∂(F ∆ H) = ∂F ∆ ∂H`. For an edge set `K` with boundary
`{o} ∆ {z}` and a set `S ∋ o` not containing `z`, there is an exit edge `xy` with `x ∈ S`, `y ∉ S`,
and a subset `Q ⊆ K` inside `S` with boundary `{o} ∆ {x}` not containing `xy` (`HighTempFirstExit`).
Symmetric differences with `Q` preserve the total number of edges and the product of edge weights,
which makes the switching map weight-preserving.

## ii. Key results

- `hasOddBoundary_symmDiff` : boundaries add under symmetric difference
- `sourcePair` : the source set `{a} ∆ {b}`
- `HighTempFirstExit` : first-exit data for an edge set
- `exists_highTempFirstExit` : existence of first-exit data
- `prod_switch_erase_exit` : weights are preserved by the switching

## iii. Table of contents

- A. Boundaries and symmetric differences
- B. Source pairs and paths
- C. First exits
- D. Weights

## iv. References

- B. Simon, "Correlation inequalities and the decay of correlations in ferromagnets", Comm. Math.
  Phys. 77 (1980) 111–126
- E. H. Lieb, "A refinement of Simon's correlation inequality", Comm. Math. Phys. 77 (1980) 127–135

-/

@[expose] public section

open Finset
open scoped symmDiff

namespace StatMech
namespace Sharpness

open Ising

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## A. Boundaries and symmetric differences -/

lemma hasOddBoundary_iff_srcP (F : Finset (Sym2 V)) (A : Finset V) :
    HasOddBoundary F A ↔ srcP F = A := by
  constructor
  · intro h
    ext v
    rw [mem_srcP]
    simpa [incCount, degP] using h v
  · intro h v
    rw [← h, mem_srcP]
    simp [incCount, degP]

lemma hasOddBoundary_symmDiff {F H : Finset (Sym2 V)}
    {A B : Finset V} (hF : HasOddBoundary F A)
    (hH : HasOddBoundary H B) :
    HasOddBoundary (F ∆ H) (A ∆ B) := by
  rw [hasOddBoundary_iff_srcP, srcP_symmDiff,
    (hasOddBoundary_iff_srcP F A).mp hF,
    (hasOddBoundary_iff_srcP H B).mp hH]

lemma mem_symmDiff_singleton_iff {α : Type*} [DecidableEq α]
    (S : Finset α) (a x : α) :
    x ∈ S ∆ {a} ↔ (x ∈ S ↔ x ≠ a) := by
  simp only [Finset.mem_symmDiff, Finset.mem_singleton]
  tauto

private lemma symmDiff_singleton_eq {α : Type*} [DecidableEq α] (F : Finset α) (e : α) :
    F ∆ {e} = if e ∈ F then F.erase e else insert e F := by
  by_cases he : e ∈ F
  · rw [ite_eq_left he, symmDiff_of_ge (singleton_subset_iff.mpr he), sdiff_singleton_eq_erase]
  · rw [ite_eq_right he, symmDiff_eq_union (disjoint_singleton_right.mpr he), union_singleton]

lemma card_pair_symmDiff_singleton {α : Type*} [DecidableEq α]
    (F H : Finset α) {e : α} (he : e ∈ F ∆ H) :
    (F ∆ {e}).card + (H ∆ {e}).card = F.card + H.card := by
  rcases Finset.mem_symmDiff.mp he with ⟨heF, heH⟩ | ⟨heH, heF⟩
  · rw [symmDiff_singleton_eq, ite_eq_left heF, symmDiff_singleton_eq, ite_eq_right heH,
      card_erase_of_mem heF, card_insert_of_notMem heH]
    have hFpos : 0 < F.card := card_pos.mpr ⟨e, heF⟩
    omega
  · rw [symmDiff_singleton_eq, ite_eq_right heF, symmDiff_singleton_eq, ite_eq_left heH,
      card_insert_of_notMem heF, card_erase_of_mem heH]
    have hHpos : 0 < H.card := card_pos.mpr ⟨e, heH⟩
    omega

-- Invariance under transferring one edge extends to any subset of the symmetric difference.
private lemma pair_symmDiff_eq_of_singleton {α β : Type*} [DecidableEq α]
    (f : Finset α → Finset α → β)
    (hstep : ∀ (F H : Finset α) {e : α}, e ∈ F ∆ H → f (F ∆ {e}) (H ∆ {e}) = f F H)
    (F H Q : Finset α) (hQ : Q ⊆ F ∆ H) : f (F ∆ Q) (H ∆ Q) = f F H := by
  induction Q using Finset.induction_on generalizing F H with
  | empty => exact congrArg₂ f (symmDiff_bot F) (symmDiff_bot H)
  | @insert e Q heQ ih =>
      have hQsub : Q ⊆ (F ∆ {e}) ∆ (H ∆ {e}) := by
        rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot]
        exact (subset_insert e Q).trans hQ
      rw [← singleton_union, ← symmDiff_eq_union (disjoint_singleton_left.mpr heQ),
        ← symmDiff_assoc, ← symmDiff_assoc]
      exact (ih _ _ hQsub).trans (hstep F H (hQ (mem_insert_self e Q)))

lemma card_pair_symmDiff_eq {α : Type*} [DecidableEq α]
    (F H Q : Finset α) (hQ : Q ⊆ F ∆ H) :
    (F ∆ Q).card + (H ∆ Q).card = F.card + H.card := by
  exact pair_symmDiff_eq_of_singleton (fun A B => A.card + B.card)
    card_pair_symmDiff_singleton F H Q hQ

/-! ## B. Source pairs and paths -/

/-- The source set `{a} ∆ {b}` (empty when `a = b`). -/
def sourcePair (a b : V) : Finset V := ({a} : Finset V) ∆ {b}

@[simp]
lemma sourcePair_self (a : V) : sourcePair a a = ∅ := by
  simp [sourcePair]

omit [Fintype V] in
lemma sourcePair_eq_pair {a b : V} (hab : a ≠ b) :
    sourcePair a b = {a, b} := by
  ext v
  simp only [sourcePair, Finset.mem_symmDiff, Finset.mem_singleton,
    Finset.mem_insert]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, hab⟩
    · exact Or.inr ⟨rfl, hab.symm⟩

omit [Fintype V] in
lemma sourcePair_chain (a b c d : V) :
    sourcePair a b ∆ sourcePair b c ∆ sourcePair c d = sourcePair a d := by
  ext v
  simp only [sourcePair, Finset.mem_symmDiff, Finset.mem_singleton]
  tauto

omit [Fintype V] in
lemma hasOddBoundary_path_edges {K : SimpleGraph V} {a b : V}
    (p : K.Walk a b) (hp : p.IsPath) :
    HasOddBoundary p.edges.toFinset (sourcePair a b) := by
  intro v
  have hdeg : incCount p.edges.toFinset v = walkDeg p v := by
    unfold incCount walkDeg
    have hfilter :
        p.edges.toFinset.filter (fun e => v ∈ e) =
          (p.edges.filter (fun e => decide (v ∈ e))).toFinset := by
      ext e
      simp
    rw [hfilter]
    exact List.toFinset_card_of_nodup (hp.edges_nodup.filter _)
  rw [hdeg, walkDeg_odd_iff p hp v]
  simp only [sourcePair, Finset.mem_symmDiff, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hab⟩
    · exact Or.inl ⟨rfl, hab⟩
    · exact Or.inr ⟨rfl, hab.symm⟩
  · rintro (⟨hva, hvb⟩ | ⟨hvb, hva⟩)
    · exact ⟨Or.inl hva, fun hab => hvb (hva.trans hab)⟩
    · exact ⟨Or.inr hvb, fun hab => hva (hvb.trans hab.symm)⟩

omit [Fintype V] [DecidableEq V] in
private lemma walk_edge_getElem {K : SimpleGraph V} {a b : V}
    (p : K.Walk a b) (i : ℕ) (hi : i < p.length) :
    p.edges[i]'(by rw [SimpleGraph.Walk.length_edges]; exact hi) =
      s(p.getVert i, p.getVert (i + 1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons hadj q ih =>
      cases i with
      | zero =>
          simp only [SimpleGraph.Walk.edges_cons, List.getElem_cons_zero,
            SimpleGraph.Walk.getVert_zero]
          congr 1
          rw [SimpleGraph.Walk.getVert_cons_succ,
            SimpleGraph.Walk.getVert_zero]
      | succ n =>
          simp only [SimpleGraph.Walk.edges_cons, List.getElem_cons_succ]
          rw [SimpleGraph.Walk.length_cons] at hi
          rw [ih n (by omega), SimpleGraph.Walk.getVert_cons_succ,
            SimpleGraph.Walk.getVert_cons_succ]

omit [Fintype V] in
private lemma edge_notMem_take {K : SimpleGraph V} {a b : V}
    (p : K.Walk a b) (hp : p.IsTrail) {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ p.length) :
    s(p.getVert (k - 1), p.getVert k) ∉ (p.take (k - 1)).edges.toFinset := by
  have hi : k - 1 < p.length := by omega
  have hlen : k - 1 < p.edges.length := by simpa using hi
  have hedge := walk_edge_getElem p (k - 1) hi
  rw [show k - 1 + 1 = k by omega] at hedge
  intro he
  rw [List.mem_toFinset, SimpleGraph.Walk.edges_take] at he
  apply List.disjoint_take_drop hp.edges_nodup (le_refl (k - 1)) he
  rw [List.drop_eq_getElem_cons hlen, hedge]
  exact List.mem_cons_self

omit [Fintype V] in
private lemma mem_of_odd_edgeIndicatorCurrent {K : Finset (Sym2 V)} {e : Sym2 V}
    (h : Odd (edgeIndicatorCurrent K e)) : e ∈ K := by
  by_contra he
  simp [edgeIndicatorCurrent, he] at h

omit [Fintype V] in
private lemma backbone_take_edges_subset {G : SimpleGraph V} {K : Finset (Sym2 V)} {o z : V}
    (p : IsBackbonePath G (edgeIndicatorCurrent K) o z) (i : ℕ) :
    (p.1.take i).edges.toFinset ⊆ K := by
  intro e he
  rw [List.mem_toFinset, SimpleGraph.Walk.edges_take] at he
  exact mem_of_odd_edgeIndicatorCurrent (isBackbonePath_edge_odd G p (List.mem_of_mem_take he))

lemma sourcePair_symmDiff_firstExit
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F H : Finset (Sym2 V)) {o z : V}
    (hFsub : F ⊆ G.edgeFinset) (hHsub : H ⊆ G.edgeFinset)
    (hoz : o ≠ z) (hF : HasOddBoundary F (sourcePair o z))
    (hH : HasOddBoundary H ∅) (S : Finset V) (ho : o ∈ S) (hz : z ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, ∃ Q : Finset (Sym2 V),
      Q ⊆ F ∆ H ∧ HasOddBoundary Q (sourcePair o x) ∧
        s(x, y) ∉ Q ∧ s(x, y) ∈ F ∆ H := by
  have hUsub : F ∆ H ⊆ G.edgeFinset := by
    intro e he
    simp only [Finset.mem_symmDiff] at he
    rcases he with ⟨heF, _⟩ | ⟨heH, _⟩
    · exact hFsub heF
    · exact hHsub heH
  have hU0 := hasOddBoundary_symmDiff hF hH
  have hU : HasOddBoundary (F ∆ H) (sourcePair o z) := by
    convert hU0 using 1
    ext v
    simp only [sourcePair, Finset.mem_symmDiff, Finset.mem_singleton]
    tauto
  have hUpair : HasOddBoundary (F ∆ H) {o, z} := by
    rw [← sourcePair_eq_pair hoz]
    exact hU
  let p := (hasOddBoundary_backbone G (F ∆ H) hUsub hoz hUpair).some
  obtain ⟨k, hk1, hkle, hx, hy, _, hodd, _, _⟩ :=
    backbone_firstExit G p S ho hz
  let x := p.1.getVert (k - 1)
  let y := p.1.getVert k
  let Q := (p.1.take (k - 1)).edges.toFinset
  have hQbd : HasOddBoundary Q (sourcePair o x) := by
    exact hasOddBoundary_path_edges (p.1.take (k - 1)) (p.2.take (k - 1))
  have hQsub : Q ⊆ F ∆ H := backbone_take_edges_subset p (k - 1)
  have heQ : s(x, y) ∉ Q := edge_notMem_take p.1 p.2.isTrail hk1 hkle
  have heU : s(x, y) ∈ F ∆ H := mem_of_odd_edgeIndicatorCurrent hodd
  exact ⟨x, hx, y, hy, Q, hQsub, hQbd, heQ, heU⟩

lemma erase_eq_symmDiff_singleton {α : Type*} [DecidableEq α]
    (F : Finset α) {e : α} (he : e ∈ F) :
    F.erase e = F ∆ {e} := by
  rw [symmDiff_singleton_eq, ite_eq_left he]

lemma card_switch_erase_exit {α : Type*} [DecidableEq α]
    (F H Q : Finset α) {e : α} (hQ : Q ⊆ F ∆ H)
    (heF : e ∈ F) (heQ : e ∉ Q) :
    (H ∆ Q).card + ((F ∆ Q).erase e).card + 1 = F.card + H.card := by
  have heToggle : e ∈ F ∆ Q := by
    simp only [Finset.mem_symmDiff]
    exact Or.inl ⟨heF, heQ⟩
  have hcard := card_pair_symmDiff_eq F H Q hQ
  have herase := card_erase_of_mem heToggle
  have hpos : 0 < (F ∆ Q).card := card_pos.mpr ⟨e, heToggle⟩
  omega

lemma hasOddBoundary_singleton_sourcePair {x y : V} (hxy : x ≠ y) :
    HasOddBoundary ({s(x, y)} : Finset (Sym2 V)) (sourcePair x y) := by
  rw [hasOddBoundary_iff_srcP, sourcePair_eq_pair hxy]
  exact srcP_singleton s(x, y) x y rfl hxy

lemma hasOddBoundary_switch_erase_exit
    {F H Q : Finset (Sym2 V)} {o x y z : V}
    (hF : HasOddBoundary F (sourcePair o z))
    (hH : HasOddBoundary H ∅)
    (hQ : HasOddBoundary Q (sourcePair o x))
    (hxy : x ≠ y) (heF : s(x, y) ∈ F) (heQ : s(x, y) ∉ Q) :
    HasOddBoundary (H ∆ Q) (sourcePair o x) ∧
      HasOddBoundary ((F ∆ Q).erase s(x, y)) (sourcePair y z) := by
  have hleft := hasOddBoundary_symmDiff hH hQ
  have heToggle : s(x, y) ∈ F ∆ Q := by
    simp only [Finset.mem_symmDiff]
    exact Or.inl ⟨heF, heQ⟩
  have hright0 := hasOddBoundary_symmDiff hF hQ
  have hedge := hasOddBoundary_singleton_sourcePair (V := V) hxy
  have hright1 := hasOddBoundary_symmDiff hright0 hedge
  constructor
  · have hempty : (∅ : Finset V) ∆ sourcePair o x = sourcePair o x := by
      ext v
      simp [Finset.mem_symmDiff]
    rw [hempty] at hleft
    exact hleft
  · rw [erase_eq_symmDiff_singleton (F ∆ Q) heToggle]
    convert hright1 using 1
    ext v
    simp only [sourcePair, Finset.mem_symmDiff, Finset.mem_singleton]
    tauto

/-! ## C. First exits -/

/-- First-exit data for an edge set `K` with boundary `{o} ∆ {z}` and a set `S ∋ o`, `z ∉ S`: an
exit edge `xy` of `K` with `x ∈ S`, `y ∉ S`, and a subset `Q ⊆ K` of edges inside `S` with boundary
`{o} ∆ {x}` not containing `xy`. -/
structure HighTempFirstExit (K : Finset (Sym2 V)) (o z : V)
    (S : Finset V) where
  /-- The last vertex in `S`. -/
  x : V
  /-- The first vertex outside `S`. -/
  y : V
  /-- The part of `K` inside `S` joining `o` to `x`. -/
  Q : Finset (Sym2 V)
  /-- `x ∈ S`. -/
  x_mem : x ∈ S
  /-- `y ∉ S`. -/
  y_notMem : y ∉ S
  /-- `Q ⊆ K`. -/
  Q_subset : Q ⊆ K
  /-- Every edge of `Q` lies inside `S`. -/
  Q_inside : ∀ e ∈ Q, edgeInside S e
  /-- `Q` has boundary `{o} ∆ {x}`. -/
  Q_sources : HasOddBoundary Q (sourcePair o x)
  /-- The exit edge belongs to `K`. -/
  exit_mem : s(x, y) ∈ K
  /-- The exit edge is not in `Q`. -/
  exit_notMem : s(x, y) ∉ Q
  /-- `x ≠ y`. -/
  ne : x ≠ y

lemma exists_highTempFirstExit (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Finset (Sym2 V)) (hK : K ⊆ G.edgeFinset) {o z : V}
    (hbd : HasOddBoundary K (sourcePair o z)) (S : Finset V)
    (ho : o ∈ S) (hz : z ∉ S) :
    Nonempty (HighTempFirstExit K o z S) := by
  have hoz : o ≠ z := fun h => hz (h ▸ ho)
  have hbd' : HasOddBoundary K {o, z} := by
    rwa [sourcePair_eq_pair hoz] at hbd
  let p := (hasOddBoundary_backbone G K hK hoz hbd').some
  obtain ⟨k, hk1, hkle, hx, hy, _heG, hodd, _hpos, hprev⟩ :=
    backbone_firstExit G p S ho hz
  let x := p.1.getVert (k - 1)
  let y := p.1.getVert k
  let qwalk := p.1.take (k - 1)
  let Q := qwalk.edges.toFinset
  have hQsub : Q ⊆ K := backbone_take_edges_subset p (k - 1)
  have hQinside : ∀ e ∈ Q, edgeInside S e := by
    intro e he v hv
    have heList : e ∈ qwalk.edges := by simpa [Q] using he
    have hvSupp : v ∈ qwalk.support := qwalk.mem_support_of_mem_edges heList hv
    change v ∈ (p.1.take (k - 1)).support at hvSupp
    rw [SimpleGraph.Walk.support_take,
      List.mem_take_iff_getElem] at hvSupp
    obtain ⟨j, hj, hvj⟩ := hvSupp
    have hjk : j < k := by
      have : j < k - 1 + 1 := hj.trans_le (Nat.min_le_left _ _)
      omega
    have hjlen : j ≤ p.1.length := hjk.le.trans hkle
    have hget : p.1.getVert j = v := by
      rw [p.1.getVert_eq_support_getElem hjlen]
      exact hvj
    exact hget ▸ hprev j hjk
  have hQsrc : HasOddBoundary Q (sourcePair o x) := by
    have hpath : qwalk.IsPath := p.2.take (k - 1)
    simpa only [Q, qwalk, x] using hasOddBoundary_path_edges qwalk hpath
  have hexitK : s(x, y) ∈ K := mem_of_odd_edgeIndicatorCurrent hodd
  have hexitQ : s(x, y) ∉ Q := edge_notMem_take p.1 p.2.isTrail hk1 hkle
  refine ⟨⟨x, y, Q, hx, hy, hQsub, hQinside, hQsrc,
    hexitK, hexitQ, ?_⟩⟩
  exact (SimpleGraph.mem_edgeFinset.mp (hK hexitK)).ne

/-- A choice of first-exit data, from `exists_highTempFirstExit`. -/
noncomputable def highTempFirstExit (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Finset (Sym2 V)) (hK : K ⊆ G.edgeFinset) {o z : V}
    (hbd : HasOddBoundary K (sourcePair o z)) (S : Finset V)
    (ho : o ∈ S) (hz : z ∉ S) : HighTempFirstExit K o z S :=
  (exists_highTempFirstExit G K hK hbd S ho hz).some

lemma highTempFirstExit_Q_congr (G : SimpleGraph V) [DecidableRel G.Adj]
    {K L : Finset (Sym2 V)} (hKL : K = L)
    (hK : K ⊆ G.edgeFinset) (hL : L ⊆ G.edgeFinset) {o z : V}
    (hbdK : HasOddBoundary K (sourcePair o z))
    (hbdL : HasOddBoundary L (sourcePair o z)) (S : Finset V)
    (ho : o ∈ S) (hz : z ∉ S) :
    (highTempFirstExit G K hK hbdK S ho hz).Q =
      (highTempFirstExit G L hL hbdL S ho hz).Q := by
  subst L
  rfl

/-! ## D. Weights -/

lemma prod_pair_symmDiff_eq {α : Type*} [DecidableEq α]
    (t : α → ℝ) (F H Q : Finset α) (hQ : Q ⊆ F ∆ H) :
    (∏ e ∈ F ∆ Q, t e) * (∏ e ∈ H ∆ Q, t e) =
      (∏ e ∈ F, t e) * (∏ e ∈ H, t e) := by
  refine pair_symmDiff_eq_of_singleton (fun A B => (∏ e ∈ A, t e) * (∏ e ∈ B, t e))
    ?_ F H Q hQ
  intro A B e he
  rcases Finset.mem_symmDiff.mp he with ⟨heA, heB⟩ | ⟨heB, heA⟩
  · rw [symmDiff_singleton_eq, ite_eq_left heA, symmDiff_singleton_eq, ite_eq_right heB,
      Finset.prod_insert heB, ← Finset.prod_erase_mul A t heA]
    ring
  · rw [symmDiff_singleton_eq, ite_eq_right heA, symmDiff_singleton_eq, ite_eq_left heB,
      Finset.prod_insert heA, ← Finset.prod_erase_mul B t heB]
    ring

omit [Fintype V] in
lemma prod_switch_erase_exit (t : Sym2 V → ℝ)
    (F H Q : Finset (Sym2 V)) {x y : V} (hQ : Q ⊆ F ∆ H)
    (heF : s(x, y) ∈ F) (heQ : s(x, y) ∉ Q) :
    (∏ e ∈ H ∆ Q, t e) * t s(x, y) *
        (∏ e ∈ (F ∆ Q).erase s(x, y), t e) =
      (∏ e ∈ F, t e) * (∏ e ∈ H, t e) := by
  have he : s(x, y) ∈ F ∆ Q := by
    exact Finset.mem_symmDiff.mpr (Or.inl ⟨heF, heQ⟩)
  have hprod := prod_pair_symmDiff_eq t F H Q hQ
  have herase := Finset.prod_erase_mul (F ∆ Q) t he
  rw [mul_comm (∏ e ∈ F ∆ Q, t e) (∏ e ∈ H ∆ Q, t e)] at hprod
  calc
    (∏ e ∈ H ∆ Q, t e) * t s(x, y) *
        (∏ e ∈ (F ∆ Q).erase s(x, y), t e) =
      (∏ e ∈ H ∆ Q, t e) *
        ((∏ e ∈ (F ∆ Q).erase s(x, y), t e) * t s(x, y)) := by ring
    _ = (∏ e ∈ H ∆ Q, t e) * (∏ e ∈ F ∆ Q, t e) := by rw [herase]
    _ = _ := hprod

end Sharpness
end StatMech
