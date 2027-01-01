/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartiteDefs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.TreewidthDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# SAT reduction to TREEWIDTH OF PERFECT ELIMINATION BIPARTITE GRAPHS

The theorem `satDec_polyManyOneRed_treewidthPerfectEliminationBipartite` reduces SAT
to the decision problem `treewidthPerfectEliminationBipartiteDec` in polynomial time.
It first reduces to CLIQUE. A graph made of two cliques has a tree decomposition
within the prescribed bound exactly when the CLIQUE instance has a solution.
Replacing edges by two-edge paths and adding a leaf at each original vertex preserves
that bound and gives a perfect edge elimination ordering.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartite

open MetaMathlibExt.Complexity.NPComplete.Treewidth
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartite
  (IsPerfectEliminationBipartite)

/-- Well-formedness of an instance: a well-formed TREEWIDTH instance (simple edge list) whose
graph is perfect elimination bipartite (bipartite, with a perfect edge elimination ordering). -/
def PerfectEliminationBipartiteWellFormed (i : TreewidthInstance) : Prop :=
  WellFormed i ∧ IsPerfectEliminationBipartite (Graph i)

open Classical in
/-- TREEWIDTH OF PERFECT ELIMINATION BIPARTITE GRAPHS as a decision problem over bitstrings. -/
noncomputable def treewidthPerfectEliminationBipartiteDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TreewidthInstance) x with
  | some i => decide (PerfectEliminationBipartiteWellFormed i ∧ TreewidthFeasible i)
  | none => false

open SimpleGraph

private structure Ranked {V : Type} (G : SimpleGraph V) (k : ℕ) where
  rank : V → ℕ
  earlier : V → Finset V
  size : ∀ u, (earlier u).card ≤ k
  covers : ∀ u v, G.Adj u v → v ∈ earlier u ∨ u ∈ earlier v
  parent : ∀ u, earlier u = ∅ ∨
    ∃ p, rank p < rank u ∧ ∀ v ∈ earlier u, v = p ∨ v ∈ earlier p

private theorem Ranked.below {V : Type} {G : SimpleGraph V} {k : ℕ}
    (D : Ranked G k) {u v : V} (h : v ∈ D.earlier u) : D.rank v < D.rank u := by
  classical
  induction u using (measure D.rank).wf.induction with
  | h u ih =>
    rcases D.parent u with he | ⟨p, hp, hs⟩
    · simp [he] at h
    rcases hs v h with heq | hv
    · simpa only [heq] using hp
    exact (ih p hp hv).trans hp

private def Ranked.fill {V : Type} {G : SimpleGraph V} {k : ℕ} (D : Ranked G k) :
    SimpleGraph V where
  Adj u v := v ∈ D.earlier u ∨ u ∈ D.earlier v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (lt_irrefl _) (D.below (h.elim id id))⟩

private theorem Ranked.fill_mem {V : Type} {G : SimpleGraph V} {k : ℕ}
    (D : Ranked G k) {u v : V} (h : D.fill.Adj u v) (hle : D.rank v ≤ D.rank u) :
    v ∈ D.earlier u :=
  h.resolve_right (fun hv => (not_lt_of_ge hle) (D.below hv))

private theorem Ranked.fill_clique {V : Type} {G : SimpleGraph V} {k : ℕ}
    (D : Ranked G k) {u v w : V} (hv : v ∈ D.earlier u) (hw : w ∈ D.earlier u)
    (hne : v ≠ w) : D.fill.Adj v w := by
  classical
  induction u using (measure D.rank).wf.induction with
  | h u ih =>
    rcases D.parent u with he | ⟨p, hp, hs⟩
    · simp [he] at hv
    rcases hs v hv with hv' | hv'
    · subst p
      exact Or.inl ((hs w hw).resolve_left (Ne.symm hne))
    rcases hs w hw with hw' | hw'
    · subst p
      exact Or.inr hv'
    exact ih p hp hv' hw'

private theorem Ranked.fill_chord {V : Type} {G : SimpleGraph V} {k : ℕ}
    (D : Ranked G k) {a b c d : V} (hab : D.fill.Adj a b) (hbc : D.fill.Adj b c)
    (hcd : D.fill.Adj c d) (hda : D.fill.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) :
    D.fill.Adj a c ∨ D.fill.Adj b d := by
  by_cases hb : max (D.rank a) (D.rank c) ≤ D.rank b
  · exact Or.inl (D.fill_clique (D.fill_mem hab.symm ((le_max_left ..).trans hb))
      (D.fill_mem hbc ((le_max_right ..).trans hb)) hac)
  by_cases hd : max (D.rank a) (D.rank c) ≤ D.rank d
  · exact Or.inl (D.fill_clique (D.fill_mem hda ((le_max_left ..).trans hd))
      (D.fill_mem hcd.symm ((le_max_right ..).trans hd)) hac)
  rcases le_total (D.rank a) (D.rank c) with h | h
  · rw [max_eq_right h] at hb hd
    exact Or.inr (D.fill_clique (D.fill_mem hbc.symm (le_of_not_ge hb))
      (D.fill_mem hcd (le_of_not_ge hd)) hbd)
  · rw [max_eq_left h] at hb hd
    exact Or.inr (D.fill_clique (D.fill_mem hab (le_of_not_ge hb))
      (D.fill_mem hda.symm (le_of_not_ge hd)) hbd)

private theorem Ranked.clique_size {V : Type} {G : SimpleGraph V} {k : ℕ}
    (D : Ranked G k) (s : Finset V) (hs : D.fill.IsClique (s : Set V)) : s.card ≤ k + 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image s D.rank h
  have hsub : s.erase v ⊆ D.earlier v := fun u hu =>
    D.fill_mem (hs hv (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu).symm)
      (hmax u (Finset.mem_of_mem_erase hu))
  have hcard := (Finset.card_le_card hsub).trans (D.size v)
  rw [Finset.card_erase_of_mem hv] at hcard
  omega

open scoped Classical in
private theorem Ranked.ofOrder {V : Type} [Fintype V] {G H : SimpleGraph V} {k : ℕ}
    (hst : G ≤ H) (rank : V → ℕ) (hinj : Function.Injective rank)
    (hcl : ∀ u v w, H.Adj u v → H.Adj u w → rank v < rank u → rank w < rank u →
      v ≠ w → H.Adj v w)
    (hsize : ∀ u, (Finset.univ.filter fun v => H.Adj u v ∧ rank v < rank u).card ≤ k) :
    Nonempty (Ranked G k) := by
  classical
  let B (u : V) := Finset.univ.filter fun v => H.Adj u v ∧ rank v < rank u
  have bm (u v : V) : v ∈ B u ↔ H.Adj u v ∧ rank v < rank u := by simp [B]
  refine ⟨⟨rank, B, hsize, ?_, ?_⟩⟩
  · intro u v huv
    have hh := hst huv
    rcases lt_or_gt_of_ne (fun he => huv.ne (hinj he)) with hr | hr
    · exact Or.inr ((bm v u).mpr ⟨hh.symm, hr⟩)
    · exact Or.inl ((bm u v).mpr ⟨hh, hr⟩)
  · intro u
    rcases (B u).eq_empty_or_nonempty with h | h
    · exact Or.inl h
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (B u) rank h
    refine Or.inr ⟨p, ((bm u p).mp hp).2, fun v hv => ?_⟩
    by_cases he : v = p
    · exact .inl he
    apply Or.inr
    obtain ⟨hvA, hvR⟩ := (bm u v).mp hv
    obtain ⟨hpA, hpR⟩ := (bm u p).mp hp
    exact (bm p v).mpr ⟨hcl u p v hpA hvA hpR hvR (Ne.symm he),
      lt_of_le_of_ne (hmax v hv) (fun he' => he (hinj he'))⟩

private theorem ranked_iff_width {n k : ℕ} {G : SimpleGraph (Fin n)} :
    Nonempty (Ranked G k) ↔ TreewidthAtMost G k := by
  constructor
  · rintro ⟨D⟩
    apply treewidthAtMost_of_rankedBags D.rank D.earlier D.size D.covers
    intro u
    rcases D.parent u with he | ⟨p, hr, hs⟩
    · exact .inl he
    exact .inr ⟨p, hr, fun v hv => Finset.mem_insert.mpr (hs v hv)⟩
  · intro h
    obtain ⟨r, B, _, hw, he, hp⟩ := h.rankedBags
    refine ⟨⟨r, B, hw, he, fun u => ?_⟩⟩
    rcases hp u with he | ⟨p, hr, hs⟩
    · exact .inl he
    exact .inr ⟨p, hr, fun v hv => Finset.mem_insert.mp (hs hv)⟩

private def multiplicity (n : ℕ) := n * n + 1

private def copies (n k : ℕ) := 2 * multiplicity n * k

private abbrev Left (n k : ℕ) := Fin n × Fin (copies n k)

private abbrev Right (n : ℕ) :=
  ((Fin n × Fin n) × Fin (multiplicity n)) ⊕ (Fin n × Fin n)

private def rightCount (n : ℕ) := n * n * multiplicity n + n * n

private def bagBound (n k : ℕ) := rightCount n + copies n k + (n * n) * (k * k)

-- For each ordered pair there is one additional right vertex. For a nondiagonal nonedge,
-- that vertex meets every left group.
private def cross {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : Right n → Prop
  | .inl (p, _) => i = p.1 ∨ i = p.2
  | .inr p => i = p.1 ∨ i = p.2 ∨ ¬ (p.1 = p.2 ∨ G.Adj p.1 p.2)

private def twoCliques {L R : Type} (E : L → R → Prop) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl x, .inl y => x ≠ y
    | .inr x, .inr y => x ≠ y
    | .inl x, .inr y | .inr y, .inl x => E x y
  symm := ⟨by rintro (a | a) (b | b) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (a | a) h <;> exact h rfl⟩

private def auxiliary {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    SimpleGraph (Left n k ⊕ Right n) :=
  twoCliques fun x => cross G x.1

private theorem card_right (n : ℕ) : Fintype.card (Right n) = rightCount n := by
  simp [Right, rightCount]

open scoped Classical in
private noncomputable def goodPairs {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  (S ×ˢ S).filter fun p => p.1 = p.2 ∨ G.Adj p.1 p.2

private theorem goodPairs_le {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (goodPairs G S).card ≤ S.card * S.card := by
  classical
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_product ..)

private theorem goodPairs_eq {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (goodPairs G S).card = S.card * S.card ↔ G.IsClique (S : Set (Fin n)) := by
  classical
  constructor
  · intro h u hu v hv huv
    have he : goodPairs G S = S ×ˢ S := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      exact (Finset.card_product S S).le.trans h.ge
    have hm : (u, v) ∈ goodPairs G S := he.symm ▸ Finset.mem_product.mpr ⟨hu, hv⟩
    exact (Finset.mem_filter.mp hm).2.resolve_left huv
  · intro h
    have he : goodPairs G S = S ×ˢ S := by
      ext ⟨u, v⟩
      simp only [goodPairs, Finset.mem_filter, Finset.mem_product]
      exact and_iff_left_of_imp fun huv => or_iff_not_imp_left.mpr (h huv.1 huv.2)
    simp [he]

open scoped Classical in
private noncomputable def unseen {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Finset (Right n) :=
  ((S ×ˢ S) ×ˢ Finset.univ).disjSum (goodPairs G S)

private theorem mem_unseen {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hS : Sᶜ.Nonempty) (j : Right n) :
    j ∈ unseen G S ↔ ∀ i, i ∉ S → ¬ cross G i j := by
  classical
  have hxy (x y : Fin n) :
      (x ∈ S ∧ y ∈ S) ↔ ∀ i, i ∉ S → ¬ (i = x ∨ i = y) := by
    constructor
    · rintro ⟨hx, hy⟩ i hi (rfl | rfl)
      · exact hi hx
      · exact hi hy
    · intro h
      exact ⟨Classical.byContradiction fun hx => h x hx (.inl rfl),
        Classical.byContradiction fun hy => h y hy (.inr rfl)⟩
  rcases j with ⟨⟨x,y⟩, a⟩ | ⟨x,y⟩
  · simpa [unseen, cross] using hxy x y
  · obtain ⟨i₀, hi₀⟩ := hS
    simp only [unseen, Finset.inr_mem_disjSum, goodPairs, Finset.mem_filter,
      Finset.mem_product, cross]
    constructor
    · rintro ⟨h, hg⟩ i hi (hx | hy | hn)
      · exact (hxy x y).mp h i hi (.inl hx)
      · exact (hxy x y).mp h i hi (.inr hy)
      · exact hn hg
    · intro h
      exact ⟨(hxy x y).mpr fun i hi he => h i hi (he.elim Or.inl (Or.inr ∘ Or.inl)),
        Classical.byContradiction fun hn => h i₀ (Finset.mem_compl.mp hi₀) (.inr (.inr hn))⟩

private theorem card_unseen {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (unseen G S).card = S.card * S.card * multiplicity n + (goodPairs G S).card := by
  simp [unseen]

-- The difference from the maximum is a multiple of the square of the distance from k.
private theorem peak_bound {n k s g : ℕ} (hk : k ≤ n) (he : s = k → g = k * k) :
    (s + 1) * copies n k + rightCount n ≤
      bagBound n k + (s * s * multiplicity n + g) := by
  by_cases hsk : s = k
  · subst s
    rw [he rfl]
    unfold bagBound copies multiplicity
    exact le_of_eq (by ring)
  have hsq : 1 ≤ (s : ℤ) * s + (k : ℤ) * k - 2 * s * k := by
    rcases lt_or_gt_of_ne hsk with h | h
    · have hh : (1 : ℤ) ≤ (k : ℤ) - s := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show (0 : ℤ) ≤ (k : ℤ) - s by omega)]
    · have hh : (1 : ℤ) ≤ (s : ℤ) - k := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show (0 : ℤ) ≤ (s : ℤ) - k by omega)]
  have hm : (0 : ℤ) ≤ multiplicity n := by positivity
  have hx := mul_nonneg hm (sub_nonneg.mpr hsq)
  have hkn : (k : ℤ) * k ≤ (n : ℤ) * n := by exact_mod_cast Nat.mul_le_mul hk hk
  have hg' : (0 : ℤ) ≤ g := by positivity
  zify
  unfold bagBound copies multiplicity at *
  push_cast at *
  nlinarith only [hx, hkn, hg']

private theorem orderedEquiv {n : ℕ} (f : Fin n → ℕ) :
    ∃ e : Fin n ≃ Fin n, ∀ i j, e i ≤ e j → f i ≤ f j := by
  classical
  let key (i : Fin n) := f i * n + i.val
  have mono : ∀ i j, f i < f j → key i < key j := by
    intro i j h
    have hm := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hm
    exact (Nat.add_lt_add_left i.isLt _).trans_le (hm.trans (Nat.le_add_right ..))
  have ki : Function.Injective key := by
    intro i j h
    have he : f i = f j :=
      le_antisymm (le_of_not_gt fun h' => (mono j i h').ne h.symm)
        (le_of_not_gt fun h' => (mono i j h').ne h)
    apply Fin.ext
    simpa [key, he] using h
  let P := Finset.univ.map (⟨key, ki⟩ : Fin n ↪ ℕ)
  have hP : P.card = n := by simp [P]
  let q : Fin n ≃ ↥P := (P.orderIsoOfFin hP).toEquiv
  let m : Fin n → ↥P := fun i => ⟨key i, Finset.mem_map.mpr
    ⟨i, Finset.mem_univ _, rfl⟩⟩
  have mb : Function.Bijective m := by
    refine ⟨fun x y h => ki (congrArg Subtype.val h), ?_⟩
    intro a
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp a.property
    exact ⟨i, Subtype.ext hi⟩
  let e := (Equiv.ofBijective m mb).trans q.symm
  refine ⟨e, fun i j h => le_of_not_gt fun hh => ?_⟩
  have hm : m i ≤ m j := by
    simpa [e, q] using (P.orderIsoOfFin hP).monotone h
  exact (not_lt_of_ge hm) (mono j i hh)

private def suffix {n : ℕ} (e : Fin n ≃ Fin n) (j : Fin n) : Finset (Fin n) :=
  (Finset.Ioi j).map e.symm.toEmbedding

private theorem mem_suffix {n : ℕ} (e : Fin n ≃ Fin n) (j i : Fin n) :
    i ∈ suffix e j ↔ j < e i := by simp [suffix]

private theorem suffix_card {n : ℕ} (e : Fin n ≃ Fin n) (j : Fin n) :
    (suffix e j).card = n - 1 - j.val := by
  simp [suffix, Fin.card_Ioi]

open scoped Classical in
private noncomputable def active {n : ℕ} (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n) (j : Fin n) :
    Finset (Right n) := (unseen G (suffix e j))ᶜ

private theorem mem_active {n : ℕ} (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n)
    (j : Fin n) (v : Right n) :
    v ∈ active G e j ↔ ∃ i, e i ≤ j ∧ cross G i v := by
  classical
  have hN : (suffix e j)ᶜ.Nonempty := ⟨e.symm j, by simp [mem_suffix]⟩
  simp only [active, Finset.mem_compl, mem_unseen G _ hN, mem_suffix]
  push Not
  rfl

open scoped Classical in
private noncomputable def stepBag {n k : ℕ} (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n)
    (j : Fin n) :
    Finset (Left n k ⊕ Right n) :=
  ((insert (e.symm j) (suffix e j)) ×ˢ Finset.univ).disjSum (active G e j)

private theorem mem_step_left {n k : ℕ} {G : SimpleGraph (Fin n)} {e : Fin n ≃ Fin n}
    {j : Fin n} {x : Left n k} :
    Sum.inl x ∈ stepBag (k := k) G e j ↔ j ≤ e x.1 := by
  classical
  simp only [stepBag, Finset.inl_mem_disjSum, Finset.mem_product, Finset.mem_insert, mem_suffix,
    Finset.mem_univ, and_true, Equiv.eq_symm_apply]
  rw [le_iff_eq_or_lt, eq_comm]

private theorem mem_step_right {n k : ℕ} {G : SimpleGraph (Fin n)} {e : Fin n ≃ Fin n}
    {j : Fin n} {x : Right n} :
    Sum.inr x ∈ stepBag (k := k) G e j ↔ ∃ i, e i ≤ j ∧ cross G i x := by
  classical
  simpa [stepBag] using mem_active G e j x

private theorem step_card {n k : ℕ} (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n)
    (j : Fin n) :
    (stepBag (k := k) G e j).card + (unseen G (suffix e j)).card =
      ((suffix e j).card + 1) * copies n k + rightCount n := by
  classical
  have hj : e.symm j ∉ suffix e j := by simp [mem_suffix]
  have hA := Finset.card_compl_add_card (unseen G (suffix e j))
  simp only [stepBag, Finset.card_disjSum, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, Finset.card_insert_of_notMem hj]
  unfold active
  rw [card_right] at hA
  omega

private theorem nested_neighbors {L R : Type} {P : L → R → Prop} {k : ℕ}
    (D : Ranked (twoCliques P) k) (u v : L) :
    (∀ r, D.fill.Adj (.inl u) (.inr r) → D.fill.Adj (.inl v) (.inr r)) ∨
    (∀ r, D.fill.Adj (.inl v) (.inr r) → D.fill.Adj (.inl u) (.inr r)) := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨⟨r, hur, hvr⟩, ⟨s, hvs, hus⟩⟩ := hn
  have huv : u ≠ v := fun he => hvr (he ▸ hur)
  have hrs : r ≠ s := fun he => hus (he ▸ hur)
  have hc := D.fill_chord hur (D.covers _ _ (show (twoCliques P).Adj (.inr r) (.inr s) from hrs))
    hvs.symm (D.covers _ _ (show (twoCliques P).Adj (.inl v) (.inl u) from huv.symm))
    (by simp) (by simp)
  exact hc.elim hus (fun h => hvr h.symm)

private theorem auxiliary_sound {n k : ℕ} {G : SimpleGraph (Fin n)} (hk : 0 < k) (hn : k < n)
    (D : Ranked (auxiliary G k) (bagBound n k - 1)) : ∃ S, G.IsNClique k S := by
  classical
  let N (x : Left n k) := Finset.univ.filter fun r => D.fill.Adj (.inl x) (.inr r)
  have memN (x : Left n k) (r : Right n) :
      r ∈ N x ↔ D.fill.Adj (.inl x) (.inr r) := by simp [N]
  have incl (x y : Left n k) (h : (N x).card ≤ (N y).card) : N x ⊆ N y := by
    rcases nested_neighbors D x y with hxy | hyx
    · exact fun r hr => (memN y r).mpr (hxy r ((memN x r).mp hr))
    · have hh : N y ⊆ N x := fun r hr => (memN x r).mpr (hyx r ((memN y r).mp hr))
      exact (Finset.eq_of_subset_of_card_le hh h).ge
  have hW : 0 < copies n k := by unfold copies multiplicity; positivity
  have pick (i : Fin n) : ∃ a : Fin (copies n k),
      ∀ b : Fin (copies n k), (N (i,a)).card ≤ (N (i,b)).card := by
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ
      (fun a : Fin (copies n k) => (N (i,a)).card)
      ⟨⟨0,hW⟩, Finset.mem_univ _⟩
    exact ⟨a, fun b => ha b (Finset.mem_univ _)⟩
  choose a ha using pick
  obtain ⟨e, he⟩ := orderedEquiv fun i => (N (i,a i)).card
  let j : Fin n := ⟨n - 1 - k, by omega⟩
  let S := suffix e j
  have hs : S.card = k := by rw [suffix_card]; dsimp [j]; omega
  have hb : D.fill.IsClique (stepBag (k := k) G e j : Set (Left n k ⊕ Right n)) := by
    intro u hu v hv huv
    have mix (x : Left n k) (r : Right n)
        (hx : Sum.inl x ∈ stepBag (k := k) G e j)
        (hr : Sum.inr r ∈ stepBag (k := k) G e j) : D.fill.Adj (.inl x) (.inr r) := by
      obtain ⟨i, hi, hadj⟩ := mem_step_right.mp hr
      apply (memN x r).mp
      exact incl _ x ((he _ _ (hi.trans (mem_step_left.mp hx))).trans (ha x.1 x.2))
        ((memN (i, a i) r).mpr (D.covers _ _ hadj))
    rcases u with u | u <;> rcases v with v | v
    · exact D.covers _ _ (fun h => huv (congrArg Sum.inl h))
    · exact mix u v hu hv
    · exact (mix v u hv hu).symm
    · exact D.covers _ _ (fun h => huv (congrArg Sum.inr h))
  have hsize := D.clique_size _ hb
  have hp : 0 < bagBound n k := by unfold bagBound; omega
  have hcard := step_card (k := k) G e j
  change (stepBag (k := k) G e j).card + (unseen G S).card = _ at hcard
  rw [card_unseen, hs] at hcard
  have hG := goodPairs_le G S
  rw [hs] at hG
  have heq : (k + 1) * copies n k + rightCount n =
      bagBound n k + k * k * multiplicity n + k * k := by
    unfold bagBound copies multiplicity
    ring
  have hgood : (goodPairs G S).card = k * k := by
    have : (stepBag (k := k) G e j).card ≤ bagBound n k := by omega
    omega
  refine ⟨S, (goodPairs_eq G S).mp ?_, hs⟩
  simpa only [hs] using hgood

private theorem auxiliary_complete {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hn : k < n) {S : Finset (Fin n)} (hS : G.IsNClique k S) :
    Nonempty (Ranked (auxiliary G k) (bagBound n k - 1)) := by
  classical
  obtain ⟨e, he⟩ := orderedEquiv (fun i : Fin n => if i ∈ S then 1 else 0)
  have same (j : Fin n) (h : (suffix e j).card = k) : suffix e j = S := by
    have eqCard : (suffix e j).card = S.card := h.trans hS.2.symm
    by_cases hsub : S ⊆ suffix e j
    · exact (Finset.eq_of_subset_of_card_le hsub eqCard.le).symm
    · apply Finset.eq_of_subset_of_card_le _ eqCard.ge
      obtain ⟨x, hx, hnx⟩ := Finset.not_subset.mp hsub
      intro y hy
      have hxy : e x ≤ e y := (le_of_not_gt (mt (mem_suffix e j x).mpr hnx)).trans
        (mem_suffix e j y |>.mp hy).le
      by_contra hn
      simpa [hx, hn] using he x y hxy
  let E (x : Left n k) (r : Right n) := ∃ i, e i ≤ e x.1 ∧ cross G i r
  let H := twoCliques E
  have hGH : auxiliary G k ≤ H := by
    rintro (u | u) (v | v) hu
    · exact hu
    · exact ⟨u.1, le_rfl, hu⟩
    · exact ⟨v.1, le_rfl, hu⟩
    · exact hu
  let r := Fintype.equivFin (Right n)
  let l (x : Left n k) := finProdFinEquiv ((e x.1).rev, x.2)
  let d : Left n k ⊕ Right n → ℕ :=
    Sum.elim (fun x => Fintype.card (Right n) + (l x).val) (fun y => (r y).val)
  have lr (x : Left n k) (y : Right n) : d (.inr y) < d (.inl x) :=
    (r y).isLt.trans_le (Nat.le_add_right ..)
  have leftOrder (x y : Left n k) (h : d (.inl y) < d (.inl x)) : e x.1 ≤ e y.1 := by
    by_contra hn
    have hv : (e x.1).rev.val < (e y.1).rev.val := by
      have hh : (e y.1).val < (e x.1).val := lt_of_not_ge hn
      have hx := (e x.1).isLt
      have hy := (e y.1).isLt
      simp only [Fin.val_rev]
      omega
    have hm := Nat.mul_le_mul_left (copies n k) (Nat.succ_le_of_lt hv)
    rw [Nat.mul_succ] at hm
    have hb := x.2.isLt
    change Fintype.card (Right n) + (y.2.val + copies n k * (e y.1).rev.val) <
      Fintype.card (Right n) + (x.2.val + copies n k * (e x.1).rev.val) at h
    omega
  have di : Function.Injective d := by
    rintro (x | x) (y | y) h
    · apply congrArg Sum.inl
      have hh : l x = l y := Fin.ext (Nat.add_left_cancel h)
      have hh' := finProdFinEquiv.injective hh
      exact Prod.ext (e.injective (Fin.rev_injective (congrArg Prod.fst hh')))
        (Prod.mk.inj hh').2
    · exact ((lr x y).ne h.symm).elim
    · exact ((lr y x).ne h).elim
    · exact congrArg Sum.inr (r.injective (Fin.ext h))
  refine Ranked.ofOrder hGH d di ?_ ?_
  · rintro (u | u) (v | v) (w | w) hv hw hdv hdw hne
    all_goals try solve | exact (not_lt_of_ge (lr _ _).le hdv).elim |
      exact (not_lt_of_ge (lr _ _).le hdw).elim
    · exact fun h => hne (congrArg Sum.inl h)
    · obtain ⟨i, hi, h⟩ := hw
      exact ⟨i, hi.trans (leftOrder u v hdv), h⟩
    · obtain ⟨i, hi, h⟩ := hv
      exact ⟨i, hi.trans (leftOrder u w hdw), h⟩
    · exact fun h => hne (congrArg Sum.inr h)
    · exact fun h => hne (congrArg Sum.inr h)
  · intro u
    let B := Finset.univ.filter fun v => H.Adj u v ∧ d v < d u
    have hnu : u ∉ B := by simp [B]
    suffices h : (insert u B).card ≤ bagBound n k by
      rw [Finset.card_insert_of_notMem hnu] at h
      change B.card ≤ bagBound n k - 1
      omega
    cases u with
    | inl x =>
      have hsubset : insert (Sum.inl x) B ⊆ stepBag (k := k) G e (e x.1) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact mem_step_left.mpr le_rfl
        obtain ⟨ha, hd⟩ := (Finset.mem_filter.mp hv).2
        cases v with
        | inl v => exact mem_step_left.mpr (leftOrder x v hd)
        | inr v => exact mem_step_right.mpr ha
      apply (Finset.card_le_card hsubset).trans
      have hc := step_card (k := k) G e (e x.1)
      rw [card_unseen] at hc
      have hp := peak_bound (Nat.le_of_lt hn) (s := (suffix e (e x.1)).card)
        (g := (goodPairs G (suffix e (e x.1))).card) (fun h => by
          rw [same _ h, (goodPairs_eq G S).mpr hS.1, hS.2])
      omega
    | inr y =>
      have hsub : insert (Sum.inr y) B ⊆
          Finset.univ.map (⟨Sum.inr, Sum.inr_injective⟩ : Right n ↪ Left n k ⊕ Right n) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Finset.mem_map.mpr ⟨y, Finset.mem_univ _, rfl⟩
        cases v with
        | inl x =>
          exact ((not_lt_of_ge (lr x y).le) (Finset.mem_filter.mp hv).2.2).elim
        | inr z => exact Finset.mem_map.mpr ⟨z, Finset.mem_univ _, rfl⟩
      refine (Finset.card_le_card hsub).trans ?_
      simp only [Finset.card_map, Finset.card_univ, card_right]
      unfold bagBound
      omega

private theorem Ranked.pull {V U : Type} {G : SimpleGraph V} {H : SimpleGraph U} {k : ℕ}
    (D : Ranked G k) (e : U ≃ V) (he : ∀ u v, H.Adj u v → G.Adj (e u) (e v)) :
    Nonempty (Ranked H k) := by
  classical
  let B (u : U) := (D.earlier (e u)).map e.symm.toEmbedding
  have bm (u v : U) : v ∈ B u ↔ e v ∈ D.earlier (e u) := by
    simp [B]
  refine ⟨⟨D.rank ∘ e, B, fun u => by simpa [B] using D.size (e u), ?_, ?_⟩⟩
  · intro u v h
    simpa only [bm] using D.covers (e u) (e v) (he u v h)
  · intro u
    rcases D.parent (e u) with h | ⟨p, hdp, hB⟩
    · exact Or.inl (by simp [B, h])
    refine Or.inr ⟨e.symm p, by simpa using hdp, fun v hv => ?_⟩
    rcases hB (e v) ((bm u v).mp hv) with heq | hmem
    · exact .inl (e.eq_symm_apply.mpr heq)
    · exact .inr ((bm _ _).mpr (by simpa using hmem))

private theorem width_pull {V U : Type} [Finite V] [Finite U] {G : SimpleGraph V}
    {H : SimpleGraph U} {f : U → V} (hf : Function.Injective f)
    (hadj : ∀ u v, H.Adj u v → G.Adj (f u) (f v)) {k : ℕ} (hG : TreewidthAtMost G k) :
    TreewidthAtMost H k := by
  classical
  let instFintype := Fintype.ofFinite U
  obtain ⟨N, T, β, ⟨ht, hv, he, hconn⟩, hw⟩ := hG
  let B (t : Fin N) := Finset.univ.filter fun u : U => f u ∈ β t
  have bm (t : Fin N) (u : U) : u ∈ B t ↔ f u ∈ β t := by simp [B]
  refine ⟨N, T, B, ⟨ht, ?_, ?_, ?_⟩, ?_⟩
  · intro u
    simpa only [bm] using hv (f u)
  · intro u v huv
    simpa only [bm] using he (f u) (f v) (hadj u v huv)
  · intro u
    have heq : {x | u ∈ B x} = {x | f u ∈ β x} := Set.ext fun x => bm x u
    rw [heq]
    exact hconn (f u)
  · intro t
    have hs : (B t).map ⟨f,hf⟩ ⊆ β t := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
      exact (bm t u).mp hu
    simpa only [Finset.card_map] using (Finset.card_le_card hs).trans (hw t)

private theorem ranked_width {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    Nonempty (Ranked G k) ↔ TreewidthAtMost G k := by
  let instFintype := Fintype.ofFinite V
  let e := Fintype.equivFin V
  let H := G.comap e.symm
  constructor
  · rintro ⟨D⟩
    have hh : Nonempty (Ranked H k) := D.pull e.symm fun _ _ h => h
    exact width_pull e.injective (fun u v h => by simpa [H] using h) (ranked_iff_width.mp hh)
  · intro h
    have hH : TreewidthAtMost H k := width_pull e.symm.injective (fun _ _ h => h) h
    obtain ⟨D⟩ := ranked_iff_width.mpr hH
    exact D.pull e fun u v h => by simpa [H] using h

private abbrev NewVertex (V : Type) (k : ℕ) := V ⊕ ((V × V) × Fin (k + 1))

private def bipartiteAdj {V : Type} (G : SimpleGraph V) (k : ℕ) (v : V) :
    NewVertex V k → Prop
  | .inl u => v = u
  | .inr ((u,w),_) => G.Adj u w ∧ (v = u ∨ v = w)

private def bipartize {V : Type} (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph (V ⊕ NewVertex V k) where
  Adj
    | .inl u, .inr v | .inr v, .inl u => bipartiteAdj G k u v
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) h <;> exact h⟩
  loopless := ⟨by rintro (a | a) h <;> exact h⟩

private theorem bipartize_peb {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    IsPerfectEliminationBipartite (bipartize G k) := by
  classical
  let instFintype := Fintype.ofFinite V
  let e := (Fintype.equivFin V).symm
  let edge (i : Fin (Fintype.card V)) : (V ⊕ NewVertex V k) × (V ⊕ NewVertex V k) :=
    (.inl (e i), .inr (.inl (e i)))
  let es := List.ofFn edge
  refine ⟨?_, es, ?_, ?_⟩
  · let L : Set (V ⊕ NewVertex V k) := Set.range Sum.inl
    apply SimpleGraph.IsBipartiteWith.isBipartite (s := L) (t := Lᶜ)
    refine ⟨disjoint_compl_right, ?_⟩
    rintro (u | u) (v | v) h
    · exact h.elim
    · exact Or.inl ⟨⟨u, rfl⟩, by simp [L]⟩
    · exact Or.inr ⟨by simp [L], ⟨v, rfl⟩⟩
    · exact h.elim
  · intro i hi
    have hil : i < Fintype.card V := by simpa [es] using hi
    let v := e ⟨i,hil⟩
    have he : es[i] = (Sum.inl v, Sum.inr (.inl v)) := by simp [es, edge, v]
    have hleft : Sum.inl v ∉
        FeedbackVertexSetPerfectEliminationBipartite.endpoints (es.take i) := by
      rintro ⟨p, hp, h⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp hp
      have hj' : j < Fintype.card V := (lt_of_lt_of_le hj (min_le_left ..)).trans hil
      have hv : e ⟨i,hil⟩ = e ⟨j,hj'⟩ := by simpa [es, edge, v] using h
      have heq : i = j := congrArg Fin.val (e.injective hv)
      omega
    have hright : Sum.inr (.inl v) ∉
        FeedbackVertexSetPerfectEliminationBipartite.endpoints (es.take i) := by
      rintro ⟨p, hp, h⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp hp
      have hj' : j < Fintype.card V := (lt_of_lt_of_le hj (min_le_left ..)).trans hil
      have hv : e ⟨i,hil⟩ = e ⟨j,hj'⟩ := by simpa [es, edge, v] using h
      have heq : i = j := congrArg Fin.val (e.injective hv)
      omega
    rw [he]
    refine ⟨hleft, hright, rfl, ?_⟩
    rintro u hu (w | w) hw hv hwv
    · change w = v at hwv
      subst w
      exact hv.symm
    · exact hwv.elim
  · have hall (u : V) : Sum.inl u ∈ FeedbackVertexSetPerfectEliminationBipartite.endpoints es :=
      ⟨edge (e.symm u), List.mem_ofFn.mpr ⟨e.symm u, rfl⟩, Or.inl (by simp [edge])⟩
    rintro (u | u) (v | v) hu hv h
    · exact hu (hall u)
    · exact hu (hall u)
    · exact hv (hall v)
    · exact h

private theorem bipartize_complete {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (D : Ranked G k) : Nonempty (Ranked (bipartize G k) k) := by
  classical
  let instFintype := Fintype.ofFinite V
  let old : V ↪ V ⊕ NewVertex V k := ⟨Sum.inl, Sum.inl_injective⟩
  let cap := Finset.univ.sup D.rank + 1
  have high (v : V) : D.rank v < cap :=
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ v))
  let d := Sum.elim D.rank (fun _ : NewVertex V k => cap)
  let B : V ⊕ NewVertex V k → Finset (V ⊕ NewVertex V k)
    | .inl u => (D.earlier u).map old
    | .inr (.inl u) => {old u}
    | .inr (.inr ((u,v),_)) => if G.Adj u v then {old u, old v} else ∅
  refine ⟨⟨d, B, ?_, ?_, ?_⟩⟩
  · rintro (u | u)
    · simpa [B] using D.size u
    rcases u with u | ⟨⟨u,v⟩,i⟩
    · simpa [B] using (show 1 ≤ k by omega)
    · by_cases h : G.Adj u v
      · simp only [B, h, ↓reduceIte]
        exact (Finset.card_insert_le ..).trans (by simpa using hk)
      · simp [B, h]
  · have cover (u : V) (z : NewVertex V k) (h : bipartiteAdj G k u z) :
        old u ∈ B (.inr z) := by
      rcases z with v | ⟨⟨v,w⟩,i⟩
      · simpa [B] using (show u = v from h)
      · obtain ⟨hadj, heq | heq⟩ := h
        · simp [B, hadj, heq]
        · simp [B, hadj, heq]
    rintro (u | u) (v | v) h
    · exact h.elim
    · exact Or.inr (cover u v h)
    · exact Or.inl (cover v u h)
    · exact h.elim
  · rintro (u | u)
    · rcases D.parent u with he | ⟨p, hd, hs⟩
      · exact Or.inl (by simp [B, he])
      refine Or.inr ⟨.inl p, hd, ?_⟩
      intro v hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
      rcases hs x hx with rfl | hx'
      · exact .inl rfl
      · exact .inr (Finset.mem_map.mpr ⟨x, hx', rfl⟩)
    rcases u with u | ⟨⟨u,v⟩,i⟩
    · exact Or.inr ⟨.inl u, high u, by simp [B, old]⟩
    by_cases h : G.Adj u v
    · rcases D.covers u v h with hv | hu
      · exact Or.inr ⟨.inl u, high u, by simp [B, h, old, hv]⟩
      · exact Or.inr ⟨.inl v, high v, by simp [B, h, old, hu]⟩
    · exact Or.inl (by simp [B, h])

-- A missing edge between old vertices would force its common neighbors into a clique
-- in the completion. There are enough common neighbors to exceed the width bound.
private theorem bipartize_sound {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (D : Ranked (bipartize G k) k) : TreewidthAtMost G k := by
  classical
  let old : V → V ⊕ NewVertex V k := Sum.inl
  have edge (u v : V) (huv : G.Adj u v) : D.fill.Adj (old u) (old v) := by
    by_contra h
    let mid : Fin (k + 1) ↪ V ⊕ NewVertex V k :=
      ⟨fun j => .inr (.inr ((u,v),j)), by intro i j hij; simpa using hij⟩
    have ha (i : Fin (k + 1)) : D.fill.Adj (old u) (mid i) :=
      D.covers _ _ ⟨huv, Or.inl rfl⟩
    have hb (i : Fin (k + 1)) : D.fill.Adj (old v) (mid i) :=
      D.covers _ _ ⟨huv, Or.inr rfl⟩
    have hm (i j : Fin (k + 1)) (hij : i ≠ j) : D.fill.Adj (mid i) (mid j) :=
      (D.fill_chord (ha i) (hb i).symm (hb j) (ha j).symm
        (fun he => huv.ne (Sum.inl_injective he)) (fun he => hij (mid.injective he))).resolve_left h
    let S := Finset.univ.map mid
    have hno : old u ∉ S := by simp [S, mid, old, Finset.mem_map]
    have hc : D.fill.IsClique (↑(insert (old u) S) : Set _) := by
      intro a ha' b hb' hab
      rcases Finset.mem_insert.mp ha' with rfl | hi <;>
        rcases Finset.mem_insert.mp hb' with rfl | hj
      · exact (hab rfl).elim
      · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hj
        exact ha j
      · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hi
        exact (ha i).symm
      · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hj
        exact hm i j (fun he => hab (congrArg mid he))
    have hsize := D.clique_size _ hc
    rw [Finset.card_insert_of_notMem hno] at hsize
    simp [S] at hsize
  have h : TreewidthAtMost D.fill k :=
    ranked_width.mp ⟨⟨D.rank, D.earlier, D.size, fun _ _ h => h, D.parent⟩⟩
  exact width_pull Sum.inl_injective edge h

open Cslib.Complexity.Karp
open MetaMathlibExt BitstringEncoding

private def paddedAdj (n : ℕ) (b : List Bool) (u v : ℕ) : Bool :=
  decide (u < n) && decide (v < n) && !(u == v) && adjBits n b u v

private def padded (n : ℕ) (b : List Bool) : SimpleGraph (Fin (n + 1)) where
  Adj u v := paddedAdj n b u.val v.val = true
  symm := ⟨by
    intro u v h
    simp only [paddedAdj, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne] at h ⊢
    exact ⟨⟨⟨h.1.1.2, h.1.1.1⟩, Ne.symm h.1.2⟩, (adjBits_comm n b _ _).trans h.2⟩⟩
  loopless := ⟨fun u => by simp [paddedAdj]⟩

private theorem padded_clique {n k : ℕ} {b : List Bool} (hk : 0 < k) (hn : k ≤ n) :
    (∃ S, (padded n b).IsNClique k S) ↔ ∃ S, (toGraph n b).IsNClique k S := by
  classical
  let e : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  have adj (u v : Fin n) : (padded n b).Adj (e u) (e v) ↔ (toGraph n b).Adj u v := by
    change paddedAdj n b u.val v.val = true ↔ u ≠ v ∧ adjBits n b u.val v.val = true
    simp [paddedAdj, u.isLt, v.isLt, Fin.ext_iff]
  constructor
  · rintro ⟨S, hS, hc⟩
    by_cases h1 : k = 1
    · rw [h1]
      let v : Fin n := ⟨0, by omega⟩
      exact ⟨{v}, by simp, by simp⟩
    have allBounds (u : Fin (n + 1)) (hu : u ∈ S) : u.val < n := by
      have hn' : 1 < S.card := by omega
      have hE : (S.erase u).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hu]
        omega
      obtain ⟨v,hv⟩ := hE
      have he := hS hu (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm
      change paddedAdj n b u.val v.val = true at he
      simp [paddedAdj, Bool.and_eq_true] at he
      tauto
    let T : Finset (Fin n) := Finset.univ.filter fun v => e v ∈ S
    have he : T.map e = S := by
      ext v
      constructor
      · intro hv
        obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
        exact (Finset.mem_filter.mp hu).2
      · intro hv
        exact Finset.mem_map.mpr ⟨⟨v.val, allBounds v hv⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, Fin.ext rfl⟩
    refine ⟨T, ?_, by simpa [← he] using hc⟩
    intro u hu v hv huv
    exact (adj u v).mp (hS ((Finset.mem_filter.mp hu).2) ((Finset.mem_filter.mp hv).2)
      (fun he' => huv (e.injective he')))
  · rintro ⟨S, hS, hc⟩
    refine ⟨S.map e, ?_, by simpa using hc⟩
    intro u hu v hv huv
    obtain ⟨u,hu',rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v,hv',rfl⟩ := Finset.mem_map.mp hv
    exact (adj u v).mpr (hS hu' hv' (fun h => huv (congrArg e h)))

private def leftCount (n k : ℕ) := n * copies n k

private def oldCount (n k : ℕ) := leftCount n k + rightCount n

private def oldIndex (n k : ℕ) : Left n k ⊕ Right n ≃ Fin (oldCount n k) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr
      ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)
      finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

private def original (n k : ℕ) (b : List Bool) : SimpleGraph (Fin (oldCount (n + 1) k)) :=
  (auxiliary (padded n b) k).comap (oldIndex (n + 1) k).symm

private theorem original_width {n k : ℕ} {b : List Bool} (hk : 0 < k) (hn : k ≤ n) :
    TreewidthAtMost (original n k b) (bagBound (n + 1) k - 1) ↔
      ∃ S, (toGraph n b).IsNClique k S := by
  rw [← padded_clique hk hn, ← ranked_iff_width]
  constructor
  · rintro ⟨D⟩
    obtain ⟨D'⟩ := D.pull (oldIndex (n + 1) k) (fun u v h => by simpa [original] using h)
    exact auxiliary_sound hk (by omega) D'
  · rintro ⟨S,hS⟩
    obtain ⟨D⟩ := auxiliary_complete (by omega) hS
    exact D.pull (oldIndex (n + 1) k).symm (fun _ _ h => h)

private def addCount (m k : ℕ) := m + m * m * (k + 1)

private def vertexIndex (m k : ℕ) : Fin m ⊕ NewVertex (Fin m) k ≃ Fin (m + addCount m k) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv

private def crossBit (n : ℕ) (b : List Bool) (u r : ℕ) : Bool :=
  let m := n + 1
  let h := m * m * multiplicity m
  if r < h then
    let p := r / multiplicity m
    (u == p / m) || (u == p % m)
  else
    let p := r - h
    let v := p / m
    let w := p % m
    (u == v) || (u == w) || !((v == w) || paddedAdj n b v w)

private def originalBit (n k : ℕ) (b : List Bool) (u v : ℕ) : Bool :=
  let L := leftCount (n + 1) k
  let W := copies (n + 1) k
  if u < L then
    if v < L then !(u == v) else crossBit n b (u / W) (v - L)
  else if v < L then crossBit n b (v / W) (u - L) else !(u == v)

private def incidenceBit (n k : ℕ) (b : List Bool) (u r : ℕ) : Bool :=
  let m := oldCount (n + 1) k
  let w := bagBound (n + 1) k - 1
  if r < m then u == r
  else
    let p := (r - m) / (w + 1)
    let a := p / m
    let c := p % m
    originalBit n k b a c && ((u == a) || (u == c))

private def edgeList (n k : ℕ) (b : List Bool) : List (ℕ × ℕ) :=
  let m := oldCount (n + 1) k
  let w := bagBound (n + 1) k - 1
  (List.range m).flatMap fun u =>
    (List.range (addCount m w)).flatMap fun v =>
      if incidenceBit n k b u v then [(u, m + v)] else []

private def instanceOf (n k : ℕ) (b : List Bool) : TreewidthInstance :=
  let m := oldCount (n + 1) k
  let w := bagBound (n + 1) k - 1
  (m + addCount m w, edgeList n k b, w)

private theorem mem_edgeList {n k : ℕ} {b : List Bool} {u v : ℕ} :
    (u,v) ∈ edgeList n k b ↔
      u < oldCount (n + 1) k ∧ oldCount (n + 1) k ≤ v ∧
        v < (instanceOf n k b).1 ∧ incidenceBit n k b u (v - oldCount (n + 1) k) = true := by
  unfold edgeList
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, r, hr, ht⟩
    split at ht
    next h =>
      simp only [List.mem_singleton, Prod.mk.injEq] at ht
      obtain ⟨rfl,rfl⟩ := ht
      refine ⟨ha, by omega, ?_, by simpa using h⟩
      simp only [instanceOf]
      omega
    next _ => simp at ht
  · rintro ⟨hu,hvl,hvu,h⟩
    refine ⟨u, hu, v - oldCount (n + 1) k, ?_, ?_⟩
    · simp only [instanceOf] at hvu
      omega
    · simp [h, Nat.add_sub_of_le hvl]

private theorem instance_wellFormed (n k : ℕ) (b : List Bool) :
    WellFormed (instanceOf n k b) := by
  let m := oldCount (n + 1) k
  let w := bagBound (n + 1) k - 1
  change (edgeList n k b).Nodup ∧ _
  constructor
  · have hL : edgeList n k b =
        (((List.range m).product (List.range (addCount m w))).filter
          (fun e => incidenceBit n k b e.1 e.2)).map (fun e => (e.1, m + e.2)) := by
      simp only [edgeList, m, w, List.product, List.filter_flatMap, List.filter_map,
        List.map_flatMap]
      apply List.flatMap_congr
      intro u hu
      induction List.range (addCount (oldCount (n + 1) k) (bagBound (n + 1) k - 1)) with
      | nil => simp
      | cons v vs ih => by_cases h : incidenceBit n k b u v <;> simp [h, ih]
    rw [hL]
    exact ((List.Nodup.product List.nodup_range List.nodup_range).filter _).map
      (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Nat.add_left_cancel (Prod.mk.inj h).2))
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hvl,hvu,_⟩ := mem_edgeList.mp h
    refine ⟨?_, hvu, by omega, fun h' => ?_⟩
    · simp only [instanceOf]
      omega
    · exact (not_lt_of_ge hvl) (mem_edgeList.mp h').1

private theorem div_index {a b : ℕ} (u : Fin a) (v : Fin b) :
    (finProdFinEquiv (u, v)).val / b = u.val := by
  change (v.val + b * u.val) / b = u.val
  rw [Nat.add_comm, Nat.mul_add_div (Nat.zero_lt_of_lt v.isLt),
    Nat.div_eq_of_lt v.isLt, Nat.add_zero]

private theorem mod_index {a b : ℕ} (u : Fin a) (v : Fin b) :
    (finProdFinEquiv (u, v)).val % b = v.val := by
  change (v.val + b * u.val) % b = v.val
  rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]

private def rightIndex (n : ℕ) : Right n ≃ Fin (rightCount n) :=
  (Equiv.sumCongr ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)
    finProdFinEquiv).trans finSumFinEquiv

private theorem crossBit_correct {n : ℕ} {b : List Bool} (u : Fin (n + 1)) (r : Right (n + 1)) :
    crossBit n b u.val (rightIndex (n + 1) r).val = true ↔ cross (padded n b) u r := by
  rcases r with ⟨⟨a,c⟩,i⟩ | ⟨a,c⟩
  · let p : Fin ((n + 1) * (n + 1)) := finProdFinEquiv (a,c)
    let q : Fin ((n + 1) * (n + 1) * multiplicity (n + 1)) := finProdFinEquiv (p,i)
    change crossBit n b u.val q.val = true ↔ _
    unfold crossBit
    dsimp only
    rw [ite_eq_left q.isLt]
    have hq : q.val / multiplicity (n + 1) = p.val := div_index p i
    have hp₁ : p.val / (n + 1) = a.val := div_index a c
    have hp₂ : p.val % (n + 1) = c.val := mod_index a c
    simp [hq, hp₁, hp₂, cross, Fin.ext_iff]
  · let p : Fin ((n + 1) * (n + 1)) := finProdFinEquiv (a,c)
    let h := (n + 1) * (n + 1) * multiplicity (n + 1)
    change crossBit n b u.val (h + p.val) = true ↔ _
    unfold crossBit
    dsimp only
    have hp₁ : p.val / (n + 1) = a.val := div_index a c
    have hp₂ : p.val % (n + 1) = c.val := mod_index a c
    rw [ite_eq_right (not_lt_of_ge (Nat.le_add_right h p.val)), Nat.add_sub_cancel_left, hp₁, hp₂]
    simp [cross, padded, Fin.ext_iff, or_assoc]

private theorem originalBit_correct {n k : ℕ} {b : List Bool} (u v : Fin (oldCount (n + 1) k)) :
    originalBit n k b u.val v.val = true ↔ (original n k b).Adj u v := by
  let e := oldIndex (n + 1) k
  obtain ⟨u,rfl⟩ := e.surjective u
  obtain ⟨v,rfl⟩ := e.surjective v
  change originalBit n k b (e u).val (e v).val = true ↔
    (auxiliary (padded n b) k).Adj (e.symm (e u)) (e.symm (e v))
  simp only [Equiv.symm_apply_apply]
  let L := leftCount (n + 1) k
  have ri (u : Right (n + 1)) : (e (.inr u)).val = L + (rightIndex (n + 1) u).val := rfl
  have ltL (u : Left (n + 1) k) : (e (.inl u)).val < L := (finProdFinEquiv u).isLt
  have geL (v : Right (n + 1)) : ¬ (e (.inr v)).val < L :=
    not_lt_of_ge (ri v ▸ Nat.le_add_right L _)
  have divL (u : Left (n + 1) k) : (e (.inl u)).val / copies (n + 1) k = u.1.val :=
    div_index u.1 u.2
  have subL (v : Right (n + 1)) : (e (.inr v)).val - L = (rightIndex (n + 1) v).val := by
    rw [ri, Nat.add_sub_cancel_left]
  rcases u with u | u <;> rcases v with v | v
  · unfold originalBit
    dsimp only
    rw [ite_eq_left (ltL u), ite_eq_left (ltL v), Bool.not_eq_true', beq_eq_false_iff_ne]
    exact not_congr ⟨fun h => Sum.inl_injective (e.injective (Fin.ext h)),
      fun h => congrArg (fun x => (e (.inl x)).val) h⟩
  · unfold originalBit
    dsimp only
    rw [ite_eq_left (ltL u), ite_eq_right (geL v), divL, subL]
    exact crossBit_correct u.1 v
  · unfold originalBit
    dsimp only
    rw [ite_eq_right (geL u), ite_eq_left (ltL v), divL, subL]
    exact crossBit_correct v.1 u
  · unfold originalBit
    dsimp only
    rw [ite_eq_right (geL u), ite_eq_right (geL v), Bool.not_eq_true', beq_eq_false_iff_ne]
    exact not_congr ⟨fun h => Sum.inr_injective (e.injective (Fin.ext h)),
      fun h => congrArg (fun x => (e (.inr x)).val) h⟩

private theorem incidenceBit_correct {n k : ℕ} {b : List Bool}
    (u : Fin (oldCount (n + 1) k))
    (v : NewVertex (Fin (oldCount (n + 1) k)) (bagBound (n + 1) k - 1)) :
    incidenceBit n k b u.val ((vertexIndex (oldCount (n + 1) k) (bagBound (n + 1) k - 1)
      (.inr v)).val - oldCount (n + 1) k) = true ↔
      bipartiteAdj (original n k b) (bagBound (n + 1) k - 1) u v := by
  let m := oldCount (n + 1) k
  let w := bagBound (n + 1) k - 1
  rcases v with z | ⟨⟨a,c⟩,i⟩
  · change incidenceBit n k b u.val (m + z.val - m) = true ↔ u = z
    simp [incidenceBit, z.isLt, Fin.ext_iff]
  · let p : Fin (m*m) := finProdFinEquiv (a,c)
    let q : Fin (m*m*(w + 1)) := finProdFinEquiv (p,i)
    change incidenceBit n k b u.val (m + (m + q.val) - m) = true ↔ _
    have h₁ : q.val / (w + 1) = p.val := div_index p i
    have h₂ : p.val / m = a.val := div_index a c
    have h₃ : p.val % m = c.val := mod_index a c
    unfold incidenceBit
    dsimp only
    rw [Nat.add_sub_cancel_left, ite_eq_right (not_lt_of_ge (Nat.le_add_right m q.val)),
      Nat.add_sub_cancel_left, h₁, h₂, h₃, Bool.and_eq_true, originalBit_correct]
    simp [bipartiteAdj, Fin.ext_iff]

private theorem graph_instanceOf {n k : ℕ} {b : List Bool} :
    ∃ e : Fin (instanceOf n k b).1 ≃
        Fin (oldCount (n + 1) k) ⊕ NewVertex (Fin (oldCount (n + 1) k)) (bagBound (n + 1) k - 1),
      ∀ u v, (Graph (instanceOf n k b)).Adj u v ↔
        (bipartize (original n k b) (bagBound (n + 1) k - 1)).Adj (e u) (e v) := by
  let m := oldCount (n + 1) k
  let w := bagBound (n + 1) k - 1
  let f : Fin m ⊕ NewVertex (Fin m) w ≃ Fin (instanceOf n k b).1 := vertexIndex m w
  refine ⟨f.symm, fun u v => ?_⟩
  obtain ⟨a,rfl⟩ := f.surjective u
  obtain ⟨c,rfl⟩ := f.surjective v
  rw [f.symm_apply_apply, f.symm_apply_apply]
  have ltL (a : Fin m) : (f (.inl a)).val < oldCount (n + 1) k := a.isLt
  have geL (a : NewVertex (Fin m) w) : oldCount (n + 1) k ≤ (f (.inr a)).val := by
    rcases a with z | ⟨p, i⟩
    · exact Nat.le_add_right m z.val
    · exact Nat.le_add_right m (m + (finProdFinEquiv (finProdFinEquiv p, i)).val)
  have g (x y : Fin (instanceOf n k b).1) :
      (Graph (instanceOf n k b)).Adj x y ↔ x ≠ y ∧
        ((x.val,y.val) ∈ edgeList n k b ∨ (y.val,x.val) ∈ edgeList n k b) := Iff.rfl
  rcases a with a | a <;> rcases c with c | c
  · simp [g, mem_edgeList, not_le_of_gt (ltL a), not_le_of_gt (ltL c), bipartize]
  · have hne : f (.inl a) ≠ f (.inr c) := fun h => by simpa using f.injective h
    simp only [g, true_and, mem_edgeList, ltL, geL,
      not_lt_of_ge (geL c), false_and, or_false, Fin.isLt]
    exact (and_iff_right hne).trans (incidenceBit_correct (b := b) a c)
  · have hne : f (.inr a) ≠ f (.inl c) := fun h => by simpa using f.injective h
    simp only [g, true_and, mem_edgeList, ltL, geL,
      not_lt_of_ge (geL a), false_and, false_or, Fin.isLt]
    exact (and_iff_right hne).trans (incidenceBit_correct (b := b) c a)
  · simp [g, mem_edgeList, not_lt_of_ge (geL a), not_lt_of_ge (geL c), bipartize]

private theorem peb_pull {V U : Type} {G : SimpleGraph V} {H : SimpleGraph U}
    (e : U ≃ V) (ha : ∀ u v, H.Adj u v ↔ G.Adj (e u) (e v))
    (h : IsPerfectEliminationBipartite G) : IsPerfectEliminationBipartite H := by
  classical
  obtain ⟨⟨color⟩, l, hstep, hend⟩ := h
  let f (p : V × V) := (e.symm p.1, e.symm p.2)
  have memEnd (l : List (V × V)) (u : U) :
      u ∈ FeedbackVertexSetPerfectEliminationBipartite.endpoints (l.map f) ↔
      e u ∈ FeedbackVertexSetPerfectEliminationBipartite.endpoints l := by
    simp only [FeedbackVertexSetPerfectEliminationBipartite.endpoints, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p,hp,he⟩
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact ⟨q,hq,he.imp (fun h => by simp [f, h]) (fun h => by simp [f, h])⟩
    · rintro ⟨p,hp,he⟩
      exact ⟨f p,List.mem_map_of_mem hp, he.imp e.eq_symm_apply.mpr e.eq_symm_apply.mpr⟩
  refine ⟨⟨SimpleGraph.Coloring.mk (color ∘ e) (fun huv => color.valid ((ha _ _).mp huv))⟩,
    l.map f, ?_, ?_⟩
  · intro i hi
    have hi' : i < l.length := by simpa using hi
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hstep i hi'
    simp only [List.getElem_map, ← List.map_take, f]
    refine ⟨?_, ?_, (ha _ _).mpr (by simpa using h₃), ?_⟩
    · change ¬ e.symm l[i].1 ∈
        FeedbackVertexSetPerfectEliminationBipartite.endpoints ((l.take i).map f)
      rw [memEnd, Equiv.apply_symm_apply]
      exact h₁
    · change ¬ e.symm l[i].2 ∈
        FeedbackVertexSetPerfectEliminationBipartite.endpoints ((l.take i).map f)
      rw [memEnd, Equiv.apply_symm_apply]
      exact h₂
    · intro u hu v hv hu' hv'
      apply (ha _ _).mpr
      refine h₄ (e u) (fun hm => hu ((memEnd _ _).mpr hm)) (e v)
        (fun hm => hv ((memEnd _ _).mpr hm)) ?_ ?_
      · simpa using (ha _ _).mp hu'
      · simpa using (ha _ _).mp hv'
  · exact fun u v hu hv huv =>
      hend (e u) (e v) (fun hm => hu ((memEnd _ _).mpr hm))
        (fun hm => hv ((memEnd _ _).mpr hm)) ((ha _ _).mp huv)

private theorem instance_correct {n k : ℕ} {b : List Bool} (hk : 0 < k) (hn : k ≤ n) :
    treewidthPerfectEliminationBipartiteDec (bitEncode (instanceOf n k b)) = true ↔
      ∃ S, (toGraph n b).IsNClique k S := by
  classical
  let w := bagBound (n + 1) k - 1
  have hw : 2 ≤ w := by
    have hp : 1 ≤ (n + 1)*(n + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hq : 2 ≤ multiplicity (n + 1) := by unfold multiplicity; omega
    have hr := Nat.mul_le_mul hp hq
    unfold w bagBound rightCount
    omega
  obtain ⟨e, he⟩ := graph_instanceOf (n := n) (k := k) (b := b)
  have hpeb := peb_pull e he (bipartize_peb (original n k b) w)
  simp only [treewidthPerfectEliminationBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq,
    PerfectEliminationBipartiteWellFormed, instance_wellFormed, hpeb, true_and]
  change TreewidthAtMost (Graph (instanceOf n k b)) w ↔ _
  rw [← original_width hk hn]
  constructor
  · intro h
    have hB := width_pull e.symm.injective (fun u v h' => (he _ _).mpr (by simpa using h')) h
    obtain ⟨D⟩ := ranked_width.mpr hB
    exact bipartize_sound D
  · intro h
    obtain ⟨D⟩ := ranked_width.mpr h
    exact width_pull e.injective (fun u v => (he u v).mp)
      (ranked_width.mp (bipartize_complete hw D))

open Cslib.Complexity.PolynomialEncoding

open StreamScan FrameLoop
open BinaryNatArith
open MetaMathlibExt.ComplexityTheory

private abbrev Word := List Bool

private def unaryHead : Word → Word :=
  scan (fun active b => (active && b, if active && b then [false] else [])) (fun _ => []) true

private def unaryTail : Word → Word :=
  scan (fun active b => (active && b, if active then [] else [b])) (fun _ => []) true

private theorem unaryHead_encode (i : ℕ) (x : Word) :
    unaryHead (List.replicate i true ++ false :: x) = List.replicate i false := by
  have h (s : Word) :
      scan (fun active b => (active && b, if active && b then [false] else []))
        (fun _ => []) false s = [] := by
    induction s with
    | nil => rfl
    | cons b s ih => simpa [scan] using ih
  induction i with
  | zero => simpa [unaryHead, scan] using h x
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, List.replicate_succ]
    change false :: unaryHead (List.replicate i true ++ false :: x) = _
    rw [ih]

private theorem unaryTail_encode (i : ℕ) (x : Word) :
    unaryTail (List.replicate i true ++ false :: x) = x := by
  have h (s : Word) :
      scan (fun active b => (active && b, if active then [] else [b]))
        (fun _ => []) false s = s := by
    induction s with
    | nil => rfl
    | cons b s ih => simp [scan, ih]
  induction i with
  | zero => simpa [unaryTail, scan] using h x
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ih

private theorem polyUnaryHead : IsPolyTime unaryHead := polyScan _ _ _
private theorem polyUnaryTail : IsPolyTime unaryTail := polyScan _ _ _

private def readK (x : Word) := (unaryHead x).length
private def readN (x : Word) := (unaryHead (unaryTail x)).length
private def readBits (x : Word) := unaryTail (unaryTail x)

private theorem countK : PolyCount readK := PolyCount.length polyUnaryHead
private theorem countN : PolyCount readN := PolyCount.length (polyUnaryTail.comp polyUnaryHead)

private theorem rawCount {f : Word → ℕ} (hf : PolyCount f) : PolyRaw f := by
  have hU : IsPolyTime unframeBits := polyBlocks _ _ _
  exact ⟨fun w => bitEncode (f (unframeBits w)), hU.comp hf.binary,
    fun x => by simp only [unframeBits_encode]⟩

private theorem countRange {f : Word → ℕ} (hf : PolyCount f) :
    PolyRaw (fun x => List.range (f x)) := by
  unfold PolyCount at hf
  exact ((PolyRaw.of_bits hf).comp PolyRaw.rangeLength).congr fun x => by simp

section
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawAdd {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a + g a) := (hf.pair hg).comp natAdd_raw

private theorem rawMul {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a * g a) := (hf.pair hg).comp natMul_raw

private theorem rawSub {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a - g a) := (hf.pair hg).comp natSub_raw

private theorem rawDiv {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a / g a) := (hf.pair hg).comp natDiv_raw

private theorem rawMod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a % g a) := (hf.pair hg).comp natMod_raw

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) := (hf.pair hg).comp PolyRaw.natLt

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a == g a) :=
  ((hf.pair hg).comp PolyRaw.natEq).congr fun a => Bool.eq_iff_iff.mpr (by simp)

private theorem rawNot {f : α → Bool} (hf : PolyRaw f) :
    PolyRaw (fun a => !(f a)) := PolyRaw.boolOp (fun a _ => !a) hf (PolyRaw.const false)

private theorem rawAnd {f g : α → Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a && g a) := PolyRaw.boolOp Bool.and hf hg

private theorem rawOr {f g : α → Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a || g a) := PolyRaw.boolOp Bool.or hf hg

private theorem rawIf {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : PolyRaw (fun a => decide (p a))) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => if p a then f a else g a) :=
  (PolyRaw.ite hp hf hg).congr (fun a => by simp)

private theorem rawMin {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => min (f a) (g a)) :=
  (rawIf (rawLt hf hg) hf hg).congr fun a => by
    split_ifs with h
    · exact (min_eq_left h.le).symm
    · exact (min_eq_right (le_of_not_gt h)).symm

private theorem rawMax {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => max (f a) (g a)) :=
  (rawIf (rawLt hf hg) hg hf).congr fun a => by
    split_ifs with h
    · exact (max_eq_right h.le).symm
    · exact (max_eq_left (le_of_not_gt h)).symm

end

private theorem rawPairs : PolyRaw (fun x => pairs (readN x)) := by
  have rr := countRange countN
  let f (x : Word) (i j : ℕ) :=
    let r := readN x - 1 - j
    if i < r then [(i,r)] else []
  have hF : PolyRaw (fun p : (Word × ℕ) × ℕ => f p.1.1 p.1.2 p.2) := by
    have hn : PolyRaw (fun p : (Word × ℕ) × ℕ => readN p.1.1) :=
      (PolyRaw.fst.comp PolyRaw.fst).comp (rawCount countN)
    have hi : PolyRaw (fun p : (Word × ℕ) × ℕ => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
    have hr : PolyRaw (fun p : (Word × ℕ) × ℕ => readN p.1.1 - 1 - p.2) := by
      exact rawSub (rawSub hn (PolyRaw.const 1)) PolyRaw.snd
    exact rawIf (rawLt hi hr) ((hi.pair hr).singleton) PolyRaw.nil
  refine (PolyRaw.listFlatMap (f := fun x i => (List.range (readN x)).flatMap (f x i)) rr
    (PolyRaw.listFlatMap (f := fun p j => f p.1 p.2 j) (PolyRaw.fst.comp rr) hF)).congr ?_
  intro x
  have hrev : (List.range (readN x)).reverse =
      (List.range (readN x)).map (fun j => readN x - 1 - j) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [List.getElem_reverse]
  unfold pairs
  rw [hrev]
  refine List.flatMap_congr fun i _ => ?_
  simp only [List.filter_map, List.map_map, Function.comp_def]
  induction List.range (readN x) with
  | nil => simp
  | cons j js ih => by_cases h : i < readN x - 1 - j <;> simp [f, h, ih]

private abbrev Table := List ((ℕ × ℕ) × Bool)

private theorem rawTable : PolyRaw (fun x => (pairs (readN x)).zip (readBits x)) :=
  (rawPairs.pair (PolyRaw.of_bits (polyUnaryTail.comp polyUnaryTail))).comp PolyRaw.zip

private theorem rawLookup : PolyRaw (fun p : (ℕ × ℕ) × Table => (p.2.lookup p.1).getD false) := by
  let selectRow (p : ℕ × ℕ) (r : (ℕ × ℕ) × Bool) :=
    if (r.1.1 == p.1) && (r.1.2 == p.2) then [r.2] else []
  have hm : PolyRaw (fun q : ((ℕ × ℕ) × Table) × ((ℕ × ℕ) × Bool) =>
      selectRow q.1.1 q.2) := by
    have h₁ : PolyRaw (fun q : ((ℕ × ℕ) × Table) × ((ℕ × ℕ) × Bool) => q.1.1.1) :=
      (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.fst
    have h₂ : PolyRaw (fun q : ((ℕ × ℕ) × Table) × ((ℕ × ℕ) × Bool) => q.1.1.2) :=
      (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.snd
    have h₃ : PolyRaw (fun q : ((ℕ × ℕ) × Table) × ((ℕ × ℕ) × Bool) => q.2.1.1) :=
      (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.fst
    have h₄ : PolyRaw (fun q : ((ℕ × ℕ) × Table) × ((ℕ × ℕ) × Bool) => q.2.1.2) :=
      (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.snd
    exact PolyRaw.ite (rawAnd (rawEq h₃ h₁) (rawEq h₄ h₂))
      ((PolyRaw.snd.comp PolyRaw.snd).singleton) PolyRaw.nil
  refine ((PolyRaw.listFlatMap (f := fun p r => selectRow p.1 r) PolyRaw.snd hm).comp
    (PolyRaw.of_bits (PolyTime.headD false))).congr ?_
  rintro ⟨p,l⟩
  change (l.flatMap (selectRow p)).headD false = (l.lookup p).getD false
  induction l with
  | nil => rfl
  | cons r l ih =>
    obtain ⟨q,b⟩ := r
    by_cases h : p = q
    · subst q
      simp [selectRow]
    · have he : selectRow p (q, b) = [] := by
        have hn : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun hh => h (Prod.ext hh.1 hh.2).symm
        simp [selectRow, hn]
      rw [List.flatMap_cons, he, List.nil_append, List.lookup_cons, beq_false_of_ne h]
      exact ih

private theorem rawAdjacency {α : Type} [BitstringEncoding α] {x : α → Word} {u v : α → ℕ}
    (hx : PolyRaw x) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun a => paddedAdj (readN (x a)) (readBits (x a)) (u a) (v a)) := by
  have hn := hx.comp (rawCount countN)
  have htab := hx.comp rawTable
  have hlo := rawMin hu hv
  have hhi := rawMax hu hv
  have ha := ((hlo.pair hhi).pair htab).comp rawLookup
  exact rawAnd (rawAnd (rawAnd (rawLt hu hn) (rawLt hv hn)) (rawNot (rawEq hu hv))) ha

private theorem rawCross {α : Type} [BitstringEncoding α] {x : α → Word} {u r : α → ℕ}
    (hx : PolyRaw x) (hu : PolyRaw u) (hr : PolyRaw r) :
    PolyRaw (fun a => crossBit (readN (x a)) (readBits (x a)) (u a) (r a)) := by
  have hm := rawAdd (hx.comp (rawCount countN)) (PolyRaw.const 1)
  have hs := rawMul hm hm
  have hd := rawAdd hs (PolyRaw.const 1)
  have hh := rawMul hs hd
  have hp := rawDiv hr hd
  have hv := rawDiv (rawSub hr hh) hm
  have hw := rawMod (rawSub hr hh) hm
  exact rawIf (rawLt hr hh)
    (rawOr (rawEq hu (rawDiv hp hm)) (rawEq hu (rawMod hp hm)))
    (rawOr (rawOr (rawEq hu hv) (rawEq hu hw))
      (rawNot (rawOr (rawEq hv hw) (rawAdjacency hx hv hw))))

private theorem rawOriginal {α : Type} [BitstringEncoding α] {x : α → Word} {u v : α → ℕ}
    (hx : PolyRaw x) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun a => originalBit (readN (x a)) (readK (x a)) (readBits (x a)) (u a) (v a)) := by
  have hn := rawAdd (hx.comp (rawCount countN)) (PolyRaw.const 1)
  have hd := rawAdd (rawMul hn hn) (PolyRaw.const 1)
  have hw := rawMul (rawMul (PolyRaw.const 2) hd) (hx.comp (rawCount countK))
  have hl := rawMul hn hw
  have hne := rawNot (rawEq hu hv)
  exact rawIf (rawLt hu hl)
    (rawIf (rawLt hv hl) hne (rawCross hx (rawDiv hu hw) (rawSub hv hl)))
    (rawIf (rawLt hv hl) (rawCross hx (rawDiv hv hw) (rawSub hu hl)) hne)

private theorem rawIncidence {α : Type} [BitstringEncoding α] {x : α → Word} {u v : α → ℕ}
    (hx : PolyRaw x) (hu : PolyRaw u) (hv : PolyRaw v)
    (hm : PolyRaw (fun a => oldCount (readN (x a) + 1) (readK (x a))))
    (hw : PolyRaw (fun a => bagBound (readN (x a) + 1) (readK (x a)) - 1)) :
    PolyRaw (fun a => incidenceBit (readN (x a)) (readK (x a)) (readBits (x a)) (u a) (v a)) := by
  have hp := rawDiv (rawSub hv hm) (rawAdd hw (PolyRaw.const 1))
  have ha := rawDiv hp hm
  have hc := rawMod hp hm
  exact rawIf (rawLt hv hm) (rawEq hu hv)
    (rawAnd (rawOriginal hx ha hc) (rawOr (rawEq hu ha) (rawEq hu hc)))

private theorem countPred {f : Word → ℕ} (hf : PolyCount f) :
    PolyCount (fun x => f x - 1) := by
  unfold PolyCount at hf ⊢
  refine PolyTime.of_eq (hf.comp polyTail) fun x => ?_
  simp

private def acceptEmpty : TreewidthInstance := (0, [], 0)

private def reduction (x : Word) : Word :=
  if readK x = 0 then bitEncode acceptEmpty
  else if readN x < readK x then []
  else bitEncode (instanceOf (readN x) (readK x) (readBits x))

private theorem polyCounts :
    PolyCount (fun x => oldCount (readN x + 1) (readK x)) ∧
    PolyCount (fun x => bagBound (readN x + 1) (readK x) - 1) := by
  let n := fun x => readN x + 1
  have hn : PolyCount n := countN.add (PolyCount.const 1)
  have hs : PolyCount (fun x => n x * n x) := hn.mul hn
  have hM : PolyCount (fun x => multiplicity (n x)) := hs.add (PolyCount.const 1)
  have hW : PolyCount (fun x => copies (n x) (readK x)) :=
    ((PolyCount.const 2).mul hM).mul countK
  have hR : PolyCount (fun x => rightCount (n x)) := (hs.mul hM).add hs
  have hm : PolyCount (fun x => oldCount (n x) (readK x)) := (hn.mul hW).add hR
  have hB : PolyCount (fun x => bagBound (n x) (readK x)) :=
    (hR.add hW).add (hs.mul (countK.mul countK))
  exact ⟨hm, countPred hB⟩

private theorem polyNewCount :
    PolyCount (fun x => addCount (oldCount (readN x + 1) (readK x))
      (bagBound (readN x + 1) (readK x) - 1)) := by
  obtain ⟨hm, hw⟩ := polyCounts
  exact hm.add ((hm.mul hm).mul (hw.add (PolyCount.const 1)))

private theorem rawEdges : PolyRaw (fun x => edgeList (readN x) (readK x) (readBits x)) := by
  let n := fun x => readN x + 1
  obtain ⟨hm, hw⟩ := polyCounts
  have hr := polyNewCount
  have hc : PolyRaw (fun p : (Word × ℕ) × ℕ =>
      if incidenceBit (readN p.1.1) (readK p.1.1) (readBits p.1.1) p.1.2 p.2 then
        [(p.1.2, oldCount (n p.1.1) (readK p.1.1) + p.2)] else []) := by
    have hx : PolyRaw (fun p : (Word × ℕ) × ℕ => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
    have hu : PolyRaw (fun p : (Word × ℕ) × ℕ => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
    have hv : PolyRaw (fun p : (Word × ℕ) × ℕ => p.2) := PolyRaw.snd
    have hi := rawIncidence hx hu hv (hx.comp (rawCount hm)) (hx.comp (rawCount hw))
    exact PolyRaw.ite hi
      ((hu.pair (rawAdd (hx.comp (rawCount hm)) hv)).singleton) PolyRaw.nil
  let f (x : Word) (u v : ℕ) :=
    if incidenceBit (readN x) (readK x) (readBits x) u v then
      [(u, oldCount (n x) (readK x) + v)] else []
  have hrow := PolyRaw.listFlatMap (α := Word × ℕ) (f := fun p v => f p.1 p.2 v)
    (PolyRaw.fst.comp (countRange hr)) hc
  exact PolyRaw.listFlatMap (f := fun x u =>
    (List.range (addCount (oldCount (n x) (readK x)) (bagBound (n x) (readK x) - 1))).flatMap
      (f x u)) (countRange hm) hrow

private theorem rawInstance :
    PolyRaw (fun x => instanceOf (readN x) (readK x) (readBits x)) := by
  obtain ⟨hm, hw⟩ := polyCounts
  exact (rawCount (hm.add polyNewCount)).pair (rawEdges.pair (rawCount hw))

private theorem polyReduction : IsPolyTime reduction := by
  have enc : IsPolyTime (bitEncode : TreewidthInstance → Word) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  have hOut := rawInstance.isPolyTime.comp enc
  have ht := PolyTime.ite (rawLt (rawCount countN) (rawCount countK)).isPolyTime
    (PolyTime.const ([] : Word)) hOut
  refine PolyTime.of_eq (PolyTime.ite (countK.eq (PolyCount.const 0))
    (PolyTime.const (bitEncode acceptEmpty)) ht) fun x => ?_
  simp only [decide_eq_true_eq, Function.comp_apply, reduction]

private theorem empty_yes :
    treewidthPerfectEliminationBipartiteDec (bitEncode acceptEmpty) = true := by
  classical
  rw [treewidthPerfectEliminationBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨by decide, by simp [acceptEmpty]⟩, ?_⟩, ?_⟩
  · refine ⟨⟨Coloring.mk Fin.elim0 (fun {u} => Fin.elim0 u)⟩, [], ?_, ?_⟩
    · simp
    · exact fun x => Fin.elim0 x
  · apply ranked_iff_width.mp
    exact ⟨⟨Fin.elim0, Fin.elim0, fun u => Fin.elim0 u, fun u => Fin.elim0 u,
      fun u => Fin.elim0 u⟩⟩

private theorem reduction_correct {n k : ℕ} {b : Word} (hlen : b.length = (pairs n).length) :
    cliqueDec (encodeKG k n b) = treewidthPerfectEliminationBipartiteDec
      (reduction (encodeKG k n b)) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hlen]
  simp only [reduction, readK, readN, readBits, encodeKG, unaryHead_encode, unaryTail_encode,
    List.length_replicate]
  by_cases hk : k = 0
  · subst k
    rw [ite_eq_left rfl, empty_yes]
    exact ⟨fun _ => rfl, fun _ => ⟨∅, by simp, by simp⟩⟩
  by_cases hkn : n < k
  · rw [ite_eq_right hk, ite_eq_left hkn]
    change (∃ S, (toGraph n b).IsNClique k S) ↔ false = true
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨S, _, hS⟩
    have hc := S.card_le_univ
    simp [hS] at hc
    omega
  rw [ite_eq_right hk, ite_eq_right hkn]
  exact (instance_correct (Nat.pos_of_ne_zero hk) (le_of_not_gt hkn)).symm

/-- **SAT reduces to TREEWIDTH OF PERFECT ELIMINATION BIPARTITE GRAPHS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Liu (2014). -/
public theorem satDec_polyManyOneRed_treewidthPerfectEliminationBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec treewidthPerfectEliminationBipartiteDec := by
  refine ⟨reduction ∘ reduceClique, isPolyTime_reduceClique.comp polyReduction, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique]
  change cliqueDec (reduceClique x) =
    treewidthPerfectEliminationBipartiteDec (reduction (reduceClique x))
  unfold reduceClique
  split
  · exact reduction_correct (by simp [cliqueBits])
  · exact reduction_correct (by simp [pairs])

end MetaMathlibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartite
