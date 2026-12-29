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
public import CSLibExt.Complexity.NPComplete.BandwidthMemNP
public import CSLibExt.Complexity.NPComplete.TopologicalBandwidthTopologicalBandwidthMemNP
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-!
# SAT reduces to topological bandwidth

The theorem `satDec_polyManyOneRed_topologicalBandwidth` reduces SAT through CLIQUE.
Two cliques of size `K` share a universal neighbor. In a subdivision layout, the paths
from that neighbor occupy all `2 * K` nearby positions. This gives a layout of the
original graph in which the two cliques lie on opposite sides of the neighbor.

The cross edges encode a matrix. A layout orders its rows and columns so that each row
comes after every column it requires. Each source vertex occupies a block of columns.
Just before the next block can finish after `k` blocks, the schedule needs every available
row for all ordered pairs of those `k` vertices. This forces a clique. Conversely, placing
the clique first gives enough rows at every step.

Source: F. S. Makedon, C. H. Papadimitriou, and I. H. Sudborough, "Topological bandwidth",
SIAM Journal on Algebraic and Discrete Methods 6(3) (1985), 418–444 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TopologicalBandwidth

open MetaMathlibExt.Complexity.NPComplete.Bandwidth (BandwidthInstance)

@[expose] public section

end

open Finset

private abbrev Edge := ℕ × ℕ

private structure Ranking (n : ℕ) (f : ℕ → ℕ) : Prop where
  lt : ∀ i < n, f i < n
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j

private theorem Ranking.onto {n f} (h : Ranking n f) (x : ℕ) (hx : x < n) :
    ∃ i < n, f i = x := by
  have eq : (range n).image f = range n := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i hi => mem_range.mpr (h.lt _ (mem_range.mp hi))
    · rw [card_image_of_injOn (fun i hi j hj =>
        h.inj i (mem_range.mp hi) j (mem_range.mp hj))]
  simpa using (show x ∈ (range n).image f by rw [eq]; exact mem_range.mpr hx)

private theorem Ranking.toList {n f} (h : Ranking n f) :
    ∃ l : List ℕ, l.Perm (List.range n) ∧ ∀ i < n, l.idxOf i = f i := by
  let F : Fin n → Fin n := fun i => ⟨f i, h.lt _ i.isLt⟩
  have hi : Function.Injective F := fun i j e =>
    Fin.ext (h.inj _ i.isLt _ j.isLt (congrArg Fin.val e))
  let σ := Equiv.ofBijective F (Finite.injective_iff_bijective.mp hi)
  let l := List.ofFn (Fin.val ∘ σ.symm)
  have perm : l.Perm (List.range n) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr
      (Fin.val_injective.comp σ.symm.injective)) List.nodup_range).mpr
    intro x
    rw [List.mem_ofFn, List.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact (σ.symm i).isLt
    · intro hx
      exact ⟨σ ⟨x, hx⟩, by simp⟩
  refine ⟨l, perm, fun i hi => ?_⟩
  have hj : f i < l.length := by simpa [l] using h.lt _ hi
  have get : l[f i] = i := by
    simp only [l, List.getElem_ofFn]
    change (σ.symm (σ ⟨i, hi⟩)).val = i
    simp
  simpa only [get] using (perm.nodup_iff.mpr List.nodup_range).idxOf_getElem _ hj

-- A path whose endpoints disagree on a predicate has a step across the cut.
private theorem cross_zip {a b : ℕ} {l : List ℕ} {P : ℕ → Prop} (ha : P a) (hb : ¬P b) :
    ∃ e ∈ List.zip (a :: l) (l ++ [b]), P e.1 ∧ ¬P e.2 ∧
      (e.1 = a ∨ e.1 ∈ l) ∧ (e.2 = b ∨ e.2 ∈ l) := by
  induction l generalizing a with
  | nil => exact ⟨(a, b), by simp, ha, hb, .inl rfl, .inl rfl⟩
  | cons v l ih =>
    by_cases hv : P v
    · obtain ⟨e, he, h, h', h₁, h₂⟩ := ih hv
      exact ⟨e, by simp [he], h, h', .inr (List.mem_cons.mpr h₁),
        h₂.imp_right (List.mem_cons_of_mem v)⟩
    · exact ⟨(a, v), by simp, ha, hv, .inl rfl, .inr (by simp)⟩

private def tag (e : Edge) := if e.1 = 0 then e.2 else 0

-- The fresh vertices on each spoke inherit the number of its endpoint.
private theorem label_paths (n : ℕ) (es : List Edge) (s : List ℕ)
    (hl : s.length = es.length) :
    ∃ own : ℕ → ℕ, (∀ i < n, own i = i) ∧
      ∀ e ∈ es, ∀ P : ℕ → Prop, P e.1 → ¬P e.2 →
        ∃ d ∈ subdivideEdges n es s, P d.1 ∧ ¬P d.2 ∧
          (d.1 = e.1 ∨ n ≤ d.1 ∧ d.1 < n + s.sum ∧ own d.1 = tag e) ∧
          (d.2 = e.2 ∨ n ≤ d.2 ∧ d.2 < n + s.sum ∧ own d.2 = tag e) := by
  induction es generalizing n s with
  | nil => exact ⟨id, fun _ _ => rfl, by simp⟩
  | cons e es ih =>
    cases s with
    | nil => simp at hl
    | cons m s =>
      obtain ⟨g, hg, ht⟩ := ih (n + m) s (by simpa using hl)
      let own (i : ℕ) := if n ≤ i ∧ i < n + m then tag e else g i
      refine ⟨own, fun i hi => by simp [own, hi.not_ge, hg i (by omega)], ?_⟩
      intro a h P hp hq
      rw [subdivideEdges, List.sum_cons, ← Nat.add_assoc]
      rcases List.mem_cons.mp h with heq | h
      · subst a
        obtain ⟨d, hd, hx, hy, ha, hb⟩ := cross_zip (l := List.range' n m) hp hq
        have aux (i) (hi : i ∈ List.range' n m) :
            n ≤ i ∧ i < n + m + s.sum ∧ own i = tag e := by
          simp at hi
          exact ⟨by omega, by omega, ite_eq_left (by omega)⟩
        exact ⟨d, List.mem_append_left _ hd, hx, hy, ha.imp_right (aux _), hb.imp_right (aux _)⟩
      · obtain ⟨d, hd, hx, hy, ha, hb⟩ := ht _ h P hp hq
        have aux (i) (hi : n + m ≤ i ∧ i < n + m + s.sum ∧ g i = tag a) :
            n ≤ i ∧ i < n + m + s.sum ∧ own i = tag a :=
          ⟨by omega, hi.2.1, by simp [own, hi.1.not_gt, hi.2.2]⟩
        exact ⟨d, List.mem_append_right _ hd, hx, hy, ha.imp_right (aux _), hb.imp_right (aux _)⟩

private def Fits (n K : ℕ) (es : List Edge) :=
  ∃ f, Ranking n f ∧ f 0 = K ∧ ∀ e ∈ es, Nat.dist (f e.1) (f e.2) ≤ K

set_option maxHeartbeats 1200000 in
-- The arithmetic proof splits on the sides of several vertices at once.
private theorem saturated {K : ℕ} {es : List Edge}
    (hw : ∀ e ∈ es, e.1 < e.2 ∧ e.2 ≤ 2 * K)
    (hs : ∀ i, 0 < i → i ≤ 2 * K → (0, i) ∈ es)
    (h : TopologicalBandwidthFeasible (2 * K + 1, es, K)) : Fits (2 * K + 1) K es := by
  obtain ⟨s, hl, l, perm, bound⟩ := h
  let n := 2 * K + 1
  let p (i : ℕ) := l.idxOf i
  let c := p 0
  have pinj {i j : ℕ} (hi : i < n + s.sum) (he : p i = p j) : i = j :=
    (List.idxOf_inj (perm.mem_iff.mpr (List.mem_range.mpr hi))).mp he
  obtain ⟨own, ho, paths⟩ := label_paths n es s hl
  have step (d) (hd : d ∈ subdivideEdges n es s) :
      p d.1 ≤ p d.2 + K ∧ p d.2 ≤ p d.1 + K := by
    have hdist : Nat.dist (p d.1) (p d.2) ≤ K := bound d hd
    unfold Nat.dist at hdist
    omega
  have spoke (i : ℕ) (hi : i < n) :
      ∃ j < n + s.sum, own j = i ∧ p j ≤ c + K ∧ c ≤ p j + K ∧ (p j < c ↔ p i < c) := by
    by_cases hz : i = 0
    · subst i
      exact ⟨0, by omega, ho _ hi, by dsimp [c]; omega, by dsimp [c]; omega, Iff.rfl⟩
    let P (x : ℕ) := if p i < c then c ≤ p x else p x ≤ c
    have ne : p i ≠ c := fun eq => hz (pinj (by omega) eq)
    have hp : P 0 := by simp [P, c]
    have hq : ¬P i := by unfold P; split <;> omega
    obtain ⟨d, hd, hx, hy, -, hb⟩ := paths (0, i) (hs i (by omega) (by omega)) P hp hq
    have hown : d.2 < n + s.sum ∧ own d.2 = i := by
      rcases hb with he | he
      · change d.2 = i at he
        rw [he]
        exact ⟨by omega, ho _ hi⟩
      · exact ⟨he.2.1, by simpa [tag] using he.2.2⟩
    refine ⟨d.2, hown.1, hown.2, ?_⟩
    have := step d hd
    unfold P at hx hy
    split at hx <;> split at hy <;> omega
  choose! g hg using spoke
  let f (i : ℕ) := p (g i) + K - c
  have rank : Ranking n f := by
    constructor
    · intro i hi
      have := hg i hi
      unfold f n
      omega
    · intro i hi j hj he
      have h₁ := hg i hi
      have h₂ := hg j hj
      unfold f at he
      have eq : g i = g j := pinj h₁.1 (by omega)
      exact h₁.2.1.symm.trans ((congrArg own eq).trans h₂.2.1)
  have full (j : ℕ) (hj : j < n + s.sum) (h₁ : p j ≤ c + K) (h₂ : c ≤ p j + K) :
      f (own j) = p j + K - c ∧ own j < n := by
    obtain ⟨i, hi, he⟩ := rank.onto (p j + K - c) (by unfold n; omega)
    have hgi := hg i hi
    have eq : g i = j := pinj hgi.1 (by unfold f at he; omega)
    rw [← eq, hgi.2.1]
    exact ⟨rfl, hi⟩
  have hzero : f 0 = K := by
    have hz := (full 0 (by omega) (by dsimp [c]; omega) (by dsimp [c]; omega)).1
    rw [ho 0 (by omega)] at hz
    dsimp [c] at hz
    omega
  refine ⟨f, rank, hzero, fun e he => ?_⟩
  obtain ⟨hab, hb⟩ := hw e he
  have ha : e.1 < n := by omega
  have hb' : e.2 < n := by omega
  have fa := rank.lt _ ha
  have fb := rank.lt _ hb'
  have side (i) (hi : i < n) : f i < K ↔ p i < c := by
    have := hg _ hi
    unfold f
    omega
  have sa := side _ ha
  have sb := side _ hb'
  unfold Nat.dist
  by_cases hz : e.1 = 0
  · rw [hz, hzero]; omega
  by_cases same : (p e.1 < c ↔ p e.2 < c)
  · omega
  let P (x : ℕ) := p x < c ↔ p e.1 < c
  obtain ⟨d, hd, hx, hy, hu, hv⟩ := paths e he P Iff.rfl (fun h => same h.symm)
  have := step d hd
  unfold P at hx hy
  have hu' : d.1 < n + s.sum ∧ (own d.1 = e.1 ∨ own d.1 = 0) := by
    rcases hu with eq | ht
    · rw [eq]; exact ⟨by omega, .inl (ho _ ha)⟩
    · exact ⟨ht.2.1, .inr (by simpa [tag, hz] using ht.2.2)⟩
  have hv' : d.2 < n + s.sum ∧ (own d.2 = e.2 ∨ own d.2 = 0) := by
    rcases hv with eq | ht
    · rw [eq]; exact ⟨by omega, .inl (ho _ hb')⟩
    · exact ⟨ht.2.1, .inr (by simpa [tag, hz] using ht.2.2)⟩
  have fu := (full _ hu'.1 (by omega) (by omega)).1
  have fv := (full _ hv'.1 (by omega) (by omega)).1
  have pu : p d.1 ≠ c := by
    intro eq
    have eq' : d.1 = 0 := pinj hu'.1 eq
    rcases hu with h | h <;> omega
  have pv : p d.2 ≠ c := by
    intro eq
    have eq' : d.2 = 0 := pinj hv'.1 eq
    rcases hv with h | h <;> omega
  rcases hu'.2 with h | h <;> rw [h] at fu
  · rcases hv'.2 with h | h <;> rw [h] at fv <;> omega
  · omega

private theorem unsubdivided {n K : ℕ} {es : List Edge}
    (hw : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (h : Fits n K es) :
    TopologicalBandwidthFeasible (n, es, K) := by
  obtain ⟨f, hr, -, hf⟩ := h
  obtain ⟨l, hp, he⟩ := hr.toList
  have same (m) (xs : List Edge) :
      subdivideEdges m xs (List.replicate xs.length 0) = xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [List.replicate_succ, subdivideEdges, ih]
  refine ⟨List.replicate es.length 0, List.length_replicate, l, ?_, ?_⟩
  · simpa [subdivide] using hp
  · change ∀ e ∈ subdivideEdges n es (List.replicate es.length 0), _
    rw [same]
    intro e h
    obtain ⟨h₁, h₂⟩ := hw _ h
    rw [he _ (h₁.trans h₂), he _ h₂]
    exact hf _ h


private def triangular (K : ℕ) (A : (ℕ → ℕ → Bool)) : Prop :=
  ∃ r c, Ranking K r ∧ Ranking K c ∧
    ∀ i < K, ∀ j < K, A i j = true → c j < r i

private def link (K : ℕ) (A : (ℕ → ℕ → Bool)) (x y : ℕ) : Bool :=
  decide (x < y) && (decide (x = 0) || decide (y ≤ K) || decide (K < x) ||
    A (x - 1) (y - (K + 1)))

private def graph (K : ℕ) (A : (ℕ → ℕ → Bool)) : List Edge :=
  (List.range (2 * K + 1) ×ˢ List.range (2 * K + 1)).filter fun e => link K A e.1 e.2

private theorem edge_iff {K A x y} :
    (x, y) ∈ graph K A ↔ x < y ∧ y ≤ 2 * K ∧
      (x = 0 ∨ y ≤ K ∨ K < x ∨ A (x - 1) (y - (K + 1)) = true) := by
  rw [graph, List.mem_filter, List.mem_product]
  simp only [List.mem_range, link,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
  constructor
  · rintro ⟨⟨_, hy⟩, hxy, h⟩
    exact ⟨hxy, by omega, h⟩
  · rintro ⟨hxy, hy, h⟩
    exact ⟨⟨by omega, by omega⟩, hxy, h⟩

private theorem wf {K : ℕ} (hk : 0 < K) (A : (ℕ → ℕ → Bool)) :
    WellFormed (2 * K + 1, graph K A, K) := by
  refine ⟨⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩, hk⟩
  rintro ⟨x, y⟩ h
  obtain ⟨hxy, hy, -⟩ := edge_iff.mp h
  exact ⟨by dsimp; omega, by dsimp; omega, hxy.ne,
    fun h' => hxy.not_gt (edge_iff.mp h').1⟩

set_option maxHeartbeats 800000 in
-- The arithmetic proof splits on the sides of several vertices at once.
private theorem lay_out {K A} (h : triangular K A) : Fits (2 * K + 1) K (graph K A) := by
  obtain ⟨r, c, hr, hc, ht⟩ := h
  let f (i : ℕ) := if i = 0 then K else if i ≤ K then r (i - 1) else K + 1 + c (i - (K + 1))
  have spec (i) (hi : i < 2 * K + 1) :
      (i = 0 ∧ f i = K) ∨ (0 < i ∧ i ≤ K ∧ f i = r (i - 1) ∧ f i < K) ∨
        (K < i ∧ f i = K + 1 + c (i - (K + 1)) ∧ K < f i ∧ f i ≤ 2 * K) := by
    unfold f
    split_ifs with h₁ h₂
    · exact .inl ⟨h₁, rfl⟩
    · exact .inr (.inl ⟨by omega, h₂, rfl, hr.lt _ (by omega)⟩)
    · have := hc.lt (i - (K + 1)) (by omega)
      omega
  refine ⟨f, ⟨fun i hi => by have := spec i hi; omega, ?_⟩, by simp [f], ?_⟩
  · intro i hi j hj he
    rcases spec i hi with h | h | h <;> rcases spec j hj with g | g | g <;> try omega
    · have := hr.inj (i - 1) (by omega) (j - 1) (by omega) (by omega)
      omega
    · have := hc.inj (i - (K + 1)) (by omega) (j - (K + 1)) (by omega) (by omega)
      omega
  · rintro ⟨x, y⟩ he
    obtain ⟨hxy, hy, hm⟩ := edge_iff.mp he
    change Nat.dist (f x) (f y) ≤ K
    unfold Nat.dist
    have sx := spec x (by omega)
    have sy := spec y (by omega)
    by_cases hc : 0 < x ∧ x ≤ K ∧ K < y
    · have hA : A (x - 1) (y - (K + 1)) = true := by
        rcases hm with h | h | h | h <;> first | exact h | omega
      have := ht (x - 1) (by omega) (y - (K + 1)) (by omega) hA
      omega
    · omega

set_option maxHeartbeats 800000 in
-- The arithmetic proof splits on the sides of several vertices at once.
private theorem read_layout {K A} (hk : 0 < K) (h : Fits (2 * K + 1) K (graph K A)) :
    triangular K A := by
  obtain ⟨p, hr, hz, he⟩ := h
  obtain ⟨a, ha, ea⟩ := hr.onto 0 (by omega)
  obtain ⟨b, hb, eb⟩ := hr.onto (2 * K) (by omega)
  have pa : 0 < a := by by_contra! h; rw [show a = 0 by omega] at ea; omega
  have pb : 0 < b := by by_contra! h; rw [show b = 0 by omega] at eb; omega
  have close (x y : ℕ) (hx : 0 < x) (hxx : x ≤ 2 * K) (hy : 0 < y) (hyy : y ≤ 2 * K)
      (hs : x ≤ K ↔ y ≤ K) : p x ≤ p y + K ∧ p y ≤ p x + K := by
    rcases lt_trichotomy x y with hl | rfl | hl
    · have hd : Nat.dist (p x) (p y) ≤ K := he (x, y) (edge_iff.mpr (by omega))
      unfold Nat.dist at hd
      omega
    · omega
    · have hd : Nat.dist (p y) (p x) ≤ K := he (y, x) (edge_iff.mpr (by omega))
      unfold Nat.dist at hd
      omega
  have diff : ¬(a ≤ K ↔ b ≤ K) := by
    intro hs
    have := close a b pa (by omega) pb (by omega) hs
    omega
  let f (x) := if a ≤ K then p x else 2 * K - p x
  have loc (x) (hx : 0 < x) (hxx : x ≤ 2 * K) :
      (x ≤ K → f x < K) ∧ (K < x → K < f x) ∧ f x ≤ 2 * K := by
    have lt := hr.lt x (by omega)
    have ne : p x ≠ K := fun eq =>
      hx.ne' (hr.inj x (by omega) 0 (by omega) (eq.trans hz.symm))
    by_cases hs : a ≤ K ↔ x ≤ K
    · have := close a x pa (by omega) hx hxx hs
      unfold f; split <;> omega
    · have := close b x pb (by omega) hx hxx (by omega)
      unfold f; split <;> omega
  have inj (x y) (hx : x ≤ 2 * K) (hy : y ≤ 2 * K) (eq : f x = f y) : x = y := by
    have := hr.lt x (by omega)
    have := hr.lt y (by omega)
    apply hr.inj _ (by omega) _ (by omega)
    unfold f at eq; split at eq <;> omega
  refine ⟨fun i => f (i + 1), fun j => f (K + 1 + j) - (K + 1), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact fun i hi => (loc (i + 1) (by omega) (by omega)).1 (by omega)
  · intro i hi j hj eq
    exact Nat.succ.inj (inj _ _ (by omega) (by omega) eq)
  · intro j hj
    have := loc (K + 1 + j) (by omega) (by omega)
    omega
  · intro i hi j hj eq
    have := loc (K + 1 + i) (by omega) (by omega)
    have := loc (K + 1 + j) (by omega) (by omega)
    exact Nat.add_left_cancel (inj (K + 1 + i) (K + 1 + j) (by omega) (by omega) (by omega))
  · intro i hi j hj hA
    have hm : (i + 1, K + 1 + j) ∈ graph K A := edge_iff.mpr
      ⟨by omega, by omega, .inr (.inr (.inr (by simpa using hA)))⟩
    have hd : Nat.dist (p (i + 1)) (p (K + 1 + j)) ≤ K := he _ hm
    have := loc (K + 1 + j) (by omega) (by omega)
    unfold Nat.dist at hd
    change f (K + 1 + j) - (K + 1) < f (i + 1)
    unfold f at *
    split_ifs at * <;> omega

private theorem graph_iff {K : ℕ} (hk : 0 < K) (A : (ℕ → ℕ → Bool)) :
    TopologicalBandwidthFeasible (2 * K + 1, graph K A, K) ↔ triangular K A := by
  have hw (e : Edge) (he : e ∈ graph K A) : e.1 < e.2 ∧ e.2 ≤ 2 * K :=
    ⟨(edge_iff.mp he).1, (edge_iff.mp he).2.1⟩
  exact ⟨fun h => read_layout hk (saturated hw
    (fun i hi hi' => edge_iff.mpr ⟨hi, hi', .inl rfl⟩) h),
    fun h => unsubdivided (fun e he => ⟨(hw e he).1, Nat.lt_succ_of_le (hw e he).2⟩)
      (lay_out h)⟩

private def cut (n : ℕ) (f : ℕ → ℕ) (t : ℕ) :=
  (range n).filter fun i => f i < t

private theorem Ranking.count {n f} (hf : Ranking n f) (t) (ht : t ≤ n) :
    (cut n f t).card = t := by
  have he : (cut n f t).image f = range t := by
    ext x
    simp only [mem_image, cut, mem_filter, mem_range]
    constructor
    · rintro ⟨i, ⟨-, hi⟩, rfl⟩
      exact hi
    · intro hx
      obtain ⟨i, hi, rfl⟩ := hf.onto x (hx.trans_le ht)
      exact ⟨i, ⟨hi, hx⟩, rfl⟩
  have hi (i) (h : i ∈ cut n f t) := mem_range.mp (mem_filter.mp h).1
  rw [← card_image_of_injOn (f := f) (fun i h j g => hf.inj i (hi i h) j (hi j g)), he,
    card_range]

-- Give earlier positions to smaller scores, breaking ties by the original index.
private theorem sorted (n : ℕ) (score : ℕ → ℕ) :
    ∃ f, Ranking n f ∧ ∀ i < n, ∀ j < n, score i < score j → f i < f j := by
  let before (i j : ℕ) := score i < score j ∨ (score i = score j ∧ i < j)
  let s (j : ℕ) := (range n).filter fun i => score i < score j ∨ (score i = score j ∧ i < j)
  have lt (i) (hi : i < n) (j) (h : before i j) : (s i).card < (s j).card := by
    unfold before at h
    apply card_lt_card
    constructor
    · intro k hk
      simp only [s, mem_filter, mem_range] at hk ⊢
      omega
    · intro sub
      have hh := sub (show i ∈ s j from mem_filter.mpr ⟨mem_range.mpr hi, h⟩)
      simp [s] at hh
  refine ⟨fun i => (s i).card, ⟨?_, ?_⟩, fun i hi j _ h => lt i hi j (.inl h)⟩
  · intro i hi
    rw [← card_range n]
    apply card_lt_card
    exact ⟨filter_subset _ _, fun sub => by simpa [s] using sub (mem_range.mpr hi)⟩
  · intro i hi j hj eq
    by_contra ne
    rcases show before i j ∨ before j i by unfold before; omega with h | h
    · exact (lt i hi j h).ne eq
    · exact (lt j hj i h).ne eq.symm

open Classical in
private noncomputable def ready (K : ℕ) (A : (ℕ → ℕ → Bool)) (c : ℕ → ℕ) (t : ℕ) :=
  (range K).filter fun i => ∀ j < K, A i j = true → c j < t

private theorem mem_ready {K A c t i} :
    i ∈ ready K A c t ↔ i < K ∧ ∀ j < K, A i j = true → c j < t := by
  simp only [ready, mem_filter, mem_range]

private theorem count_ready {K A r c} (hr : Ranking K r)
    (ht : ∀ i < K, ∀ j < K, A i j = true → c j < r i) (b) (hb : b < K) :
    b < (ready K A c b).card := by
  rw [Nat.lt_iff_add_one_le, ← hr.count (b + 1) hb]
  apply card_le_card
  intro i hi
  simp only [cut, mem_filter, mem_range] at hi
  exact mem_ready.mpr ⟨hi.1, fun j hj h => (ht i hi.1 j hj h).trans_le (by omega)⟩

private theorem schedule {K A c} (hc : Ranking K c)
    (h : ∀ b < K, b < (ready K A c b).card) : triangular K A := by
  classical
  let cost (i : ℕ) := ((range K).filter fun j => A i j = true).sup fun j => c j + 1
  obtain ⟨r, hr, hs⟩ := sorted K cost
  refine ⟨r, c, hr, hc, fun i hi j hj ha => ?_⟩
  have ge : c j + 1 ≤ cost i :=
    le_sup (f := fun v => c v + 1) (mem_filter.mpr ⟨mem_range.mpr hj, ha⟩)
  by_contra! bad
  have sub : ready K A c (r i) ⊆ cut K r (r i) := by
    intro u hu
    obtain ⟨hu, ht⟩ := mem_ready.mp hu
    have le : cost u ≤ r i := by
      apply Finset.sup_le
      intro v hv
      exact ht _ (mem_range.mp (mem_filter.mp hv).1) (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_range.mpr hu, hs u hu i hi (by omega)⟩
  exact (h _ (hr.lt _ hi)).not_ge ((card_le_card sub).trans (hr.count _ (hr.lt _ hi).le).le)

-- Number the cells of a rectangle in row-major order.
private def rect (w : ℕ) (s t : Finset ℕ) :=
  (s ×ˢ t).image fun p => w * p.1 + p.2

private theorem unpack {w y : ℕ} (hy : y < w) (x : ℕ) :
    (w * x + y) / w = x ∧ (w * x + y) % w = y := by
  rw [Nat.mul_add_div (by omega : 0 < w), Nat.div_eq_of_lt hy, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hy, Nat.add_zero]
  exact ⟨rfl, rfl⟩

private theorem rect_card {w : ℕ} {s t : Finset ℕ} (h : ∀ y ∈ t, y < w) :
    (rect w s t).card = s.card * t.card := by
  rw [rect, card_image_of_injOn, card_product]
  rintro ⟨x, y⟩ hp ⟨u, v⟩ hq he
  change w * x + y = w * u + v at he
  have a := unpack (h y (mem_product.mp hp).2) x
  have b := unpack (h v (mem_product.mp hq).2) u
  rw [he] at a
  exact Prod.ext (a.1.symm.trans b.1) (a.2.symm.trans b.2)

private theorem rect_mem {w x y : ℕ} {s t : Finset ℕ} (hx : x ∈ s) (hy : y ∈ t) :
    w * x + y ∈ rect w s t :=
  mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩

-- Each vertex costs q columns. There are F free rows and D potential rows per ordered pair.
-- The last row of each group requires adjacency. Unused rows wait for all vertex columns.
private def matrix (N q F D : ℕ) (A : (ℕ → ℕ → Bool)) (i j : ℕ) : Bool :=
  let x := (i - F) / D / N
  let y := (i - F) / D % N
  if decide (i < F) then false
  else if decide (x < N) && (decide ((i - F) % D + 1 < D) || A x y) then
    decide (j / q = x) || decide (j / q = y)
  else decide (j / q < N)

private def pool (N F D d : ℕ) (s : Finset ℕ) :=
  range F ∪ (rect D (rect N s s) (range d)).image (F + ·)

private theorem pool_card {N F D d : ℕ} {s : Finset ℕ}
    (hs : ∀ x ∈ s, x < N) (hd : d ≤ D) :
    (pool N F D d s).card = F + s.card * s.card * d := by
  have h : Disjoint (range F) ((rect D (rect N s s) (range d)).image (F + ·)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact (mem_range.mp hx).not_ge (Nat.le_add_right _ _)
  rw [pool, card_union_of_disjoint h, card_range, card_image_of_injective _ (add_right_injective F),
    rect_card (fun _ hy => (mem_range.mp hy).trans_le hd), rect_card hs, card_range]

private theorem pair_row {N q F D x y z : ℕ} (hx : x < N) (hy : y < N) (hz : z < D)
    (A : (ℕ → ℕ → Bool)) (j : ℕ) :
    matrix N q F D A (F + (D * (N * x + y) + z)) j =
      if decide (z + 1 < D) || A x y then decide (j / q = x) || decide (j / q = y)
      else decide (j / q < N) := by
  obtain ⟨h₁, h₂⟩ := unpack hy x
  obtain ⟨h₃, h₄⟩ := unpack hz (N * x + y)
  simp [matrix, h₃, h₄, h₁, h₂, hx]

private theorem ready_lower {N q F D d K b : ℕ} {A : (ℕ → ℕ → Bool)} {c : ℕ → ℕ}
    {s : Finset ℕ} (hs : ∀ x ∈ s, x < N) (hd : d ≤ D)
    (hk : F + N * N * D ≤ K)
    (hc : ∀ j < K, j / q ∈ s → c j < b)
    (ha : ∀ x ∈ s, ∀ y ∈ s, d < D ∨ A x y = true) :
    F + s.card * s.card * d ≤ (ready K (matrix N q F D A) c b).card := by
  rw [← pool_card (F := F) hs hd]
  apply card_le_card
  intro i hi
  rcases mem_union.mp hi with hi | hi
  · have h := mem_range.mp hi
    exact mem_ready.mpr ⟨by omega, fun j _ h' => by simp [matrix, h] at h'⟩
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hi
  obtain ⟨⟨u, z⟩, hu, rfl⟩ := mem_image.mp hr
  obtain ⟨hu, hz⟩ := mem_product.mp hu
  obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.mp hu
  obtain ⟨hx, hy⟩ := mem_product.mp hp
  have hz' : z < d := mem_range.mp hz
  have hx' : x < N := hs x hx
  have hy' : y < N := hs y hy
  have hu' : N * x + y < N * N := by
    have h := Nat.mul_le_mul_left N hx'
    rw [Nat.mul_succ] at h
    omega
  have hr' : D * (N * x + y) + z < N * N * D := by
    have h := Nat.mul_le_mul_left D hu'
    rw [Nat.mul_succ, Nat.mul_comm D (N * N)] at h
    omega
  change F + (D * (N * x + y) + z) ∈ _
  refine mem_ready.mpr ⟨by omega, fun j hj he => hc j hj ?_⟩
  rw [pair_row hx' hy' (hz'.trans_le hd)] at he
  have ok : (decide (z + 1 < D) || A x y) = true := by
    rw [Bool.or_eq_true, decide_eq_true_eq]
    exact (ha x hx y hy).imp_left fun h => by omega
  simp only [ok, ite_true, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with h | h
  · exact h.symm ▸ hx
  · exact h.symm ▸ hy

-- Before the next block can finish, the free and pair rows must sustain the schedule.
private theorem extract {N q F D K k : ℕ} {A : (ℕ → ℕ → Bool)} (hq : 0 < q) (hd : 0 < D)
    (hn : k < N) (hk : N * q ≤ K) (eq : F + k * k * D = (k + 1) * q)
    (h : triangular K (matrix N q F D A)) :
    ∃ s : Finset ℕ, (∀ x ∈ s, x < N) ∧ s.card = k ∧ ∀ x ∈ s, ∀ y ∈ s, A x y = true := by
  classical
  obtain ⟨r, c, hr, hc, ht⟩ := h
  let b := (k + 1) * q - 1
  have pos : 0 < (k + 1) * q := by positivity
  have hb : b < N * q := (Nat.sub_lt pos (by decide : 0 < 1)).trans_le
    (Nat.mul_le_mul_right q hn)
  have hcount := hc.count b (by omega)
  have missing : ¬∀ j < K, j / q < N → c j < b := by
    intro all
    have sub : range (N * q) ⊆ cut K c b := by
      intro j hj
      have hj' := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        all j (by omega) ((Nat.div_lt_iff_lt_mul hq).mpr hj')⟩
    have := card_le_card sub
    rw [card_range, hcount] at this
    omega
  let s := (range N).filter fun x => ∀ j < K, j / q = x → c j < b
  have hs : ∀ x ∈ s, x < N := fun _ hx => mem_range.mp (mem_filter.mp hx).1
  have sk : s.card ≤ k := by
    have sub : rect q s (range q) ⊆ cut K c b := by
      intro i hi
      obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.mp hi
      obtain ⟨hx, hy⟩ := mem_product.mp hp
      have e := (unpack (mem_range.mp hy) x).1
      have hiK := ((Nat.div_lt_iff_lt_mul hq).mp (e.trans_lt (hs _ hx))).trans_le hk
      exact mem_filter.mpr ⟨mem_range.mpr hiK, (mem_filter.mp hx).2 _ hiK e⟩
    have hh := card_le_card sub
    rw [rect_card (fun _ h => mem_range.mp h), card_range, hcount] at hh
    by_contra! h
    exact (Nat.sub_lt pos (by decide : 0 < 1)).not_ge ((Nat.mul_le_mul_right q h).trans hh)
  let R := ready K (matrix N q F D A) c b
  have enough : (k + 1) * q ≤ R.card := by
    have hR : b < R.card := count_ready hr ht b (by omega)
    omega
  have sub : R ⊆ pool N F D D s := by
    intro i hi
    obtain ⟨_, hi⟩ := mem_ready.mp hi
    by_cases hF : i < F
    · exact mem_union_left _ (mem_range.mpr hF)
    let u := (i - F) / D
    let x := u / N
    let y := u % N
    let ok := decide (x < N) && (decide ((i - F) % D + 1 < D) || A x y)
    have test (j) : matrix N q F D A i j =
        if ok then decide (j / q = x) || decide (j / q = y) else decide (j / q < N) := by
      simp only [matrix, hF, decide_false, Bool.false_eq_true, ite_false]
      rfl
    have valid : ok = true := by
      by_contra bad
      apply missing
      intro j hj h
      exact hi j hj (by rw [test, ite_eq_right bad, decide_eq_true h])
    have hx : x < N := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1
    have hy : y < N := Nat.mod_lt _ (by omega)
    have both (j) (hj : j < K) (hj' : j / q = x ∨ j / q = y) : c j < b := by
      apply hi j hj
      rw [test, ite_eq_left valid, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact hj'
    have sx : x ∈ s := mem_filter.mpr ⟨mem_range.mpr hx, fun j hj e => both j hj (.inl e)⟩
    have sy : y ∈ s := mem_filter.mpr ⟨mem_range.mpr hy, fun j hj e => both j hj (.inr e)⟩
    apply mem_union_right
    refine mem_image.mpr ⟨i - F, ?_, by omega⟩
    have hu : u ∈ rect N s s := by
      simpa only [x, y, Nat.div_add_mod] using (rect_mem (w := N) sx sy)
    simpa only [u, Nat.div_add_mod] using
      (rect_mem (w := D) hu (mem_range.mpr (Nat.mod_lt (i - F) hd)))
  have low := enough.trans (card_le_card sub)
  rw [pool_card hs le_rfl] at low
  have sc : s.card = k := by
    by_contra h
    have lt := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_self_lt_mul_self (show s.card < k by omega)) hd
    omega
  have full : R = pool N F D D s := eq_of_subset_of_card_le sub (by
    rw [pool_card hs le_rfl, sc, eq]
    exact enough)
  refine ⟨s, hs, sc, fun x hx y hy => ?_⟩
  have hz : D - 1 < D := by omega
  have mem : F + (D * (N * x + y) + (D - 1)) ∈ R := by
    rw [full]
    exact mem_union_right _ (mem_image_of_mem _ (rect_mem (rect_mem hx hy) (mem_range.mpr hz)))
  by_contra bad
  apply missing
  intro j hj h
  apply (mem_ready.mp mem).2 j hj
  rw [pair_row (hs x hx) (hs y hy) hz]
  simp [show ¬(D - 1 + 1 < D) by omega, bad, h]

-- Sort the columns by vertex rank, with the padding last.
private theorem columns {N q K f} (hf : Ranking N f) (hq : 0 < q) :
    ∃ c, Ranking K c ∧ ∀ t ≤ N, ∀ j < K, j / q ∈ cut N f t → c j < t * q := by
  let score (j : ℕ) := if j / q < N then f (j / q) else N
  obtain ⟨c, hc, h⟩ := sorted K score
  refine ⟨c, hc, fun t ht j hj hm => ?_⟩
  obtain ⟨hu, hv⟩ := mem_filter.mp hm
  have hsj : score j < t := by simpa [score, mem_range.mp hu] using hv
  have sub : cut K c (c j + 1) ⊆ rect q (cut N f t) (range q) := by
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    have hsi : score i < t := by
      by_contra! bad
      have := h j hj i (mem_range.mp hi) (hsj.trans_le bad)
      omega
    have hu' : i / q < N := by
      by_contra bad
      simp [score, bad, ht.not_gt] at hsi
    have hin : i / q ∈ cut N f t := mem_filter.mpr ⟨mem_range.mpr hu', by
      simpa [score, hu'] using hsi⟩
    simpa only [Nat.div_add_mod] using
      (rect_mem (w := q) hin (mem_range.mpr (Nat.mod_lt i hq)))
  have cnt := card_le_card sub
  rw [hc.count _ (hc.lt j hj), rect_card (fun _ hx => mem_range.mp hx), hf.count t ht,
    card_range] at cnt
  exact cnt

private theorem construct {N q F D K k : ℕ} {A : (ℕ → ℕ → Bool)} (hq : 0 < q) (hd : 0 < D)
    (hn : k < N) (hk : F + N * N * D ≤ K) (eq : F + k * k * D = (k + 1) * q)
    (gap : ∀ t < N, t ≠ k → (t + 1) * q ≤ F + t * t * (D - 1))
    (s : Finset ℕ) (hs : ∀ x ∈ s, x < N) (sc : s.card = k)
    (ha : ∀ x ∈ s, ∀ y ∈ s, A x y = true) : triangular K (matrix N q F D A) := by
  obtain ⟨f, hf, h⟩ := sorted N (fun i => if i ∈ s then 0 else 1)
  have first : cut N f k = s := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      refine mem_filter.mpr ⟨mem_range.mpr (hs x hx), ?_⟩
      have sub : cut N f (f x + 1) ⊆ s := by
        intro y hy
        obtain ⟨hy, he⟩ := mem_filter.mp hy
        by_contra bad
        have := h x (hs x hx) y (mem_range.mp hy) (by simp [hx, bad])
        omega
      have := card_le_card sub
      rw [hf.count _ (hf.lt x (hs x hx)), sc] at this
      exact this
    · rw [hf.count _ hn.le, sc]
  obtain ⟨c, hc, blocks⟩ := columns (K := K) hf hq
  apply schedule hc
  intro b hb
  by_cases late : N * q ≤ b
  · have all : range K ⊆ ready K (matrix N q F D A) c b := by
      intro i hi
      refine mem_ready.mpr ⟨mem_range.mp hi, fun j hj he => ?_⟩
      have hj' : j / q < N := by
        have hy := Nat.mod_lt ((i - F) / D) (show 0 < N by omega)
        simp only [matrix] at he
        split_ifs at he <;> simp only [Bool.and_eq_true,
          Bool.or_eq_true, decide_eq_true_eq] at * <;> omega
      exact (blocks N le_rfl j hj
        (mem_filter.mpr ⟨mem_range.mpr hj', hf.lt _ hj'⟩)).trans_le late
    exact hb.trans_le (by simpa only [card_range] using card_le_card all)
  let t := b / q
  have ht : t < N := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  have high : b < (t + 1) * q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self t)
  have low (j) (hj : j < K) (hm : j / q ∈ cut N f t) : c j < b :=
    (blocks t ht.le j hj hm).trans_le (Nat.div_mul_le_self b q)
  by_cases e : t = k
  · rw [e, first] at low
    rw [e, ← eq] at high
    have bound := ready_lower (A := A) hs (le_refl D) hk low
      (fun x hx y hy => Or.inr (ha x hx y hy))
    rw [sc] at bound
    exact high.trans_le bound
  · have ht' : ∀ x ∈ cut N f t, x < N := fun _ hx => mem_range.mp (mem_filter.mp hx).1
    have bound := ready_lower (A := A) ht' (Nat.sub_le D 1) hk low
      (fun _ _ _ _ => Or.inl (by omega))
    rw [hf.count t ht.le] at bound
    exact high.trans_le ((gap t ht e).trans bound)

-- D dominates all possible missing bonus rows away from the critical cut.
private def copies (N : ℕ) := N * N + N + 1
private def cost (k D : ℕ) := 2 * k * D + 1
private def freeRows (k D : ℕ) := (k * k + 2 * k) * D + k + 1
private def size (N k : ℕ) :=
  freeRows k (copies N) + N * N * copies N + N * cost k (copies N) + 1

private theorem slack {N k t : ℕ} (ht : t < N) (ne : t ≠ k) :
    (t + 1) * cost k (copies N) ≤ freeRows k (copies N) + t * t * (copies N - 1) := by
  have h : 2 * t * k + 1 ≤ t * t + k * k := by
    rcases lt_or_gt_of_ne ne with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
  have hh := Nat.mul_le_mul_right (copies N) h
  have hsq := Nat.mul_le_mul ht.le ht.le
  unfold cost freeRows copies
  unfold copies at hh
  rw [Nat.add_sub_cancel]
  nlinarith only [hh, hsq, ht]

private def instanceOf (N k : ℕ) (A : (ℕ → ℕ → Bool)) : BandwidthInstance :=
  let D := copies N
  let K := size N k
  (2 * K + 1, graph K (matrix N (cost k D) (freeRows k D) D A), K)

open MetaMathlibExt BitstringEncoding ComplexityTheory

private theorem correct {N k : ℕ} (hn : k < N) (A : (ℕ → ℕ → Bool)) :
    topologicalBandwidthDec (bitEncode (instanceOf N k A)) = true ↔
      ∃ s : Finset ℕ, (∀ x ∈ s, x < N) ∧ s.card = k ∧ ∀ x ∈ s, ∀ y ∈ s, A x y = true := by
  have hk : 0 < size N k := Nat.succ_pos _
  let D := copies N
  have hd : 0 < D := Nat.succ_pos _
  have hq : 0 < cost k D := Nat.succ_pos _
  have eq : freeRows k D + k * k * D = (k + 1) * cost k D := by unfold freeRows cost; ring
  rw [topologicalBandwidthDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  simp only [instanceOf, wf hk, true_and, graph_iff hk]
  exact ⟨extract (K := size N k) hq hd hn (by unfold size; omega) eq, fun ⟨s, hs, sc, ha⟩ =>
    construct (K := size N k) hq hd hn (by unfold size; omega) eq
      (fun _ ht ne => slack ht ne) s hs sc ha⟩

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect


-- The extra isolated indices lack even their diagonal bonus.
private def bonus (n : ℕ) (es : List Edge) (x y : ℕ) : Bool :=
  decide (x < n) && (decide (y ≤ x) || decide ((x, y) ∈ es))

private def input (x : List Bool) : (ℕ × List Edge × ℕ × ℕ) :=
  match decodeKG x with
  | some (k, n, bits) =>
    if bits.length = (pairs n).length then (n, edgesOfBits n bits, k, k.choose 2)
    else (0, [], 1, 0)
  | none => (0, [], 1, 0)

private def make (p : (ℕ × List Edge × ℕ × ℕ)) :=
  instanceOf (p.1 + p.2.2.1 + 1) p.2.2.1 (bonus p.1 p.2.1)

private def reduce (x : List Bool) := bitEncode (make (input x))

private theorem accepted (n k m : ℕ) (es : List Edge) :
    topologicalBandwidthDec (bitEncode (make (n, es, k, m))) = true ↔
      ∃ s : Finset ℕ, (∀ x ∈ s, x < n) ∧ s.card = k ∧
        ∀ x ∈ s, ∀ y ∈ s, x < y → (x, y) ∈ es := by
  rw [make, correct (show k < n + k + 1 by omega)]
  constructor
  · rintro ⟨s, _, sc, h⟩
    refine ⟨s, fun x hx => ?_, sc, fun x hx y hy hxy => ?_⟩
    · have := h x hx x hx
      simpa [bonus] using this
    · have := h x hx y hy
      simpa [hxy.not_ge] using (Bool.and_eq_true_iff.mp this).2
  · rintro ⟨s, hs, sc, h⟩
    refine ⟨s, fun x hx => by have := hs x hx; omega, sc, fun x hx y hy => ?_⟩
    rcases le_or_gt y x with he | he
    · simp [bonus, hs x hx, he]
    · simp [bonus, hs x hx, h x hx y hy he]

private theorem reduce_correct (x : List Bool) :
    cliqueDec x = topologicalBandwidthDec (reduce x) := by
  have bad : topologicalBandwidthDec (bitEncode (make (0, [], 1, 0))) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨s, hs, hc, _⟩ := (accepted _ _ _ _).mp yes
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < s.card by omega)
    exact Nat.not_lt_zero _ (hs v hv)
  unfold cliqueDec reduce input
  cases h : decodeKG x with
  | none => rw [kgDec_of_decodeKG_eq_none h]; exact bad.symm
  | some data =>
    obtain ⟨k, n, bits⟩ := data
    rw [decodeKG_eq_some_iff] at h
    subst x
    rw [Bool.eq_iff_iff, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · simp only [hb, true_and, ite_true, accepted, exists_natClique_iff]
      exact ⟨fun ⟨s, hs, sc, ha⟩ => ⟨s, hs, sc, fun u hu v hv h =>
        (mem_edges hb h (hs v hv)).mpr (ha u hu v hv h)⟩,
        fun ⟨s, hs, sc, ha⟩ => ⟨s, hs, sc, fun u hu v hv h =>
          (mem_edges hb h (hs v hv)).mp (ha u hu v hv h)⟩⟩
    · simp [hb, bad]

open Cslib.Complexity.PolynomialEncoding
open BinaryNatArith FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

-- The CLIQUE encoder already returns the required tuple on valid input.
private theorem poly_input : PolyRaw input := by
  apply PolyRaw.of_bits
  apply polyDecode
  have h := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  let z : ℕ × List Edge × ℕ × ℕ := (0, [], 1, 0)
  refine PolyTime.of_eq (polyIte (h.comp polyIsEmpty) (polyConst (bitEncode z)) h) fun x => ?_
  let restore (bs : List Bool) := if bs.isEmpty then bitEncode z else bs
  change restore (cliqueToDensest x) = bitEncode (input x)
  unfold cliqueToDensest input
  cases decodeKG x with
  | none => rfl
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    by_cases hb : bits.length = (pairs n).length
    · have hn : (delimit (bitEncode n)).isEmpty = false := by cases bitEncode n <;> rfl
      simp only [restore, hb, ite_true, PolyRaw.encode_pair, List.isEmpty_append, hn,
        Bool.false_and, Bool.false_eq_true, ite_false]
    · simp [hb, restore, z]

section

variable {α : Type} [BitstringEncoding α] {f g : α → ℕ}

private theorem plus (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => f a + g a) :=
  (hf.pair hg).comp natAdd_raw

private theorem times (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => f a * g a) :=
  (hf.pair hg).comp natMul_raw

private theorem poly_keep {es : α → List Edge} {p : α → Edge → Bool} (he : PolyRaw es)
    (hp : PolyRaw (fun a : α × Edge => p a.1 a.2)) :
    PolyRaw (fun a => (es a).filter (p a)) := by
  refine (PolyRaw.listFlatMap (f := fun a e => if p a e then [e] else []) he
    (hp.ite PolyRaw.snd.singleton PolyRaw.nil)).congr fun a => ?_
  induction es a with
  | nil => rfl
  | cons e l ih => cases h : p a e <;> simp [h, ih]

private theorem poly_bonus {n : α → ℕ} {es : α → List Edge}
    (hn : PolyRaw n) (he : PolyRaw es) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => bonus (n a) (es a) (f a) (g a)) := by
  let p (a : α) (e : Edge) := decide (e.1 = f a) && decide (e.2 = g a)
  have filt := poly_keep (p := p) he (PolyRaw.boolOp (· && ·)
    (((PolyRaw.snd.comp PolyRaw.fst).pair (PolyRaw.fst.comp hf)).comp PolyRaw.natEq)
    (((PolyRaw.snd.comp PolyRaw.snd).pair (PolyRaw.fst.comp hg)).comp PolyRaw.natEq))
  have mem : PolyRaw (fun a => decide ((f a, g a) ∈ es a)) := by
    refine (((PolyRaw.const 0).pair (filt.comp PolyRaw.length)).comp PolyRaw.natLt).congr
      fun a => ?_
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq, List.length_pos_iff_exists_mem]
    constructor
    · rintro ⟨⟨x, y⟩, h⟩
      simp only [List.mem_filter, p, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [← h.2.1, ← h.2.2]
      exact h.1
    · exact fun h => ⟨(f a, g a), by simp [p, h]⟩
  exact PolyRaw.boolOp (· && ·) ((hf.pair hn).comp PolyRaw.natLt)
    (PolyRaw.boolOp (· || ·) ((hg.pair hf).comp natLe_raw) mem)

private theorem poly_copies (hf : PolyRaw f) : PolyRaw (fun a => copies (f a)) :=
  (plus (times hf hf) hf).comp PolyRaw.succ

private theorem poly_cost (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => cost (f a) (g a)) :=
  (times (times (PolyRaw.const 2) hf) hg).comp PolyRaw.succ

private theorem poly_free (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => freeRows (f a) (g a)) :=
  (plus (times (plus (times hf hf) (times (PolyRaw.const 2) hf)) hg) hf).comp PolyRaw.succ

private theorem poly_size (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => size (f a) (g a)) :=
  let hd := poly_copies hf
  (plus (plus (poly_free hg hd) (times (times hf hf) hd)) (times hf (poly_cost hg hd))).comp
    PolyRaw.succ

private theorem poly_matrix {N k n : α → ℕ} {es : α → List Edge}
    (hN : PolyRaw N) (hk : PolyRaw k) (hn : PolyRaw n) (he : PolyRaw es)
    (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => matrix (N a) (cost (k a) (copies (N a))) (freeRows (k a) (copies (N a)))
      (copies (N a)) (bonus (n a) (es a)) (f a) (g a)) := by
  have hd := poly_copies hN
  have hF := poly_free hk hd
  have hj : PolyRaw (fun a => g a / cost (k a) (copies (N a))) :=
    (hg.pair (poly_cost hk hd)).comp natDiv_raw
  have sub : PolyRaw (fun a => f a - freeRows (k a) (copies (N a))) :=
    (hf.pair hF).comp natSub_raw
  have div : PolyRaw (fun p : ℕ × ℕ => p.1 / p.2) := natDiv_raw
  have rem : PolyRaw (fun p : ℕ × ℕ => p.1 % p.2) := natMod_raw
  have hu := ((sub.pair hd).comp div).pair hN
  have hx := hu.comp div
  have hy := hu.comp rem
  have hz := ((sub.pair hd).comp rem).comp PolyRaw.succ
  have active := PolyRaw.boolOp (· && ·) ((hx.pair hN).comp PolyRaw.natLt)
    (PolyRaw.boolOp (· || ·) ((hz.pair hd).comp PolyRaw.natLt) (poly_bonus hn he hx hy))
  exact ((hf.pair hF).comp PolyRaw.natLt).ite (PolyRaw.const false)
    (active.ite (PolyRaw.boolOp (· || ·) ((hj.pair hx).comp PolyRaw.natEq)
      ((hj.pair hy).comp PolyRaw.natEq)) ((hj.pair hN).comp PolyRaw.natLt))

private theorem poly_link {N k n : α → ℕ} {es : α → List Edge}
    (hN : PolyRaw N) (hk : PolyRaw k) (hn : PolyRaw n) (he : PolyRaw es)
    (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => link (size (N a) (k a))
      (matrix (N a) (cost (k a) (copies (N a))) (freeRows (k a) (copies (N a)))
        (copies (N a)) (bonus (n a) (es a))) (f a) (g a)) := by
  have hK := poly_size hN hk
  have sub : PolyRaw (fun p : ℕ × ℕ => p.1 - p.2) := natSub_raw
  have le : PolyRaw (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := natLe_raw
  have hA := poly_matrix hN hk hn he ((hf.pair (PolyRaw.const 1)).comp sub)
    ((hg.pair (hK.comp PolyRaw.succ)).comp sub)
  have localEdge := PolyRaw.boolOp (· || ·)
    ((hf.pair (PolyRaw.const 0)).comp PolyRaw.natEq) ((hg.pair hK).comp le)
  exact PolyRaw.boolOp (· && ·) ((hf.pair hg).comp PolyRaw.natLt)
    (PolyRaw.boolOp (· || ·)
      (PolyRaw.boolOp (· || ·) localEdge ((hK.pair hf).comp PolyRaw.natLt)) hA)

private theorem poly_square {l : α → List ℕ} (hl : PolyRaw l) :
    PolyRaw (fun a => l a ×ˢ l a) :=
  PolyRaw.listFlatMap (f := fun a i => (l a).map (Prod.mk i)) hl
    (PolyRaw.listMap (f := fun p j => (p.2, j)) (PolyRaw.fst.comp hl)
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))

end

-- The two unary fields bound the entire output range by a polynomial in the input length.
private theorem vertices_bound (x : List Bool) :
    (input x).1 + (input x).2.2.1 + 1 ≤ (bitEncode x).length + 2 := by
  have hlen := PolyRaw.length_le_encode_list x
  unfold input
  cases hx : decodeKG x with
  | none => simp
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    rw [decodeKG_eq_some_iff] at hx
    have h : x.length = k + (n + bits.length + 1) + 1 := by
      rw [hx]
      simp only [encodeKG, List.length_append, List.length_replicate, List.length_cons]
      omega
    by_cases hb : bits.length = (pairs n).length <;> simp only [hb, ite_true, ite_false] <;> omega

private theorem poly_reduce : IsPolyTime reduce := by
  let n (x : List Bool) := (input x).1
  let k (x : List Bool) := (input x).2.2.1
  let N (x : List Bool) := n x + k x + 1
  have hn : PolyRaw n := poly_input.comp PolyRaw.fst
  have he := (poly_input.comp PolyRaw.snd).comp PolyRaw.fst
  have hk : PolyRaw k := ((poly_input.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have hN : PolyRaw N := (plus hn hk).comp PolyRaw.succ
  have hK := poly_size hN hk
  have hv := (times (PolyRaw.const 2) hK).comp PolyRaw.succ
  let u : Polynomial ℕ := Polynomial.X + Polynomial.C 2
  let d := u * u + u + 1
  let q := Polynomial.C 2 * u * d + 1
  let z := (u * u + Polynomial.C 2 * u) * d + u + 1
  have hr := PolyRaw.range hv
    (Polynomial.C 2 * (z + u * u * d + u * q + 1) + 1) (by
      intro x
      have ha : N x ≤ (bitEncode x).length + 2 := vertices_bound x
      have hb : k x ≤ (bitEncode x).length + 2 := by unfold N at ha; omega
      simp only [z, q, d, u, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one, size, freeRows, cost, copies]
      gcongr)
  have hl := poly_link (α := List Bool × Edge) (PolyRaw.fst.comp hN) (PolyRaw.fst.comp hk)
    (PolyRaw.fst.comp hn) (PolyRaw.fst.comp he) (PolyRaw.snd.comp PolyRaw.fst)
    (PolyRaw.snd.comp PolyRaw.snd)
  have edges : PolyRaw (fun x => (make (input x)).2.1) := by
    apply poly_keep (poly_square hr)
    exact hl
  have inst : PolyRaw (fun x => make (input x)) := hv.pair (edges.pair hK)
  exact inst.isPolyTime.comp polyEncode

/-- **SAT reduces to TOPOLOGICAL BANDWIDTH.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Makedon, Papadimitriou and Sudborough (1985). -/
public theorem satDec_polyManyOneRed_topologicalBandwidth :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec topologicalBandwidthDec :=
  satDec_polyManyOneRed_cliqueDec.trans ⟨reduce, poly_reduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TopologicalBandwidth
