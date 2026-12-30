/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.MECWordRAM
public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DCJMedian.Hardness
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# The sigma-k double distance with an unbounded cutoff is NP-complete

A genome on a fixed alphabet is represented by the matching of its gene extremities.
Unmatched extremities are telomeres. The duplicated input has two indexed copies of each
family; its labeling is fixed while choosing either matching on each lifted adjacency
square of the singular genome. At the unbounded cutoff every cycle and every path with an even
number of edges of the breakpoint graph scores, which is the double-cut-and-join case.

## Main definitions

* `Cslib.Bioinformatics.SigmaKDoubleDistance.language`: the threshold problem as a language of
  bit strings, for a layout and a cutoff. The bound is on twice the distance.

## Main results

* `Cslib.Bioinformatics.SigmaKDoubleDistance.unbounded_npComplete`: the threshold problem with
  the unbounded cutoff is NP-complete for linear genomes, for circular genomes and without a
  layout restriction.

## Proof

Membership in NP. The certificate lists the switched squares, a label for each extremity that is
constant along the edges of the breakpoint graph, distinct labels of classes in which every
extremity has both edges, and distinct labels of classes of odd size. A class of the first kind
contains a cycle, and one of the second kind an odd component, which is not a cycle, so the
listed labels bound the score from below. Labelling each component by one of its vertices attains
the score. For the linear layout the certificate also gives each extremity a height that decreases
along some edge until it reaches a telomere.

Hardness. The repository's reduction from 3-COLOR to the double-cut-and-join median problem
(`CSLibExt.Complexity.NPComplete.DCJMedian.Hardness`) builds a perfect matching on blocks of four
extremities, and shows that it is hard to choose one of two matchings on each block with many
cycles in the union. The two matchings of a block are the two resolutions of a lifted adjacency.
For circular genomes the singular genome consists of circular chromosomes with one gene each. For
linear genomes every extremity becomes a gene of its own, whose other end is a telomere of both
genomes; the added isolated vertices score one half each and leave the cost unchanged.

Cunha, Lopes, Souza, Bohnenkämper, Braga and Stoye, *Closing the Complexity Gap of the
Double Distance Problem*, IEEE Transactions on Computational Biology and Bioinformatics 22
(2025), 2194–2205, doi:10.1109/tcbbio.2025.3590588; arXiv:2411.01691, Sections 2–5.
The decision problem has a bound on **twice** the distance, so half-integral values at
finite cutoffs are preserved.
-/

@[expose] public section

namespace Cslib.Bioinformatics.SigmaKDoubleDistance

open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome)
open WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
  (IsCycleComponent IsOddPathComponent numCycles numOddPaths)
open MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal (IsPerfectGenome canonGraph)
open Cslib.Complexity.Karp (edgeGraph)

open Classical in
/-- The threshold language over canonical bitstrings. Accept exactly well-formed inputs
with some resolution of cost at most the supplied bound. The bound is in half units.
Undecodable inputs, and those violating the requested layout, are rejected. -/
noncomputable def language (layout : Layout) (k : Cutoff) : Cslib.Complexity.DecisionProblem :=
  fun bits => match bitDecode (α := InstanceData × ℕ) bits with
    | none => false
    | some (i, bound) => decide (WellFormed layout i ∧
        ∃ choose, resolutionCost k i choose ≤ (bound : ℤ))

/-! ### Certifying component counts by labels -/

section Labels

variable {N : ℕ} {A B : SimpleGraph (Fin (2 * N))}

private lemma even_cycle (hB : IsGenome B) {K : (A ⊔ B).ConnectedComponent}
    (hK : IsCycleComponent A B K) :
    Even (Nat.card {v // (A ⊔ B).connectedComponentMk v = K}) := by
  classical
  choose f hf using fun v (h : (A ⊔ B).connectedComponentMk v = K) => (hK v h).2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← ZMod.natCast_eq_zero_iff_even]
  have hs := Finset.sum_involution
    (s := Finset.univ.filter fun v => (A ⊔ B).connectedComponentMk v = K)
    (f := fun _ => (1 : ZMod 2)) (fun v hv => f v (Finset.mem_filter.mp hv).2)
    (fun _ _ => by decide) (fun v hv _ => (hf v (Finset.mem_filter.mp hv).2).ne')
    (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (Or.inr (hf v (Finset.mem_filter.mp hv).2))).symm.trans (Finset.mem_filter.mp hv).2⟩)
    (fun v hv => hB _ _ _ (hf _ _) (hf v (Finset.mem_filter.mp hv).2).symm)
  simpa using hs

private lemma label_const {G : SimpleGraph (Fin (2 * N))} {f : Fin (2 * N) → ℕ}
    (hf : ∀ u v, G.Adj u v → f u = f v) {u v : Fin (2 * N)}
    (h : G.connectedComponentMk u = G.connectedComponentMk v) : f u = f v := by
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact h
  induction p with
  | nil => rfl
  | cons a p ih =>
    exact (hf _ _ a).trans (ih (SimpleGraph.ConnectedComponent.sound ⟨p⟩))

private lemma count_le {G : SimpleGraph (Fin (2 * N))} {f : Fin (2 * N) → ℕ}
    (hf : ∀ u v, G.Adj u v → f u = f v) {R : G.ConnectedComponent → Prop} {P : List ℕ}
    (hP : P.Nodup) (h : ∀ c ∈ P, ∃ u, f u = c ∧ R (G.connectedComponentMk u)) :
    P.length ≤ Nat.card {K // R K} := by
  classical
  choose g hg hR using h
  rw [← List.toFinset_card_of_nodup hP, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective
    (fun c : P.toFinset => ⟨G.connectedComponentMk (g c.val (List.mem_toFinset.mp c.property)),
      hR _ _⟩) fun c d hcd => Subtype.ext ?_
  have := label_const hf (congrArg Subtype.val hcd)
  rwa [hg, hg] at this

private lemma score_ge (hB : IsGenome B) {f : Fin (2 * N) → ℕ}
    (hf : ∀ u v, (A ⊔ B).Adj u v → f u = f v) {P Q : List ℕ} (hP : P.Nodup) (hQ : Q.Nodup)
    (hPc : ∀ c ∈ P, (∃ u, f u = c) ∧ ∀ u, f u = c → (∃ v, A.Adj u v) ∧ ∃ v, B.Adj u v)
    (hQc : ∀ c ∈ Q, Odd (Nat.card {u // f u = c})) :
    2 * P.length + Q.length ≤ 2 * numCycles A B + numOddPaths A B := by
  classical
  have h₁ : P.length ≤ numCycles A B := by
    refine count_le hf hP fun c hc => ?_
    obtain ⟨⟨u, hu⟩, h⟩ := hPc c hc
    exact ⟨u, hu, fun v hv => h v ((label_const hf hv).trans hu)⟩
  have h₂ : Q.length ≤ numOddPaths A B := by
    refine count_le hf hQ fun c hc => ?_
    by_contra hn
    push Not at hn
    refine Nat.not_even_iff_odd.mpr (hQc c hc) ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise (f := (A ⊔ B).connectedComponentMk) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    refine Finset.even_sum _ fun K _ => ?_
    by_cases hK : ∃ u, f u = c ∧ (A ⊔ B).connectedComponentMk u = K
    · obtain ⟨u, hu, rfl⟩ := hK
      have he : Even (Nat.card {v // (A ⊔ B).connectedComponentMk v =
          (A ⊔ B).connectedComponentMk u}) := by
        by_cases hc : IsCycleComponent A B ((A ⊔ B).connectedComponentMk u)
        · exact even_cycle hB hc
        · exact Nat.not_odd_iff_even.mp fun ho => hn u hu ⟨hc, ho⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at he
      convert he using 2
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun v _ =>
        ⟨And.right, fun h => ⟨(label_const hf h).trans hu, h⟩⟩
    · rw [Finset.card_eq_zero.mpr]
      · exact Even.zero
      · refine Finset.filter_eq_empty_iff.mpr fun v hv hvK => hK ⟨v, ?_, hvK⟩
        exact (Finset.mem_filter.mp hv).2
  omega

-- Label a component by a chosen vertex.
private noncomputable def root (G : SimpleGraph (Fin (2 * N))) (u : Fin (2 * N)) : ℕ :=
  (Quot.out (G.connectedComponentMk u)).val

private lemma root_eq {G : SimpleGraph (Fin (2 * N))} {u v : Fin (2 * N)} :
    root G u = root G v ↔ G.connectedComponentMk u = G.connectedComponentMk v := by
  constructor
  · intro h
    exact (Quot.out_eq (G.connectedComponentMk u)).symm.trans
      ((congrArg G.connectedComponentMk (Fin.ext h)).trans
        (Quot.out_eq (G.connectedComponentMk v)))
  · intro h
    rw [root, root, h]

private lemma roots_exist (G : SimpleGraph (Fin (2 * N))) (R : G.ConnectedComponent → Prop) :
    ∃ P : List ℕ, P.Nodup ∧ P.length = Nat.card {K // R K} ∧ P.length ≤ 2 * N ∧
      (∀ c ∈ P, c < 2 * N) ∧ ∀ c ∈ P, ∃ u, root G u = c ∧ R (G.connectedComponentMk u) := by
  classical
  let s := (Finset.univ.filter fun u : Fin (2 * N) =>
    R (G.connectedComponentMk u) ∧ root G u = u.val).map Fin.valEmbedding
  have hs (c : ℕ) (hc : c ∈ s) : c < 2 * N ∧ ∃ u, root G u = c ∧
      R (G.connectedComponentMk u) := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hc
    exact ⟨u.isLt, u, (Finset.mem_filter.mp hu).2.2, (Finset.mem_filter.mp hu).2.1⟩
  refine ⟨s.toList, s.nodup_toList, ?_, ?_, fun c hc => (hs c (Finset.mem_toList.mp hc)).1,
    fun c hc => (hs c (Finset.mem_toList.mp hc)).2⟩
  · rw [Finset.length_toList, Finset.card_map, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    refine Nat.card_eq_of_bijective
      (fun u => ⟨G.connectedComponentMk u.val, u.property.1⟩) ⟨fun u v h => ?_, ?_⟩
    · have := root_eq.mpr (congrArg Subtype.val h)
      rw [u.property.2, v.property.2] at this
      exact Subtype.ext (Fin.ext this)
    · rintro ⟨K, hK⟩
      have hk : G.connectedComponentMk (Quot.out K) = K := Quot.out_eq K
      refine ⟨⟨Quot.out K, by rwa [hk], ?_⟩, Subtype.ext hk⟩
      rw [root, hk]
  · rw [Finset.length_toList, Finset.card_map]
    exact (Finset.card_filter_le _ _).trans (by simp)

end Labels

/-! ### Certifying that every chromosome has a telomere -/

private lemma heights_exist {M : ℕ} (H : SimpleGraph (Fin M)) (T : Fin M → Prop)
    (h : ∀ u, ∃ v, T v ∧ H.Reachable u v) :
    ∃ d : Fin M → ℕ, (∀ u, d u < M) ∧
      ∀ u, (d u = 0 ∧ T u) ∨ ∃ v, H.Adj u v ∧ d v < d u := by
  classical
  have ex (u) : ∃ k, ∃ v, T v ∧ ∃ w : H.Walk u v, w.length = k := by
    obtain ⟨v, hv, ⟨w⟩⟩ := h u
    exact ⟨_, v, hv, w, rfl⟩
  refine ⟨fun u => Nat.find (ex u), fun u => ?_, fun u => ?_⟩
  · obtain ⟨v, hv, ⟨w⟩⟩ := h u
    have hl := w.toPath.property.length_lt
    rw [Fintype.card_fin] at hl
    exact (Nat.find_min' (ex u) ⟨v, hv, w.toPath, rfl⟩).trans_lt hl
  · obtain ⟨v, hv, w, hw⟩ := Nat.find_spec (ex u)
    cases w with
    | nil => exact Or.inl ⟨hw.symm, hv⟩
    | cons a p =>
      refine Or.inr ⟨_, a, ?_⟩
      have := Nat.find_min' (ex _) ⟨v, hv, p, rfl⟩
      rw [SimpleGraph.Walk.length_cons] at hw
      dsimp only
      omega

private lemma telomere_of_heights {M : ℕ} {H : SimpleGraph (Fin M)} {T : Fin M → Prop}
    {d : Fin M → ℕ} (h : ∀ u, (d u = 0 ∧ T u) ∨ ∃ v, H.Adj u v ∧ d v < d u) (u : Fin M) :
    ∃ v, T v ∧ H.Reachable u v := by
  induction hk : d u using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    rcases h u with ⟨_, hu⟩ | ⟨v, hv, hlt⟩
    · exact ⟨u, hu, .rfl⟩
    · obtain ⟨w, hw, hr⟩ := ih _ (hk ▸ hlt) v rfl
      exact ⟨w, hw, hv.reachable.trans hr⟩

/-! ### The verifier -/

private abbrev Edges := List (ℕ × ℕ)

-- The switched squares, a label for each extremity, the labels of the cycles and of the odd
-- paths, and heights above a telomere for the singular and the duplicated genome.
private abbrev Cert := Edges × List ℕ × (List ℕ × List ℕ) × (List ℕ × List ℕ)

private def joined (es : Edges) (u v : ℕ) : Bool :=
  !decide (u = v) && (decide ((u, v) ∈ es) || decide ((v, u) ∈ es))

private def lifted (S W : Edges) (u v : ℕ) : Bool :=
  joined S (2 * (u / 4) + u % 2) (2 * (v / 4) + v % 2) &&
    decide ((!decide (decide (u / 2 % 2 = 1) = decide (v / 2 % 2 = 1))) =
      joined W (2 * (u / 4) + u % 2) (2 * (v / 4) + v % 2))

private def listCheck (V : List ℕ) (es : Edges) : Bool :=
  decide (es.dedup = es) && (es.all fun e => decide (e.1 < e.2) && decide (e.2 < V.length)) &&
    V.all fun u => V.all fun v => V.all fun w =>
      !(joined es u v && joined es u w) || decide (v = w)

private def layoutCheck (layout : Layout) (V : List ℕ) (es : Edges) (d : List ℕ) : Bool :=
  match layout with
  | .linear => V.all fun u => (decide (d.getD u 0 = 0) && V.all fun v => !joined es u v) ||
      V.any fun v => (joined es u v || (!decide (u = v) && decide (u / 2 = v / 2))) &&
        decide (d.getD v 0 < d.getD u 0)
  | .circular => V.all fun u => V.any fun v => joined es u v
  | .unrestricted => true

private def scoreCheck (V : List ℕ) (S D W : Edges) (f P Q : List ℕ) : Bool :=
  (V.all fun u => V.all fun v => !(lifted S W u v || joined D u v) ||
      decide (f.getD u 0 = f.getD v 0)) &&
  (decide (P.dedup = P) && decide (Q.dedup = Q)) &&
  (P.all fun c => (V.any fun u => decide (f.getD u 0 = c)) &&
    V.all fun u => !decide (f.getD u 0 = c) ||
      ((V.any fun v => lifted S W u v) && V.any fun v => joined D u v)) &&
  Q.all fun c => decide ((V.filter fun u => decide (f.getD u 0 = c)).length % 2 = 1)

private def twice (l : List Bool) : List Bool := l ++ l

private def check (layout : Layout) (p : (InstanceData × ℕ) × Cert) : Bool :=
  (p.1.1.1.all fun b => decide (b = true)) &&
  listCheck (List.range (twice p.1.1.1).length) p.1.1.2.1 &&
  listCheck (List.range (twice (twice p.1.1.1)).length) p.1.1.2.2 &&
  layoutCheck layout (List.range (twice p.1.1.1).length) p.1.1.2.1 p.2.2.2.2.1 &&
  layoutCheck layout (List.range (twice (twice p.1.1.1)).length) p.1.1.2.2 p.2.2.2.2.2 &&
  scoreCheck (List.range (twice (twice p.1.1.1)).length) p.1.1.2.1 p.1.1.2.2 p.2.1 p.2.2.1
    p.2.2.2.1.1 p.2.2.2.1.2 &&
  decide (4 * p.1.1.1.length <
    p.1.2 + 2 * p.2.2.2.1.1.length + p.2.2.2.1.2.length + 1)

/-! ### The verifier runs in polynomial time -/

section Poly

open Cslib.Complexity.PolynomialEncoding

variable {α : Type} [MetaMathlibExt.BitstringEncoding α]

private lemma polyMod {f : α → ℕ} (hf : PolyRaw f) : PolyRaw (fun a => f a % 2) :=
  PolyRaw.congr (f := fun a => f a - 2 * (f a / 2)) (by fun_prop) fun a => by omega

private lemma polyJoined {es : α → Edges} {u v : α → ℕ} (he : PolyRaw es) (hu : PolyRaw u)
    (hv : PolyRaw v) : PolyRaw (fun a => joined (es a) (u a) (v a)) := by
  unfold joined
  fun_prop

private lemma polyLifted {S W : α → Edges} {u v : α → ℕ} (hS : PolyRaw S) (hW : PolyRaw W)
    (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun a => lifted (S a) (W a) (u a) (v a)) := by
  unfold lifted
  have h₁ := polyMod hu
  have h₂ := polyMod hv
  have h₃ := polyMod (f := fun a => u a / 2) (by fun_prop)
  have h₄ := polyMod (f := fun a => v a / 2) (by fun_prop)
  have j₁ := polyJoined hS (u := fun a => 2 * (u a / 4) + u a % 2)
    (v := fun a => 2 * (v a / 4) + v a % 2) (by fun_prop) (by fun_prop)
  have j₂ := polyJoined hW (u := fun a => 2 * (u a / 4) + u a % 2)
    (v := fun a => 2 * (v a / 4) + v a % 2) (by fun_prop) (by fun_prop)
  fun_prop

attribute [local fun_prop] polyMod polyJoined polyLifted

private lemma polyListCheck {V : α → List ℕ} {es : α → Edges} (hV : PolyRaw V)
    (he : PolyRaw es) : PolyRaw (fun a => listCheck (V a) (es a)) := by
  unfold listCheck
  fun_prop

private lemma polyLayoutCheck (layout : Layout) {V : α → List ℕ} {es : α → Edges}
    {d : α → List ℕ} (hV : PolyRaw V) (he : PolyRaw es) (hd : PolyRaw d) :
    PolyRaw (fun a => layoutCheck layout (V a) (es a) (d a)) := by
  cases layout <;> unfold layoutCheck <;> dsimp only <;> fun_prop

private lemma polyScoreCheck {V : α → List ℕ} {S D W : α → Edges} {f P Q : α → List ℕ}
    (hV : PolyRaw V) (hS : PolyRaw S) (hD : PolyRaw D) (hW : PolyRaw W) (hf : PolyRaw f)
    (hP : PolyRaw P) (hQ : PolyRaw Q) :
    PolyRaw (fun a => scoreCheck (V a) (S a) (D a) (W a) (f a) (P a) (Q a)) := by
  unfold scoreCheck
  fun_prop

private lemma polyTwice {l : α → List Bool} (hl : PolyRaw l) : PolyRaw (fun a => twice (l a)) := by
  unfold twice
  fun_prop

attribute [local fun_prop] polyListCheck polyLayoutCheck polyScoreCheck polyTwice

private lemma polyCheck (layout : Layout) : PolyRaw (check layout) := by
  unfold check
  fun_prop

end Poly

/-! ### What the verifier checks -/

section Meaning

private lemma all_range {N : ℕ} {p : ℕ → Bool} :
    (List.range N).all p = true ↔ ∀ u : Fin N, p u.val = true := by
  rw [List.all_eq_true]
  exact ⟨fun h u => h _ (List.mem_range.mpr u.isLt),
    fun h u hu => h ⟨u, List.mem_range.mp hu⟩⟩

private lemma any_range {N : ℕ} {p : ℕ → Bool} :
    (List.range N).any p = true ↔ ∃ u : Fin N, p u.val = true := by
  rw [List.any_eq_true]
  exact ⟨fun ⟨u, hu, h⟩ => ⟨⟨u, List.mem_range.mp hu⟩, h⟩,
    fun ⟨u, h⟩ => ⟨u, List.mem_range.mpr u.isLt, h⟩⟩

private lemma guard_iff {a b : Bool} : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> simp

private lemma guard_or {a : Bool} {p : Prop} : ((!a) = true ∨ p) ↔ (a = true → p) := by
  cases a <;> simp

private lemma joined_iff {N : ℕ} (es : Edges) (u v : Fin N) :
    joined es u.val v.val = true ↔ (edgeGraph N es).Adj u v := by
  simp only [joined, edgeGraph, SimpleGraph.fromRel_adj, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, ne_eq, Fin.ext_iff]

open Classical in
private noncomputable def chosen (n : ℕ) (W : Edges) : Resolution n :=
  fun e => decide (e ∈ (edgeGraph (2 * n) W).edgeSet)

private lemma lifted_iff {n : ℕ} (S W : Edges) (u v : Fin (2 * (2 * n))) :
    lifted S W u.val v.val = true ↔
      (resolved (edgeGraph (2 * n) S) (chosen n W)).Adj u v := by
  classical
  unfold lifted
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr (joined_iff S (forgetCopy u) (forgetCopy v)) ?_
  have h₁ : (!decide (decide (u.val / 2 % 2 = 1) = decide (v.val / 2 % 2 = 1))) =
      (copyLabel u != copyLabel v) := by
    unfold copyLabel
    rcases Nat.mod_two_eq_zero_or_one (u.val / 2) with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one (v.val / 2) with k | k <;> rw [h, k] <;> rfl
  have h₂ : joined W (2 * (u.val / 4) + u.val % 2) (2 * (v.val / 4) + v.val % 2) =
      chosen n W s(forgetCopy u, forgetCopy v) := by
    rw [Bool.eq_iff_iff, chosen, decide_eq_true_eq, SimpleGraph.mem_edgeSet]
    exact joined_iff W (forgetCopy u) (forgetCopy v)
  rw [h₁, h₂]

private lemma listCheck_iff {N : ℕ} {es : Edges} :
    listCheck (List.range N) es = true ↔
      IsAdjacencyList N es ∧ IsGenome (edgeGraph N es) := by
  simp only [listCheck, IsAdjacencyList, IsGenome, Bool.and_eq_true, decide_eq_true_eq,
    List.dedup_eq_self, List.length_range, all_range, guard_iff, joined_iff, and_imp,
    List.all_eq_true (l := es), Fin.val_inj]

private lemma layoutCheck_sound {n : ℕ} {layout : Layout} {es : Edges} {d : List ℕ}
    (h : layoutCheck layout (List.range (2 * n)) es d = true) :
    HasLayout layout (edgeGraph (2 * n) es) := by
  cases layout with
  | unrestricted => trivial
  | circular =>
    simp only [layoutCheck, all_range, any_range, joined_iff] at h
    exact fun u hu => hu (h u)
  | linear =>
    simp only [layoutCheck, all_range, any_range, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, joined_iff] at h
    refine telomere_of_heights (d := fun u => d.getD u.val 0) fun u => ?_
    rcases h u with ⟨h₀, ht⟩ | ⟨v, hv, hlt⟩
    · exact Or.inl ⟨h₀, fun ⟨v, hv⟩ => ht v hv⟩
    · refine Or.inr ⟨v, hv.imp id fun ⟨hne, he⟩ => ?_, hlt⟩
      exact ⟨fun hh => hne (congrArg Fin.val hh), Or.inl he⟩

private lemma getD_ofFn {N : ℕ} (f : Fin N → ℕ) (u : Fin N) :
    (List.ofFn f).getD u.val 0 = f u := by
  simp [List.getD_eq_getElem?_getD]

private lemma layoutCheck_complete {n : ℕ} {layout : Layout} {es : Edges}
    (h : HasLayout layout (edgeGraph (2 * n) es)) :
    ∃ d : List ℕ, d.length ≤ 2 * n ∧ (∀ a ∈ d, a < 2 * n) ∧
      layoutCheck layout (List.range (2 * n)) es d = true := by
  cases layout with
  | unrestricted => exact ⟨[], by simp, by simp, rfl⟩
  | circular =>
    refine ⟨[], by simp, by simp, ?_⟩
    simp only [layoutCheck, all_range, any_range, joined_iff]
    exact fun u => not_not.mp (h u)
  | linear =>
    obtain ⟨d, hd, hstep⟩ := heights_exist (edgeGraph (2 * n) es ⊔ geneLinks n) _ h
    refine ⟨List.ofFn d, by simp, fun a ha => ?_, ?_⟩
    · obtain ⟨u, rfl⟩ := (List.mem_ofFn' _ _).mp ha
      exact hd u
    · simp only [layoutCheck, all_range, any_range, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, joined_iff, getD_ofFn]
      intro u
      rcases hstep u with ⟨h₀, ht⟩ | ⟨v, hv, hlt⟩
      · exact Or.inl ⟨h₀, fun v hv => ht ⟨v, hv⟩⟩
      · refine Or.inr ⟨v, hv.imp id fun ⟨hne, he⟩ => ?_, hlt⟩
        exact ⟨fun hh => hne (Fin.ext hh), he.elim id Eq.symm⟩

private lemma length_class {N : ℕ} (f : List ℕ) (c : ℕ) :
    ((List.range N).filter fun u => decide (f.getD u 0 = c)).length =
      Nat.card {u : Fin N // f.getD u.val 0 = c} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _), ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext u
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  exact ⟨fun ⟨hu, h⟩ => ⟨⟨u, hu⟩, h, rfl⟩, fun ⟨v, h, hv⟩ => hv ▸ ⟨v.isLt, h⟩⟩

private lemma scoreCheck_iff {n : ℕ} {S D W : Edges} {f P Q : List ℕ} :
    scoreCheck (List.range (2 * (2 * n))) S D W f P Q = true ↔
      (((∀ u v, (resolved (edgeGraph (2 * n) S) (chosen n W) ⊔
          edgeGraph (2 * (2 * n)) D).Adj u v → f.getD u.val 0 = f.getD v.val 0) ∧
        P.Nodup ∧ Q.Nodup) ∧
        ∀ c ∈ P, (∃ u : Fin (2 * (2 * n)), f.getD u.val 0 = c) ∧
          ∀ u : Fin (2 * (2 * n)), f.getD u.val 0 = c →
            (∃ v, (resolved (edgeGraph (2 * n) S) (chosen n W)).Adj u v) ∧
              ∃ v, (edgeGraph (2 * (2 * n)) D).Adj u v) ∧
        ∀ c ∈ Q, Odd (Nat.card {u : Fin (2 * (2 * n)) // f.getD u.val 0 = c}) := by
  simp only [scoreCheck, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self, all_range,
    any_range, Bool.or_eq_true, guard_or, joined_iff, lifted_iff, SimpleGraph.sup_adj,
    List.all_eq_true (l := P), List.all_eq_true (l := Q), length_class, Nat.odd_iff]

private lemma chosen_filter {n : ℕ} (S : Edges) (choose : Resolution n) :
    ∃ W : Edges, W.length ≤ S.length ∧ (∀ e ∈ W, e.1 < 2 * n ∧ e.2 < 2 * n) ∧
      resolved (edgeGraph (2 * n) S) (chosen n W) = resolved (edgeGraph (2 * n) S) choose := by
  classical
  refine ⟨S.filter fun e => decide (∃ (h₁ : e.1 < 2 * n) (h₂ : e.2 < 2 * n),
    choose s(⟨e.1, h₁⟩, ⟨e.2, h₂⟩) = true), List.length_filter_le _ _, fun e he => ?_, ?_⟩
  · obtain ⟨h₁, h₂, _⟩ := of_decide_eq_true (List.mem_filter.mp he).2
    exact ⟨h₁, h₂⟩
  · ext u v
    refine and_congr_right fun h => ?_
    rw [show chosen n _ s(forgetCopy u, forgetCopy v) =
      choose s(forgetCopy u, forgetCopy v) from ?_]
    rw [Bool.eq_iff_iff, chosen, decide_eq_true_eq, SimpleGraph.mem_edgeSet]
    generalize forgetCopy u = a at *
    generalize forgetCopy v = b at *
    obtain ⟨hne, h⟩ := h
    simp only [edgeGraph, SimpleGraph.fromRel_adj, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩⟩
      · exact hc
      · rwa [Sym2.eq_swap] at hc
    · intro hc
      refine ⟨hne, h.imp (fun h => ⟨h, a.isLt, b.isLt, hc⟩) fun h => ⟨h, b.isLt, a.isLt, ?_⟩⟩
      rwa [Sym2.eq_swap]

private lemma length_twice (l : List Bool) : (twice l).length = 2 * l.length := by
  rw [twice, List.length_append]
  omega

private lemma check_sound {layout : Layout} {i : InstanceData} {bound : ℕ} {q : Cert}
    (h : check layout ((i, bound), q) = true) :
    WellFormed layout i ∧ ∃ choose, resolutionCost .unbounded i choose ≤ (bound : ℤ) := by
  obtain ⟨l, S, D⟩ := i
  obtain ⟨W, f, ⟨P, Q⟩, dS, dD⟩ := q
  simp only [check, Bool.and_eq_true, length_twice, listCheck_iff, scoreCheck_iff,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hl, hS, gS⟩, hD, gD⟩, lS⟩, lD⟩, ⟨⟨hf, hP, hQ⟩, hPc⟩, hQc⟩, hb⟩ := h
  refine ⟨⟨hl, hS, ?_, gS, gD, layoutCheck_sound lS, layoutCheck_sound lD⟩,
    chosen l.length W, ?_⟩
  · change IsAdjacencyList (4 * l.length) D
    rwa [show 4 * l.length = 2 * (2 * l.length) by omega]
  · have hs := score_ge (N := 2 * l.length) gD hf hP hQ hPc hQc
    change 4 * (l.length : ℤ) - ((2 * numCycles (resolved (edgeGraph (2 * l.length) S)
      (chosen l.length W)) (edgeGraph (2 * (2 * l.length)) D) +
        numOddPaths (resolved (edgeGraph (2 * l.length) S)
          (chosen l.length W)) (edgeGraph (2 * (2 * l.length)) D) : ℕ) : ℤ) ≤ bound
    omega

private lemma check_complete {layout : Layout} {i : InstanceData} {bound : ℕ}
    (hi : WellFormed layout i) {choose : Resolution (familyCount i)}
    (hc : resolutionCost .unbounded i choose ≤ (bound : ℤ)) :
    ∃ (W : Edges) (f P Q dS dD : List ℕ),
      check layout ((i, bound), W, f, (P, Q), dS, dD) = true ∧
      (W.length ≤ i.2.1.length ∧ ∀ e ∈ W, e.1 < 4 * i.1.length ∧ e.2 < 4 * i.1.length) ∧
      ∀ as ∈ [f, P, Q, dS, dD], as.length ≤ 4 * i.1.length ∧ ∀ a ∈ as, a < 4 * i.1.length := by
  obtain ⟨l, S, D⟩ := i
  obtain ⟨hl, hS, hD, gS, gD, lS, lD⟩ := hi
  change Resolution l.length at choose
  change IsAdjacencyList (4 * l.length) D at hD
  rw [show 4 * l.length = 2 * (2 * l.length) by omega] at hD
  obtain ⟨W, hWl, hWb, hW⟩ := chosen_filter S choose
  obtain ⟨dS, hdS, hdS', cS⟩ := layoutCheck_complete (n := l.length) lS
  obtain ⟨dD, hdD, hdD', cD⟩ := layoutCheck_complete (n := 2 * l.length) lD
  let A := resolved (edgeGraph (2 * l.length) S) choose
  let B := edgeGraph (2 * (2 * l.length)) D
  obtain ⟨P, hP, hPn, hPl, hPb, hPc⟩ := roots_exist (A ⊔ B) (IsCycleComponent A B)
  obtain ⟨Q, hQ, hQn, hQl, hQb, hQc⟩ := roots_exist (A ⊔ B) (IsOddPathComponent A B)
  refine ⟨W, List.ofFn (root (A ⊔ B)), P, Q, dS, dD, ?_, ⟨hWl, fun e he => ?_⟩, ?_⟩
  · simp only [check, Bool.and_eq_true, length_twice, listCheck_iff, scoreCheck_iff,
      decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨hl, hS, gS⟩, hD, gD⟩, cS⟩, cD⟩, ⟨⟨?_, hP, hQ⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hW]
      intro u v huv
      rw [getD_ofFn, getD_ofFn, root_eq]
      exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv
    · rw [hW]
      simp only [getD_ofFn]
      intro c hcP
      obtain ⟨u, rfl, hu⟩ := hPc c hcP
      exact ⟨⟨u, rfl⟩, fun v hv => hu v (root_eq.mp hv)⟩
    · simp only [getD_ofFn]
      intro c hcQ
      obtain ⟨u, rfl, _, hu⟩ := hQc c hcQ
      simpa only [root_eq] using hu
    · change 4 * (l.length : ℤ) -
        ((2 * numCycles A B + numOddPaths A B : ℕ) : ℤ) ≤ bound at hc
      unfold numCycles numOddPaths at hc
      rw [← hPn, ← hQn] at hc
      omega
  · have := hWb e he
    dsimp only
    omega
  · have hr (u) : root (A ⊔ B) u < 2 * (2 * l.length) := Fin.isLt _
    intro as has
    simp only [List.mem_cons, List.not_mem_nil, or_false] at has
    dsimp only
    rcases has with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by simp; omega, fun a ha => ?_⟩
      obtain ⟨u, rfl⟩ := (List.mem_ofFn' _ _).mp ha
      have := hr u
      omega
    · exact ⟨by omega, fun a ha => by have := hPb a ha; omega⟩
    · exact ⟨by omega, fun a ha => by have := hQb a ha; omega⟩
    · exact ⟨by omega, fun a ha => by have := hdS' a ha; omega⟩
    · exact ⟨by omega, fun a ha => by have := hdD' a ha; omega⟩

end Meaning

/-! ### Membership in NP -/

section Membership

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
  (polyDecodable_nat polyDecodable_bool polyDecodable_prod polyDecodable_list)

private def verify (layout : Layout) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := (InstanceData × ℕ) × Cert) (delimit q.1 ++ q.2)).elim false (check layout)

private lemma polyVerify (layout : Layout) : IsPolyTime (verify layout) := by
  have cn := polyCanonical_list polyCanonical_nat
  have cp := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have ci := polyCanonical_prod (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
    (polyCanonical_prod cp cp)) polyCanonical_nat
  have cc := polyCanonical_prod cp (polyCanonical_prod cn
    (polyCanonical_prod (polyCanonical_prod cn cn) (polyCanonical_prod cn cn)))
  have dn := polyDecodable_list polyDecodable_nat
  have dp := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have di := polyDecodable_prod (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
    (polyDecodable_prod dp dp)) polyDecodable_nat
  have dc := polyDecodable_prod dp (polyDecodable_prod dn
    (polyDecodable_prod (polyDecodable_prod dn dn) (polyDecodable_prod dn dn)))
  have hj : PolyRaw fun q : List Bool × List Bool => delimit q.1 ++ q.2 :=
    (PolyRaw.fst.comp (PolyRaw.of_bits StreamScan.polyDelimit)).append PolyRaw.snd
  exact hj.isPolyTime.comp ((polyCheck layout).decodeElim (polyCanonical_prod ci cc)
    (polyDecodable_prod di dc) false)

private lemma verify_iff {layout : Layout} {x w : List Bool} :
    verify layout (x, w) = true ↔ ∃ p q, bitDecode (α := InstanceData × ℕ) x = some p ∧
      bitDecode (α := Cert) w = some q ∧ check layout (p, q) = true := by
  unfold verify
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some]
  cases bitDecode (α := InstanceData × ℕ) x <;> cases bitDecode (α := Cert) w <;> simp

private lemma cert_length {n X : ℕ} (hn : n ≤ X) {W : Edges} {f P Q dS dD : List ℕ}
    (hW : W.length ≤ X) (hWb : ∀ e ∈ W, e.1 < 4 * n ∧ e.2 < 4 * n)
    (h : ∀ as ∈ [f, P, Q, dS, dD], as.length ≤ 4 * n ∧ ∀ a ∈ as, a < 4 * n) :
    (bitEncode (W, f, (P, Q), dS, dD)).length ≤ 1000 * (X + 1) ^ 2 := by
  have hw := Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_pair W (f, (P, Q), dS, dD)
  have hw₁ : (bitEncode W).length ≤ X * (24 * X + 3) := by
    refine (MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.witness_length_le
      W _ hWb).trans (Nat.mul_le_mul hW (by omega))
  have hl (as) (has : as ∈ [f, P, Q, dS, dD]) :
      (bitEncode as).length ≤ 4 * X * (8 * X + 1) :=
    (bounded_nat_list_encode_length_le as (4 * n) (h as has).1 (h as has).2).trans
      (Nat.mul_le_mul (by omega) (by omega))
  have h₁ := hl f (by simp)
  have h₂ := hl P (by simp)
  have h₃ := hl Q (by simp)
  have h₄ := hl dS (by simp)
  have h₅ := hl dD (by simp)
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
  nlinarith

private lemma language_mem_NP (layout : Layout) :
    language layout .unbounded ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 1000 * (Polynomial.X + 1) ^ 2, verify layout, polyVerify layout,
    fun x => ?_⟩
  simp only [verify_iff]
  constructor
  · intro hx
    unfold language at hx
    cases hd : bitDecode (α := InstanceData × ℕ) x with
    | none => simp [hd] at hx
    | some p =>
      obtain ⟨i, bound⟩ := p
      simp only [hd, decide_eq_true_eq] at hx
      obtain ⟨hi, choose, hc⟩ := hx
      obtain ⟨W, f, P, Q, dS, dD, hcheck, ⟨hW, hWb⟩, hl⟩ := check_complete hi hc
      obtain ⟨p, r, hxp, hp, _⟩ := decoded_pair_parts hd
      have hpx : p.length ≤ x.length := by
        rw [hxp, List.length_append, length_delimit]
        omega
      have hn := (decoded_fst_list_length_le hp).trans hpx
      have hS := (decoded_middle_list_length_le hp).trans hpx
      refine ⟨bitEncode (W, f, (P, Q), dS, dD), ?_, _, _, rfl, bitDecode_bitEncode _, hcheck⟩
      simpa using cert_length hn (hW.trans hS) hWb hl
  · rintro ⟨w, _, ⟨i, bound⟩, q, hd, _, hc⟩
    simp only [language, hd, decide_eq_true_eq]
    exact check_sound hc

end Membership

/-! ### Adding isolated vertices -/

section Embed

variable {a b : ℕ} {A B : SimpleGraph (Fin (2 * a))} {A' B' : SimpleGraph (Fin (2 * b))}
  {φ : Fin (2 * a) → Fin (2 * b)}

private def Copies (φ : Fin (2 * a) → Fin (2 * b)) (A : SimpleGraph (Fin (2 * a)))
    (A' : SimpleGraph (Fin (2 * b))) : Prop :=
  ∀ x y, A'.Adj x y ↔ ∃ u v, A.Adj u v ∧ φ u = x ∧ φ v = y

private lemma Copies.sup (hA : Copies φ A A') (hB : Copies φ B B') :
    Copies φ (A ⊔ B) (A' ⊔ B') := by
  intro x y
  simp only [SimpleGraph.sup_adj, hA x y, hB x y, or_and_right, exists_or]

private lemma Copies.reach (hA : Copies φ A A') {u : Fin (2 * a)} {x : Fin (2 * b)}
    (hφ : Function.Injective φ) (h : A'.Reachable (φ u) x) :
    ∃ v, φ v = x ∧ A.Reachable u v := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨u, rfl, .rfl⟩
  | tail _ hs ih =>
    obtain ⟨v, rfl, hv⟩ := ih
    obtain ⟨v', w, hw, he, rfl⟩ := (hA _ _).mp hs
    obtain rfl := hφ he
    exact ⟨w, rfl, hv.trans hw.reachable⟩

private lemma Copies.map_reach (hA : Copies φ A A') {u v : Fin (2 * a)} (h : A.Reachable u v) :
    A'.Reachable (φ u) (φ v) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .rfl
  | tail _ hs ih => exact ih.trans ((hA _ _).mpr ⟨_, _, hs, rfl, rfl⟩ : A'.Adj _ _).reachable

-- Copying two perfect matchings into a larger vertex set turns every component into a cycle, and
-- each remaining vertex into an odd path with one vertex.
private lemma score_copies (hφ : Function.Injective φ) (hA : Copies φ A A') (hB : Copies φ B B')
    (hcA : ∀ v, ∃ w, A.Adj v w) (hcB : ∀ v, ∃ w, B.Adj v w) :
    2 * numCycles A' B' + numOddPaths A' B' =
      2 * Nat.card (A ⊔ B).ConnectedComponent + (2 * b - 2 * a) := by
  classical
  have hG := hA.sup hB
  have cyc (u : Fin (2 * a)) :
      IsCycleComponent A' B' ((A' ⊔ B').connectedComponentMk (φ u)) := by
    intro x hx
    obtain ⟨v, rfl, _⟩ := hG.reach hφ (SimpleGraph.ConnectedComponent.exact hx.symm)
    obtain ⟨w, hw⟩ := hcA v
    obtain ⟨z, hz⟩ := hcB v
    exact ⟨⟨φ w, (hA _ _).mpr ⟨_, _, hw, rfl, rfl⟩⟩, φ z, (hB _ _).mpr ⟨_, _, hz, rfl, rfl⟩⟩
  have hC : numCycles A' B' = Nat.card (A ⊔ B).ConnectedComponent := by
    symm
    refine Nat.card_eq_of_bijective (fun K => ⟨K.lift
      (fun u => (A' ⊔ B').connectedComponentMk (φ u)) (fun u v p _ =>
        SimpleGraph.ConnectedComponent.sound (hG.map_reach p.reachable)), ?_⟩) ⟨?_, ?_⟩
    · induction K using SimpleGraph.ConnectedComponent.ind with
      | h u => exact cyc u
    · intro K L h
      induction K using SimpleGraph.ConnectedComponent.ind with
      | h u =>
        induction L using SimpleGraph.ConnectedComponent.ind with
        | h v =>
          obtain ⟨w, hw, hr⟩ := hG.reach hφ
            (SimpleGraph.ConnectedComponent.exact (congrArg Subtype.val h))
          obtain rfl := hφ hw
          exact SimpleGraph.ConnectedComponent.sound hr
    · rintro ⟨K, hK⟩
      induction K using SimpleGraph.ConnectedComponent.ind with
      | h x =>
        obtain ⟨⟨y, hy⟩, _⟩ := hK x rfl
        obtain ⟨u, v, _, rfl, _⟩ := (hA _ _).mp hy
        exact ⟨(A ⊔ B).connectedComponentMk u, rfl⟩
  have alone (x : Fin (2 * b)) (hx : x ∉ Set.range φ) (y : Fin (2 * b))
      (h : (A' ⊔ B').connectedComponentMk y = (A' ⊔ B').connectedComponentMk x) : y = x := by
    have hr := SimpleGraph.ConnectedComponent.exact h.symm
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    rcases hr.cases_head with rfl | ⟨z, hz, _⟩
    · rfl
    · obtain ⟨u, _, _, hu, _⟩ := (hG _ _).mp hz
      exact (hx ⟨u, hu⟩).elim
  have hI : numOddPaths A' B' = 2 * b - 2 * a := by
    have hcard : Nat.card {x : Fin (2 * b) // x ∉ Set.range φ} = 2 * b - 2 * a := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin]
      congr 1
      exact (Set.card_range_of_injective hφ).trans (Fintype.card_fin _)
    rw [← hcard]
    symm
    refine Nat.card_eq_of_bijective
      (fun x => ⟨(A' ⊔ B').connectedComponentMk x.val, ?_, ?_⟩) ⟨?_, ?_⟩
    · intro h
      obtain ⟨y, hy⟩ := (h x.val rfl).1
      obtain ⟨u, _, _, hu, _⟩ := (hA _ _).mp hy
      exact x.property ⟨u, hu⟩
    · have : Nat.card {y // (A' ⊔ B').connectedComponentMk y =
          (A' ⊔ B').connectedComponentMk x.val} = 1 := by
        rw [Nat.card_eq_one_iff_unique]
        exact ⟨⟨fun y z => Subtype.ext ((alone _ x.property _ y.property).trans
          (alone _ x.property _ z.property).symm)⟩, ⟨⟨x.val, rfl⟩⟩⟩
      rw [this]
      exact odd_one
    · intro x y h
      exact Subtype.ext (alone _ y.property _ (congrArg Subtype.val h))
    · rintro ⟨K, hK, _⟩
      induction K using SimpleGraph.ConnectedComponent.ind with
      | h x =>
        refine ⟨⟨x, ?_⟩, rfl⟩
        rintro ⟨u, rfl⟩
        exact hK (cyc u)
  rw [hC, hI]

end Embed

/-! ### The target instance -/

private def place (c u : ℕ) : ℕ :=
  if c = 1 then u else 8 * (u / 4) + 4 * (u - 2 * (u / 2)) + 2 * (u / 2 - 2 * (u / 4))

private def sortPair (e : ℕ × ℕ) : ℕ × ℕ := if e.1 < e.2 then e else (e.2, e.1)

private def target (c m : ℕ) (l : List Bool) (L : List (ℕ × ℕ)) : InstanceData :=
  (l, (List.range m).map fun g => (2 * c * g, 2 * c * g + c),
    L.map fun e => sortPair (place c e.1, place c e.2))

section Target

variable {c m : ℕ} {l : List Bool} {L : List (ℕ × ℕ)}

private lemma place_lt (hc : c = 1 ∨ c = 2) (hl : l.length = c * m) {u : ℕ}
    (hu : u < 2 * (2 * m)) : place c u < 2 * (2 * l.length) := by
  rw [hl]
  rcases hc with rfl | rfl <;> simp only [place] <;> norm_num <;> omega

private lemma place_inj (hc : c = 1 ∨ c = 2) {u v : ℕ} (h : place c u = place c v) : u = v := by
  unfold place at h
  rcases hc with rfl | rfl <;> norm_num at h
  · exact h
  · have h₄ : u / 4 = v / 4 := by omega
    have h₂ : u - 2 * (u / 2) = v - 2 * (v / 2) := by omega
    omega

private def placeFin (hc : c = 1 ∨ c = 2) (hl : l.length = c * m) (u : Fin (2 * (2 * m))) :
    Fin (2 * (2 * l.length)) :=
  ⟨place c u.val, place_lt hc hl u.isLt⟩

private lemma placeFin_inj (hc : c = 1 ∨ c = 2) (hl : l.length = c * m) :
    Function.Injective (placeFin hc hl) :=
  fun _ _ h => Fin.ext (place_inj hc (congrArg Fin.val h))

private lemma sortPair_mem {x y : ℕ} (e : ℕ × ℕ) :
    sortPair e = (x, y) ∨ sortPair e = (y, x) ↔ e = (x, y) ∨ e = (y, x) := by
  obtain ⟨p, q⟩ := e
  unfold sortPair
  split_ifs
  · rfl
  · simp only [Prod.mk.injEq]
    omega

private lemma duplicated_copies (hc : c = 1 ∨ c = 2) (hl : l.length = c * m)
    (hL : ∀ e ∈ L, e.1 < 2 * (2 * m) ∧ e.2 < 2 * (2 * m)) :
    Copies (placeFin hc hl) (edgeGraph (2 * (2 * m)) L) (duplicated (target c m l L)) := by
  intro (x : Fin (2 * (2 * l.length))) (y : Fin (2 * (2 * l.length)))
  have key : (duplicated (target c m l L)).Adj x y ↔ x ≠ y ∧
      ∃ e ∈ L, (place c e.1, place c e.2) = (x.val, y.val) ∨
        (place c e.1, place c e.2) = (y.val, x.val) := by
    change (x ≠ y ∧
      ((x.val, y.val) ∈ L.map (fun e => sortPair (place c e.1, place c e.2)) ∨
        (y.val, x.val) ∈ L.map (fun e => sortPair (place c e.1, place c e.2)))) ↔ _
    refine and_congr_right fun _ => ?_
    simp only [List.mem_map]
    constructor
    · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
      · exact ⟨e, he, (sortPair_mem _).mp (Or.inl h)⟩
      · exact ⟨e, he, (sortPair_mem _).mp (Or.inr h)⟩
    · rintro ⟨e, he, h⟩
      rcases (sortPair_mem _).mpr h with h | h
      · exact Or.inl ⟨e, he, h⟩
      · exact Or.inr ⟨e, he, h⟩
  rw [key]
  constructor
  · rintro ⟨hne, e, he, h⟩
    obtain ⟨h₁, h₂⟩ := hL e he
    simp only [Prod.mk.injEq] at h
    have hd : e.1 ≠ e.2 := by
      intro hh
      rw [hh] at h
      exact hne (Fin.ext (by omega))
    rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨⟨e.1, h₁⟩, ⟨e.2, h₂⟩, ⟨fun h => hd (congrArg Fin.val h), Or.inl he⟩,
        Fin.ext hx, Fin.ext hy⟩
    · exact ⟨⟨e.2, h₂⟩, ⟨e.1, h₁⟩, ⟨fun h => hd (congrArg Fin.val h).symm, Or.inr he⟩,
        Fin.ext hx, Fin.ext hy⟩
  · rintro ⟨u, v, ⟨hne, h⟩, rfl, rfl⟩
    refine ⟨fun h => hne (placeFin_inj hc hl h), ?_⟩
    rcases h with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩

private lemma singular_adj (x y : Fin (2 * l.length)) :
    (singular (target c m l L)).Adj x y ↔ x ≠ y ∧ ∃ g < m,
      (x.val = 2 * c * g ∧ y.val = 2 * c * g + c) ∨
        (y.val = 2 * c * g ∧ x.val = 2 * c * g + c) := by
  change (x ≠ y ∧
    ((x.val, y.val) ∈ (List.range m).map (fun g => (2 * c * g, 2 * c * g + c)) ∨
      (y.val, x.val) ∈ (List.range m).map (fun g => (2 * c * g, 2 * c * g + c)))) ↔ _
  refine and_congr_right fun _ => ?_
  simp only [List.mem_map, List.mem_range, Prod.mk.injEq, ← exists_or, ← and_or_left]
  refine exists_congr fun g => and_congr_right fun _ => ?_
  constructor <;> rintro (⟨h, k⟩ | ⟨h, k⟩)
  · exact Or.inl ⟨h.symm, k.symm⟩
  · exact Or.inr ⟨h.symm, k.symm⟩
  · exact Or.inl ⟨h.symm, k.symm⟩
  · exact Or.inr ⟨h.symm, k.symm⟩

private def leftEnd (hc : c = 1 ∨ c = 2) (hl : l.length = c * m) (g : Fin m) :
    Fin (2 * l.length) :=
  ⟨2 * c * g.val, by rw [hl]; rcases hc with rfl | rfl <;> omega⟩

private def rightEnd (hc : c = 1 ∨ c = 2) (hl : l.length = c * m) (g : Fin m) :
    Fin (2 * l.length) :=
  ⟨2 * c * g.val + c, by rw [hl]; rcases hc with rfl | rfl <;> omega⟩

private lemma resolved_copies (hc : c = 1 ∨ c = 2) (hl : l.length = c * m)
    (choose : Resolution l.length) (X : Fin m → Bool)
    (hX : ∀ g, choose s(leftEnd hc hl g, rightEnd hc hl g) = X g) :
    Copies (placeFin hc hl) (canonGraph X) (resolved (singular (target c m l L)) choose) := by
  intro (x : Fin (2 * (2 * l.length))) (y : Fin (2 * (2 * l.length)))
  change ((singular (target c m l L)).Adj (forgetCopy (n := l.length) x)
      (forgetCopy (n := l.length) y) ∧
    (copyLabel x != copyLabel y) = choose s(forgetCopy x, forgetCopy y)) ↔ _
  rw [singular_adj]
  have mk (g : Fin m) (x y : Fin (2 * (2 * l.length)))
      (hx : (forgetCopy (n := l.length) x).val = 2 * c * g.val)
      (hy : (forgetCopy (n := l.length) y).val = 2 * c * g.val + c)
      (hs : (copyLabel x != copyLabel y) = X g) :
      ∃ u v, (canonGraph X).Adj u v ∧ placeFin hc hl u = x ∧ placeFin hc hl v = y := by
    have hg := g.isLt
    refine ⟨⟨4 * g.val + 2 * (x.val / 2 % 2), by omega⟩,
      ⟨4 * g.val + 1 + 2 * (y.val / 2 % 2), by omega⟩, ⟨?_, ?_⟩, Fin.ext ?_, Fin.ext ?_⟩
    · change (4 * g.val + 2 * (x.val / 2 % 2)) / 4 = (4 * g.val + 1 + 2 * (y.val / 2 % 2)) / 4
      omega
    · have hi : (⟨(4 * g.val + 2 * (x.val / 2 % 2)) / 4, by omega⟩ : Fin m) = g :=
        Fin.ext (by change _ / 4 = _; omega)
      change if X ⟨(4 * g.val + 2 * (x.val / 2 % 2)) / 4, _⟩ then _ else _
      rw [hi]
      have hs' : X g = true ↔ ¬ (x.val / 2 % 2 = 1 ↔ y.val / 2 % 2 = 1) := by
        rw [← hs, bne_iff_ne, ne_eq, copyLabel, copyLabel, Bool.eq_iff_iff, beq_iff_eq,
          beq_iff_eq]
      split_ifs with hx'
      · have := hs'.mp hx'
        dsimp only
        omega
      · have := not_not.mp (fun h => hx' (hs'.mpr h))
        refine ⟨by dsimp only; omega, fun h => ?_⟩
        have := congrArg Fin.val h
        dsimp only at this
        omega
    all_goals
      simp only [forgetCopy, forgetCopyIndex, placeFin, place] at hx hy ⊢
      rcases hc with rfl | rfl <;> norm_num at hx hy ⊢ <;> omega
  constructor
  · rintro ⟨⟨hne, g, hg, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩, hs⟩
    · refine mk ⟨g, hg⟩ x y hx hy (hs.trans ?_)
      rw [← hX]
      exact congrArg choose (congrArg₂ (fun p q => s(p, q)) (Fin.ext hx) (Fin.ext hy))
    · obtain ⟨v, u, h, hv, hu⟩ := mk ⟨g, hg⟩ y x hy hx (by
        rw [← hX, bne_comm, hs, Sym2.eq_swap]
        exact congrArg choose (congrArg₂ (fun p q => s(p, q)) (Fin.ext hy) (Fin.ext hx)))
      exact ⟨u, v, h.symm, hu, hv⟩
  · rintro ⟨u, v, ⟨hd, h⟩, rfl, rfl⟩
    have hu := u.isLt
    have hv := v.isLt
    have flip (u v : Fin (2 * (2 * m))) (hd : u.val / 4 = v.val / 4) (hu : u.val % 2 = 0)
        (hv : v.val % 2 = 1)
        (h : (u.val / 2 % 2 = v.val / 2 % 2) ↔ X ⟨u.val / 4, by omega⟩ = false) :
        ((forgetCopy (placeFin hc hl u)).val = 2 * c * (u.val / 4) ∧
          (forgetCopy (placeFin hc hl v)).val = 2 * c * (u.val / 4) + c) ∧
        (copyLabel (placeFin hc hl u) != copyLabel (placeFin hc hl v)) =
          choose s(forgetCopy (placeFin hc hl u), forgetCopy (placeFin hc hl v)) := by
      have e : (forgetCopy (placeFin hc hl u)).val = 2 * c * (u.val / 4) ∧
          (forgetCopy (placeFin hc hl v)).val = 2 * c * (u.val / 4) + c := by
        simp only [forgetCopy, forgetCopyIndex, placeFin, place]
        rcases hc with rfl | rfl <;> norm_num <;> omega
      refine ⟨e, ?_⟩
      have hs : choose s(forgetCopy (placeFin hc hl u), forgetCopy (placeFin hc hl v)) =
          X ⟨u.val / 4, by omega⟩ := by
        rw [← hX]
        exact congrArg choose (congrArg₂ (fun p q => s(p, q)) (Fin.ext e.1) (Fin.ext e.2))
      rw [hs]
      have lab (w : Fin (2 * (2 * m))) : copyLabel (placeFin hc hl w) = (w.val / 2 % 2 == 1) := by
        simp only [copyLabel, placeFin, place]
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        rcases hc with rfl | rfl
        · norm_num
        · norm_num
          omega
      rw [lab, lab]
      cases hxx : X ⟨u.val / 4, by omega⟩
      · have := h.mpr hxx
        rw [this]
        simp
      · have : ¬ u.val / 2 % 2 = v.val / 2 % 2 := fun hh => by simp [h.mp hh] at hxx
        rw [bne_iff_ne, ne_eq, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        omega
    have hne' : u ≠ v := by
      rintro rfl
      split_ifs at h
      · omega
      · exact h.2 rfl
    have hpar : (u.val % 2 = 0 ∧ v.val % 2 = 1) ∨ (v.val % 2 = 0 ∧ u.val % 2 = 1) := by
      have := fun hh => hne' (Fin.ext hh)
      split_ifs at h <;> omega
    have hsw : (u.val / 2 % 2 = v.val / 2 % 2) ↔ X ⟨u.val / 4, by omega⟩ = false := by
      have := fun hh => hne' (Fin.ext hh)
      split_ifs at h with hxx
      · simp only [hxx, Bool.true_eq_false, iff_false]
        omega
      · simp only [Bool.not_eq_true] at hxx
        simp only [hxx, iff_true]
        omega
    have hcp : 0 < c := by omega
    rcases hpar with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨e, hs⟩ := flip u v hd h₁ h₂ hsw
      refine ⟨⟨fun hh => ?_, u.val / 4, by omega, Or.inl e⟩, hs⟩
      have := congrArg Fin.val hh
      omega
    · have hi : (⟨v.val / 4, by omega⟩ : Fin m) = ⟨u.val / 4, by omega⟩ := Fin.ext hd.symm
      obtain ⟨e, hs⟩ := flip v u hd.symm h₁ h₂ (by rw [hi, ← hsw]; exact eq_comm)
      refine ⟨⟨fun hh => ?_, v.val / 4, by omega, Or.inr e⟩, ?_⟩
      · have := congrArg Fin.val hh
        omega
      · rw [bne_comm, hs, Sym2.eq_swap]

private structure Placeable (c m : ℕ) (l : List Bool) (L : List (ℕ × ℕ)) : Prop where
  factor : c = 1 ∨ c = 2
  length : l.length = c * m
  unary : ∀ b ∈ l, b = true
  nodup : L.Nodup
  edge : ∀ e ∈ L, e.1 < 2 * (2 * m) ∧ e.2 < 2 * (2 * m) ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ L
  perfect : IsPerfectGenome (edgeGraph (2 * (2 * m)) L)

private def LayoutFits (c : ℕ) : Layout → Prop
  | .linear => c = 2
  | .circular => c = 1
  | .unrestricted => True

namespace Placeable

private lemma dupCopies (h : Placeable c m l L) :
    Copies (placeFin h.factor h.length) (edgeGraph (2 * (2 * m)) L)
    (duplicated (target c m l L)) :=
  duplicated_copies h.factor h.length fun e he => ⟨(h.edge e he).1, (h.edge e he).2.1⟩

private lemma isGenome_singular (h : Placeable c m l L) : IsGenome (singular (target c m l L)) := by
  intro (x : Fin (2 * l.length)) (y : Fin (2 * l.length)) (z : Fin (2 * l.length)) hy hz
  obtain ⟨_, g, _, hg⟩ := (singular_adj x y).mp hy
  obtain ⟨_, k, _, hk⟩ := (singular_adj x z).mp hz
  apply Fin.ext
  rcases h.factor with rfl | rfl <;> omega

private lemma isGenome_duplicated (h : Placeable c m l L) :
    IsGenome (duplicated (target c m l L)) := by
  intro x y z hy hz
  obtain ⟨u, v, huv, rfl, rfl⟩ := (h.dupCopies x y).mp hy
  obtain ⟨u', w, huw, he, rfl⟩ := (h.dupCopies _ z).mp hz
  obtain rfl := placeFin_inj h.factor h.length he
  rw [h.perfect.1 _ _ _ huv huw]

private lemma singularList (h : Placeable c m l L) :
    IsAdjacencyList (2 * l.length) (target c m l L).2.1 := by
  have hc := h.factor
  have hl := h.length
  refine ⟨List.nodup_range.map fun g k hgk => ?_, fun e he => ?_⟩
  · simp only [Prod.mk.injEq] at hgk
    rcases hc with rfl | rfl <;> omega
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
    have := List.mem_range.mp hg
    rw [hl]
    rcases hc with rfl | rfl <;> dsimp only <;> omega

private lemma duplicatedList (h : Placeable c m l L) :
    IsAdjacencyList (4 * l.length) (target c m l L).2.2 := by
  refine ⟨h.nodup.map_on fun e he f hf hef => ?_, fun e he => ?_⟩
  · have hmem : sortPair (place c e.1, place c e.2) = (place c f.1, place c f.2) ∨
        sortPair (place c e.1, place c e.2) = (place c f.2, place c f.1) := by
      rw [hef]
      unfold sortPair
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases (sortPair_mem _).mp hmem with hh | hh <;> simp only [Prod.mk.injEq] at hh
    · exact Prod.ext (place_inj h.factor hh.1) (place_inj h.factor hh.2)
    · refine ((h.edge f hf).2.2.2 ?_).elim
      rw [← place_inj h.factor hh.1, ← place_inj h.factor hh.2]
      exact he
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    obtain ⟨h₁, h₂, h₃, _⟩ := h.edge f hf
    have p₁ := place_lt h.factor h.length h₁
    have p₂ := place_lt h.factor h.length h₂
    have hne : place c f.1 ≠ place c f.2 := fun hh => h₃ (place_inj h.factor hh)
    unfold sortPair
    split_ifs with hlt <;> dsimp only at hlt ⊢ <;> omega

private lemma layout (h : Placeable c m l L) {ℓ : Layout} (hℓ : LayoutFits c ℓ) :
    HasLayout ℓ (singular (target c m l L)) ∧ HasLayout ℓ (duplicated (target c m l L)) := by
  have hl := h.length
  match ℓ, hℓ with
  | .unrestricted, _ => exact ⟨trivial, trivial⟩
  | .circular, hc =>
    have hc : c = 1 := hc
    subst hc
    refine ⟨fun (x : Fin (2 * l.length)) hx => hx ?_, fun (x : Fin (2 * (2 * l.length))) hx =>
      hx ?_⟩
    · by_cases hp : x.val % 2 = 0
      · let y : Fin (2 * l.length) := ⟨x.val + 1, by omega⟩
        exact ⟨y, (singular_adj x y).mpr ⟨fun hh => by
          have := congrArg Fin.val hh
          dsimp only [y] at this
          omega, x.val / 2, by omega, Or.inl (by dsimp only [y]; omega)⟩⟩
      · let y : Fin (2 * l.length) := ⟨x.val - 1, by omega⟩
        exact ⟨y, (singular_adj x y).mpr ⟨fun hh => by
          have := congrArg Fin.val hh
          dsimp only [y] at this
          omega, x.val / 2, by omega, Or.inr (by dsimp only [y]; omega)⟩⟩
    · let u : Fin (2 * (2 * m)) := ⟨x.val, by omega⟩
      obtain ⟨v, hv⟩ := h.perfect.2 u
      exact ⟨_, (h.dupCopies _ _).mpr ⟨u, v, hv, rfl, rfl⟩⟩
  | .linear, hc =>
    have hc : c = 2 := hc
    subst hc
    have go {n : ℕ} (G : SimpleGraph (Fin (2 * n)))
        (hG : ∀ x y, G.Adj x y → x.val % 2 = 0) (x : Fin (2 * n)) :
        ∃ y, IsTelomere G y ∧ (G ⊔ geneLinks n).Reachable x y := by
      let y : Fin (2 * n) := ⟨2 * (x.val / 2) + 1, by omega⟩
      refine ⟨y, fun ⟨z, hz⟩ => ?_, ?_⟩
      · have := hG _ _ hz
        dsimp only [y] at this
        omega
      · by_cases hxy : x = y
        · rw [← hxy]
        · refine SimpleGraph.Adj.reachable (Or.inr ⟨hxy, Or.inl ?_⟩)
          dsimp only [y]
          omega
    refine ⟨go _ ?_, go _ ?_⟩
    · intro (x : Fin (2 * l.length)) (y : Fin (2 * l.length)) hxy
      obtain ⟨_, g, _, hg⟩ := (singular_adj x y).mp hxy
      omega
    · intro x y hxy
      obtain ⟨u, v, _, rfl, _⟩ := (h.dupCopies _ _).mp hxy
      change place 2 u.val % 2 = 0
      unfold place
      norm_num
      omega

private lemma wellFormed (h : Placeable c m l L) {ℓ : Layout} (hℓ : LayoutFits c ℓ) :
    WellFormed ℓ (target c m l L) :=
  ⟨h.unary, h.singularList, h.duplicatedList, h.isGenome_singular, h.isGenome_duplicated,
    h.layout hℓ⟩

private lemma cost (h : Placeable c m l L) (choose : Resolution l.length) (X : Fin m → Bool)
    (hX : ∀ g, choose s(leftEnd h.factor h.length g, rightEnd h.factor h.length g) = X g) :
    resolutionCost .unbounded (target c m l L) choose = 4 * (m : ℤ) -
      2 * Nat.card (edgeGraph (2 * (2 * m)) L ⊔ canonGraph X).ConnectedComponent := by
  have hX' := MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal.isPerfectGenome_canonGraph X
  have hs := score_copies (placeFin_inj h.factor h.length)
    (resolved_copies (L := L) h.factor h.length choose X hX) h.dupCopies hX'.2 h.perfect.2
  have hle : m ≤ l.length := by
    rw [h.length]
    rcases h.factor with rfl | rfl <;> omega
  rw [sup_comm] at hs
  refine (congrArg (fun t : ℕ => 4 * (l.length : ℤ) - (t : ℤ)) hs).trans ?_
  push_cast
  omega

private lemma feasible_iff (h : Placeable c m l L) {k : ℕ} (hk : k ≤ 2 * m) :
    (∃ choose, resolutionCost .unbounded (target c m l L) choose ≤ ((4 * m - 2 * k : ℕ) : ℤ)) ↔
      ∃ X : Fin m → Bool,
        k ≤ Nat.card (edgeGraph (2 * (2 * m)) L ⊔ canonGraph X).ConnectedComponent := by
  classical
  constructor
  · rintro ⟨(choose : Resolution l.length), hc⟩
    refine ⟨fun g => choose s(leftEnd h.factor h.length g, rightEnd h.factor h.length g), ?_⟩
    rw [h.cost choose _ fun _ => rfl] at hc
    omega
  · rintro ⟨X, hX⟩
    let choose : Resolution l.length := fun e => decide (∃ g : Fin m,
      e = s(leftEnd h.factor h.length g, rightEnd h.factor h.length g) ∧ X g = true)
    refine ⟨choose, ?_⟩
    rw [h.cost choose X fun g => ?_]
    · omega
    · rw [Bool.eq_iff_iff]
      simp only [choose, decide_eq_true_eq]
      constructor
      · rintro ⟨g', he, hg⟩
        have : g = g' := by
          have hc := h.factor
          rcases Sym2.eq_iff.mp he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
            have e₁ := congrArg Fin.val e₁ <;> have e₂ := congrArg Fin.val e₂ <;>
            simp only [leftEnd, rightEnd] at e₁ e₂ <;> apply Fin.ext <;>
            rcases hc with rfl | rfl <;> omega
        rwa [this]
      · exact fun hg => ⟨g, rfl, hg⟩

end Placeable

end Target

/-! ### Hardness -/

section Hardness

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
  (polyDecodable_nat polyDecodable_bool polyDecodable_prod polyDecodable_list)
open MetaMathlibExt.Complexity.NPComplete.DCJMedian (DCJMedianInstance numGenes genome)
open MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal

private lemma genome_eq {n m : ℕ} (hn : n = m) {G : SimpleGraph (Fin (2 * n))}
    {H : SimpleGraph (Fin (2 * m))}
    (h : ∀ u v : Fin (2 * n), G.Adj u v ↔ H.Adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩) :
    G = hn ▸ H := by
  subst hn
  ext u v
  exact h u v

private lemma ports_cover : ∀ p : Fin 60, (∃ e ∈ internalEdges, e.1 = p ∨ e.2 = p) ∨
    (∃ s, outPort s = p) ∨ ∃ s, inPort s = p := by
  decide

variable {n : ℕ} {es : List (ℕ × ℕ)}

private def network (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  networkIntList (colV n es.length) ++ colExtList n es

private lemma network_cover (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) {u : ℕ}
    (hu : u < 60 * colV n es.length) : ∃ e ∈ network n es, e.1 = u ∨ e.2 = u := by
  have hv : u / 60 < colV n es.length := by omega
  have ext (p : Fin (colV n es.length) × Fin 6) :
      extPair (colWire n es hb) p ∈ network n es :=
    List.mem_append_right _ ((colExtList_mem_iff hb _).mpr ⟨p, rfl⟩)
  rcases ports_cover ⟨u % 60, by omega⟩ with ⟨e, he, h⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
  · refine ⟨(60 * (u / 60) + e.1.val, 60 * (u / 60) + e.2.val), List.mem_append_left _
      (List.mem_flatMap.mpr ⟨u / 60, List.mem_range.mpr hv, List.mem_map_of_mem he⟩), ?_⟩
    refine h.imp (fun h => ?_) fun h => ?_ <;> have := congrArg Fin.val h <;>
      dsimp only at this ⊢ <;> omega
  · refine ⟨_, ext (⟨u / 60, hv⟩, s), Or.inl ?_⟩
    have := congrArg Fin.val hs
    dsimp only [extPair] at this ⊢
    omega
  · refine ⟨_, ext ((colWire n es hb).symm (⟨u / 60, hv⟩, s)), Or.inr ?_⟩
    have := congrArg Fin.val hs
    simp only [extPair, Equiv.apply_symm_apply]
    dsimp only at this
    omega

private def geneList (c : ℕ) (l : List Bool) : List Bool :=
  if c = 1 then l.take (l.length / 2) else l

private lemma placeable {c : ℕ} (hc : c = 1 ∨ c = 2)
    (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) :
    Placeable c (15 * colV n es.length) (geneList c (colInstance n es).1) (network n es) := by
  have hN : (colInstance n es).1.length = 2 * (15 * colV n es.length) := List.length_replicate
  obtain ⟨_, _, _, hnd, hedge, hg⟩ := (colInstance_spec n es hb).1
  have edge : ∀ e ∈ network n es, e.1 < 2 * (2 * (15 * colV n es.length)) ∧
      e.2 < 2 * (2 * (15 * colV n es.length)) ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ network n es := by
    intro e he
    have h := hedge e he
    rwa [show numGenes (colInstance n es) = 2 * (15 * colV n es.length) from hN] at h
  refine ⟨hc, ?_, ?_, hnd, edge, ?_, fun u => ?_⟩
  · unfold geneList
    rcases hc with rfl | rfl
    · rw [ite_eq_left rfl, List.length_take, hN]
      omega
    · rw [ite_eq_right (by decide), hN]
  · intro b hb
    have hm : b ∈ (colInstance n es).1 := by
      unfold geneList at hb
      split_ifs at hb
      · exact List.mem_of_mem_take hb
      · exact hb
    exact List.eq_of_mem_replicate hm
  · change IsGenome (edgeGraph (2 * (colInstance n es).1.length) (network n es)) at hg
    rwa [hN] at hg
  · obtain ⟨e, he, h⟩ := network_cover hb (u := u.val) (by omega)
    obtain ⟨h₁, h₂, hne, _⟩ := edge e he
    rcases h with h | h
    · have hm : (u.val, e.2) ∈ network n es := by rwa [← h]
      exact ⟨⟨e.2, h₂⟩, fun hh => hne (h.trans (congrArg Fin.val hh)), Or.inl hm⟩
    · have hm : (e.1, u.val) ∈ network n es := by rwa [← h]
      exact ⟨⟨e.1, h₁⟩, fun hh => hne ((congrArg Fin.val hh).symm.trans h.symm), Or.inr hm⟩

private lemma budget_bounds (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) :
    15 * colV n es.length ≤ colBudget n es.length ∧
      colBudget n es.length ≤ 3 * (15 * colV n es.length) := by
  have hle : es.length ≤ n * es.length := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · cases es with
      | nil => simp
      | cons e es => exact absurd (hb e (by simp)).1 (Nat.not_lt_zero _)
    · exact Nat.le_mul_of_pos_left _ hn
  have hV : colV n es.length = 54 * (n * es.length) + 111 * n := by
    unfold colV colQ
    ring
  have hB : colBudget n es.length = 2214 * (n * es.length) + 4567 * n + 12 * es.length := by
    unfold colBudget
    ring
  rw [hV, hB]
  omega

private lemma feasible_iff_cycles (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) :
    MetaMathlibExt.Complexity.NPComplete.DCJMedian.DCJMedianFeasible (colInstance n es) ↔
      ∃ X : Fin (15 * colV n es.length) → Bool,
        3 * (15 * colV n es.length) - colBudget n es.length ≤
          Nat.card (edgeGraph (2 * (2 * (15 * colV n es.length))) (network n es) ⊔
            canonGraph X).ConnectedComponent := by
  have hN : numGenes (colInstance n es) = 2 * (15 * colV n es.length) := List.length_replicate
  have hp := (placeable (n := n) (es := es) (Or.inl rfl) hb).perfect
  refine dcjMedianFeasible_iff_cycles (Nat.sub_le _ _) hN (genome_eq hN fun u v => ?_)
    (genome_eq hN fun u v => ?_) hp (genome_eq hN fun u v => ?_) ?_
  · change (u ≠ v ∧ ((u.val, v.val) ∈ pi1List _ ∨ (v.val, u.val) ∈ pi1List _)) ↔
      (u.val / 2 = v.val / 2 ∧ (⟨u.val, _⟩ : Fin _) ≠ ⟨v.val, _⟩)
    simp only [pi1List, List.mem_map, List.mem_range, Prod.mk.injEq, ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨hne, ⟨j, _, h⟩ | ⟨j, _, h⟩⟩ <;> exact ⟨by omega, hne⟩
    · rintro ⟨hd, hne⟩
      refine ⟨hne, ?_⟩
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact Or.inl ⟨u.val / 2, by omega, by omega, by omega⟩
      · exact Or.inr ⟨u.val / 2, by omega, by omega, by omega⟩
  · change (u ≠ v ∧ ((u.val, v.val) ∈ pi2List _ ∨ (v.val, u.val) ∈ pi2List _)) ↔
      (u.val / 4 = v.val / 4 ∧ u.val % 4 + v.val % 4 = 3)
    simp only [pi2List, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq, ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨_, ⟨j, _, h⟩ | ⟨j, _, h⟩⟩ <;> omega
    · rintro ⟨hd, hs⟩
      have hj : u.val / 4 < 15 * colV n es.length := by omega
      refine ⟨by omega, ?_⟩
      rcases Nat.lt_or_ge (u.val % 4) (v.val % 4) with hlt | hlt
      · exact Or.inl ⟨u.val / 4, hj, by omega⟩
      · exact Or.inr ⟨u.val / 4, hj, by omega⟩
  · simp only [genome, edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
    rfl
  · change colBudget n es.length = _
    have := budget_bounds hb
    omega

private def convert (c : ℕ) (i : DCJMedianInstance) : InstanceData × ℕ :=
  (target c (i.1.length / 2) (geneList c i.1) i.2.2.2.1, 2 * i.2.2.2.2 - i.1.length)

private lemma polyConvert (c : ℕ) : PolyRaw (convert c) := by
  have hr : PolyRaw fun i : DCJMedianInstance => List.range (i.1.length / 2) :=
    PolyRaw.congr (f := fun i => List.range (i.1.take (i.1.length / 2)).length) (by fun_prop)
      fun i => by rw [List.length_take, min_eq_left (Nat.div_le_self _ _)]
  unfold convert target geneList sortPair place
  fun_prop

private lemma convert_mem {c : ℕ} (hc : c = 1 ∨ c = 2) {layout : Layout}
    (hℓ : LayoutFits c layout) (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) :
    language layout .unbounded (bitEncode (convert c (colInstance n es))) = true ↔
      (edgeGraph n es).Colorable 3 := by
  have hp := placeable (n := n) (es := es) hc hb
  have hB := budget_bounds hb
  have hl : (colInstance n es).1.length = 2 * (15 * colV n es.length) := List.length_replicate
  have he : convert c (colInstance n es) =
      (target c (15 * colV n es.length) (geneList c (colInstance n es).1) (network n es),
        4 * (15 * colV n es.length) -
          2 * (3 * (15 * colV n es.length) - colBudget n es.length)) := by
    change (target c ((colInstance n es).1.length / 2) _ (network n es),
      2 * colBudget n es.length - (colInstance n es).1.length) = _
    rw [hl]
    congr 1
    · congr 1
      omega
    · omega
  rw [he]
  simp only [language, bitDecode_bitEncode, decide_eq_true_eq]
  rw [← (colInstance_spec n es hb).2, feasible_iff_cycles hb, ← hp.feasible_iff (by omega)]
  exact and_iff_right (hp.wellFormed hℓ)

private lemma satDec_red_language (layout : Layout) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (language layout .unbounded) := by
  obtain ⟨c, hc, hℓ⟩ : ∃ c, (c = 1 ∨ c = 2) ∧ LayoutFits c layout := by
    cases layout
    · exact ⟨2, Or.inr rfl, rfl⟩
    · exact ⟨1, Or.inl rfl, rfl⟩
    · exact ⟨1, Or.inl rfl, trivial⟩
  have cp := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have dp := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hd := (polyConvert c).decodeElim
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_prod cp (polyCanonical_prod cp (polyCanonical_prod cp polyCanonical_nat))))
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_prod dp (polyDecodable_prod dp (polyDecodable_prod dp polyDecodable_nat))))
    (([], [], []), 0)
  refine ⟨_, ((Cslib.Complexity.Karp.isPolyTime_reduceCol.comp Emit.isPolyTime_convF).comp
    hd).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  obtain ⟨n, es, hred, hb⟩ :=
    MetaMathlibExt.Complexity.NPComplete.GraphColoring.Hardness.reduceCol_range x
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol]
  simp only [Function.comp_apply, hred, Emit.convF_encodeE, bitDecode_bitEncode, Option.elim_some]
  rw [Bool.eq_iff_iff, convert_mem hc hℓ hb, Cslib.Complexity.Karp.col3Dec_encodeE_eq_true]
  exact and_iff_right fun e he => ⟨(hb e he).1, (hb e he).2.1⟩

end Hardness

/-- **The double-cut-and-join case.** Counting cycles and even paths of any length gives
an NP-complete threshold problem in both pure layouts and with no layout restriction.
Source: Cunha et al., arXiv:2411.01691, Section 5 and Theorem 3, including Tannier,
Zheng and Sankoff's antecedent for circular genomes (doi:10.1186/1471-2105-10-120). -/
public theorem unbounded_npComplete (layout : Layout) :
    Cslib.Complexity.NPComplete (language layout .unbounded) :=
  ⟨language_mem_NP layout, fun A hA =>
    (Cslib.Complexity.CookLevin.Hardness.satDec_npHard A hA).trans (satDec_red_language layout)⟩

end Cslib.Bioinformatics.SigmaKDoubleDistance
