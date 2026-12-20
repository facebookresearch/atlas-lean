/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Subadditive
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Set.Card.Arithmetic
import MathlibExt.Combinatorics.SimpleGraph.Expander

/-!
# Growth of the number of minimal vertex cuts

An elementary bound suffices here: a minimal cut is the external neighbourhood of either
side of any separation it leaves. One of the three parts has size at most a third of the
order of the graph. Count such parts by weighting the binomial expansion.

For convergence, adjoin two terminals. Count only cuts that leave exactly two components,
one at each terminal: these cuts compose in parallel. For an arbitrary minimal cut, scan the
vertices until all surviving components have been met. The last component met can be joined
to one terminal and all the earlier ones to the other, using only the scan position as data.
This gives a supermultiplicative count with the same exponential rate.

## References

The problem statement is from UnsolvedMath record UM-30006742 (`EP-150`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0 (not read; unverified). Original problem: T. F. Bloom,
Erdős Problems, Problem #150, https://www.erdosproblems.com/150 (not read; unverified).
The statement was compared with `ErdosProblems/150.lean`, `erdos_150` in Formal Conjectures
(not read; unverified). No code was imported from that formalization.

The problem's bibliography credits D. Bradač for convergence, *On a question of Erdős and
Nešetřil about minimal cuts in a graph*, arXiv:2409.02974 (2024),
https://arxiv.org/abs/2409.02974 (not read; unverified). For stronger bounds it cites
F. V. Fomin, D. Kratsch, I. Todinca and Y. Villanger, *Exact algorithms for treewidth and
minimum fill-in*, SIAM J. Comput. 38 (2008), 1058–1079 (not read; unverified), and
F. V. Fomin and Y. Villanger, *Treewidth computation and extremal combinatorics*,
Combinatorica 32 (2012), 289–308 (not read; unverified). The problem entry also credits
Gaspers and Mackenzie for a lower bound, https://www.erdosproblems.com/150 (not read; unverified).
The arguments below are derived here.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.MinimalVertexCutsGrowthErdosProblem150Wanted

open Filter SimpleGraph

/-- `T` is a minimal cut of `G`: removing `T` disconnects `G`, and removing any proper subset of
`T` does not. -/
def IsMinimalCut {V : Type*} (G : SimpleGraph V) (T : Set V) : Prop :=
  ¬ (G.induce Tᶜ).Preconnected ∧ ∀ S ⊂ T, (G.induce Sᶜ).Preconnected

/-- `c(n)`: the maximum number of minimal cuts of a graph on `n` vertices. -/
noncomputable def maxMinimalCuts (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin n), {T : Set (Fin n) | IsMinimalCut G T}.ncard = k}

/-- Erdős Problem 150: `c(n)^{1/n} → α` for some `α < 2`. -/
def minimalCutsExponentialRateBelowTwo : Prop :=
  ∃ α : ℝ, α < 2 ∧ Tendsto (fun n : ℕ => (maxMinimalCuts n : ℝ) ^ (1 / (n : ℝ))) atTop (nhds α)

variable {V W : Type} {n : ℕ}

-- Work on the original vertex type throughout: colours at deleted vertices are immaterial.
private def LocallyConstantOff (G : SimpleGraph V) (T : Set V) (f : V → Prop) : Prop :=
  ∀ x ∉ T, ∀ y ∉ T, G.Adj x y → f x = f y

private lemma preconnected_iff_constant (G : SimpleGraph V) (T : Set V) :
    (G.induce Tᶜ).Preconnected ↔
      ∀ f, LocallyConstantOff G T f → ∀ x ∉ T, ∀ y ∉ T, f x = f y := by
  constructor
  · intro h f hf x hx y hy
    suffices ∀ u v : ↥Tᶜ, (G.induce Tᶜ).Reachable u v → f u = f v from
      this ⟨x, hx⟩ ⟨y, hy⟩ (h _ _)
    intro u v huv
    rw [reachable_iff_reflTransGen] at huv
    induction huv with
    | refl => rfl
    | @tail v w _ edge ih => exact ih.trans (hf v v.2 w w.2 edge)
  · intro h u v
    let f (x : V) := ∃ hx : x ∈ Tᶜ, (G.induce Tᶜ).Reachable u ⟨x, hx⟩
    have hf : LocallyConstantOff G T f := by
      intro x hx y hy hxy
      have edge : (G.induce Tᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
      exact propext ⟨fun ⟨_, p⟩ => ⟨hy, p.trans edge.reachable⟩,
        fun ⟨_, p⟩ => ⟨hx, p.trans edge.symm.reachable⟩⟩
    have hv : f v := (h f hf u u.2 v v.2) ▸ (show f u from ⟨u.2, .refl _⟩)
    exact hv.choose_spec

private lemma cut_counts_bdd (n : ℕ) :
    BddAbove {k : ℕ | ∃ G : SimpleGraph (Fin n), {T | IsMinimalCut G T}.ncard = k} := by
  refine ⟨Nat.card (Set (Fin n)), ?_⟩
  rintro k ⟨G, rfl⟩
  exact Set.ncard_le_card _

private lemma exists_maximizer (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), {T | IsMinimalCut G T}.ncard = maxMinimalCuts n :=
  Nat.sSup_mem (s := {k : ℕ | ∃ G : SimpleGraph (Fin n), {T | IsMinimalCut G T}.ncard = k})
    ⟨_, ⊥, rfl⟩ (cut_counts_bdd n)

/-! ### Encoding a cut by a small set -/

private lemma boundary_eq_cut {G : SimpleGraph V} {T A : Set V} (hT : IsMinimalCut G T)
    (hA : A.Nonempty) (hsub : A ⊂ Tᶜ) (hsep : G.externalNeighborSet A ⊆ T) :
    G.externalNeighborSet A = T := by
  refine hsep.eq_of_not_ssubset fun hlt => ?_
  have hc := (preconnected_iff_constant _ _).mp (hT.2 _ hlt)
  have hf : LocallyConstantOff G (G.externalNeighborSet A) (· ∈ A) := by
    intro x hx y hy hxy
    exact propext ⟨fun ax => by_contra fun ny => hy ⟨ny, x, ax, hxy⟩,
      fun ay => by_contra fun nx => hx ⟨nx, y, ay, hxy.symm⟩⟩
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy, hny⟩ := (Set.ssubset_iff_of_subset hsub.1).mp hsub
  exact hny ((hc _ hf x (fun h => h.1 hx) y (fun h => hy (hsep h))).mp hx)

private lemma small_encoding {G : SimpleGraph (Fin n)} {T : Set (Fin n)} (hT : IsMinimalCut G T) :
    3 * T.ncard ≤ n ∨ ∃ A, 3 * A.ncard ≤ n ∧ G.externalNeighborSet A = T := by
  have hd := hT.1
  rw [preconnected_iff_constant] at hd
  push Not at hd
  obtain ⟨f, hf, x, hx, y, hy, hxy⟩ := hd
  let side (p : Prop) := {z | z ∉ T ∧ f z = p}
  have boundary (u v : Fin n) (hu : u ∉ T) (hv : v ∉ T) (hne : f u ≠ f v) :
      G.externalNeighborSet (side (f u)) = T := by
    apply boundary_eq_cut (A := side (f u)) hT ⟨u, hu, rfl⟩
    · exact ⟨fun _ hz => hz.1, fun h => hne (h hv).2.symm⟩
    · rintro z ⟨hz, w, hw, hwz⟩
      by_contra hn
      exact hz ⟨hn, (hf w hw.1 z hn hwz).symm.trans hw.2⟩
  have disj : Disjoint (side (f x)) (side (f y)) :=
    Set.disjoint_left.mpr fun _ a b => hxy (a.2.symm.trans b.2)
  have hs : side (f x) ∪ side (f y) ⊆ Tᶜ := fun _ h => h.elim And.left And.left
  have hsize := Set.ncard_le_ncard hs
  rw [Set.ncard_union_eq disj] at hsize
  have htotal := Set.ncard_add_ncard_compl T
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at htotal
  by_cases ht : 3 * T.ncard ≤ n
  · exact .inl ht
  by_cases ha : 3 * (side (f x)).ncard ≤ n
  · exact .inr ⟨_, ha, boundary x y hx hy hxy⟩
  exact .inr ⟨_, by omega, boundary y x hy hx hxy.symm⟩

-- With weights 4/9 and 3/2, every set of size at most n/3 has weight at least one.
private lemma small_sets_bound (n : ℕ) :
    ({A : Set (Fin n) | 3 * A.ncard ≤ n}.ncard : ℝ) ≤ (35 / 18 : ℝ) ^ n := by
  classical
  let F := Finset.univ.filter fun A : Finset (Fin n) => 3 * A.card ≤ n
  have hF : {A : Set (Fin n) | 3 * A.ncard ≤ n}.ncard ≤ F.card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun A => A.toFinset) ?_ ?_
    · intro A hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa only [Set.mem_ofPred_eq, Set.ncard_eq_toFinset_card'] using hA⟩
    · intro A _ B _ h
      simpa using congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) h
  let w (A : Finset (Fin n)) := (4 / 9 : ℝ) ^ A.card * (3 / 2 : ℝ) ^ Aᶜ.card
  have hw (A : Finset (Fin n)) (hA : A ∈ F) : 1 ≤ w A := by
    have h := (Finset.mem_filter.mp hA).2
    have hc : 2 * A.card ≤ Aᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
    calc
      (1 : ℝ) = (4 / 9 : ℝ) ^ A.card * (3 / 2 : ℝ) ^ (2 * A.card) := by
        rw [pow_mul, ← mul_pow]
        norm_num
      _ ≤ w A := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hc) (by positivity)
  calc
    _ ≤ (F.card : ℝ) := by exact_mod_cast hF
    _ ≤ ∑ A ∈ F, w A := by simpa using F.card_nsmul_le_sum w 1 hw
    _ ≤ ∑ A, w A := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
      fun A _ _ => by unfold w; positivity
    _ = _ := by
      simpa only [w, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        show (4 / 9 : ℝ) + 3 / 2 = 35 / 18 by norm_num] using
        (Fintype.prod_add (fun _ : Fin n => (4 / 9 : ℝ)) (fun _ => 3 / 2)).symm

private lemma cuts_bound (n : ℕ) : (maxMinimalCuts n : ℝ) ≤ 2 * (35 / 18 : ℝ) ^ n := by
  obtain ⟨G, hG⟩ := exists_maximizer n
  let F := {A : Set (Fin n) | 3 * A.ncard ≤ n}
  have hs : {T | IsMinimalCut G T} ⊆ F ∪ G.externalNeighborSet '' F :=
    fun _ hT => small_encoding hT
  have h : maxMinimalCuts n ≤ F.ncard + F.ncard := by
    rw [← hG]
    exact (Set.ncard_le_ncard hs).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add_left Set.ncard_image_le _))
  rw [two_mul]
  exact (show (maxMinimalCuts n : ℝ) ≤ F.ncard + (F.ncard : ℝ) by exact_mod_cast h).trans
    (add_le_add (small_sets_bound n) (small_sets_bound n))

/-! ### Parallel composition

The sets `L` and `R` give the neighbours of two extra, nonadjacent terminals. A colouring
constant along surviving edges must match the colours `a` and `b` at their neighbours.
-/

private def Fits (G : SimpleGraph V) (L R T : Set V) (f : V → Prop) (a b : Prop) : Prop :=
  LocallyConstantOff G T f ∧ (∀ x ∉ T, x ∈ L → f x = a) ∧ (∀ x ∉ T, x ∈ R → f x = b)

-- The first condition separates the terminals. The second says that joining them, or
-- restoring any nonempty part of the cut, connects the entire remaining graph.
private def TerminalCut (G : SimpleGraph V) (L R T : Set V) : Prop :=
  (∃ f, Fits G L R T f True False) ∧
    ∀ S ⊆ T, ∀ f a b, Fits G L R S f a b → a = b ∨ ¬ T ⊆ S →
      a = b ∧ ∀ x ∉ S, f x = a

private def sumSet (A : Set V) (B : Set W) : Set (V ⊕ W) :=
  {z | Sum.elim (· ∈ A) (· ∈ B) z}

private lemma parallel {G : SimpleGraph V} {H : SimpleGraph W} {L R T : Set V} {L' R' T' : Set W}
    (h : TerminalCut G L R T) (h' : TerminalCut H L' R' T') :
    TerminalCut (G ⊕g H) (sumSet L L') (sumSet R R') (sumSet T T') := by
  constructor
  · obtain ⟨f, hf⟩ := h.1
    obtain ⟨g, hg⟩ := h'.1
    refine ⟨Sum.elim f g, ?_, ?_, ?_⟩
    · rintro (x | x) hx (y | y) hy hxy
      · exact hf.1 x hx y hy hxy
      · simp at hxy
      · simp at hxy
      · exact hg.1 x hx y hy hxy
    · rintro (x | x) hx
      · exact hf.2.1 x hx
      · exact hg.2.1 x hx
    · rintro (x | x) hx
      · exact hf.2.2 x hx
      · exact hg.2.2 x hx
  · intro S hS f a b hf hc
    have left := h.2 (Sum.inl ⁻¹' S) (fun _ hx => hS hx) (f ∘ Sum.inl) a b
      ⟨fun x hx y hy => hf.1 (.inl x) hx (.inl y) hy, fun x => hf.2.1 (.inl x),
        fun x => hf.2.2 (.inl x)⟩
    have right := h'.2 (Sum.inr ⁻¹' S) (fun _ hx => hS hx) (f ∘ Sum.inr) a b
      ⟨fun x hx y hy => hf.1 (.inr x) hx (.inr y) hy, fun x => hf.2.1 (.inr x),
        fun x => hf.2.2 (.inr x)⟩
    have hab : a = b := by
      by_contra hn
      apply hc.resolve_left hn
      rintro (x | x) hx
      · by_contra nx
        exact hn (left (.inr fun sub => nx (sub hx))).1
      · by_contra nx
        exact hn (right (.inr fun sub => nx (sub hx))).1
    refine ⟨hab, ?_⟩
    rintro (x | x) hx
    · exact (left (.inl hab)).2 x hx
    · exact (right (.inl hab)).2 x hx

-- Maximise over arbitrary finite types of the right size so composition needs no relabelling.
private def terminalCounts (n : ℕ) : Set ℕ :=
  {k | ∃ (V : Type) (_ : Fintype V), Fintype.card V = n ∧
    ∃ (G : SimpleGraph V) (L R : Set V), {T | TerminalCut G L R T}.ncard = k}

private noncomputable def best (n : ℕ) : ℕ := sSup (terminalCounts n)

private lemma counts_bound (n : ℕ) : 2 ^ n ∈ upperBounds (terminalCounts n) := by
  rintro k ⟨V, inst, hn, G, L, R, rfl⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_set, hn] using
    Set.ncard_le_card {T | TerminalCut G L R T}

private lemma count_le_best [Fintype V] (hn : Fintype.card V = n) (G : SimpleGraph V)
    (L R : Set V) : {T | TerminalCut G L R T}.ncard ≤ best n :=
  le_csSup (show BddAbove (terminalCounts n) from ⟨_, counts_bound n⟩) ⟨V, _, hn, G, L, R, rfl⟩

private lemma best_mem (n : ℕ) : best n ∈ terminalCounts n :=
  Nat.sSup_mem ⟨_, Fin n, inferInstance, Fintype.card_fin n, ⊥, ∅, ∅, rfl⟩ ⟨_, counts_bound n⟩

private lemma best_pos (n : ℕ) : 0 < best n := by
  refine lt_of_lt_of_le ?_ (count_le_best (Fintype.card_fin n) ⊥ Set.univ ∅)
  rw [Set.ncard_pos]
  refine ⟨∅, ⟨fun _ => True, fun _ _ _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ h => h.elim⟩, ?_⟩
  intro S _ f a b hf h
  exact ⟨h.resolve_right (not_not.mpr (Set.empty_subset _)), fun x hx => hf.2.1 x hx trivial⟩

private lemma best_mul_le (m n : ℕ) : best m * best n ≤ best (m + n) := by
  obtain ⟨V, instV, hm, G, L, R, hG⟩ := best_mem m
  obtain ⟨W, instW, hn, H, L', R', hH⟩ := best_mem n
  rw [← hG, ← hH, ← Set.ncard_prod]
  refine le_trans ?_ (count_le_best (by rw [Fintype.card_sum, hm, hn]) (G ⊕g H)
    (sumSet L L') (sumSet R R'))
  refine Set.ncard_le_ncard_of_injOn (fun p => sumSet p.1 p.2)
    (fun _ hp => parallel hp.1 hp.2) ?_
  intro p _ q _ he
  exact Prod.ext (congrArg (fun S => Sum.inl ⁻¹' S) he) (congrArg (fun S => Sum.inr ⁻¹' S) he)

/-! ### Comparison with the original count -/

private lemma count_le_max [Fintype V] (hn : Fintype.card V = n) (G : SimpleGraph V) :
    {T | IsMinimalCut G T}.ncard ≤ maxMinimalCuts n := by
  let e := G.overFinIso hn
  have conn (S : Set (Fin n)) : (G.induce (e ⁻¹' S)ᶜ).Preconnected ↔
      ((G.overFin hn).induce Sᶜ).Preconnected :=
    (e.induce (s := (e ⁻¹' S)ᶜ) (t := Sᶜ) (by
      rw [← Set.preimage_compl]
      exact e.bijective.bijOn_preimage)).preconnected_iff
  refine le_trans (b := {S | IsMinimalCut (G.overFin hn) S}.ncard) ?_
    (le_csSup (cut_counts_bdd n) ⟨_, rfl⟩)
  refine Set.ncard_le_ncard_of_injOn (Set.image e) ?_ (Set.image_injective.mpr e.injective).injOn
  intro T hT
  have hpre : e ⁻¹' (e '' T) = T := Set.preimage_image_eq _ e.injective
  refine ⟨fun h => hT.1 (hpre ▸ (conn _).mpr h), fun S hS => (conn S).mp (hT.2 _ ?_)⟩
  refine ⟨hpre ▸ Set.preimage_mono hS.1, fun h => hS.2 ?_⟩
  exact Set.image_subset_iff.mpr h

private def withTerminals (G : SimpleGraph V) (L R : Set V) : SimpleGraph (V ⊕ Bool) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr false | .inr false, .inl x => x ∈ L
    | .inl x, .inr true | .inr true, .inl x => x ∈ R
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (x | _ | _) (y | _ | _)
    · exact G.adj_symm
    all_goals exact id⟩
  loopless := ⟨by
    rintro (x | _ | _)
    · exact G.loopless.irrefl x
    all_goals exact id⟩

private lemma terminal_is_cut {G : SimpleGraph V} {L R T : Set V} (h : TerminalCut G L R T) :
    IsMinimalCut (withTerminals G L R) (sumSet T ∅) := by
  constructor
  · obtain ⟨f, hf⟩ := h.1
    let g := Sum.elim f (fun b : Bool => b = false)
    have hg : LocallyConstantOff (withTerminals G L R) (sumSet T ∅) g := by
      rintro (x | _ | _) hx (y | _ | _) hy hxy
      · exact hf.1 x hx y hy hxy
      · simpa [g] using hf.2.1 x hx hxy
      · simpa [g] using hf.2.2 x hx hxy
      · simpa [g] using (hf.2.1 y hy hxy).symm
      · exact False.elim hxy
      · exact False.elim hxy
      · simpa [g] using (hf.2.2 y hy hxy).symm
      · exact False.elim hxy
      · exact False.elim hxy
    intro hc
    have := (preconnected_iff_constant _ _).mp hc g hg (.inr false) (fun h => h)
      (.inr true) (fun h => h)
    simp [g] at this
  · intro S hS
    rw [preconnected_iff_constant]
    intro g hg
    have hm (b : Bool) : Sum.inr b ∉ S := fun h => hS.1 h
    have hs : Sum.inl ⁻¹' S ⊂ T := by
      refine ⟨fun _ hx => hS.1 hx, fun hsub => hS.2 ?_⟩
      rintro (x | b) hx
      · exact hsub hx
      · exact False.elim hx
    obtain ⟨he, hconst⟩ := h.2 _ hs.1 (g ∘ Sum.inl) (g (.inr false)) (g (.inr true))
      ⟨fun x hx y hy => hg (.inl x) hx (.inl y) hy,
        fun x hx => hg (.inl x) hx _ (hm false), fun x hx => hg (.inl x) hx _ (hm true)⟩
      (.inr hs.2)
    have all (x : V ⊕ Bool) (hx : x ∉ S) : g x = g (.inr false) := by
      rcases x with x | (_ | _)
      · exact hconst x hx
      · rfl
      · exact he.symm
    exact fun x hx y hy => (all x hx).trans (all y hy).symm

private lemma best_le_cuts (n : ℕ) : best n ≤ maxMinimalCuts (n + 2) := by
  obtain ⟨V, inst, hn, G, L, R, hG⟩ := best_mem n
  rw [← hG]
  refine le_trans ?_ (count_le_max (by simp [hn]) (withTerminals G L R))
  refine Set.ncard_le_ncard_of_injOn (fun T => sumSet T ∅) (fun _ h => terminal_is_cut h) ?_
  intro T _ U _ h
  exact congrArg (fun S => Sum.inl ⁻¹' S) h

-- Find the first initial segment meeting every component of the graph left by T.
-- A segment does so exactly when constancy on it implies constancy everywhere.
private lemma cut_to_terminal {G : SimpleGraph (Fin n)} {T : Set (Fin n)} (h : IsMinimalCut G T) :
    ∃ q, TerminalCut G (Set.Iio q) {q} T := by
  classical
  let covers (k : ℕ) := ∀ f, LocallyConstantOff G T f → ∀ a : Prop,
    (∀ x ∉ T, x.val < k → f x = a) → ∀ x ∉ T, f x = a
  have hn : covers n := fun _ _ _ hp x hx => hp x hx x.isLt
  have ex : ∃ k, covers k := ⟨n, hn⟩
  have hz : ¬ covers 0 := by
    intro h0
    apply h.1
    rw [preconnected_iff_constant]
    exact fun f hf x hx y _ => h0 f hf (f y) (fun _ _ hlt => (Nat.not_lt_zero _ hlt).elim) x hx
  obtain ⟨k, he⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find ex ≠ 0 from fun he => hz (he ▸ Nat.find_spec ex))
  have hc : covers k.succ := he ▸ Nat.find_spec ex
  have hprev : ¬ covers k := Nat.find_min ex (by omega)
  have hk : k < n := by have := Nat.find_min' ex hn; omega
  let q : Fin n := ⟨k, hk⟩
  have split (x : Fin n) (hx : x.val < k + 1) : x < q ∨ x = q :=
    lt_or_eq_of_le (show x.val ≤ q.val from Nat.le_of_lt_succ hx)
  unfold covers at hprev
  push Not at hprev
  obtain ⟨f, hf, a, ha, y, hy, hne⟩ := hprev
  have hq : q ∉ T ∧ f q ≠ a := by
    by_contra bad
    apply hne
    refine hc f hf a ?_ y hy
    intro x hx hlt
    rcases split x hlt with lt | rfl
    · exact ha x hx lt
    · exact by_contra fun hne => bad ⟨hx, hne⟩
  have earlier : ∃ x ∉ T, x < q := by
    by_contra hn
    apply h.1
    rw [preconnected_iff_constant]
    intro g hg x hx y hy
    have hg' := hc g hg (g q) (by
      intro z hz hlt
      rcases split z hlt with lt | rfl
      · exact (hn ⟨z, hz, lt⟩).elim
      · rfl)
    exact (hg' x hx).trans (hg' y hy).symm
  obtain ⟨u, hu, huq⟩ := earlier
  refine ⟨q, ⟨fun x => f x = a, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    exact congrArg (· = a) (hf x hx y hy hxy)
  · exact fun x hx hlt => eq_true (ha x hx hlt)
  · rintro x _ (rfl : x = q)
    exact eq_false hq.2
  · intro S hs g b c hg cond
    by_cases hts : T ⊆ S
    · obtain rfl := hs.antisymm hts
      have heq := cond.resolve_right (not_not.mpr hts)
      refine ⟨heq, hc g hg.1 b ?_⟩
      intro x hx hlt
      rcases split x hlt with lt | rfl
      · exact hg.2.1 x hx lt
      · exact (hg.2.2 _ hx rfl).trans heq.symm
    · have con := (preconnected_iff_constant _ _).mp (h.2 _ ⟨hs, hts⟩) g hg.1
      have hu' : u ∉ S := fun hu' => hu (hs hu')
      have hq' : q ∉ S := fun hq' => hq.1 (hs hq')
      have all (x) (hx : x ∉ S) := (con x hx u hu').trans (hg.2.1 u hu' huq)
      exact ⟨(all q hq').symm.trans (hg.2.2 q hq' rfl), all⟩

private lemma cuts_le_best (n : ℕ) : maxMinimalCuts n ≤ n * best n := by
  obtain ⟨G, hG⟩ := exists_maximizer n
  let F := fun q : Fin n => {T | TerminalCut G (Set.Iio q) {q} T}
  have hs : {T | IsMinimalCut G T} ⊆ ⋃ q, F q :=
    fun _ hT => Set.mem_iUnion.mpr (cut_to_terminal hT)
  calc
    _ = _ := hG.symm
    _ ≤ _ := Set.ncard_le_ncard hs
    _ ≤ _ := Set.ncard_iUnion_le_of_fintype F
    _ ≤ ∑ _q : Fin n, best n := Finset.sum_le_sum fun q _ =>
      count_le_best (Fintype.card_fin n) G (Set.Iio q) {q}
    _ = _ := by simp

/-! ### Taking roots -/

private lemma best_limit :
    ∃ α : ℝ, Tendsto (fun n : ℕ => (best n : ℝ) ^ (1 / (n : ℝ))) atTop (nhds α) := by
  let u (n : ℕ) := -Real.log (best n)
  have hp (n : ℕ) : 0 < (best n : ℝ) := by exact_mod_cast best_pos n
  have hu : Subadditive u := by
    intro m n
    dsimp only [u]
    rw [← neg_add, ← Real.log_mul (hp m).ne' (hp n).ne']
    exact neg_le_neg (Real.log_le_log (mul_pos (hp m) (hp n)) (by exact_mod_cast best_mul_le m n))
  have hb : BddBelow (Set.range fun n : ℕ => u n / n) := by
    refine ⟨-Real.log 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · simpa [hn] using Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have h : (best n : ℝ) ≤ 2 ^ n := by exact_mod_cast counts_bound n (best_mem n)
    have hl := Real.log_le_log (hp n) h
    rw [Real.log_pow, mul_comm] at hl
    rw [le_div_iff₀ (by positivity : 0 < (n : ℝ)), neg_mul]
    exact neg_le_neg hl
  refine ⟨_, (hu.tendsto_lim hb).neg.rexp.congr fun n => ?_⟩
  simp [u, Real.rpow_def_of_pos (hp n), div_eq_mul_inv]

private lemma cuts_limit {α : ℝ}
    (hb : Tendsto (fun n : ℕ => (best n : ℝ) ^ (1 / (n : ℝ))) atTop (nhds α)) :
    Tendsto (fun n : ℕ => (maxMinimalCuts n : ℝ) ^ (1 / (n : ℝ))) atTop (nhds α) := by
  have upper : Tendsto (fun n : ℕ => ((n : ℝ) * best n) ^ (1 / (n : ℝ))) atTop (nhds α) := by
    simpa only [Function.comp_def, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), one_mul]
      using (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).mul hb
  have ratio : Tendsto (fun n : ℕ => 1 - 2 / ((n : ℝ) + 2)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
  have lower : Tendsto (fun n : ℕ => (best n : ℝ) ^ (1 / ((n + 2 : ℕ) : ℝ))) atTop (nhds α) := by
    have t := hb.rpow ratio (.inr zero_lt_one)
    rw [Real.rpow_one] at t
    refine t.congr' ((eventually_ne_atTop 0).mono fun n hn => ?_)
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    field_simp
    ring
  apply (tendsto_add_atTop_iff_nat 2).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower
    ((tendsto_add_atTop_iff_nat 2).mpr upper) ?_ ?_
  · exact Eventually.of_forall fun n => Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast best_le_cuts n) (by positivity)
  · exact Eventually.of_forall fun n => Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast cuts_le_best (n + 2)) (by positivity)

/-- **Resolution of Erdős Problem 150.** For a simple graph, a minimal cut is an
inclusion-minimal set of vertices whose deletion leaves two vertices joined by no path.
In particular a graph with at most one vertex counts as connected. Let $c(n)$ be the largest
number of minimal cuts of a simple graph on $\{0, \ldots, n-1\}$. Then there is a real number
$\alpha < 2$ such that $c(n)^{1/n} \to \alpha$ as $n \to \infty$. -/
public theorem minimalCutsExponentialRateBelowTwo_holds : minimalCutsExponentialRateBelowTwo := by
  obtain ⟨α, hb⟩ := best_limit
  have hc := cuts_limit hb
  refine ⟨α, ?_, hc⟩
  have t : Tendsto (fun n : ℕ => (2 : ℝ) ^ (1 / (n : ℝ)) * (35 / 18)) atTop
      (nhds (35 / 18)) := by
    have h : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht := (tendsto_const_nhds (x := (2 : ℝ))).rpow h (.inl (by norm_num))
    simpa using ht.mul_const (35 / 18)
  refine lt_of_le_of_lt (le_of_tendsto_of_tendsto hc t ?_) (by norm_num)
  filter_upwards [eventually_ne_atTop 0] with n hn
  have h := Real.rpow_le_rpow (by positivity) (cuts_bound n) (by positivity : 0 ≤ 1 / (n : ℝ))
  rw [one_div]
  rwa [Real.mul_rpow (by norm_num) (by positivity), one_div,
    Real.pow_rpow_inv_natCast (by norm_num) hn] at h

end MathlibExt.GraphTheory.MinimalVertexCutsGrowthErdosProblem150Wanted
