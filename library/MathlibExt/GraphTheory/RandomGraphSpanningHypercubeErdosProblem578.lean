/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.Combinatorics.SimpleGraph.HypercubeExtremal

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spanning hypercubes in random graphs (Erdős Problem 578)

Erdős Problem 578 (Erdős and Bollobás): if `G` is a random graph on `2^d` vertices, including each
edge with probability `1/2`, then `G` almost surely contains a copy of `Q_d`, the `d`-dimensional
hypercube.

## Main result

* `randomGraphContainsHypercube_holds`: the probability tends to `1` as `d` tends to infinity.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.RandomGraphSpanningHypercubeErdosProblem578Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #578, https://www.erdosproblems.com/578 (status
PROVED). UnsolvedMath record UM-30006937 (`EP-578`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

With edge probability `1/2` all labelled graphs on `Fin (2^d)` are equally likely, so the
probability is the proportion of those graphs that contain `Q_d` as a subgraph, not necessarily
induced (`SimpleGraph.IsContained`); almost surely means that this tends to `1` as `d → ∞`. `Q_d` is
MathlibExt's `SimpleGraph.hypercubeGraph d`, the graph on `Fin d → Bool` joining vectors that differ
in exactly one coordinate. Compared with the
formal-conjectures statement `ErdosProblems/578.lean` (equivalent, with counting in place of
formal-conjectures' `binomialRandom`; no code imported).
-/

open Classical in
/-- The probability that the random graph `G(2^d, 1/2)` contains a copy of `Q_d`: the proportion
of the graphs on the vertex set `Fin (2 ^ d)` that contain `Q_d` as a (not necessarily induced)
subgraph. -/
noncomputable def hypercubeContainmentProbability (d : ℕ) : ℝ :=
  ((Finset.univ.filter fun G : SimpleGraph (Fin (2 ^ d)) =>
      (SimpleGraph.hypercubeGraph d).IsContained G).card : ℝ) /
    Fintype.card (SimpleGraph (Fin (2 ^ d)))

/-- Erdős Problem 578 (Erdős and Bollobás): the random graph `G(2^d, 1/2)` contains a copy of
`Q_d` with probability tending to `1` as `d → ∞`. -/
def randomGraphContainsHypercube : Prop :=
  Filter.Tendsto hypercubeContainmentProbability Filter.atTop (nhds 1)

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Connected sets of edges -/

/-- The vertex sets obtained from `{r}` by repeatedly adding a vertex joined by an edge of `F` to a
vertex already present. -/
private inductive Grown (F : Finset (Sym2 V)) (r : V) : Finset V → Prop
  | base : Grown F r {r}
  | step {S : Finset V} {u v : V} (hS : Grown F r S) (hu : u ∈ S) (hv : v ∉ S)
      (h : s(u, v) ∈ F) : Grown F r (insert v S)

/-- Being grown from `r` in `F` depends only on the edges of `F` inside the vertex set. -/
private lemma Grown.congr {F F' : Finset (Sym2 V)} {r : V} {S : Finset V} (h : Grown F r S)
    (hF : ∀ u ∈ S, ∀ v ∈ S, s(u, v) ∈ F → s(u, v) ∈ F') : Grown F' r S := by
  induction h with
  | base => exact .base
  | step hS hu hv h ih =>
    exact .step (ih fun a ha b hb => hF a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)) hu hv
      (hF _ (mem_insert_of_mem hu) _ (mem_insert_self _ _) h)

private lemma Grown.root_mem {F : Finset (Sym2 V)} {r : V} {S : Finset V} (h : Grown F r S) :
    r ∈ S := by
  induction h with
  | base => exact mem_singleton_self r
  | step _ _ _ _ ih => exact mem_insert_of_mem ih

/-- In a grown set with more than one vertex, every vertex has a neighbor. -/
private lemma Grown.eq_or_covered {F : Finset (Sym2 V)} {r : V} {S : Finset V}
    (h : Grown F r S) : S = {r} ∨ ∀ v ∈ S, ∃ u ∈ S, s(u, v) ∈ F := by
  induction h with
  | base => exact .inl rfl
  | @step S u v hS hu hv h ih =>
    refine .inr fun w hw => ?_
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨u, mem_insert_of_mem hu, h⟩
    · rcases ih with rfl | ih
      · rw [mem_singleton] at hu hw
        subst hu hw
        exact ⟨v, mem_insert_self _ _, Sym2.eq_swap ▸ h⟩
      · obtain ⟨a, ha, hF⟩ := ih w hw
        exact ⟨a, mem_insert_of_mem ha, hF⟩

/-- Some vertex set grown from `r` is closed under the edges of `F`. -/
private lemma exists_grown_closed [Finite V] (F : Finset (Sym2 V)) (r : V) :
    ∃ S, Grown F r S ∧ ∀ u ∈ S, ∀ v, s(u, v) ∈ F → v ∈ S := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨S, hS, hmax⟩ := (univ.filter (Grown F r)).exists_max_image card
    ⟨{r}, mem_filter.mpr ⟨mem_univ _, .base⟩⟩
  refine ⟨S, (mem_filter.mp hS).2, fun u hu v h => by_contra fun hv => ?_⟩
  have := hmax _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2.step hu hv h⟩)
  rw [card_insert_of_notMem hv] at this
  omega

/-- A nonempty connected set of edges (the second component), with its set of endpoints (the
first). -/
private def IsPolymer (p : Finset V × Finset (Sym2 V)) : Prop :=
  (∃ r, Grown p.2 r p.1) ∧ 2 ≤ #p.1 ∧ ∀ e ∈ p.2, ∀ v ∈ e, v ∈ p.1

private lemma IsPolymer.covered {p : Finset V × Finset (Sym2 V)} (hp : IsPolymer p) {v : V}
    (hv : v ∈ p.1) : ∃ u ∈ p.1, s(u, v) ∈ p.2 := by
  obtain ⟨⟨r, hr⟩, h2, _⟩ := hp
  rcases hr.eq_or_covered with h | h
  · rw [h, card_singleton] at h2
    omega
  · exact h v hv

/-- Every finite set of edges without loops is a disjoint union of polymers on disjoint vertex
sets. -/
private lemma exists_polymers [Finite V] (F : Finset (Sym2 V)) (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    ∃ P : Finset (Finset V × Finset (Sym2 V)), (∀ p ∈ P, IsPolymer p) ∧
      (P : Set (Finset V × Finset (Sym2 V))).PairwiseDisjoint Prod.fst ∧
      (P : Set (Finset V × Finset (Sym2 V))).PairwiseDisjoint Prod.snd ∧
      P.biUnion Prod.snd = F := by
  classical
  induction F using Finset.strongInduction with
  | H F ih =>
    rcases F.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · exact ⟨∅, by simp, by simp, by simp, by simp⟩
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨S, hS, hcl⟩ := exists_grown_closed F a
      have hb : b ∈ S := hcl a hS.root_mem b he
      have hab : a ≠ b := fun h => hF _ he (by simpa using h)
      let C := F.filter fun e => ∀ v ∈ e, v ∈ S
      have hmem : ∀ u v, s(u, v) ∈ F → u ∈ S → v ∈ S → s(u, v) ∈ C := fun u v h hu hv =>
        mem_filter.mpr ⟨h, by simp [hu, hv]⟩
      have hSC : IsPolymer (S, C) :=
        ⟨⟨a, hS.congr fun u hu v hv h => hmem u v h hu hv⟩,
          one_lt_card.mpr ⟨a, hS.root_mem, b, hb, hab⟩, fun e he v hv => (mem_filter.mp he).2 v hv⟩
      obtain ⟨P, hP, hd1, hd2, hU⟩ := ih (F \ C)
        (sdiff_ssubset (filter_subset _ _) ⟨_, hmem a b he hS.root_mem hb⟩)
        fun e he => hF e (mem_sdiff.mp he).1
      have hsub : ∀ p ∈ P, ∀ e ∈ p.2, e ∈ F \ C := fun p hp e he =>
        hU ▸ mem_biUnion.mpr ⟨p, hp, he⟩
      have hdisj : ∀ p ∈ P, Disjoint S p.1 := by
        refine fun p hp => disjoint_left.mpr fun v hvS hvp => ?_
        obtain ⟨u, -, hu⟩ := (hP p hp).covered hvp
        obtain ⟨huF, huC⟩ := mem_sdiff.mp (hsub p hp _ hu)
        exact huC (hmem u v huF (hcl v hvS u (Sym2.eq_swap ▸ huF)) hvS)
      have hdisj' : ∀ p ∈ P, Disjoint C p.2 := fun p hp =>
        disjoint_left.mpr fun e he hep => (mem_sdiff.mp (hsub p hp e hep)).2 he
      refine ⟨insert (S, C) P, fun p hp => (mem_insert.mp hp).elim (fun h => h ▸ hSC) (hP p),
        ?_, ?_, ?_⟩
      · rw [coe_insert]
        exact hd1.insert fun p hp _ => hdisj p hp
      · rw [coe_insert]
        exact hd2.insert fun p hp _ => hdisj' p hp
      · rw [biUnion_insert, hU]
        exact union_sdiff_of_subset (filter_subset _ _)

variable [Fintype V]

/-! ### Permutations mapping one set of edges into another -/

/-- The permutations carrying every edge of `F` inside `U` into `E`. -/
private def goodPerms (E F : Finset (Sym2 V)) (U : Finset V) : Finset (Equiv.Perm V) :=
  univ.filter fun π => ∀ u ∈ U, ∀ v ∈ U, s(u, v) ∈ F → s(π u, π v) ∈ E

private lemma goodPerms_anti (E F : Finset (Sym2 V)) {U U' : Finset V} (h : U ⊆ U') :
    goodPerms E F U' ⊆ goodPerms E F U := by
  intro π hπ
  rw [goodPerms, mem_filter] at hπ ⊢
  exact ⟨mem_univ _, fun u hu v hv => hπ.2 u (h hu) v (h hv)⟩

/-- If every vertex has at most `d` neighbors in `E`, then requiring one more vertex `v` joined to
`U` by an edge of `F` divides the number of permutations by at least `(n - #U) / d`. -/
private lemma card_goodPerms_insert_le {E F : Finset (Sym2 V)} {d : ℕ}
    (hdeg : ∀ a, #{b | s(a, b) ∈ E} ≤ d) {U : Finset V} {u v : V} (hu : u ∈ U) (hv : v ∉ U)
    (h : s(u, v) ∈ F) :
    (Fintype.card V - #U) * #(goodPerms E F (insert v U)) ≤ d * #(goodPerms E F U) := by
  let X := goodPerms E F U
  have h1 : #(goodPerms E F (insert v U)) ≤ #{π ∈ X | s(π u, π v) ∈ E} := by
    refine card_le_card fun π hπ => mem_filter.mpr ⟨goodPerms_anti E F (subset_insert v U) hπ, ?_⟩
    exact (mem_filter.mp hπ).2 u (mem_insert_of_mem hu) v (mem_insert_self v U) h
  -- Swapping `v` with another vertex outside `U` preserves `X`.
  have h2 : ∀ w ∈ Uᶜ, #{π ∈ X | s(π u, π w) ∈ E} = #{π ∈ X | s(π u, π v) ∈ E} := by
    intro w hw
    have hfix : ∀ a ∈ U, Equiv.swap v w a = a := fun a ha =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hv (h ▸ ha)) (fun h => mem_compl.mp hw (h ▸ ha))
    have hX : ∀ π ∈ X, π * Equiv.swap v w ∈ X := by
      intro π hπ
      refine mem_filter.mpr ⟨mem_univ _, fun a ha b hb hab => ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hfix a ha, hfix b hb]
      exact (mem_filter.mp hπ).2 a ha b hb hab
    refine card_nbij' (· * Equiv.swap v w) (· * Equiv.swap v w) ?_ ?_ ?_ ?_
    · intro π hπ
      obtain ⟨hπ, h⟩ := mem_filter.mp hπ
      refine mem_filter.mpr ⟨hX π hπ, ?_⟩
      rwa [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hfix u hu, Equiv.swap_apply_left]
    · intro π hπ
      obtain ⟨hπ, h⟩ := mem_filter.mp hπ
      refine mem_filter.mpr ⟨hX π hπ, ?_⟩
      rwa [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hfix u hu, Equiv.swap_apply_right]
    · intro π _
      simp [mul_assoc]
    · intro π _
      simp [mul_assoc]
  calc (Fintype.card V - #U) * #(goodPerms E F (insert v U))
      ≤ (Fintype.card V - #U) * #{π ∈ X | s(π u, π v) ∈ E} := Nat.mul_le_mul_left _ h1
    _ = ∑ w ∈ Uᶜ, #{π ∈ X | s(π u, π w) ∈ E} := by
        rw [sum_congr rfl h2, sum_const, card_compl, smul_eq_mul]
    _ = ∑ π ∈ X, #{w ∈ Uᶜ | s(π u, π w) ∈ E} := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ ∑ _π ∈ X, d := by
        refine sum_le_sum fun π _ => le_trans ?_ (hdeg (π u))
        refine card_le_card_of_injOn π (fun w hw => ?_) π.injective.injOn
        simpa using (mem_filter.mp hw).2
    _ = d * #X := by rw [sum_const, smul_eq_mul, mul_comm]

/-- The ratio `n ^ k / (n (n - 1) ⋯ (n - k + 1))`. -/
private noncomputable def fallRatio (n k : ℕ) : ℝ := ∏ i ∈ range k, (n : ℝ) / (n - i)

private lemma fallRatio_nonneg {n k : ℕ} (h : k ≤ n) : 0 ≤ fallRatio n k := by
  refine prod_nonneg fun i hi => div_nonneg n.cast_nonneg (sub_nonneg.mpr ?_)
  exact_mod_cast ((mem_range.mp hi).trans_le h).le

private lemma fallRatio_le_succ {n k : ℕ} (h : k < n) :
    fallRatio n k ≤ fallRatio n (k + 1) := by
  rw [fallRatio, fallRatio, prod_range_succ]
  refine le_mul_of_one_le_right (fallRatio_nonneg h.le) ?_
  have : (0 : ℝ) < n - k := sub_pos.mpr (by exact_mod_cast h)
  rw [one_le_div this]
  exact sub_le_self _ k.cast_nonneg

private lemma fallRatio_le_exp {n k : ℕ} (h : k ≤ n) : fallRatio n k ≤ Real.exp k := by
  calc fallRatio n k ≤ ∏ i ∈ range k, (k : ℝ) / (k - i : ℕ) := by
        refine prod_le_prod₀ (fun i hi => ?_) fun i hi => ?_
        · refine div_nonneg n.cast_nonneg (sub_nonneg.mpr ?_)
          exact_mod_cast ((mem_range.mp hi).trans_le h).le
        · have hi := mem_range.mp hi
          have h1 : (0 : ℝ) < n - i := sub_pos.mpr (by exact_mod_cast hi.trans_le h)
          have h2 : (0 : ℝ) < k - i := sub_pos.mpr (by exact_mod_cast hi)
          rw [Nat.cast_sub hi.le, div_le_div_iff₀ h1 h2]
          have : (k : ℝ) ≤ n := by exact_mod_cast h
          nlinarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    _ = (k : ℝ) ^ k / k.factorial := by
        rw [prod_div_distrib, prod_const, card_range, ← Nat.cast_prod,
          ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
    _ ≤ Real.exp k := Real.pow_div_factorial_le_exp _ k.cast_nonneg _

private lemma fallRatio_le_exp_sq {n k T : ℕ} (hk : k ≤ T) (hT : 2 * T ≤ n) :
    fallRatio n k ≤ Real.exp (2 * T ^ 2 / n) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa [fallRatio] using Real.one_le_exp (by positivity)
  have hT0 : 0 < T := hk0.trans_le hk
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT' : 2 * (T : ℝ) ≤ n := by exact_mod_cast hT
  calc fallRatio n k ≤ ∏ i ∈ range k, Real.exp (2 * T / n) := by
        refine prod_le_prod₀ (fun i hi => ?_) fun i hi => ?_
        · refine div_nonneg n.cast_nonneg (sub_nonneg.mpr ?_)
          exact_mod_cast ((mem_range.mp hi).le.trans hk).trans (by omega)
        · have hi : (i : ℝ) ≤ T := by exact_mod_cast (mem_range.mp hi).le.trans hk
          have h1 : (0 : ℝ) < n - i := by linarith [(by exact_mod_cast hT0 : (0 : ℝ) < T)]
          refine le_trans ?_ (Real.add_one_le_exp _)
          rw [div_le_iff₀ h1, ← sub_nonneg]
          have : (2 * (T : ℝ) / n + 1) * (n - i) - n =
              (T * (n - 2 * i) + n * (T - i)) / n := by
            field_simp
            ring
          rw [this]
          refine div_nonneg (add_nonneg (mul_nonneg T.cast_nonneg ?_)
            (mul_nonneg hn.le ?_)) hn.le
          · linarith
          · linarith
    _ = Real.exp (2 * T / n * k) := by
        rw [prod_const, card_range, ← Real.exp_nat_mul]
        ring_nf
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have hk' : (k : ℝ) ≤ T := by exact_mod_cast hk
        calc 2 * (T : ℝ) / n * k ≤ 2 * T / n * T := by gcongr
          _ = _ := by ring

private lemma fallRatio_le {n k T : ℕ} (hk : k ≤ n) (hT : 2 * T ≤ n) :
    fallRatio n k ≤ Real.exp (2 * T ^ 2 / n) + Real.exp (-T) * Real.exp 2 ^ k := by
  rcases le_total k T with h | h
  · exact (fallRatio_le_exp_sq h hT).trans (le_add_of_nonneg_right (by positivity))
  · refine (fallRatio_le_exp hk).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have : (T : ℝ) ≤ k := by exact_mod_cast h
    linarith

private lemma card_goodPerms_union_le {E F : Finset (Sym2 V)} {d : ℕ}
    (hdeg : ∀ a, #{b | s(a, b) ∈ E} ≤ d) {U : Finset V} {A : ℝ} (hA : 0 ≤ A)
    (hU : (#(goodPerms E F U) : ℝ) ≤ fallRatio (Fintype.card V) #U * A) {r : V} {S : Finset V}
    (hS : Grown F r S) (hd : Disjoint U S) :
    (#(goodPerms E F (U ∪ S)) : ℝ) ≤
      fallRatio (Fintype.card V) (#U + #S) * (A * ((d : ℝ) / Fintype.card V) ^ (#S - 1)) := by
  induction hS with
  | base =>
    have hr : r ∉ U := disjoint_singleton_right.mp hd
    have hlt : #U < Fintype.card V := by
      have := card_le_univ (insert r U)
      rwa [card_insert_of_notMem hr] at this
    rw [card_singleton, Nat.sub_self, pow_zero, mul_one]
    calc (#(goodPerms E F (U ∪ {r})) : ℝ) ≤ #(goodPerms E F U) := by
          exact_mod_cast card_le_card (goodPerms_anti E F subset_union_left)
      _ ≤ _ := hU.trans (mul_le_mul_of_nonneg_right (fallRatio_le_succ hlt) hA)
  | @step S u v hS hu hv h ih =>
    have hd' : Disjoint U S := hd.mono_right (subset_insert v S)
    have hvU : v ∉ U := fun h => disjoint_left.mp hd h (mem_insert_self v S)
    have hvUS : v ∉ U ∪ S := by simp [hvU, hv]
    have hlt : #U + #S < Fintype.card V := by
      have := card_le_univ (insert v (U ∪ S))
      rwa [card_insert_of_notMem hvUS, card_union_of_disjoint hd'] at this
    have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast (Nat.zero_le _).trans_lt hlt
    have hpos : (0 : ℝ) < Fintype.card V - (#U + #S : ℕ) :=
      sub_pos.mpr (by exact_mod_cast hlt)
    have key := card_goodPerms_insert_le (E := E) (F := F) hdeg (mem_union_right U hu) hvUS h
    rw [card_union_of_disjoint hd'] at key
    have key' : ((Fintype.card V : ℝ) - (#U + #S : ℕ)) * #(goodPerms E F (insert v (U ∪ S))) ≤
        d * #(goodPerms E F (U ∪ S)) := by
      rw [← Nat.cast_sub hlt.le]
      exact_mod_cast key
    have hS1 : 1 ≤ #S := card_pos.mpr ⟨u, hu⟩
    rw [union_insert, card_insert_of_notMem hv, (by omega : #S + 1 - 1 = (#S - 1) + 1),
      ← add_assoc, fallRatio, prod_range_succ, ← fallRatio, pow_succ]
    calc (#(goodPerms E F (insert v (U ∪ S))) : ℝ)
        ≤ d * #(goodPerms E F (U ∪ S)) / (Fintype.card V - (#U + #S : ℕ)) := by
          rw [le_div_iff₀ hpos, mul_comm]
          exact key'
      _ ≤ d * (fallRatio (Fintype.card V) (#U + #S) *
            (A * ((d : ℝ) / Fintype.card V) ^ (#S - 1))) / (Fintype.card V - (#U + #S : ℕ)) := by
          gcongr
          exact ih hd'
      _ = _ := by field_simp

/-- For polymers `p` on disjoint vertex sets with edges in `F`, the permutations carrying every edge
of `F` inside the union of these vertex sets into `E` number at most `n!` times the product of the
`(d / n) ^ (#p.1 - 1)`, up to the factor `fallRatio`. -/
private lemma card_goodPerms_biUnion_le {E F : Finset (Sym2 V)} {d : ℕ}
    (hdeg : ∀ a, #{b | s(a, b) ∈ E} ≤ d) (P : Finset (Finset V × Finset (Sym2 V)))
    (hP : ∀ p ∈ P, IsPolymer p) (hPF : ∀ p ∈ P, p.2 ⊆ F)
    (hd : (P : Set (Finset V × Finset (Sym2 V))).PairwiseDisjoint Prod.fst) :
    (#(goodPerms E F (P.biUnion Prod.fst)) : ℝ) ≤
      fallRatio (Fintype.card V) (∑ p ∈ P, #p.1) *
        ((Fintype.card V).factorial * ∏ p ∈ P, ((d : ℝ) / Fintype.card V) ^ (#p.1 - 1)) := by
  induction P using Finset.induction_on with
  | empty =>
    have : #(goodPerms E F ∅) ≤ (Fintype.card V).factorial := by
      rw [← Fintype.card_perm]
      exact card_le_univ _
    simpa [fallRatio] using (by exact_mod_cast this :
      (#(goodPerms E F ∅) : ℝ) ≤ (Fintype.card V).factorial)
  | insert p P hp ih =>
    rw [coe_insert] at hd
    have hdP := hd.subset (Set.subset_insert _ _)
    have hdis : Disjoint (P.biUnion Prod.fst) p.1 := by
      rw [disjoint_biUnion_left]
      intro q hq
      exact hd (Set.mem_insert_of_mem _ hq) (Set.mem_insert _ _) (fun h => hp (h ▸ hq))
    obtain ⟨⟨r, hr⟩, -⟩ := hP p (mem_insert_self _ _)
    have hr' : Grown F r p.1 := hr.congr fun u _ v _ h => hPF p (mem_insert_self _ _) h
    have hcard : #(P.biUnion Prod.fst) = ∑ q ∈ P, #q.1 := card_biUnion hdP
    have key := card_goodPerms_union_le (E := E) hdeg (U := P.biUnion Prod.fst)
      (A := (Fintype.card V).factorial * ∏ p ∈ P, ((d : ℝ) / Fintype.card V) ^ (#p.1 - 1))
      (by positivity) (by
        rw [hcard]
        exact ih (fun q hq => hP q (mem_insert_of_mem hq))
          (fun q hq => hPF q (mem_insert_of_mem hq)) hdP) hr' hdis
    rw [hcard] at key
    rw [biUnion_insert, union_comm, sum_insert hp, prod_insert hp, add_comm (#p.1)]
    refine key.trans (le_of_eq ?_)
    ring

/-! ### The exponential moment of the number of common edges -/

open Classical in
/-- The polymers whose edges lie in `E`. -/
private noncomputable def polymers (E : Finset (Sym2 V)) : Finset (Finset V × Finset (Sym2 V)) :=
  univ.filter fun p => IsPolymer p ∧ p.2 ⊆ E

private lemma mem_polymers {E : Finset (Sym2 V)} {p : Finset V × Finset (Sym2 V)} :
    p ∈ polymers E ↔ IsPolymer p ∧ p.2 ⊆ E := by
  simp [polymers]

/-- A sum over sets of edges of products over their polymers is at most the exponential of the sum
over all polymers. -/
private lemma sum_prod_polymers_le {E : Finset (Sym2 V)}
    (P : Finset (Sym2 V) → Finset (Finset V × Finset (Sym2 V)))
    (hP : ∀ F ⊆ E, (∀ p ∈ P F, IsPolymer p) ∧ (P F).biUnion Prod.snd = F)
    (w : Finset V × Finset (Sym2 V) → ℝ) (hw : ∀ p, 0 ≤ w p) :
    ∑ F ∈ E.powerset, ∏ p ∈ P F, w p ≤ Real.exp (∑ p ∈ polymers E, w p) := by
  classical
  have hinj : Set.InjOn P (E.powerset : Set (Finset (Sym2 V))) := by
    intro F hF F' hF' h
    rw [← (hP F (mem_powerset.mp hF)).2, h, (hP F' (mem_powerset.mp hF')).2]
  calc ∑ F ∈ E.powerset, ∏ p ∈ P F, w p
      = ∑ Q ∈ E.powerset.image P, ∏ p ∈ Q, w p :=
        (sum_image (f := fun Q => ∏ p ∈ Q, w p) hinj).symm
    _ ≤ ∑ Q ∈ (polymers E).powerset, ∏ p ∈ Q, w p := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun Q _ _ => prod_nonneg fun p _ => hw p
        intro Q hQ
        obtain ⟨F, hF, rfl⟩ := mem_image.mp hQ
        have hF := mem_powerset.mp hF
        refine mem_powerset.mpr fun p hp => mem_polymers.mpr ⟨(hP F hF).1 p hp, ?_⟩
        refine subset_trans ?_ hF
        conv_rhs => rw [← (hP F hF).2]
        exact subset_biUnion_of_mem Prod.snd hp
    _ = ∏ p ∈ polymers E, (1 + w p) := (prod_one_add _).symm
    _ ≤ ∏ p ∈ polymers E, Real.exp (w p) := by
        refine prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (hw p)) fun p _ => ?_
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ = _ := (Real.exp_sum _ _).symm

/-- An upper bound for the exponential moment of the number of edges that a uniformly random
permutation maps into `E`, in terms of the total weight of the polymers. -/
private lemma sum_pow_card_common_le {E : Finset (Sym2 V)} {d T : ℕ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hdeg : ∀ a, #{b | s(a, b) ∈ E} ≤ d)
    (hT : 2 * T ≤ Fintype.card V) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∑ π : Equiv.Perm V, (1 + θ) ^ #{e ∈ E | Sym2.map π e ∈ E} ≤
      (Fintype.card V).factorial * (Real.exp (2 * T ^ 2 / Fintype.card V) *
        Real.exp (∑ p ∈ polymers E, θ ^ #p.2 * ((d : ℝ) / Fintype.card V) ^ (#p.1 - 1)) +
        Real.exp (-T) * Real.exp (∑ p ∈ polymers E,
          θ ^ #p.2 * ((d : ℝ) / Fintype.card V) ^ (#p.1 - 1) * Real.exp 2 ^ #p.1)) := by
  classical
  set q : ℝ := (d : ℝ) / Fintype.card V with hq
  have hq0 : 0 ≤ q := by positivity
  choose! P hP using fun F : Finset (Sym2 V) => exists_polymers F
  have hloop : ∀ F ⊆ E, ∀ e ∈ F, ¬ e.IsDiag := fun F hF e he => hE e (hF he)
  have hF : ∀ F ∈ E.powerset, (#{π : Equiv.Perm V | ∀ e ∈ F, Sym2.map π e ∈ E} : ℝ) * θ ^ #F ≤
      (Fintype.card V).factorial * (Real.exp (2 * T ^ 2 / Fintype.card V) *
        ∏ p ∈ P F, θ ^ #p.2 * q ^ (#p.1 - 1) +
        Real.exp (-T) * ∏ p ∈ P F, θ ^ #p.2 * q ^ (#p.1 - 1) * Real.exp 2 ^ #p.1) := by
    intro F hF
    have hF := mem_powerset.mp hF
    obtain ⟨h1, h2, h3, h4⟩ := hP F (hloop F hF)
    have hle : (#{π : Equiv.Perm V | ∀ e ∈ F, Sym2.map π e ∈ E} : ℝ) ≤
        #(goodPerms E F ((P F).biUnion Prod.fst)) := by
      refine Nat.cast_le.mpr (card_le_card fun π hπ => mem_filter.mpr ⟨mem_univ _, ?_⟩)
      intro u _ v _ h
      simpa using (mem_filter.mp hπ).2 _ h
    have hsub : ∀ p ∈ P F, p.2 ⊆ F := fun p hp => by
      conv_rhs => rw [← h4]
      exact subset_biUnion_of_mem Prod.snd hp
    have hcount := hle.trans (card_goodPerms_biUnion_le hdeg (P F) h1 hsub h2)
    have hv : ∑ p ∈ P F, #p.1 ≤ Fintype.card V := by
      rw [← card_biUnion h2]
      exact card_le_univ _
    have hθF : θ ^ #F = ∏ p ∈ P F, θ ^ #p.2 := by
      rw [prod_pow_eq_pow_sum, ← card_biUnion h3, h4]
    have hprod0 : 0 ≤ ∏ p ∈ P F, θ ^ #p.2 * q ^ (#p.1 - 1) :=
      prod_nonneg fun p _ => mul_nonneg (pow_nonneg hθ _) (pow_nonneg hq0 _)
    calc _ ≤ fallRatio (Fintype.card V) (∑ p ∈ P F, #p.1) *
          ((Fintype.card V).factorial * ∏ p ∈ P F, q ^ (#p.1 - 1)) * θ ^ #F := by
          gcongr
      _ = (Fintype.card V).factorial * (fallRatio (Fintype.card V) (∑ p ∈ P F, #p.1) *
          ∏ p ∈ P F, θ ^ #p.2 * q ^ (#p.1 - 1)) := by
          rw [hθF, prod_mul_distrib]
          ring
      _ ≤ (Fintype.card V).factorial * ((Real.exp (2 * T ^ 2 / Fintype.card V) +
          Real.exp (-T) * Real.exp 2 ^ (∑ p ∈ P F, #p.1)) *
          ∏ p ∈ P F, θ ^ #p.2 * q ^ (#p.1 - 1)) := by
          gcongr
          exact fallRatio_le hv hT
      _ = _ := by
          rw [← prod_pow_eq_pow_sum, add_mul, mul_assoc, ← prod_mul_distrib]
          congr 3
          exact prod_congr rfl fun p _ => mul_comm _ _
  have hexpand : ∀ π : Equiv.Perm V, (1 + θ) ^ #{e ∈ E | Sym2.map π e ∈ E} =
      ∑ F ∈ E.powerset, if ∀ e ∈ F, Sym2.map π e ∈ E then θ ^ #F else 0 := by
    intro π
    have := sum_pow_mul_eq_add_pow θ 1 {e ∈ E | Sym2.map π e ∈ E}
    simp only [one_pow, mul_one] at this
    rw [add_comm, ← this, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext F
    simp only [mem_powerset, mem_filter, subset_iff]
    exact ⟨fun h => ⟨fun e he => (h he).1, fun e he => (h he).2⟩,
      fun h e he => ⟨h.1 he, h.2 e he⟩⟩
  have hpoly : ∀ F ⊆ E, (∀ p ∈ P F, IsPolymer p) ∧ (P F).biUnion Prod.snd = F := fun F hF =>
    ⟨(hP F (hloop F hF)).1, (hP F (hloop F hF)).2.2.2⟩
  calc ∑ π : Equiv.Perm V, (1 + θ) ^ #{e ∈ E | Sym2.map π e ∈ E}
      = ∑ F ∈ E.powerset, (#{π : Equiv.Perm V | ∀ e ∈ F, Sym2.map π e ∈ E} : ℝ) * θ ^ #F := by
        simp_rw [hexpand]
        rw [sum_comm]
        refine sum_congr rfl fun F _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hF
    _ = (Fintype.card V).factorial * (Real.exp (2 * T ^ 2 / Fintype.card V) *
        ∑ F ∈ E.powerset, ∏ p ∈ P F, θ ^ #p.2 * q ^ (#p.1 - 1) +
        Real.exp (-T) * ∑ F ∈ E.powerset,
          ∏ p ∈ P F, θ ^ #p.2 * q ^ (#p.1 - 1) * Real.exp 2 ^ #p.1) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := by
        gcongr
        · exact sum_prod_polymers_le P hpoly _ fun p => by positivity
        · exact sum_prod_polymers_le P hpoly _ fun p => by positivity

/-! ### The number of connected vertex sets -/

/-- The vertices visited by the walk from a vertex that follows the listed directions, where
`nb u i` is the neighbor of `u` in direction `i`. -/
private def visit {V : Type*} [DecidableEq V] {d : ℕ} (nb : V → Fin d → V) :
    V → List (Fin d) → Finset V
  | r, [] => {r}
  | r, i :: l => insert r (visit nb (nb r i) l)

omit [Fintype V] in
private lemma exists_visit_insert {d : ℕ} {nb : V → Fin d → V} {u v : V} {i j : Fin d}
    (hi : nb u i = v) (hj : nb v j = u) (l : List (Fin d)) :
    ∀ r, u ∈ visit nb r l →
      ∃ l' : List (Fin d), l'.length = l.length + 2 ∧ visit nb r l' = insert v (visit nb r l) := by
  induction l with
  | nil =>
    intro r hr
    obtain rfl : u = r := by simpa [visit] using hr
    refine ⟨[i, j], rfl, ?_⟩
    simp only [visit, hi, hj]
    ext w
    simp only [mem_insert, mem_singleton]
    tauto
  | cons a l ih =>
    intro r hr
    by_cases hur : u = r
    · subst hur
      refine ⟨i :: j :: a :: l, rfl, ?_⟩
      simp only [visit, hi, hj]
      ext w
      simp only [mem_insert]
      tauto
    · have hr' : u ∈ visit nb (nb r a) l := by
        rw [visit, mem_insert] at hr
        exact hr.resolve_left hur
      obtain ⟨l', hl', h⟩ := ih _ hr'
      refine ⟨a :: l', by simp [hl'], ?_⟩
      rw [visit, visit, h, insert_comm]

omit [Fintype V] in
private lemma Grown.exists_visit {E : Finset (Sym2 V)} {d : ℕ} {nb : V → Fin d → V}
    (hnb : ∀ u v, s(u, v) ∈ E → ∃ i, nb u i = v) {r : V} {S : Finset V} (h : Grown E r S) :
    ∃ l : List (Fin d), l.length = 2 * (#S - 1) ∧ visit nb r l = S := by
  induction h with
  | base => exact ⟨[], by simp, rfl⟩
  | @step S u v hS hu hv h ih =>
    obtain ⟨l, hl, hl'⟩ := ih
    obtain ⟨i, hi⟩ := hnb u v h
    obtain ⟨j, hj⟩ := hnb v u (Sym2.eq_swap ▸ h)
    obtain ⟨l₁, h₁, h₂⟩ := exists_visit_insert hi hj l r (hl' ▸ hu)
    refine ⟨l₁, ?_, by rw [h₂, hl']⟩
    have : 0 < #S := card_pos.mpr ⟨u, hu⟩
    rw [h₁, hl, card_insert_of_notMem hv]
    omega

open Classical in
/-- The vertex sets of size `s` that are connected in `E`. -/
private noncomputable def connectedSets (E : Finset (Sym2 V)) (s : ℕ) : Finset (Finset V) :=
  univ.filter fun S => #S = s ∧ ∃ r, Grown E r S

/-- If every neighbor of `u` in `E` is `nb u i` for some `i`, then at most `n * d ^ (2 * (s - 1))`
vertex sets of size `s` are connected in `E`. -/
private lemma card_connectedSets_le {E : Finset (Sym2 V)} {d : ℕ} {nb : V → Fin d → V}
    (hnb : ∀ u v, s(u, v) ∈ E → ∃ i, nb u i = v) (s : ℕ) :
    #(connectedSets E s) ≤ Fintype.card V * d ^ (2 * (s - 1)) := by
  classical
  have : connectedSets E s ⊆ (univ : Finset (V × List.Vector (Fin d) (2 * (s - 1)))).image
      fun x => visit nb x.1 x.2.toList := by
    intro S hS
    obtain ⟨-, hs, r, hr⟩ := mem_filter.mp hS
    obtain ⟨l, hl, hl'⟩ := hr.exists_visit hnb
    exact mem_image.mpr ⟨(r, ⟨l, by rw [hl, hs]⟩), mem_univ _, hl'⟩
  refine (card_le_card this).trans (card_image_le.trans (le_of_eq ?_))
  rw [card_univ, Fintype.card_prod, card_vector, Fintype.card_fin]

private lemma card_neighbors_le {E : Finset (Sym2 V)} {d : ℕ} {nb : V → Fin d → V}
    (hnb : ∀ u v, s(u, v) ∈ E → ∃ i, nb u i = v) (a : V) : #{b | s(a, b) ∈ E} ≤ d := by
  calc #{b | s(a, b) ∈ E} ≤ #((univ : Finset (Fin d)).image (nb a)) := by
        refine card_le_card fun b hb => ?_
        obtain ⟨i, hi⟩ := hnb a b (mem_filter.mp hb).2
        exact mem_image.mpr ⟨i, mem_univ _, hi⟩
    _ ≤ d := card_image_le.trans (by simp)

/-! ### The total weight of the polymers -/

/-- The edges of `E` with both endpoints in `S`. -/
private def inside (E : Finset (Sym2 V)) (S : Finset V) : Finset (Sym2 V) :=
  E.filter fun e => ∀ v ∈ e, v ∈ S

private lemma mk_mem_inside {E : Finset (Sym2 V)} {S : Finset V} {u v : V} :
    s(u, v) ∈ inside E S ↔ s(u, v) ∈ E ∧ u ∈ S ∧ v ∈ S := by
  simp [inside]

/-- The handshake bound for the edges inside `S`. -/
private lemma two_mul_card_inside_le {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (S : Finset V) {D : ℕ} (hD : ∀ a ∈ S, #{b ∈ S | s(a, b) ∈ E} ≤ D) :
    2 * #(inside E S) ≤ D * #S := by
  classical
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph V, G.edgeSet = inside E S := by
    refine ⟨SimpleGraph.fromEdgeSet (inside E S), ?_⟩
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    exact fun e he => hE e (mem_filter.mp he).1
  have hadj : ∀ a b, G.Adj a b → s(a, b) ∈ E ∧ a ∈ S ∧ b ∈ S := by
    intro a b h
    rw [← SimpleGraph.mem_edgeSet, hG, mem_coe] at h
    exact mk_mem_inside.mp h
  have hsum : 2 * #(inside E S) = ∑ v, G.degree v := by
    rw [G.sum_degrees_eq_twice_card_edges]
    congr 2
    ext e
    rw [SimpleGraph.mem_edgeFinset, hG, mem_coe]
  rw [hsum]
  calc ∑ v, G.degree v = ∑ v ∈ S, G.degree v := by
        refine (sum_subset (subset_univ S) fun v _ hv => ?_).symm
        rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero]
        refine eq_empty_of_forall_notMem fun w hw => hv ?_
        exact (hadj v w (by simpa using hw)).2.1
    _ ≤ ∑ _v ∈ S, D := by
        refine sum_le_sum fun v hv => le_trans ?_ (hD v hv)
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine card_le_card fun w hw => ?_
        have := hadj v w (by simpa using hw)
        exact mem_filter.mpr ⟨this.2.2, this.1⟩
    _ = D * #S := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma sum_polymers_card_eq_le {E : Finset (Sym2 V)} {d : ℕ} {nb : V → Fin d → V}
    (hnb : ∀ u v, s(u, v) ∈ E → ∃ i, nb u i = v) {θ q K H : ℝ} (hθ : 0 ≤ θ) (hq : 0 ≤ q)
    (hK : 0 ≤ K) {s : ℕ} (hH : ∀ S : Finset V, #S = s → (1 + θ) ^ #(inside E S) ≤ H)
    (hH0 : 0 ≤ H) :
    ∑ p ∈ polymers E with #p.1 = s, θ ^ #p.2 * q ^ (#p.1 - 1) * K ^ #p.1 ≤
      Fintype.card V * d ^ (2 * (s - 1)) * (q ^ (s - 1) * K ^ s * H) := by
  classical
  let R : Finset (Finset V × Finset (Sym2 V)) :=
    univ.filter fun p => p.1 ∈ connectedSets E s ∧ p.2 ∈ (inside E p.1).powerset
  have hsub : (polymers E).filter (fun p => #p.1 = s) ⊆ R := by
    intro p hp
    obtain ⟨hp, hs⟩ := mem_filter.mp hp
    obtain ⟨⟨⟨r, hr⟩, -, hin⟩, hE⟩ := mem_polymers.mp hp
    refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hs, r, ?_⟩, ?_⟩
    · exact hr.congr fun u _ v _ h => hE h
    · exact mem_powerset.mpr fun e he => mem_filter.mpr ⟨hE he, hin e he⟩
  calc ∑ p ∈ polymers E with #p.1 = s, θ ^ #p.2 * q ^ (#p.1 - 1) * K ^ #p.1
      ≤ ∑ p ∈ R, θ ^ #p.2 * q ^ (#p.1 - 1) * K ^ #p.1 :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
    _ = ∑ S ∈ connectedSets E s, ∑ C ∈ (inside E S).powerset,
          θ ^ #C * q ^ (#S - 1) * K ^ #S :=
        sum_finset_product R _ (fun S => (inside E S).powerset) (by simp [R])
    _ = ∑ S ∈ connectedSets E s, q ^ (s - 1) * K ^ s * (1 + θ) ^ #(inside E S) := by
        refine sum_congr rfl fun S hS => ?_
        have hs : #S = s := (mem_filter.mp hS).2.1
        have := sum_pow_mul_eq_add_pow θ 1 (inside E S)
        simp only [one_pow, mul_one] at this
        rw [add_comm 1 θ, ← this, mul_sum, hs]
        exact sum_congr rfl fun C _ => by ring
    _ ≤ ∑ _S ∈ connectedSets E s, q ^ (s - 1) * K ^ s * H := by
        refine sum_le_sum fun S hS => ?_
        gcongr
        exact hH S (mem_filter.mp hS).2.1
    _ = #(connectedSets E s) * (q ^ (s - 1) * K ^ s * H) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        exact_mod_cast card_connectedSets_le hnb s

private lemma sum_polymers_card_eq_two_le {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag)
    {θ q K : ℝ} (hθ : 0 ≤ θ) (hq : 0 ≤ q) :
    ∑ p ∈ polymers E with #p.1 = 2, θ ^ #p.2 * q ^ (#p.1 - 1) * K ^ #p.1 ≤
      #E * (θ * q * K ^ 2) := by
  classical
  have hform : ∀ p ∈ (polymers E).filter (fun p => #p.1 = 2),
      ∃ e ∈ E, p = (e.toFinset, {e}) := by
    intro p hp
    obtain ⟨hp, hs⟩ := mem_filter.mp hp
    obtain ⟨hpoly, hpE⟩ := mem_polymers.mp hp
    obtain ⟨a, b, hab, hS⟩ := card_eq_two.mp hs
    have hedge : ∀ e ∈ p.2, e = s(a, b) := by
      intro e he
      have hin := hpoly.2.2 e he
      have hdiag := hE e (hpE he)
      induction e using Sym2.ind with
      | h x y =>
        have hx := hin x (Sym2.mem_mk_left x y)
        have hy := hin y (Sym2.mem_mk_right x y)
        have hxy : x ≠ y := fun h => hdiag (by simpa using h)
        rw [hS, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hxy
    obtain ⟨u, -, hu⟩ := hpoly.covered (hS ▸ mem_insert_self a {b} : a ∈ p.1)
    have habp : s(a, b) ∈ p.2 := hedge _ hu ▸ hu
    refine ⟨s(a, b), hpE habp, Prod.ext ?_ ?_⟩
    · rw [hS]
      ext x
      simp
    · exact eq_singleton_iff_unique_mem.mpr ⟨habp, hedge⟩
  have hcard : #((polymers E).filter (fun p => #p.1 = 2)) ≤ #E := by
    refine (card_le_card fun p hp => ?_ : _ ≤ #(E.image fun e => (e.toFinset, {e}))).trans
      card_image_le
    obtain ⟨e, he, rfl⟩ := hform p hp
    exact mem_image_of_mem _ he
  calc ∑ p ∈ polymers E with #p.1 = 2, θ ^ #p.2 * q ^ (#p.1 - 1) * K ^ #p.1
      = ∑ p ∈ polymers E with #p.1 = 2, θ * q * K ^ 2 := by
        refine sum_congr rfl fun p hp => ?_
        rw [(mem_filter.mp hp).2]
        obtain ⟨e, -, rfl⟩ := hform p hp
        simp
    _ = #((polymers E).filter (fun p => #p.1 = 2)) * (θ * q * K ^ 2) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

/-- The total weight of the polymers: single edges contribute `#E * (θ * q * K ^ 2)`, polymers with
three and with four vertices the next two terms, and larger polymers the last one. -/
private lemma sum_polymers_le {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) {d : ℕ}
    {nb : V → Fin d → V} (hnb : ∀ u v, s(u, v) ∈ E → ∃ i, nb u i = v) {θ q K h : ℝ}
    (hθ : 0 ≤ θ) (hq : 0 ≤ q) (hK : 0 ≤ K) (hh : 0 ≤ h) (hh2 : (1 + θ) ^ d ≤ h ^ 2)
    (hτ : d ^ 2 * q * K * h ≤ 1 / 2) :
    ∑ p ∈ polymers E, θ ^ #p.2 * q ^ (#p.1 - 1) * K ^ #p.1 ≤
      #E * (θ * q * K ^ 2) + Fintype.card V * d ^ 4 * (q ^ 2 * K ^ 3 * (1 + θ) ^ 3) +
        Fintype.card V * d ^ 6 * (q ^ 3 * K ^ 4 * (1 + θ) ^ 6) +
        2 * (Fintype.card V * K * h * (d ^ 2 * q * K * h) ^ 4) := by
  classical
  have h1θ : 1 ≤ 1 + θ := le_add_of_nonneg_right hθ
  have hdeg : ∀ (S : Finset V), ∀ a ∈ S, #{b ∈ S | s(a, b) ∈ E} ≤ d := fun S a _ =>
    (card_le_card (filter_subset_filter _ (subset_univ S))).trans (card_neighbors_le hnb a)
  have hdeg' : ∀ (S : Finset V), ∀ a ∈ S, #{b ∈ S | s(a, b) ∈ E} ≤ #S - 1 := by
    intro S a ha
    rw [← card_erase_of_mem ha]
    refine card_le_card fun b hb => mem_erase.mpr ⟨?_, (mem_filter.mp hb).1⟩
    rintro rfl
    exact hE _ (mem_filter.mp hb).2 (by simp)
  have hH : ∀ S : Finset V, (1 + θ) ^ #(inside E S) ≤ h ^ #S := by
    intro S
    refine le_of_sq_le_sq ?_ (by positivity)
    calc ((1 + θ) ^ #(inside E S)) ^ 2 = (1 + θ) ^ (2 * #(inside E S)) := by
          rw [← pow_mul, mul_comm]
      _ ≤ (1 + θ) ^ (d * #S) := pow_le_pow_right₀ h1θ (two_mul_card_inside_le hE S (hdeg S))
      _ = ((1 + θ) ^ d) ^ #S := pow_mul _ _ _
      _ ≤ (h ^ 2) ^ #S := by gcongr
      _ = (h ^ #S) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hH' : ∀ (S : Finset V) (m : ℕ), #S * (#S - 1) ≤ 2 * m →
      (1 + θ) ^ #(inside E S) ≤ (1 + θ) ^ m := by
    intro S m hm
    refine pow_le_pow_right₀ h1θ ?_
    have := two_mul_card_inside_le hE S (hdeg' S)
    rw [mul_comm (#S - 1)] at this
    omega
  let A : ℕ → ℝ := fun s =>
    ∑ p ∈ polymers E with #p.1 = s, θ ^ #p.2 * q ^ (#p.1 - 1) * K ^ #p.1
  have hA01 : ∀ s < 2, A s = 0 := by
    intro s hs
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨hp, hps⟩ := mem_filter.mp hp
    have := (mem_polymers.mp hp).1.2.1
    omega
  have hsum : ∑ p ∈ polymers E, θ ^ #p.2 * q ^ (#p.1 - 1) * K ^ #p.1 =
      ∑ s ∈ range (5 + Fintype.card V), A s := by
    refine (sum_fiberwise_of_maps_to (fun p _ => ?_) _).symm
    have := card_le_univ p.1
    exact mem_range.mpr (by omega)
  have hA2 : A 2 ≤ #E * (θ * q * K ^ 2) := sum_polymers_card_eq_two_le hE hθ hq
  have hA3 : A 3 ≤ Fintype.card V * d ^ 4 * (q ^ 2 * K ^ 3 * (1 + θ) ^ 3) :=
    sum_polymers_card_eq_le hnb hθ hq hK (fun S hS => hH' S 3 (by simp [hS])) (by positivity)
  have hA4 : A 4 ≤ Fintype.card V * d ^ 6 * (q ^ 3 * K ^ 4 * (1 + θ) ^ 6) :=
    sum_polymers_card_eq_le hnb hθ hq hK (fun S hS => hH' S 6 (by simp [hS])) (by positivity)
  have hA5 : ∀ j, A (5 + j) ≤
      Fintype.card V * K * h * (d ^ 2 * q * K * h) ^ 4 * (1 / 2) ^ j := by
    intro j
    refine (sum_polymers_card_eq_le hnb hθ hq hK (H := h ^ (5 + j))
      (fun S hS => hS ▸ hH S) (by positivity)).trans ?_
    have h0 : 0 ≤ (d : ℝ) ^ 2 * q * K * h := by positivity
    calc _ = Fintype.card V * K * h * (d ^ 2 * q * K * h) ^ 4 * (d ^ 2 * q * K * h) ^ j := by
          rw [(by omega : 5 + j - 1 = 4 + j)]
          ring
      _ ≤ _ := by gcongr
  have htail : ∑ j ∈ range (Fintype.card V), A (5 + j) ≤
      2 * (Fintype.card V * K * h * (d ^ 2 * q * K * h) ^ 4) := by
    refine (sum_le_sum fun j _ => hA5 j).trans ?_
    have hgeom : ∑ j ∈ range (Fintype.card V), (1 / 2 : ℝ) ^ j ≤ 2 := by
      rw [range_eq_Ico]
      exact (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (by norm_num)
    rw [← mul_sum, mul_comm 2]
    gcongr
  have hhead : ∑ s ∈ range 5, A s = A 2 + A 3 + A 4 := by simp [sum_range_succ, hA01]
  rw [hsum, sum_range_add, hhead]
  linarith

/-! ### The weighted second moment -/

private lemma sum_pow_card_superset {α : Type*} [DecidableEq α] {A U : Finset α} (h : A ⊆ U)
    (y : ℝ) :
    ∑ G ∈ U.powerset with A ⊆ G, y ^ #G = y ^ #A * (1 + y) ^ (#U - #A) := by
  have h1 : U.powerset.filter (A ⊆ ·) = (U \ A).powerset.image (A ∪ ·) := by
    rw [← Icc_eq_image_powerset h]
    ext G
    simp [and_comm]
  have hinj : Set.InjOn (A ∪ ·) ((U \ A).powerset : Set (Finset α)) := by
    intro B hB C hC hBC
    have hB : Disjoint A B := disjoint_sdiff.mono_right (mem_powerset.mp hB)
    have hC : Disjoint A C := disjoint_sdiff.mono_right (mem_powerset.mp hC)
    have := congrArg (· \ A) hBC
    simpa [union_sdiff_cancel_left hB, union_sdiff_cancel_left hC] using this
  rw [h1, sum_image hinj, ← card_sdiff_of_subset h, add_comm 1 y]
  have := sum_pow_mul_eq_add_pow y 1 (U \ A)
  simp only [one_pow, mul_one] at this
  rw [← this, mul_sum]
  refine sum_congr rfl fun B hB => ?_
  rw [card_union_of_disjoint (disjoint_sdiff.mono_right (mem_powerset.mp hB)), pow_add]

/-- The Cauchy–Schwarz inequality for the number of permutations mapping `E` into a random subset
of `U`, each subset `G` being weighted by `x ^ #G`. -/
private lemma second_moment {E U : Finset (Sym2 V)} (hE : E ⊆ U)
    (hU : ∀ (π : Equiv.Perm V), ∀ e ∈ U, Sym2.map π e ∈ U) (h2 : 2 * #E ≤ #U) {x : ℝ}
    (hx : 0 < x) :
    ((Fintype.card V).factorial * (x ^ #E * (1 + x) ^ (#U - #E))) ^ 2 ≤
      #{G ∈ U.powerset | ∃ φ : Equiv.Perm V, E.image (Sym2.map φ) ⊆ G} *
        ((Fintype.card V).factorial * (x ^ (4 * #E) * (1 + x ^ 2) ^ (#U - 2 * #E) *
          ∑ π : Equiv.Perm V, (1 + (x ^ 2)⁻¹) ^ #{e ∈ E | Sym2.map π e ∈ E})) := by
  let im : Equiv.Perm V → Finset (Sym2 V) := fun φ => E.image (Sym2.map φ)
  have him : ∀ φ, im φ ⊆ U := fun φ e he => by
    obtain ⟨e', he', rfl⟩ := mem_image.mp he
    exact hU φ e' (hE he')
  have hcard : ∀ φ, #(im φ) = #E := fun φ =>
    card_image_of_injective _ (Sym2.map.injective φ.injective)
  let X : Finset (Sym2 V) → ℝ := fun G => #{φ : Equiv.Perm V | im φ ⊆ G}
  let R : Finset (Finset (Sym2 V)) := {G ∈ U.powerset | ∃ φ : Equiv.Perm V, im φ ⊆ G}
  have hX : ∀ G, X G = ∑ φ : Equiv.Perm V, if im φ ⊆ G then 1 else 0 := fun G =>
    (sum_boole _ _).symm
  have hfirst : ∑ G ∈ U.powerset, X G * x ^ #G =
      (Fintype.card V).factorial * (x ^ #E * (1 + x) ^ (#U - #E)) := by
    simp_rw [hX, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    simp_rw [← sum_filter, sum_pow_card_superset (him _), hcard]
    rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
  have hpair : ∀ φ ψ : Equiv.Perm V,
      #(im φ ∩ im ψ) = #{e ∈ E | Sym2.map (φ⁻¹ * ψ) e ∈ E} := by
    intro φ ψ
    rw [← card_image_of_injective {e ∈ E | Sym2.map (φ⁻¹ * ψ) e ∈ E}
      (Sym2.map.injective ψ.injective)]
    congr 1
    ext e
    simp only [im, mem_inter, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
      refine ⟨b, ⟨hb, ?_⟩, hab⟩
      have : Sym2.map (φ⁻¹ * ψ) b = a := by
        rw [Equiv.Perm.coe_mul, ← Sym2.map_map, hab, Sym2.map_map]
        simp
      rwa [this]
    · rintro ⟨b, ⟨hb, hb'⟩, rfl⟩
      refine ⟨⟨_, hb', ?_⟩, b, hb, rfl⟩
      rw [Sym2.map_map]
      congr 1
      ext v
      simp
  have hsecond : ∑ G ∈ U.powerset, (X G * x ^ #G) ^ 2 =
      (Fintype.card V).factorial * (x ^ (4 * #E) * (1 + x ^ 2) ^ (#U - 2 * #E) *
          ∑ π : Equiv.Perm V, (1 + (x ^ 2)⁻¹) ^ #{e ∈ E | Sym2.map π e ∈ E}) := by
    have hterm : ∀ G, (X G * x ^ #G) ^ 2 = ∑ φ : Equiv.Perm V, ∑ ψ : Equiv.Perm V,
        if im φ ∪ im ψ ⊆ G then (x ^ 2) ^ #G else 0 := by
      intro G
      rw [mul_pow, hX, sq (∑ φ : Equiv.Perm V, _), sum_mul_sum, sum_mul, ← pow_mul, ← pow_mul,
        mul_comm (#G)]
      refine sum_congr rfl fun φ _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun ψ _ => ?_
      by_cases h1 : im φ ⊆ G <;> by_cases h2 : im ψ ⊆ G <;> simp [h1, h2, union_subset_iff]
    simp_rw [hterm]
    rw [sum_comm]
    have hinner : ∀ φ : Equiv.Perm V, ∑ G ∈ U.powerset, ∑ ψ : Equiv.Perm V,
        (if im φ ∪ im ψ ⊆ G then (x ^ 2) ^ #G else 0) =
        x ^ (4 * #E) * (1 + x ^ 2) ^ (#U - 2 * #E) *
          ∑ π : Equiv.Perm V, (1 + (x ^ 2)⁻¹) ^ #{e ∈ E | Sym2.map π e ∈ E} := by
      intro φ
      rw [sum_comm, ← Equiv.sum_comp (Equiv.mulLeft φ), mul_sum]
      refine sum_congr rfl fun π _ => ?_
      rw [Equiv.coe_mulLeft, ← sum_filter, sum_pow_card_superset (union_subset (him _) (him _))]
      have hi := hpair φ (φ * π)
      rw [inv_mul_cancel_left] at hi
      have hadd := card_union_add_card_inter (im φ) (im (φ * π))
      rw [hcard, hcard, hi] at hadd
      set i := #{e ∈ E | Sym2.map π e ∈ E}
      set u := #(im φ ∪ im (φ * π))
      have hu : #U - u = (#U - 2 * #E) + i := by omega
      have hx2 : (x ^ 2) ^ i * (1 + (x ^ 2)⁻¹) ^ i = (1 + x ^ 2) ^ i := by
        rw [← mul_pow]
        congr 1
        field_simp
        ring
      have h4 : x ^ (4 * #E) = (x ^ 2) ^ u * (x ^ 2) ^ i := by
        rw [← pow_add, hadd, ← pow_mul]
        congr 1
        ring
      rw [hu, h4, pow_add, ← hx2]
      ring
    simp_rw [hinner]
    rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
  have hzero : ∑ G ∈ U.powerset, X G * x ^ #G = ∑ G ∈ R, X G * x ^ #G := by
    refine (sum_filter_of_ne fun G _ hG => ?_).symm
    by_contra hne
    push Not at hne
    refine hG ?_
    have : X G = 0 := by
      simp only [X, Nat.cast_eq_zero, card_eq_zero]
      exact filter_eq_empty_iff.mpr fun φ _ => hne φ
    rw [this, zero_mul]
  rw [← hfirst, ← hsecond, hzero]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  gcongr
  exact filter_subset _ _

/-- The normalizing factor of `second_moment`, with `e = #E` and `N = #U`, compared with an
exponential. -/
private lemma exp_mul_le_sq {e N : ℕ} (h2 : 2 * e ≤ N) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    Real.exp (e * (1 - x) - N * ((1 - x) / (1 + x)) ^ 2) *
        (2 ^ N * (x ^ (4 * e) * (1 + x ^ 2) ^ (N - 2 * e))) ≤
      (x ^ e * (1 + x) ^ (N - e)) ^ 2 := by
  have h1 : Real.exp (-((1 - x) / (1 + x)) ^ 2) ≤ (1 + x) ^ 2 / (2 * (1 + x ^ 2)) := by
    rw [← Real.le_log_iff_exp_le (by positivity)]
    refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity))
    field_simp
    ring
  have h3 : Real.exp ((1 - x) / 2) ≤ (1 + x ^ 2) / (x * (1 + x)) := by
    rw [← Real.le_log_iff_exp_le (by positivity)]
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
    have : 1 - ((1 + x ^ 2) / (x * (1 + x)))⁻¹ = (1 - x) / (1 + x ^ 2) := by
      field_simp
      ring
    rw [this]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
  have hexp : Real.exp (e * (1 - x) - N * ((1 - x) / (1 + x)) ^ 2) =
      Real.exp (-((1 - x) / (1 + x)) ^ 2) ^ N * Real.exp ((1 - x) / 2) ^ (2 * e) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  calc _ ≤ ((1 + x) ^ 2 / (2 * (1 + x ^ 2))) ^ N * ((1 + x ^ 2) / (x * (1 + x))) ^ (2 * e) *
        (2 ^ N * (x ^ (4 * e) * (1 + x ^ 2) ^ (N - 2 * e))) := by gcongr
    _ = _ := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h2
        have hx' : x ≠ 0 := hx.ne'
        rw [(by omega : 2 * e + m - 2 * e = m), (by omega : 2 * e + m - e = e + m)]
        simp only [div_pow, mul_pow, ← pow_mul, pow_add]
        field_simp
        ring

/-! ### Counting graphs that contain a copy of a given graph -/

private lemma mem_edgeFinset_top {e : Sym2 V} :
    e ∈ (⊤ : SimpleGraph V).edgeFinset ↔ ¬ e.IsDiag := by
  simp

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The number of graphs on `W` is `2` to the number of edges of the complete graph. -/
private lemma card_simpleGraph (f : V ≃ W) :
    Fintype.card (SimpleGraph W) = 2 ^ #(⊤ : SimpleGraph V).edgeFinset := by
  classical
  rw [← Fintype.card_congr f.simpleGraph, ← card_powerset, ← card_univ]
  refine card_nbij' (fun G => G.edgeFinset) (fun S => SimpleGraph.fromEdgeSet S) ?_ ?_ ?_ ?_
  · intro G _
    exact mem_powerset.mpr (SimpleGraph.edgeFinset_mono le_top)
  · intro S _
    exact mem_univ _
  · intro G _
    simp
  · intro S hS
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe,
      and_iff_left_iff_imp]
    exact fun he => mem_edgeFinset_top.mp (mem_powerset.mp hS he)

open Classical in
/-- The sets of edges containing an image of `Q` under a permutation are at most as many as the
graphs on `W` that contain a copy of `Q`. -/
private lemma card_filter_powerset_le (Q : SimpleGraph V) (f : V ≃ W) :
    #{S ∈ (⊤ : SimpleGraph V).edgeFinset.powerset |
      ∃ φ : Equiv.Perm V, Q.edgeFinset.image (Sym2.map φ) ⊆ S} ≤
      #{G : SimpleGraph W | Q.IsContained G} := by
  refine card_le_card_of_injOn (fun S => f.simpleGraph (SimpleGraph.fromEdgeSet S)) ?_ ?_
  · intro S hS
    obtain ⟨-, φ, hφ⟩ := mem_filter.mp hS
    refine mem_filter.mpr ⟨mem_univ _, ⟨⟨⟨fun v => f (φ v), fun {a b} h => ?_⟩, ?_⟩⟩⟩
    · have hmem : s(φ a, φ b) ∈ S := hφ (mem_image.mpr ⟨s(a, b), by simpa using h, rfl⟩)
      simpa [Equiv.simpleGraph] using ⟨hmem, h.ne⟩
    · exact f.injective.comp φ.injective
  · intro S hS S' hS' h
    have h := f.simpleGraph.injective h
    have key : ∀ T ⊆ (⊤ : SimpleGraph V).edgeFinset, ∀ e,
        e ∈ T ↔ e ∈ (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).edgeSet := by
      intro T hT e
      simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe, iff_self_and]
      exact fun he => mem_edgeFinset_top.mp (hT he)
    have hS := mem_powerset.mp (mem_filter.mp hS).1
    have hS' := mem_powerset.mp (mem_filter.mp hS').1
    ext e
    rw [key S hS, key S' hS', h]

open Classical in
/-- A lower bound for the proportion of graphs on `W` that contain a copy of `Q`, for a graph `Q`
with as many vertices and with maximum degree at most `d`. -/
private lemma exp_le_proportion_mul (Q : SimpleGraph V) (f : V ≃ W) {d T : ℕ}
    {nb : V → Fin d → V} (hnb : ∀ u v, s(u, v) ∈ Q.edgeFinset → ∃ i, nb u i = v)
    (hT : 2 * T ≤ Fintype.card V) (h2 : 2 * #Q.edgeFinset ≤ #(⊤ : SimpleGraph V).edgeFinset)
    {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    Real.exp (#Q.edgeFinset * (1 - x) -
        #(⊤ : SimpleGraph V).edgeFinset * ((1 - x) / (1 + x)) ^ 2) ≤
      (#{G : SimpleGraph W | Q.IsContained G} : ℝ) / Fintype.card (SimpleGraph W) *
        (Real.exp (2 * T ^ 2 / Fintype.card V) *
          Real.exp (∑ p ∈ polymers Q.edgeFinset,
            (x ^ 2)⁻¹ ^ #p.2 * ((d : ℝ) / Fintype.card V) ^ (#p.1 - 1)) +
        Real.exp (-T) * Real.exp (∑ p ∈ polymers Q.edgeFinset,
          (x ^ 2)⁻¹ ^ #p.2 * ((d : ℝ) / Fintype.card V) ^ (#p.1 - 1) * Real.exp 2 ^ #p.1)) := by
  have hS := sum_pow_card_common_le (E := Q.edgeFinset)
    (fun e he => Q.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he))
    (card_neighbors_le hnb) hT (θ := (x ^ 2)⁻¹) (by positivity)
  have hM := second_moment (E := Q.edgeFinset) (U := (⊤ : SimpleGraph V).edgeFinset)
    (SimpleGraph.edgeFinset_mono le_top)
    (fun π e he => by
      rw [mem_edgeFinset_top] at he ⊢
      rwa [Sym2.isDiag_map π.injective]) h2 hx
  have hR := exp_mul_le_sq h2 hx hx1
  have hA := card_filter_powerset_le Q f
  rw [card_simpleGraph f]
  set M := Real.exp (2 * T ^ 2 / Fintype.card V) * Real.exp (∑ p ∈ polymers Q.edgeFinset,
    (x ^ 2)⁻¹ ^ #p.2 * ((d : ℝ) / Fintype.card V) ^ (#p.1 - 1)) +
      Real.exp (-T) * Real.exp (∑ p ∈ polymers Q.edgeFinset,
        (x ^ 2)⁻¹ ^ #p.2 * ((d : ℝ) / Fintype.card V) ^ (#p.1 - 1) * Real.exp 2 ^ #p.1)
  set e := #Q.edgeFinset
  set N := #(⊤ : SimpleGraph V).edgeFinset
  set A := #{S ∈ (⊤ : SimpleGraph V).edgeFinset.powerset |
      ∃ φ : Equiv.Perm V, Q.edgeFinset.image (Sym2.map φ) ⊆ S}
  set D : ℝ := x ^ (4 * e) * (1 + x ^ 2) ^ (N - 2 * e)
  set L := Real.exp (e * (1 - x) - N * ((1 - x) / (1 + x)) ^ 2)
  have hf : (0 : ℝ) < (Fintype.card V).factorial := by exact_mod_cast Nat.factorial_pos _
  have hD0 : 0 < D := by positivity
  have hM0 : 0 < M := by positivity
  have key : (((Fintype.card V).factorial : ℝ) ^ 2 * D) * (L * 2 ^ N) ≤
      ((Fintype.card V).factorial ^ 2 * D) * (A * M) := by
    calc _ = (Fintype.card V).factorial ^ 2 * (L * (2 ^ N * D)) := by ring
      _ ≤ (Fintype.card V).factorial ^ 2 * (x ^ e * (1 + x) ^ (N - e)) ^ 2 := by gcongr
      _ = ((Fintype.card V).factorial * (x ^ e * (1 + x) ^ (N - e))) ^ 2 := by ring
      _ ≤ _ := hM
      _ ≤ A * ((Fintype.card V).factorial * (D * ((Fintype.card V).factorial * M))) := by gcongr
      _ = _ := by ring
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine (le_of_mul_le_mul_left key (by positivity)).trans ?_
  gcongr

/-! ### The hypercube -/

private lemma pow_div_pow_le {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 1 ≤ s) {a b : ℕ} (ha : a ≤ 12)
    (hb : 1 ≤ b) : (d : ℝ) ^ a / s ^ b ≤ d ^ 12 / s := by
  have h1 : (d : ℝ) ^ a ≤ d ^ 12 := pow_le_pow_right₀ (by exact_mod_cast hd) ha
  have h2 : s ≤ s ^ b := by simpa using pow_le_pow_right₀ hs hb
  have hs0 : 0 < s := by linarith
  gcongr

private lemma inv_one_sub_sq_le {y : ℝ} (hy0 : 0 ≤ y) (hy : 56 * y ≤ 1) :
    ((1 - 2 * y) ^ 2)⁻¹ ≤ 1 + 12 * y ∧ ((1 - y) ^ 2)⁻¹ ≤ 1 + 6 * y := by
  constructor
  · rw [inv_le_iff_one_le_mul₀ (by nlinarith)]
    nlinarith [mul_nonneg hy0 (by nlinarith : (0 : ℝ) ≤ 8 - 44 * y + 48 * y ^ 2)]
  · rw [inv_le_iff_one_le_mul₀ (by nlinarith)]
    nlinarith [mul_nonneg hy0 (by nlinarith : (0 : ℝ) ≤ 4 - 11 * y + 6 * y ^ 2)]

/-- The bound of `sum_polymers_le` for the cube of dimension `d`, where `s = √2 ^ d`. -/
private lemma polymer_exponent_le {d : ℕ} (hd : 1 ≤ d) {s η y K : ℝ} (hs : 1 ≤ s)
    (hη : η = d ^ 12 / s) (hy : y = d / s ^ 2) (hK : 1 ≤ K) (hη1 : 56 * η ≤ 1) {θ : ℝ}
    (hθ : θ = ((1 - 2 * y) ^ 2)⁻¹) :
    s ^ 2 * d / 2 * (θ * y * K ^ 2) + s ^ 2 * d ^ 4 * (y ^ 2 * K ^ 3 * (1 + θ) ^ 3) +
        s ^ 2 * d ^ 6 * (y ^ 3 * K ^ 4 * (1 + θ) ^ 6) +
        2 * (s ^ 2 * K * (2 * s) * (d ^ 2 * y * K * (2 * s)) ^ 4) ≤
      K ^ 2 * d ^ 2 / 2 + 826 * K ^ 5 * η := by
  have hs0 : 0 < s := by linarith
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hpow : ∀ a b : ℕ, a ≤ 12 → 1 ≤ b → (d : ℝ) ^ a / s ^ b ≤ η := fun a b ha hb =>
    hη ▸ pow_div_pow_le hd hs ha hb
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hyη : y ≤ η := by
    rw [hy]
    simpa using hpow 1 2 (by norm_num) (by norm_num)
  have hθ1 : θ ≤ 1 + 12 * y := hθ ▸ (inv_one_sub_sq_le hy0 (by linarith)).1
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ2 : 1 + θ ≤ 3 := by linarith
  have h1 : s ^ 2 * d / 2 * (θ * y * K ^ 2) ≤ K ^ 2 * d ^ 2 / 2 + 6 * K ^ 2 * η := by
    calc s ^ 2 * d / 2 * (θ * y * K ^ 2) = K ^ 2 * d ^ 2 / 2 * θ := by
          rw [hy]
          field_simp
      _ ≤ K ^ 2 * d ^ 2 / 2 * (1 + 12 * y) := by gcongr
      _ = K ^ 2 * d ^ 2 / 2 + 6 * K ^ 2 * (d ^ 3 / s ^ 2) := by
          rw [hy]
          ring
      _ ≤ _ := by
          gcongr
          exact hpow 3 2 (by norm_num) (by norm_num)
  have h2 : s ^ 2 * d ^ 4 * (y ^ 2 * K ^ 3 * (1 + θ) ^ 3) ≤ 27 * K ^ 3 * η := by
    calc s ^ 2 * d ^ 4 * (y ^ 2 * K ^ 3 * (1 + θ) ^ 3)
        ≤ s ^ 2 * d ^ 4 * (y ^ 2 * K ^ 3 * 3 ^ 3) := by gcongr
      _ = 27 * K ^ 3 * (d ^ 6 / s ^ 2) := by
          rw [hy]
          field_simp
          ring
      _ ≤ _ := by
          gcongr
          exact hpow 6 2 (by norm_num) (by norm_num)
  have h3 : s ^ 2 * d ^ 6 * (y ^ 3 * K ^ 4 * (1 + θ) ^ 6) ≤ 729 * K ^ 4 * η := by
    calc s ^ 2 * d ^ 6 * (y ^ 3 * K ^ 4 * (1 + θ) ^ 6)
        ≤ s ^ 2 * d ^ 6 * (y ^ 3 * K ^ 4 * 3 ^ 6) := by gcongr
      _ = 729 * K ^ 4 * (d ^ 9 / s ^ 4) := by
          rw [hy]
          field_simp
          ring
      _ ≤ _ := by
          gcongr
          exact hpow 9 4 (by norm_num) (by norm_num)
  have h4 : 2 * (s ^ 2 * K * (2 * s) * (d ^ 2 * y * K * (2 * s)) ^ 4) = 64 * K ^ 5 * η := by
    rw [hy, hη]
    field_simp
    ring
  have h1' : 6 * K ^ 2 * η ≤ 6 * K ^ 5 * η := by gcongr; norm_num
  have h2' : 27 * K ^ 3 * η ≤ 27 * K ^ 5 * η := by gcongr; norm_num
  have h3' : 729 * K ^ 4 * η ≤ 729 * K ^ 5 * η := by gcongr; norm_num
  linarith

/-- The exponent of `exp_mul_le_sq` for the cube of dimension `d`, where `s = √2 ^ d` and the weight
is `1 - 2 * y`. -/
private lemma exponent_lower {d : ℕ} (hd : 1 ≤ d) {s η y : ℝ} (hs : 1 ≤ s)
    (hη : η = d ^ 12 / s) (hy : y = d / s ^ 2) (hη1 : 56 * η ≤ 1) {N : ℝ}
    (hN : N ≤ s ^ 2 * s ^ 2 / 2) :
    (d : ℝ) ^ 2 / 2 - 3 * η ≤ s ^ 2 * d / 2 * (1 - (1 - 2 * y)) -
      N * ((1 - (1 - 2 * y)) / (1 + (1 - 2 * y))) ^ 2 := by
  have hs0 : 0 < s := by linarith
  have hpow : ∀ a b : ℕ, a ≤ 12 → 1 ≤ b → (d : ℝ) ^ a / s ^ b ≤ η := fun a b ha hb =>
    hη ▸ pow_div_pow_le hd hs ha hb
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hyη : y ≤ η := by
    rw [hy]
    simpa using hpow 1 2 (by norm_num) (by norm_num)
  have h1 : s ^ 2 * d / 2 * (1 - (1 - 2 * y)) = d ^ 2 := by
    rw [hy]
    field_simp
    ring
  have h3 : (1 - (1 - 2 * y)) / (1 + (1 - 2 * y)) = y / (1 - y) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    ring
  have h4 := (inv_one_sub_sq_le hy0 (by linarith)).2
  have h5 : N * ((1 - (1 - 2 * y)) / (1 + (1 - 2 * y))) ^ 2 ≤ d ^ 2 / 2 + 3 * η := by
    calc _ ≤ s ^ 2 * s ^ 2 / 2 * ((1 - (1 - 2 * y)) / (1 + (1 - 2 * y))) ^ 2 := by gcongr
      _ = d ^ 2 / 2 * ((1 - y) ^ 2)⁻¹ := by
          have h6 : s ^ 2 * y = d := by
            rw [hy]
            field_simp
          rw [h3, div_pow, ← h6]
          ring
      _ ≤ d ^ 2 / 2 * (1 + 6 * y) := by gcongr
      _ = d ^ 2 / 2 + 3 * (d ^ 3 / s ^ 2) := by
          rw [hy]
          ring
      _ ≤ _ := by
          gcongr
          exact hpow 3 2 (by norm_num) (by norm_num)
  rw [h1]
  linarith

private lemma card_cube {d : ℕ} {s : ℝ} (hs2 : s ^ 2 = 2 ^ d) :
    (Fintype.card (Fin d → Bool) : ℝ) = s ^ 2 := by simp [hs2]

private lemma two_mul_card_top (d : ℕ) :
    2 * #(⊤ : SimpleGraph (Fin d → Bool)).edgeFinset = 2 ^ d * (2 ^ d - 1) := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd

private lemma exists_neighbor_eq {d : ℕ} [Fintype (SimpleGraph.hypercubeGraph d).edgeSet]
    (u v : Fin d → Bool)
    (h : s(u, v) ∈ (SimpleGraph.hypercubeGraph d).edgeFinset) :
    ∃ i, ((SimpleGraph.hypercubeNeighborEquiv u).symm i : Fin d → Bool) = v :=
  ⟨SimpleGraph.hypercubeNeighborEquiv u ⟨v, by simpa using h⟩, by simp⟩

private lemma two_mul_card_hypercube (d : ℕ) [Fintype (SimpleGraph.hypercubeGraph d).edgeSet] :
    2 * #(SimpleGraph.hypercubeGraph d).edgeFinset = d * 2 ^ d := by
  have h := SimpleGraph.hypercubeGraph_edgeSet_ncard d
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at h
  rw [h]
  cases d with
  | zero => simp
  | succ d =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

private lemma card_hypercube_edgeFinset {d : ℕ}
    [Fintype (SimpleGraph.hypercubeGraph d).edgeSet] {s : ℝ} (hs2 : s ^ 2 = 2 ^ d) :
    (#(SimpleGraph.hypercubeGraph d).edgeFinset : ℝ) = s ^ 2 * d / 2 := by
  have : (2 : ℝ) * #(SimpleGraph.hypercubeGraph d).edgeFinset = d * 2 ^ d := by
    exact_mod_cast two_mul_card_hypercube d
  rw [hs2]
  linarith

private lemma sum_polymers_hypercube_le {d : ℕ}
    [Fintype (SimpleGraph.hypercubeGraph d).edgeSet] (hd : 1 ≤ d) {s η y k : ℝ} (hs : 1 ≤ s)
    (hs2 : s ^ 2 = 2 ^ d) (hη : η = d ^ 12 / s) (hy : y = d / s ^ 2) (hη1 : 56 * η ≤ 1)
    (hk : 1 ≤ k) (hkη : 4 * k * η ≤ 1) :
    ∑ p ∈ polymers (SimpleGraph.hypercubeGraph d).edgeFinset,
      ((1 - 2 * y) ^ 2)⁻¹ ^ #p.2 * ((d : ℝ) / Fintype.card (Fin d → Bool)) ^ (#p.1 - 1) *
        k ^ #p.1 ≤
      k ^ 2 * d ^ 2 / 2 + 826 * k ^ 5 * η := by
  have hs0 : 0 < s := by linarith
  have hpow : ∀ a b : ℕ, a ≤ 12 → 1 ≤ b → (d : ℝ) ^ a / s ^ b ≤ η := fun a b ha hb =>
    hη ▸ pow_div_pow_le hd hs ha hb
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hyη : y ≤ η := by
    rw [hy]
    simpa using hpow 1 2 (by norm_num) (by norm_num)
  have hθ := (inv_one_sub_sq_le hy0 (by linarith)).1
  have hh2 : (1 + ((1 - 2 * y) ^ 2)⁻¹) ^ d ≤ (2 * s) ^ 2 := by
    calc (1 + ((1 - 2 * y) ^ 2)⁻¹) ^ d ≤ (2 * (6 * y + 1)) ^ d := by gcongr; linarith
      _ = 2 ^ d * (6 * y + 1) ^ d := mul_pow _ _ _
      _ ≤ 2 ^ d * Real.exp (6 * y) ^ d := by
          gcongr
          exact Real.add_one_le_exp _
      _ = 2 ^ d * Real.exp (6 * (d ^ 2 / s ^ 2)) := by
          rw [← Real.exp_nat_mul, hy]
          congr 2
          ring
      _ ≤ 2 ^ d * Real.exp 1 := by
          gcongr
          linarith [hpow 2 2 (by norm_num) (by norm_num)]
      _ ≤ 2 ^ d * 4 := by
          gcongr
          linarith [Real.exp_one_lt_d9]
      _ = (2 * s) ^ 2 := by rw [mul_pow, hs2]; ring
  have hτ : d ^ 2 * y * k * (2 * s) ≤ 1 / 2 := by
    calc d ^ 2 * y * k * (2 * s) = 2 * k * (d ^ 3 / s ^ 1) := by
          rw [hy]
          field_simp
      _ ≤ 2 * k * η := by
          gcongr
          exact hpow 3 1 (by norm_num) le_rfl
      _ ≤ 1 / 2 := by linarith
  have h := sum_polymers_le (E := (SimpleGraph.hypercubeGraph d).edgeFinset)
    (fun e he => SimpleGraph.not_isDiag_of_mem_edgeSet _ (SimpleGraph.mem_edgeFinset.mp he))
    exists_neighbor_eq (θ := ((1 - 2 * y) ^ 2)⁻¹) (K := k) (h := 2 * s) (by positivity) hy0
    (by linarith) (by positivity) hh2 hτ
  rw [card_cube hs2, card_hypercube_edgeFinset hs2] at h
  rw [card_cube hs2, ← hy]
  exact h.trans (polymer_exponent_le hd hs hη hy hk hη1 rfl)

/-- An explicit lower bound for the containment probability in large dimensions. -/
private lemma one_le_probability_mul {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : η = d ^ 12 / √2 ^ d)
    (hη1 : 8 * Real.exp 2 * η ≤ 1) :
    1 ≤ hypercubeContainmentProbability d * (Real.exp (831 * η) +
      Real.exp (-d ^ 3 + Real.exp 2 ^ 2 * d ^ 2 / 2 + (826 * Real.exp 2 ^ 5 + 3) * η)) := by
  classical
  set s : ℝ := √2 ^ d with hs
  set y : ℝ := d / s ^ 2 with hy
  have hs2 : s ^ 2 = 2 ^ d := by
    rw [hs, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have hs1 : 1 ≤ s := one_le_pow₀ (Real.one_le_sqrt.mpr (by norm_num))
  have hs0 : 0 < s := by linarith
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hK7 : 7 ≤ Real.exp 2 := by
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    nlinarith
  have hη2 : 56 * η ≤ 1 := by nlinarith
  have hpow : ∀ a b : ℕ, a ≤ 12 → 1 ≤ b → (d : ℝ) ^ a / s ^ b ≤ η := fun a b ha hb =>
    hη ▸ pow_div_pow_le hd hs1 ha hb
  have hy0 : 0 ≤ y := by positivity
  have hyη : y ≤ η := by simpa using hpow 1 2 (by norm_num) (by norm_num)
  have hdn : 8 * d ≤ 2 ^ d := by
    have h : 8 * (d : ℝ) ≤ 2 ^ d := by
      rw [← hs2]
      have := hyη
      rw [hy, div_le_iff₀ (by positivity)] at this
      nlinarith [sq_nonneg s]
    exact_mod_cast h
  have hT : 2 * d ^ 3 ≤ Fintype.card (Fin d → Bool) := by
    have h : 2 * (d : ℝ) ^ 3 ≤ 2 ^ d := by
      rw [← hs2]
      have := hpow 3 2 (by norm_num) (by norm_num)
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith [sq_nonneg s]
    simpa using (by exact_mod_cast h : 2 * d ^ 3 ≤ 2 ^ d)
  have hU := two_mul_card_top d
  have hUle : (#(⊤ : SimpleGraph (Fin d → Bool)).edgeFinset : ℝ) ≤ s ^ 2 * s ^ 2 / 2 := by
    have h : 2 * #(⊤ : SimpleGraph (Fin d → Bool)).edgeFinset ≤ 2 ^ d * 2 ^ d :=
      hU.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h' : (2 : ℝ) * #(⊤ : SimpleGraph (Fin d → Bool)).edgeFinset ≤ 2 ^ d * 2 ^ d := by
      exact_mod_cast h
    rw [hs2]
    linarith
  have h2 : 2 * #(SimpleGraph.hypercubeGraph d).edgeFinset ≤
      #(⊤ : SimpleGraph (Fin d → Bool)).edgeFinset := by
    refine Nat.le_of_mul_le_mul_left ?_ (by norm_num : 0 < 2)
    rw [two_mul_card_hypercube, hU]
    calc 2 * (d * 2 ^ d) = 2 ^ d * (2 * d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hmain := exp_le_proportion_mul (SimpleGraph.hypercubeGraph d)
    (Fintype.equivOfCardEq (by simp) : (Fin d → Bool) ≃ Fin (2 ^ d)) exists_neighbor_eq hT h2
    (x := 1 - 2 * y) (by linarith) (by linarith)
  have hw1 := sum_polymers_hypercube_le hd hs1 hs2 hη hy hη2 le_rfl (by linarith)
  have hwK := sum_polymers_hypercube_le hd hs1 hs2 hη hy hη2 (k := Real.exp 2) (by linarith)
    (by linarith)
  simp only [one_pow, mul_one, one_mul] at hw1
  have hL := exponent_lower hd hs1 hη hy hη2 hUle
  rw [← card_hypercube_edgeFinset hs2] at hL
  have hT2 : 2 * ((d ^ 3 : ℕ) : ℝ) ^ 2 / Fintype.card (Fin d → Bool) ≤ 2 * η := by
    rw [card_cube hs2]
    push_cast
    calc 2 * ((d : ℝ) ^ 3) ^ 2 / s ^ 2 = 2 * (d ^ 6 / s ^ 2) := by ring
      _ ≤ _ := by
          gcongr
          exact hpow 6 2 (by norm_num) (by norm_num)
  have hP : 0 ≤ hypercubeContainmentProbability d := by
    unfold hypercubeContainmentProbability
    positivity
  have hfin : Real.exp (d ^ 2 / 2 - 3 * η) ≤
      hypercubeContainmentProbability d * (Real.exp (2 * η) * Real.exp (d ^ 2 / 2 + 826 * η) +
        Real.exp (-(d ^ 3 : ℕ)) *
          Real.exp (Real.exp 2 ^ 2 * d ^ 2 / 2 + 826 * Real.exp 2 ^ 5 * η)) := by
    refine (Real.exp_le_exp.mpr hL).trans (hmain.trans ?_)
    unfold hypercubeContainmentProbability
    gcongr
  calc 1 = Real.exp (-(d ^ 2 / 2 - 3 * η)) * Real.exp (d ^ 2 / 2 - 3 * η) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ ≤ Real.exp (-(d ^ 2 / 2 - 3 * η)) *
        (hypercubeContainmentProbability d *
          (Real.exp (2 * η) * Real.exp (d ^ 2 / 2 + 826 * η) + Real.exp (-(d ^ 3 : ℕ)) *
            Real.exp (Real.exp 2 ^ 2 * d ^ 2 / 2 + 826 * Real.exp 2 ^ 5 * η))) := by gcongr
    _ = hypercubeContainmentProbability d *
        (Real.exp (-(d ^ 2 / 2 - 3 * η) + (2 * η + (d ^ 2 / 2 + 826 * η))) +
          Real.exp (-(d ^ 2 / 2 - 3 * η) +
            (-(d ^ 3 : ℕ) + (Real.exp 2 ^ 2 * d ^ 2 / 2 + 826 * Real.exp 2 ^ 5 * η)))) := by
        simp only [Real.exp_add]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left
          (add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)) hP
        · linarith
        · push_cast
          nlinarith [sq_nonneg (d : ℝ)]

private lemma probability_le_one (d : ℕ) : hypercubeContainmentProbability d ≤ 1 := by
  classical
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_univ _

private lemma tendsto_upper_factor :
    Filter.Tendsto (fun d : ℕ => Real.exp (831 * ((d : ℝ) ^ 12 / √2 ^ d)) +
      Real.exp (-(d : ℝ) ^ 3 + Real.exp 2 ^ 2 * d ^ 2 / 2 +
        (826 * Real.exp 2 ^ 5 + 3) * ((d : ℝ) ^ 12 / √2 ^ d))) Filter.atTop (nhds 1) := by
  have hη : Filter.Tendsto (fun d : ℕ => (d : ℝ) ^ 12 / √2 ^ d) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 12 (by rw [Real.lt_sqrt] <;> norm_num)
  have hcube : Filter.Tendsto (fun d : ℕ => -(d : ℝ) ^ 3 + Real.exp 2 ^ 2 * d ^ 2 / 2)
      Filter.atTop Filter.atBot := by
    have h1 : Filter.Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * (Real.exp 2 ^ 2 / 2 - d))
        Filter.atTop Filter.atBot :=
      ((Filter.tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).atTop_mul_atBot₀
        (Filter.tendsto_atBot_add_const_left _ _
          (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    exact h1.congr fun d => by ring
  have h1 : Filter.Tendsto (fun d : ℕ => Real.exp (831 * ((d : ℝ) ^ 12 / √2 ^ d)))
      Filter.atTop (nhds 1) := by
    simpa using (hη.const_mul 831).rexp
  simpa using h1.add (Real.tendsto_exp_atBot.comp (hcube.atBot_add (hη.const_mul _)))

/--
Resolved true: Riordan proved that `G(2^d, p)` contains a copy of `Q_d` with probability tending to
`1` for every fixed edge probability `p > 1/4`, in particular for `p = 1/2`; erdosproblems.com/578
lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem #578,
https://www.erdosproblems.com/578 (status PROVED); resolution: O. Riordan, Spanning subgraphs of
random graphs, Combin. Probab. Comput. (2000), 125-148, erdosproblems.com/578: solved by Riordan,
who proved this for any edge probability greater than 1/4,
https://doi.org/10.1017/S0963548399004150.
-/
public theorem randomGraphContainsHypercube_holds : randomGraphContainsHypercube := by
  have hinv := tendsto_upper_factor.inv₀ one_ne_zero
  rw [inv_one] at hinv
  have hsmall : ∀ᶠ d : ℕ in Filter.atTop, 8 * Real.exp 2 * ((d : ℝ) ^ 12 / √2 ^ d) ≤ 1 := by
    have h := (tendsto_pow_const_div_const_pow_of_one_lt 12
      (by rw [Real.lt_sqrt] <;> norm_num : 1 < √2)).const_mul (8 * Real.exp 2)
    rw [mul_zero] at h
    exact h.eventually_le_const one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_
    (Filter.Eventually.of_forall probability_le_one)
  filter_upwards [hsmall, Filter.eventually_ge_atTop 1] with d hd1 hd2
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  exact one_le_probability_mul hd2 rfl hd1

end MathlibExt.GraphTheory.RandomGraphSpanningHypercubeErdosProblem578Wanted
