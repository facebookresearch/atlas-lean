/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.Superspreading
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Hom.PowersetCard

/-!
# Likelihood of a partially sampled transmission tree

Infections form a branching process with negative-binomial offspring; each case is sampled
independently with probability `π`, and the outbreak is finished. The observed tree keeps the
cases that are sampled or have a sampled descendant.

## Main results

* `partiallySampledTransmissionTreeLikelihood`: the exclusion probability `ω` lies in `[0, 1]`
  and solves `ω = (1 - π) G(ω)`; Bernoulli thinning gives the included-offspring law; the
  finished-outbreak likelihood of an observed tree is the product over its nodes of the
  sampling factor, the modified offspring function and the generation-time densities; and
  complete sampling gives `ω = 0` and the original offspring law.

The proof decomposes a plane tree at its root into a tuple of subtrees. Sums over trees are
taken in `ℝ≥0∞`, where they always converge. Embeddings of an observed tree into a completion
are counted root by root: each one is a strictly increasing placement of the root's children
together with embeddings of the subtrees.

Source: X. Didelot, C. Fraser, J. Gardy and C. Colijn, "Genomic infectious disease
epidemiology in partially sampled and ongoing outbreaks", Molecular Biology and Evolution
34 (2017), 997–1007, Eqs. (2)–(7), https://doi.org/10.1093/molbev/msw275.
-/

@[expose] public section

open MeasureTheory
open MathlibExt.Biology.Epidemiology.Superspreading

namespace WantedExt.Biology.PartiallySampledTransmissionTreeLikelihood

/-- Finite, nonempty rooted plane trees, encoded by consecutive child indices. -/
def IsPlaneTree (nodes : Finset (List ℕ)) : Prop :=
  [] ∈ nodes ∧
    (∀ a ∈ nodes, ∀ b, b.IsPrefix a → b ∈ nodes) ∧
    (∀ a ∈ nodes, ∀ j k : ℕ, j < k → a ++ [k] ∈ nodes → a ++ [j] ∈ nodes)

abbrev PlaneTree := {nodes : Finset (List ℕ) // IsPlaneTree nodes}

abbrev Node (T : PlaneTree) := {a : List ℕ // a ∈ T.val}

noncomputable def children (T : PlaneTree) (u : Node T) : Finset (Node T) := by
  classical
  exact Finset.univ.filter (fun v => v.val ≠ [] ∧ v.val.dropLast = u.val)

/-- Independent offspring probabilities for a complete finite outbreak shape. -/
noncomputable def outbreakMass (R r : ℝ) (T : PlaneTree) : ℝ :=
  ∏ u : Node T, nbPmf R r (children T u).card

/-- The total probability of finite outbreaks in which no case is sampled. -/
noncomputable def exclusionProbability (R r π : ℝ) : ℝ :=
  ∑' T : PlaneTree, outbreakMass R r T * (1 - π) ^ T.val.card

/-- Bernoulli thinning of an offspring law: each child is excluded with probability `ω`.
This is the unconditioned offspring count of a case, before conditioning on its inclusion. -/
noncomputable def includedOffspringProbability (ν : Measure ℕ) (ω : ℝ) (d : ℕ) : ℝ := by
  classical
  exact ∑' k : ℕ, ν.real {k} *
    ∑ S ∈ (Finset.range k).powersetCard d,
      (1 - ω) ^ S.card * ω ^ (k - S.card)

/-- The modified offspring function; unlike the thinned law, it omits `(1 - ω) ^ d`.
The index `m` represents `k - d` in the sum over `k ≥ d`. -/
noncomputable def modifiedOffspring (R r ω : ℝ) (d : ℕ) : ℝ :=
  ∑' m : ℕ, (Nat.choose (d + m) d : ℝ) * nbPmf R r (d + m) * ω ^ m

/-- A density of nonnegative elapsed times, relative to Lebesgue measure. -/
def IsDelayDensity (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ t, 0 ≤ f t) ∧ (∀ t, t < 0 → f t = 0) ∧
    Integrable f volume ∧ (∫ t, f t) = 1

/-- An observed transmission tree. Every node is sampled or has a sampled descendant;
sampling times exist exactly for sampled cases. -/
structure IncludedTree where
  shape : PlaneTree
  infectionTime : Node shape → ℝ
  samplingTime : Node shape → Option ℝ
  included : ∀ u : Node shape, ∃ v : Node shape,
    u.val.IsPrefix v.val ∧ (samplingTime v).isSome = true
  infection_after_parent : ∀ u : Node shape, ∀ v ∈ children shape u,
    infectionTime u ≤ infectionTime v
  sampling_after_infection : ∀ u : Node shape, ∀ t,
    samplingTime u = some t → infectionTime u ≤ t

/-- Embeddings preserve the root, transmission edges, and the order of included siblings.
Nodes outside the image are the unsampled branches removed from the observation. -/
def IsCompletionEmbedding (T L : PlaneTree) (f : Node T → Node L) : Prop :=
  Function.Injective f ∧
    (∀ u, u.val = [] → (f u).val = []) ∧
    (∀ u v : Node T, ∀ j : ℕ, v.val = u.val ++ [j] →
      ∃ k : ℕ, (f v).val = (f u).val ++ [k]) ∧
    (∀ u v w : Node T, ∀ j k : ℕ,
      v.val = u.val ++ [j] → w.val = u.val ++ [k] → j < k →
      (f v).val.getLastD 0 < (f w).val.getLastD 0)

/-- Sum over placements of the observed tree in a full finite outbreak, with all hidden
cases unsampled. This definition uses the original offspring law, not its modification. -/
noncomputable def completionMass (R r π : ℝ) (T L : PlaneTree) : ℝ := by
  classical
  exact outbreakMass R r L * (1 - π) ^ (L.val.card - T.val.card) *
    ∑ f : Node T → Node L, if IsCompletionEmbedding T L f then (1 : ℝ) else 0

noncomputable def samplingFactor (π : ℝ) (σ : ℝ → ℝ) (infection : ℝ)
    (sampling : Option ℝ) : ℝ :=
  match sampling with
  | none => 1 - π
  | some t => π * σ (t - infection)

noncomputable def timingFactor (π : ℝ) (γ σ : ℝ → ℝ) (T : IncludedTree) : ℝ :=
  ∏ u : Node T.shape,
    samplingFactor π σ (T.infectionTime u) (T.samplingTime u) *
      ∏ v ∈ children T.shape u, γ (T.infectionTime v - T.infectionTime u)

/-- The finished-outbreak marginal likelihood density: sum over full finite latent trees
and order-preserving placements, after integrating the independent hidden timing densities.
The root infection time is fixed; no extinction or root-inclusion normalization is applied. -/
noncomputable def finishedTreeLikelihood (R r π : ℝ) (γ σ : ℝ → ℝ)
    (T : IncludedTree) : ℝ :=
  timingFactor π γ σ T * ∑' L : PlaneTree, completionMass R r π T.shape L


open scoped ENNReal

/-! ### Root decomposition of plane trees -/

private theorem cons_inj_on (i : ℕ) (S : Set (List ℕ)) :
    Set.InjOn (List.cons i) S := fun _ _ _ _ h => List.cons_injective h

/-- The subtree rooted at the `i`-th child of the root. -/
private noncomputable def subTree (S : Finset (List ℕ)) (i : ℕ) : Finset (List ℕ) :=
  S.preimage (List.cons i) (cons_inj_on i _)

private theorem mem_subTree {S : Finset (List ℕ)} {i : ℕ} {b : List ℕ} :
    b ∈ subTree S i ↔ i :: b ∈ S := Finset.mem_preimage

/-- Graft trees below a new root. -/
private def joinSet {k : ℕ} (Ts : Fin k → Finset (List ℕ)) : Finset (List ℕ) :=
  insert [] (Finset.univ.biUnion fun i : Fin k =>
    (Ts i).map ⟨List.cons i.val, List.cons_injective⟩)

private theorem nil_mem_joinSet {k : ℕ} (Ts : Fin k → Finset (List ℕ)) : [] ∈ joinSet Ts :=
  Finset.mem_insert_self _ _

private theorem cons_mem_joinSet_iff {k : ℕ} {Ts : Fin k → Finset (List ℕ)} {j : ℕ}
    {b : List ℕ} : j :: b ∈ joinSet Ts ↔ ∃ h : j < k, b ∈ Ts ⟨j, h⟩ := by
  simp only [joinSet, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk, List.cons.injEq]
  constructor
  · rintro ⟨i, c, hc, rfl, rfl⟩
    exact ⟨i.2, hc⟩
  · rintro ⟨h, hb⟩
    exact ⟨⟨j, h⟩, b, hb, rfl, rfl⟩

private theorem lt_of_cons_mem {k : ℕ} {Ts : Fin k → Finset (List ℕ)} {j : ℕ}
    {b : List ℕ} (h : j :: b ∈ joinSet Ts) : j < k :=
  (cons_mem_joinSet_iff.1 h).1

private theorem mem_of_cons_mem {k : ℕ} {Ts : Fin k → Finset (List ℕ)} {j : ℕ}
    {b : List ℕ} (h : j :: b ∈ joinSet Ts) : b ∈ Ts ⟨j, lt_of_cons_mem h⟩ :=
  (cons_mem_joinSet_iff.1 h).2

private theorem cons_mem_joinSet {k : ℕ} {Ts : Fin k → Finset (List ℕ)} (i : Fin k)
    {b : List ℕ} (h : b ∈ Ts i) : i.val :: b ∈ joinSet Ts :=
  cons_mem_joinSet_iff.2 ⟨i.2, h⟩

private theorem isPlaneTree_subTree {S : Finset (List ℕ)} (hS : IsPlaneTree S) {i : ℕ}
    (hi : [i] ∈ S) : IsPlaneTree (subTree S i) := by
  refine ⟨mem_subTree.2 hi, fun a ha b hb => ?_, fun a ha j k hjk hk => ?_⟩
  · exact mem_subTree.2 (hS.2.1 _ (mem_subTree.1 ha) _ (List.cons_prefix_cons.2 ⟨rfl, hb⟩))
  · have := hS.2.2 (i :: a) (hS.2.1 _ (mem_subTree.1 hk) _ ⟨[k], by simp⟩) j k hjk
      (by simpa using mem_subTree.1 hk)
    exact mem_subTree.2 (by simpa using this)

private theorem isPlaneTree_joinSet {k : ℕ} (Ts : Fin k → PlaneTree) :
    IsPlaneTree (joinSet fun i => (Ts i).val) := by
  refine ⟨nil_mem_joinSet _, fun a ha b hb => ?_, fun a ha j m hjm hm => ?_⟩
  · rcases b with _ | ⟨c, b⟩
    · exact nil_mem_joinSet _
    · rcases a with _ | ⟨c', a⟩
      · exact absurd hb (by simp)
      · obtain ⟨rfl, hba⟩ := List.cons_prefix_cons.1 hb
        exact cons_mem_joinSet ⟨c, lt_of_cons_mem ha⟩
          ((Ts _).2.2.1 _ (mem_of_cons_mem ha) _ hba)
  · rcases a with _ | ⟨c, a⟩
    · have hm' : m < k := lt_of_cons_mem hm
      exact cons_mem_joinSet ⟨j, hjm.trans hm'⟩ (Ts _).2.1
    · have hm' : c :: (a ++ [m]) ∈ joinSet fun i => (Ts i).val := hm
      change c :: (a ++ [j]) ∈ _
      have hmem := mem_of_cons_mem hm'
      exact cons_mem_joinSet ⟨c, lt_of_cons_mem hm'⟩
        ((Ts _).2.2.2 a ((Ts _).2.2.1 _ hmem _ ⟨[m], rfl⟩) j m hjm hmem)

private def joinTree {k : ℕ} (Ts : Fin k → PlaneTree) : PlaneTree :=
  ⟨joinSet fun i => (Ts i).val, isPlaneTree_joinSet Ts⟩

private theorem exists_singleton_not_mem (S : Finset (List ℕ)) : ∃ i : ℕ, [i] ∉ S := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact Set.infinite_of_injective_forall_mem (f := fun i : ℕ => [i])
    (fun _ _ h => List.singleton_injective h) h S.finite_toSet

/-- The number of children of the root. -/
private noncomputable def rootDeg (T : PlaneTree) : ℕ :=
  Nat.find (exists_singleton_not_mem T.val)

private theorem singleton_mem_iff (T : PlaneTree) (i : ℕ) : [i] ∈ T.val ↔ i < rootDeg T := by
  constructor
  · intro h
    by_contra hi
    have hspec := Nat.find_spec (exists_singleton_not_mem T.val)
    rcases (not_lt.1 hi).lt_or_eq with hi | hi
    · exact hspec (T.2.2.2 [] T.2.1 _ _ hi h)
    · subst hi
      exact hspec h
  · intro h
    have := Nat.find_min (exists_singleton_not_mem T.val) h
    simpa using this

private theorem rootDeg_joinTree {k : ℕ} (Ts : Fin k → PlaneTree) :
    rootDeg (joinTree Ts) = k := by
  refine eq_of_forall_lt_iff fun i => ?_
  rw [← singleton_mem_iff]
  constructor
  · exact lt_of_cons_mem
  · exact fun h => cons_mem_joinSet ⟨i, h⟩ (Ts _).2.1

private noncomputable def decomp (T : PlaneTree) (i : Fin (rootDeg T)) : PlaneTree :=
  ⟨subTree T.val i, isPlaneTree_subTree T.2 ((singleton_mem_iff T i).2 i.2)⟩

private theorem joinTree_decomp (T : PlaneTree) : joinTree (decomp T) = T := by
  apply Subtype.ext
  ext a
  rcases a with _ | ⟨j, b⟩
  · exact iff_of_true (nil_mem_joinSet _) T.2.1
  · change j :: b ∈ joinSet _ ↔ _
    rw [cons_mem_joinSet_iff]
    constructor
    · rintro ⟨_, hb⟩
      exact mem_subTree.1 hb
    · intro hb
      have hj : j < rootDeg T := (singleton_mem_iff T j).1
        (T.2.2.1 _ hb _ (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩))
      exact ⟨hj, mem_subTree.2 hb⟩

private theorem subTree_joinSet {k : ℕ} (Ts : Fin k → PlaneTree) (i : Fin k) :
    subTree (joinSet fun i => (Ts i).val) i = (Ts i).val := by
  ext b
  rw [mem_subTree, cons_mem_joinSet_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2, h⟩⟩

/-- Trees with `k` root children are `k`-tuples of trees. -/
private noncomputable def rootEquiv (k : ℕ) :
    (rootDeg ⁻¹' {k} : Set PlaneTree) ≃ (Fin k → PlaneTree) where
  toFun T i := decomp T.1 (Fin.cast (T.2 : rootDeg T.1 = k).symm i)
  invFun Ts := ⟨joinTree Ts, rootDeg_joinTree Ts⟩
  left_inv := by
    rintro ⟨T, hT⟩
    change rootDeg T = k at hT
    subst hT
    exact Subtype.ext (joinTree_decomp T)
  right_inv Ts := by
    funext i
    exact Subtype.ext (subTree_joinSet Ts _)

private theorem tsum_decomp (Φ : PlaneTree → ℝ≥0∞) :
    ∑' T, Φ T = ∑' k : ℕ, ∑' Ts : Fin k → PlaneTree, Φ (joinTree Ts) := by
  rw [← tsum_fiberwise Φ rootDeg]
  congr 1
  funext k
  rw [← (rootEquiv k).symm.tsum_eq]
  rfl

private theorem exists_eq_joinTree (T : PlaneTree) :
    ∃ (k : ℕ) (Ts : Fin k → PlaneTree), T = joinTree Ts :=
  ⟨_, decomp T, (joinTree_decomp T).symm⟩

/-! ### Products over the nodes of a tree -/

private theorem append_single_inj_on (a : List ℕ) (S : Set ℕ) :
    Set.InjOn (fun j : ℕ => a ++ [j]) S := fun _ _ _ _ h => by simpa using h

/-- The number of children of the node `a` in `S`. -/
private noncomputable def deg (S : Finset (List ℕ)) (a : List ℕ) : ℕ :=
  (S.preimage (fun j => a ++ [j]) (append_single_inj_on a _)).card

private theorem notMem_biUnion_cons {k : ℕ} (Ts : Fin k → Finset (List ℕ)) :
    [] ∉ Finset.univ.biUnion fun i : Fin k =>
      (Ts i).map ⟨List.cons i.val, List.cons_injective⟩ := by
  simp

private theorem pairwiseDisjoint_cons {k : ℕ} (Ts : Fin k → Finset (List ℕ)) :
    ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      fun i : Fin k => (Ts i).map ⟨List.cons i.val, List.cons_injective⟩ := by
  intro i _ j _ hij
  refine Finset.disjoint_left.2 fun a ha hb => hij ?_
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at ha hb
  obtain ⟨b, _, rfl⟩ := ha
  obtain ⟨c, _, hc⟩ := hb
  exact Fin.ext (List.cons.inj hc).1.symm

private theorem prod_joinSet {M : Type*} [CommMonoid M] {k : ℕ}
    (Ts : Fin k → Finset (List ℕ)) (h : List ℕ → M) :
    ∏ a ∈ joinSet Ts, h a = h [] * ∏ i, ∏ b ∈ Ts i, h (i.val :: b) := by
  rw [joinSet, Finset.prod_insert (notMem_biUnion_cons Ts),
    Finset.prod_biUnion (pairwiseDisjoint_cons Ts)]
  simp [Finset.prod_map]

private theorem card_joinSet {k : ℕ} (Ts : Fin k → Finset (List ℕ)) :
    (joinSet Ts).card = ∑ i, (Ts i).card + 1 := by
  rw [joinSet, Finset.card_insert_of_notMem (notMem_biUnion_cons Ts),
    Finset.card_biUnion (pairwiseDisjoint_cons Ts)]
  simp

private theorem deg_joinTree_nil {k : ℕ} (Ts : Fin k → PlaneTree) :
    deg (joinTree Ts).val [] = k := by
  rw [deg]
  refine (congrArg Finset.card (?_ : _ = Finset.range k)).trans (Finset.card_range k)
  ext j
  rw [Finset.mem_preimage, Finset.mem_range, List.nil_append]
  exact ⟨lt_of_cons_mem, fun h => cons_mem_joinSet ⟨j, h⟩ (Ts _).2.1⟩

private theorem deg_joinTree_cons {k : ℕ} (Ts : Fin k → PlaneTree) (i : Fin k) (b : List ℕ) :
    deg (joinTree Ts).val (i.val :: b) = deg (Ts i).val b := by
  rw [deg, deg]
  congr 1
  ext j
  rw [Finset.mem_preimage, Finset.mem_preimage, List.cons_append]
  change _ :: _ ∈ joinSet _ ↔ _
  rw [cons_mem_joinSet_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2, h⟩⟩

/-- A product of a function of the node degrees. -/
private noncomputable def treeProd (φ : ℕ → ℝ≥0∞) (S : Finset (List ℕ)) : ℝ≥0∞ :=
  ∏ a ∈ S, φ (deg S a)

private theorem treeProd_joinTree (φ : ℕ → ℝ≥0∞) {k : ℕ} (Ts : Fin k → PlaneTree) :
    treeProd φ (joinTree Ts).val = φ k * ∏ i, treeProd φ (Ts i).val := by
  rw [treeProd, joinTree, prod_joinSet, ← joinTree, deg_joinTree_nil]
  simp only [deg_joinTree_cons, treeProd]

private theorem card_joinTree {k : ℕ} (Ts : Fin k → PlaneTree) :
    (joinTree Ts).val.card = ∑ i, (Ts i).val.card + 1 :=
  card_joinSet _

private theorem one_le_card (T : PlaneTree) : 1 ≤ T.val.card :=
  Finset.card_pos.2 ⟨_, T.2.1⟩

/-! ### Sums over tuples of trees -/

private theorem tsum_pi_prod {α : Type*} :
    ∀ (k : ℕ) (g : Fin k → α → ℝ≥0∞),
      ∑' Ts : Fin k → α, ∏ i, g i (Ts i) = ∏ i, ∑' a, g i a
  | 0, g => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  | k + 1, g => by
    rw [← (Fin.consEquiv fun _ => α).tsum_eq, tsum_prod', Fin.prod_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, tsum_pi_prod k fun i => g i.succ, ENNReal.tsum_mul_right]

/-! ### The generating function of finite outbreaks -/

/-- `∑_T P(T) x^{|T|}`, summed over all finite plane trees. -/
private noncomputable def genF (p : ℕ → ℝ≥0∞) (x : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' T : PlaneTree, treeProd p T.val * x ^ T.val.card

private theorem term_joinTree (p : ℕ → ℝ≥0∞) (x : ℝ≥0∞) {k : ℕ} (Ts : Fin k → PlaneTree) :
    treeProd p (joinTree Ts).val * x ^ (joinTree Ts).val.card =
      p k * x * ∏ i, (treeProd p (Ts i).val * x ^ (Ts i).val.card) := by
  rw [treeProd_joinTree, card_joinTree, pow_succ, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

private theorem genF_eq (p : ℕ → ℝ≥0∞) (x : ℝ≥0∞) :
    genF p x = x * ∑' k, p k * genF p x ^ k := by
  rw [← ENNReal.tsum_mul_left]
  conv_lhs => rw [genF, tsum_decomp]
  congr 1
  funext k
  have h := tsum_pi_prod k fun (_ : Fin k) (T : PlaneTree) => treeProd p T.val * x ^ T.val.card
  simp_rw [term_joinTree, ENNReal.tsum_mul_left, h]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, genF]
  ring

private theorem genF_le_one (p : ℕ → ℝ≥0∞) (x : ℝ≥0∞) (hp : ∑' k, p k ≤ 1) (hx : x ≤ 1) :
    genF p x ≤ 1 := by
  let g : ℕ → PlaneTree → ℝ≥0∞ := fun N T =>
    if T.val.card ≤ N then treeProd p T.val * x ^ T.val.card else 0
  have htrunc : ∀ N, ∑' T, g N T ≤ 1 := by
    intro N
    induction N with
    | zero =>
      have : ∀ T, g 0 T = 0 := fun T => ite_eq_right (by have := one_le_card T; omega)
      simp [this]
    | succ N ih =>
      rw [tsum_decomp]
      calc ∑' k, ∑' Ts : Fin k → PlaneTree, g (N + 1) (joinTree Ts)
          ≤ ∑' k, ∑' Ts : Fin k → PlaneTree, p k * x * ∏ i, g N (Ts i) := by
            refine tsum_le_tsum fun k => tsum_le_tsum fun Ts => ?_
            by_cases h : (joinTree Ts).val.card ≤ N + 1
            · simp only [g, ite_eq_left h]
              rw [term_joinTree]
              gcongr with i
              have hle : (Ts i).val.card ≤ ∑ j, (Ts j).val.card :=
                Finset.single_le_sum (f := fun j => (Ts j).val.card)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              rw [card_joinTree] at h
              rw [ite_eq_left (by omega)]
            · simp only [g, ite_eq_right h]
              exact zero_le
        _ = ∑' k, p k * x * (∑' T, g N T) ^ k := by
            congr 1
            funext k
            rw [ENNReal.tsum_mul_left, tsum_pi_prod k fun _ => g N, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin]
        _ ≤ ∑' k, p k := by
            refine tsum_le_tsum fun k => ?_
            calc p k * x * (∑' T, g N T) ^ k ≤ p k * 1 * 1 := by
                  gcongr
                  exact pow_le_one₀ (zero_le) ih
              _ = p k := by ring
        _ ≤ 1 := hp
  rw [genF, tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ T ∈ s, treeProd p T.val * x ^ T.val.card
      = ∑ T ∈ s, g (s.sup fun T => T.val.card) T := by
        refine Finset.sum_congr rfl fun T hT => ?_
        simp only [g]
        rw [ite_eq_left (Finset.le_sup (f := fun T : PlaneTree => T.val.card) hT)]
    _ ≤ ∑' T, g (s.sup fun T => T.val.card) T := sum_le_tsum s
    _ ≤ 1 := htrunc _

private theorem nil_mem_joinTree {k : ℕ} (Ts : Fin k → PlaneTree) : [] ∈ (joinTree Ts).val :=
  nil_mem_joinSet _

private theorem cons_mem_joinTree {k : ℕ} {Ts : Fin k → PlaneTree} (i : Fin k) {b : List ℕ}
    (h : b ∈ (Ts i).val) : i.val :: b ∈ (joinTree Ts).val :=
  cons_mem_joinSet i h

/-! ### Counting embeddings of a tree into a completion -/

/-- Completion embeddings of `T` into `L`. -/
private abbrev Emb (T L : PlaneTree) := {f : Node T → Node L // IsCompletionEmbedding T L f}

/-- Strictly increasing placements of `d` children among `k` children. -/
private abbrev Placement (d k : ℕ) := {ι : Fin d → Fin k // StrictMono ι}

private theorem getLastD_cons_concat (x m d : ℕ) (l : List ℕ) :
    (x :: (l ++ [m])).getLastD d = m := by
  rw [← List.cons_append, List.getLastD_concat]

section Lift

variable {d k : ℕ} {Ts : Fin d → PlaneTree} {Ls : Fin k → PlaneTree}

/-- Fix the empty address. Map `i :: b` by prefixing `ι i` to the image of `b` under `gs i`.
The child at `i` maps to a direct child only if `gs i` preserves its subtree root. -/
private def liftFun (ι : Fin d → Fin k) (gs : ∀ i, Node (Ts i) → Node (Ls (ι i))) :
    Node (joinTree Ts) → Node (joinTree Ls)
  | ⟨[], _⟩ => ⟨[], nil_mem_joinTree _⟩
  | ⟨j :: b, h⟩ => ⟨_, cons_mem_joinTree (ι ⟨j, lt_of_cons_mem h⟩)
      (gs ⟨j, lt_of_cons_mem h⟩ ⟨b, mem_of_cons_mem h⟩).2⟩

private theorem liftFun_cons (ι : Fin d → Fin k) (gs : ∀ i, Node (Ts i) → Node (Ls (ι i)))
    (i : Fin d) (b : List ℕ) (h : i.val :: b ∈ (joinTree Ts).val) :
    (liftFun ι gs ⟨i.val :: b, h⟩).val = (ι i).val :: (gs i ⟨b, mem_of_cons_mem h⟩).val :=
  rfl

private theorem isCompletionEmbedding_liftFun (ι : Placement d k)
    (gs : ∀ i, Emb (Ts i) (Ls (ι.1 i))) :
    IsCompletionEmbedding (joinTree Ts) (joinTree Ls) (liftFun ι.1 fun i => (gs i).1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_ | ⟨j, b⟩, ha⟩ ⟨_ | ⟨j', b'⟩, ha'⟩ h <;> have h' := congrArg Subtype.val h
    · rfl
    · exact absurd h' (by simp [liftFun])
    · exact absurd h' (by simp [liftFun])
    · simp only [liftFun, List.cons.injEq] at h'
      have hj : j = j' := congrArg Fin.val (ι.2.injective (Fin.ext h'.1))
      subst hj
      have hb := (gs ⟨j, lt_of_cons_mem ha⟩).2.1 (Subtype.ext h'.2)
      simp only [Subtype.mk.injEq] at hb
      subst hb
      rfl
  · rintro ⟨a, ha⟩ (rfl : a = [])
    rfl
  · rintro ⟨_ | ⟨c, b⟩, hu⟩ ⟨v, hv⟩ j (rfl : v = _ ++ [j])
    · refine ⟨(ι.1 ⟨j, lt_of_cons_mem hv⟩).val, ?_⟩
      simp only [liftFun, List.nil_append, List.cons.injEq, true_and]
      exact (gs _).2.2.1 _ rfl
    · obtain ⟨m, hm⟩ := (gs ⟨c, lt_of_cons_mem hu⟩).2.2.2.1 ⟨b, mem_of_cons_mem hu⟩
        ⟨b ++ [j], mem_of_cons_mem hv⟩ j rfl
      exact ⟨m, by simp only [liftFun, List.cons_append, hm]⟩
  · rintro ⟨_ | ⟨c, b⟩, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ j j' (rfl : v = _ ++ [j]) (rfl : w = _ ++ [j']) hjj'
    · have hv' := (gs ⟨j, lt_of_cons_mem hv⟩).2.2.1 ⟨[], (Ts _).2.1⟩ rfl
      have hw' := (gs ⟨j', lt_of_cons_mem hw⟩).2.2.1 ⟨[], (Ts _).2.1⟩ rfl
      simp only [liftFun, List.nil_append]
      rw [hv', hw']
      exact ι.2 (show (⟨j, _⟩ : Fin d) < ⟨j', _⟩ from hjj')
    · have g := (gs ⟨c, lt_of_cons_mem hu⟩).2.2.2
      obtain ⟨m, hm⟩ := g.1 ⟨b, mem_of_cons_mem hu⟩ ⟨b ++ [j], mem_of_cons_mem hv⟩ j rfl
      obtain ⟨m', hm'⟩ := g.1 ⟨b, mem_of_cons_mem hu⟩ ⟨b ++ [j'], mem_of_cons_mem hw⟩ j' rfl
      have ho := g.2 ⟨b, mem_of_cons_mem hu⟩ ⟨b ++ [j], mem_of_cons_mem hv⟩
        ⟨b ++ [j'], mem_of_cons_mem hw⟩ j j' rfl rfl hjj'
      rw [hm, hm', List.getLastD_concat, List.getLastD_concat] at ho
      simp only [liftFun, List.cons_append, hm, hm', getLastD_cons_concat]
      exact ho

/-- The embedding assembled from a placement and embeddings of the subtrees. -/
private def liftEmb (x : Σ ι : Placement d k, ∀ i, Emb (Ts i) (Ls (ι.1 i))) :
    Emb (joinTree Ts) (joinTree Ls) :=
  ⟨liftFun x.1.1 fun i => (x.2 i).1, isCompletionEmbedding_liftFun x.1 x.2⟩

end Lift

private theorem exists_append_of_append {T L : PlaneTree} {f : Node T → Node L}
    (hf : IsCompletionEmbedding T L f) (u : Node T) :
    ∀ (e : List ℕ) (v : Node T), v.val = u.val ++ e → ∃ e', (f v).val = (f u).val ++ e' := by
  intro e
  induction e using List.reverseRecOn with
  | nil =>
    intro v hv
    refine ⟨[], ?_⟩
    rw [Subtype.ext (hv.trans (List.append_nil _)), List.append_nil]
  | append_singleton e0 j ih =>
    intro v hv
    let w : Node T := ⟨u.val ++ e0, T.2.2.1 _ v.2 _ ⟨[j], by rw [hv, List.append_assoc]⟩⟩
    obtain ⟨e', he'⟩ := ih w rfl
    obtain ⟨m, hm⟩ := hf.2.2.1 w v j (by rw [hv, List.append_assoc])
    exact ⟨e' ++ [m], by rw [hm, he', List.append_assoc]⟩

section Decompose

variable {d k : ℕ} {Ts : Fin d → PlaneTree} {Ls : Fin k → PlaneTree}

private def sNode (Ts : Fin d → PlaneTree) (i : Fin d) : Node (joinTree Ts) :=
  ⟨[i.val], cons_mem_joinTree i (Ts i).2.1⟩

private theorem emb_root (f : Emb (joinTree Ts) (joinTree Ls)) :
    (f.1 ⟨[], nil_mem_joinTree _⟩).val = [] :=
  f.2.2.1 _ rfl

private theorem emb_single (f : Emb (joinTree Ts) (joinTree Ls)) (i : Fin d) :
    ∃ m, (f.1 (sNode Ts i)).val = [m] := by
  obtain ⟨m, hm⟩ := f.2.2.2.1 ⟨[], nil_mem_joinTree _⟩ (sNode Ts i) i rfl
  exact ⟨m, by rw [hm, emb_root]; rfl⟩

/-- The root child of the completion hosting the `i`-th root child. -/
private def embHead (f : Emb (joinTree Ts) (joinTree Ls)) (i : Fin d) : Fin k :=
  ⟨(f.1 (sNode Ts i)).val.headD 0, by
    obtain ⟨m, hm⟩ := emb_single f i
    have h := (f.1 (sNode Ts i)).2
    rw [hm] at h ⊢
    exact lt_of_cons_mem h⟩

private theorem embHead_spec (f : Emb (joinTree Ts) (joinTree Ls)) (i : Fin d) :
    (f.1 (sNode Ts i)).val = [(embHead f i).val] := by
  obtain ⟨m, hm⟩ := emb_single f i
  simp [embHead, hm]

private theorem emb_head_tail (f : Emb (joinTree Ts) (joinTree Ls)) (i : Fin d) (b : List ℕ)
    (h : i.val :: b ∈ (joinTree Ts).val) :
    (f.1 ⟨i.val :: b, h⟩).val = (embHead f i).val :: (f.1 ⟨i.val :: b, h⟩).val.tail := by
  obtain ⟨e', he'⟩ := exists_append_of_append f.2 (sNode Ts i) b ⟨_, h⟩ rfl
  rw [he', embHead_spec]
  rfl

/-- The embedding of the `i`-th subtree. -/
private def embTail (f : Emb (joinTree Ts) (joinTree Ls)) (i : Fin d) (b : Node (Ts i)) :
    Node (Ls (embHead f i)) :=
  ⟨(f.1 ⟨i.val :: b.val, cons_mem_joinTree i b.2⟩).val.tail, by
    have h := (f.1 ⟨i.val :: b.val, cons_mem_joinTree i b.2⟩).2
    rw [emb_head_tail] at h
    exact mem_of_cons_mem h⟩

private theorem strictMono_embHead (f : Emb (joinTree Ts) (joinTree Ls)) :
    StrictMono (embHead f) := by
  intro i i' hii'
  have ho := f.2.2.2.2 ⟨[], nil_mem_joinTree _⟩ (sNode Ts i) (sNode Ts i') i i' rfl rfl hii'
  rw [embHead_spec, embHead_spec] at ho
  exact ho

private theorem isCompletionEmbedding_embTail (f : Emb (joinTree Ts) (joinTree Ls))
    (i : Fin d) : IsCompletionEmbedding (Ts i) (Ls (embHead f i)) (embTail f i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨b, hb⟩ ⟨b', hb'⟩ h
    have ht := congrArg Subtype.val h
    have hf := f.2.1 (Subtype.ext ((emb_head_tail f i b _).trans
      ((congrArg _ ht).trans (emb_head_tail f i b' _).symm)))
    exact Subtype.ext (List.cons.inj (congrArg Subtype.val hf)).2
  · rintro ⟨b, hb⟩ (rfl : b = [])
    change (f.1 (sNode Ts i)).val.tail = []
    rw [embHead_spec]
    rfl
  · rintro ⟨u, hu⟩ ⟨v, hv⟩ j (rfl : v = u ++ [j])
    obtain ⟨m, hm⟩ := f.2.2.2.1 ⟨i.val :: u, cons_mem_joinTree i hu⟩
      ⟨i.val :: (u ++ [j]), cons_mem_joinTree i hv⟩ j rfl
    refine ⟨m, ?_⟩
    change (f.1 ⟨i.val :: (u ++ [j]), _⟩).val.tail = (f.1 ⟨i.val :: u, _⟩).val.tail ++ [m]
    rw [hm, emb_head_tail f i u]
    rfl
  · rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ j j' (rfl : v = u ++ [j]) (rfl : w = u ++ [j']) hjj'
    have ho := f.2.2.2.2 ⟨i.val :: u, cons_mem_joinTree i hu⟩
      ⟨i.val :: (u ++ [j]), cons_mem_joinTree i hv⟩ ⟨i.val :: (u ++ [j']), cons_mem_joinTree i hw⟩
      j j' rfl rfl hjj'
    obtain ⟨m, hm⟩ := f.2.2.2.1 ⟨i.val :: u, cons_mem_joinTree i hu⟩
      ⟨i.val :: (u ++ [j]), cons_mem_joinTree i hv⟩ j rfl
    obtain ⟨m', hm'⟩ := f.2.2.2.1 ⟨i.val :: u, cons_mem_joinTree i hu⟩
      ⟨i.val :: (u ++ [j']), cons_mem_joinTree i hw⟩ j' rfl
    rw [hm, hm', List.getLastD_concat, List.getLastD_concat] at ho
    change (f.1 ⟨i.val :: (u ++ [j]), _⟩).val.tail.getLastD 0 <
      (f.1 ⟨i.val :: (u ++ [j']), _⟩).val.tail.getLastD 0
    have hne : (f.1 ⟨i.val :: u, cons_mem_joinTree i hu⟩).val ≠ [] := by
      rw [emb_head_tail]
      exact List.cons_ne_nil _ _
    rw [hm, hm']
    generalize (f.1 ⟨i.val :: u, cons_mem_joinTree i hu⟩).val = l at hne ⊢
    rcases l with _ | ⟨x, t⟩
    · exact absurd rfl hne
    · simpa only [List.cons_append, List.tail_cons, List.getLastD_concat] using ho

private theorem liftEmb_surjective :
    Function.Surjective (liftEmb (Ts := Ts) (Ls := Ls)) := by
  intro f
  refine ⟨⟨⟨embHead f, strictMono_embHead f⟩, fun i =>
    ⟨embTail f i, isCompletionEmbedding_embTail f i⟩⟩, ?_⟩
  apply Subtype.ext
  funext ⟨a, ha⟩
  apply Subtype.ext
  rcases a with _ | ⟨j, b⟩
  · exact (emb_root f).symm
  · exact (emb_head_tail f ⟨j, lt_of_cons_mem ha⟩ b ha).symm

private theorem liftEmb_injective :
    Function.Injective (liftEmb (Ts := Ts) (Ls := Ls)) := by
  rintro ⟨⟨ι, hι⟩, gs⟩ ⟨⟨ι', hι'⟩, gs'⟩ h
  have hv : ∀ (i : Fin d) (b : List ℕ) (hb : b ∈ (Ts i).val),
      (ι i).val :: ((gs i).1 ⟨b, hb⟩).val = (ι' i).val :: ((gs' i).1 ⟨b, hb⟩).val :=
    fun i b hb => congrArg (fun F : Emb _ _ => (F.1 ⟨i.val :: b, cons_mem_joinTree i hb⟩).val) h
  have hιι' : ι = ι' := funext fun i => Fin.ext (List.cons.inj (hv i [] (Ts i).2.1)).1
  subst hιι'
  have hg : gs = gs' := funext fun i => Subtype.ext (funext fun b =>
    Subtype.ext (List.cons.inj (hv i b.val b.2)).2)
  subst hg
  rfl

end Decompose

private noncomputable instance (d k : ℕ) : Fintype (Placement d k) := Fintype.ofFinite _

private theorem card_placement (d k : ℕ) : Fintype.card (Placement d k) = k.choose d := by
  let e : Placement d k ≃ (Fin d ↪o Fin k) :=
    { toFun := fun ι => OrderEmbedding.ofStrictMono ι.1 ι.2
      invFun := fun e => ⟨e, e.strictMono⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (e.trans Set.powersetCard.ofFinEmbEquiv),
    Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem card_emb_joinTree {d k : ℕ} (Ts : Fin d → PlaneTree) (Ls : Fin k → PlaneTree) :
    Nat.card (Emb (joinTree Ts) (joinTree Ls)) =
      ∑ ι : Placement d k, ∏ i, Nat.card (Emb (Ts i) (Ls (ι.1 i))) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨liftEmb_injective, liftEmb_surjective⟩),
    Nat.card_sigma]
  simp only [Nat.card_pi]

/-! ### Summing over completions -/

private theorem card_le_of_emb {T L : PlaneTree} (h : Nat.card (Emb T L) ≠ 0) :
    T.val.card ≤ L.val.card := by
  obtain ⟨⟨f⟩, _⟩ := Nat.card_ne_zero.1 h
  simpa using Fintype.card_le_of_injective f.1 f.2.1

private theorem prod_split {M : Type*} [CommMonoid M] {d k : ℕ} (ι : Fin d → Fin k)
    (hι : Function.Injective ι) (c : Fin k → M) :
    ∏ j, c j = (∏ i, c (ι i)) * ∏ j ∈ Finset.univ \ Finset.univ.image ι, c j := by
  rw [← Finset.prod_image (fun a _ b _ h => hι h), mul_comm,
    Finset.prod_sdiff (Finset.subset_univ _)]

private theorem sum_split {d k : ℕ} (ι : Fin d → Fin k) (hι : Function.Injective ι)
    (c : Fin k → ℕ) :
    ∑ j, c j = ∑ i, c (ι i) + ∑ j ∈ Finset.univ \ Finset.univ.image ι, c j := by
  rw [← Finset.sum_image (fun a _ b _ h => hι h), add_comm,
    Finset.sum_sdiff (Finset.subset_univ _)]

private theorem card_sdiff_image {d k : ℕ} (ι : Fin d → Fin k) (hι : Function.Injective ι) :
    (Finset.univ \ Finset.univ.image ι).card = k - d := by
  rw [Finset.card_univ_sdiff, Finset.card_image_of_injective _ hι, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]

/-- The weight of the completion `L` of the observed tree `T`. -/
private noncomputable def compE (p : ℕ → ℝ≥0∞) (x : ℝ≥0∞) (T L : PlaneTree) : ℝ≥0∞ :=
  treeProd p L.val * x ^ (L.val.card - T.val.card) * Nat.card (Emb T L)

/-- The total weight of the completions of `T`. -/
private noncomputable def genW (p : ℕ → ℝ≥0∞) (x : ℝ≥0∞) (T : PlaneTree) : ℝ≥0∞ :=
  ∑' L, compE p x T L

/-- The modified offspring weights. -/
private noncomputable def modE (p : ℕ → ℝ≥0∞) (x : ℝ≥0∞) (d : ℕ) : ℝ≥0∞ :=
  ∑' m : ℕ, (Nat.choose (d + m) d : ℝ≥0∞) * p (d + m) * genF p x ^ m

section Completion

variable (p : ℕ → ℝ≥0∞) (x : ℝ≥0∞) {d k : ℕ} (Ts : Fin d → PlaneTree)

open Classical in
/-- The weight of the `j`-th root subtree of a completion, given a placement `ι`. -/
private noncomputable def gfun (ι : Placement d k) (j : Fin k) (L : PlaneTree) : ℝ≥0∞ :=
  if h : ∃ i, ι.1 i = j then compE p x (Ts h.choose) L else treeProd p L.val * x ^ L.val.card

private theorem gfun_image (ι : Placement d k) (i : Fin d) (L : PlaneTree) :
    gfun p x Ts ι (ι.1 i) L = compE p x (Ts i) L := by
  have h : ∃ i', ι.1 i' = ι.1 i := ⟨i, rfl⟩
  rw [gfun, dite_eq_left h, ι.2.injective h.choose_spec]

private theorem gfun_not (ι : Placement d k) {j : Fin k}
    (hj : j ∈ Finset.univ \ Finset.univ.image ι.1) (L : PlaneTree) :
    gfun p x Ts ι j L = treeProd p L.val * x ^ L.val.card := by
  have h : ¬ ∃ i, ι.1 i = j := by simpa using hj
  rw [gfun, dite_eq_right h]

private theorem compE_joinTree (Ls : Fin k → PlaneTree) :
    compE p x (joinTree Ts) (joinTree Ls) =
      ∑ ι : Placement d k, p k * ∏ j, gfun p x Ts ι j (Ls j) := by
  rw [compE, card_emb_joinTree, treeProd_joinTree, card_joinTree, card_joinTree]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  have hι := ι.2.injective
  rw [prod_split ι.1 hι fun j => treeProd p (Ls j).val,
    prod_split ι.1 hι fun j => gfun p x Ts ι j (Ls j)]
  simp only [gfun_image]
  rw [Finset.prod_congr rfl fun j hj => gfun_not p x Ts ι hj (Ls j)]
  by_cases h0 : ∃ i, Nat.card (Emb (Ts i) (Ls (ι.1 i))) = 0
  · obtain ⟨i, hi⟩ := h0
    have hl : ∏ i, (Nat.card (Emb (Ts i) (Ls (ι.1 i))) : ℝ≥0∞) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    have hr : ∏ i, compE p x (Ts i) (Ls (ι.1 i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [compE, hi])
    rw [hl, hr]
    simp
  · push Not at h0
    have hle : ∀ i, (Ts i).val.card ≤ (Ls (ι.1 i)).val.card := fun i => card_le_of_emb (h0 i)
    have hexp : ∑ j, (Ls j).val.card - ∑ i, (Ts i).val.card =
        ∑ i, ((Ls (ι.1 i)).val.card - (Ts i).val.card) +
          ∑ j ∈ Finset.univ \ Finset.univ.image ι.1, (Ls j).val.card := by
      rw [sum_split ι.1 hι, Finset.sum_tsub_distrib _ fun i _ => hle i]
      have : ∑ i, (Ts i).val.card ≤ ∑ i, (Ls (ι.1 i)).val.card :=
        Finset.sum_le_sum fun i _ => hle i
      omega
    rw [hexp, pow_add, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [compE, Finset.prod_mul_distrib]
    ring

private theorem genW_joinTree :
    genW p x (joinTree Ts) = modE p x d * ∏ i, genW p x (Ts i) := by
  rw [genW, tsum_decomp]
  simp_rw [compE_joinTree]
  have hsum : ∀ k : ℕ, ∑' Ls : Fin k → PlaneTree,
      ∑ ι : Placement d k, p k * ∏ j, gfun p x Ts ι j (Ls j) =
        (k.choose d : ℝ≥0∞) * p k * genF p x ^ (k - d) * ∏ i, genW p x (Ts i) := by
    intro k
    rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    have hι : ∀ ι : Placement d k, ∑' Ls : Fin k → PlaneTree, p k * ∏ j, gfun p x Ts ι j (Ls j) =
        p k * genF p x ^ (k - d) * ∏ i, genW p x (Ts i) := by
      intro ι
      rw [ENNReal.tsum_mul_left, tsum_pi_prod k (gfun p x Ts ι), prod_split ι.1 ι.2.injective]
      simp only [gfun_image]
      rw [Finset.prod_congr rfl fun j hj => tsum_congr fun L => gfun_not p x Ts ι hj L,
        Finset.prod_const, card_sdiff_image ι.1 ι.2.injective]
      simp only [genW, genF]
      ring
    rw [Finset.sum_congr rfl fun ι _ => hι ι, Finset.sum_const, Finset.card_univ,
      card_placement, nsmul_eq_mul]
    ring
  simp_rw [hsum]
  rw [ENNReal.tsum_mul_right, modE]
  congr 1
  rw [← (add_right_injective d).tsum_eq]
  · simp
  · intro k hk
    by_cases hkd : d ≤ k
    · exact ⟨k - d, by simp [hkd]⟩
    · exact absurd (by simp [Nat.choose_eq_zero_of_lt (not_le.1 hkd)]) hk

end Completion

private theorem genW_eq (p : ℕ → ℝ≥0∞) (x : ℝ≥0∞) (T : PlaneTree) :
    genW p x T = treeProd (modE p x) T.val := by
  induction h : T.val.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    obtain ⟨k, Ts, rfl⟩ := exists_eq_joinTree T
    rw [genW_joinTree, treeProd_joinTree]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ih _ ?_ _ rfl
    rw [← h, card_joinTree]
    have := Finset.single_le_sum (f := fun j => (Ts j).val.card) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega

/-! ### Back to real numbers -/

private theorem treeProd_ne_top {φ : ℕ → ℝ≥0∞} (hφ : ∀ n, φ n ≠ ⊤) (S : Finset (List ℕ)) :
    treeProd φ S ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => hφ _

private theorem compE_ne_top {p : ℕ → ℝ≥0∞} {x : ℝ≥0∞} (hp : ∀ n, p n ≠ ⊤) (hx : x ≠ ⊤)
    (T L : PlaneTree) : compE p x T L ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (treeProd_ne_top hp _) (ENNReal.pow_ne_top hx))
    (ENNReal.natCast_ne_top _)

private theorem card_children (T : PlaneTree) (u : Node T) :
    (children T u).card = deg T.val u.val := by
  classical
  rw [deg]
  symm
  refine Finset.card_bij
    (fun j hj => ⟨u.val ++ [j], (Finset.mem_preimage (f := fun j => u.val ++ [j])).1 hj⟩)
    ?_ ?_ ?_
  · intro j _
    simp [children]
  · intro j _ j' _ h
    simpa using congrArg Subtype.val h
  · intro v hv
    simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hne, hdl⟩ := hv
    have hv' : v.val = u.val ++ [v.val.getLast hne] := by
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      rw [hdl]
    refine ⟨v.val.getLast hne,
      (Finset.mem_preimage (f := fun j => u.val ++ [j])).2 (hv' ▸ v.2), ?_⟩
    exact Subtype.ext hv'.symm

private theorem outbreakMass_eq (R r : ℝ) (T : PlaneTree) :
    outbreakMass R r T = ∏ a ∈ T.val, nbPmf R r (deg T.val a) := by
  rw [outbreakMass, ← Finset.prod_coe_sort T.val]
  exact Finset.prod_congr rfl fun u _ => by rw [card_children]

private theorem ofReal_outbreakMass {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (T : PlaneTree) :
    ENNReal.ofReal (outbreakMass R r T) =
      treeProd (fun n => ENNReal.ofReal (nbPmf R r n)) T.val := by
  rw [outbreakMass_eq, ENNReal.ofReal_prod_of_nonneg fun _ _ => nbPmf_nonneg hr hR _]
  rfl

private theorem outbreakMass_nonneg {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (T : PlaneTree) :
    0 ≤ outbreakMass R r T :=
  Finset.prod_nonneg fun _ _ => nbPmf_nonneg hr hR _

private theorem exclusionProbability_eq {R r π : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hπ : π ≤ 1) :
    exclusionProbability R r π =
      (genF (fun n => ENNReal.ofReal (nbPmf R r n)) (ENNReal.ofReal (1 - π))).toReal := by
  have hx : 0 ≤ 1 - π := sub_nonneg.2 hπ
  rw [genF, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun T => ?_
    rw [← ofReal_outbreakMass hr hR, ← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_mul
      (outbreakMass_nonneg hr hR T), ENNReal.toReal_ofReal
      (mul_nonneg (outbreakMass_nonneg hr hR T) (pow_nonneg hx _))]
  · exact fun T => ENNReal.mul_ne_top (treeProd_ne_top (fun _ => ENNReal.ofReal_ne_top) T.val)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

private theorem tsum_completionMass_eq {R r π : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hπ : π ≤ 1)
    (T : PlaneTree) :
    ∑' L, completionMass R r π T L =
      (genW (fun n => ENNReal.ofReal (nbPmf R r n)) (ENNReal.ofReal (1 - π)) T).toReal := by
  classical
  have hx : 0 ≤ 1 - π := sub_nonneg.2 hπ
  have hcount : ∀ L, (∑ f : Node T → Node L,
      if IsCompletionEmbedding T L f then (1 : ℝ) else 0) = Nat.card (Emb T L) := by
    intro L
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [genW, ENNReal.tsum_toReal_eq
    (compE_ne_top (fun _ => ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top T)]
  refine tsum_congr fun L => ?_
  have h : completionMass R r π T L =
      outbreakMass R r L * (1 - π) ^ (L.val.card - T.val.card) * Nat.card (Emb T L) := by
    rw [← hcount]
    rfl
  rw [h, compE, ENNReal.toReal_mul, ENNReal.toReal_mul, ← ofReal_outbreakMass hr hR,
    ENNReal.toReal_ofReal (outbreakMass_nonneg hr hR L), ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hx, ENNReal.toReal_natCast]

private theorem modifiedOffspring_eq {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R) {ω : ℝ} (hω : 0 ≤ ω)
    (x : ℝ≥0∞) (hF : genF (fun n => ENNReal.ofReal (nbPmf R r n)) x = ENNReal.ofReal ω)
    (d : ℕ) :
    modifiedOffspring R r ω d =
      (modE (fun n => ENNReal.ofReal (nbPmf R r n)) x d).toReal := by
  rw [modE, hF, ENNReal.tsum_toReal_eq fun _ => ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine tsum_congr fun m => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (nbPmf_nonneg hr hR _), ENNReal.toReal_ofReal hω]

private theorem tsum_ofReal_nbPmf_le {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R) :
    ∑' k, ENNReal.ofReal (nbPmf R r k) ≤ 1 := by
  have h := hasSum_nbPmf_mul_pow hr hR (s := 1) ⟨zero_le_one, le_rfl⟩
  simp only [one_pow, mul_one, nbPgf, sub_self, mul_zero, add_zero, Real.one_rpow] at h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => nbPmf_nonneg hr hR _) h.summable, h.tsum_eq,
    ENNReal.ofReal_one]

private theorem includedOffspringProbability_eq {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (ω : ℝ)
    (d : ℕ) :
    includedOffspringProbability (nbOffspring R r) ω d =
      ∑' m : ℕ, (Nat.choose (d + m) d : ℝ) * nbPmf R r (d + m) * ω ^ m * (1 - ω) ^ d := by
  have hsum : ∀ k : ℕ, ∑ S ∈ (Finset.range k).powersetCard d,
      (1 - ω) ^ S.card * ω ^ (k - S.card) = k.choose d * ((1 - ω) ^ d * ω ^ (k - d)) := by
    intro k
    rw [Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.1 hS).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
  simp only [includedOffspringProbability, hsum, nbOffspring,
    ProbabilityTheory.negBinomialMeasure_real_singleton hr hR, ← nbPmf_eq_negBinomialReal]
  rw [← (add_right_injective d).tsum_eq]
  · refine tsum_congr fun m => ?_
    simp only [add_tsub_cancel_left]
    ring
  · intro k hk
    by_cases hkd : d ≤ k
    · exact ⟨k - d, by simp [hkd]⟩
    · exact absurd (by simp [Nat.choose_eq_zero_of_lt (not_le.1 hkd)]) hk
/-- Likelihood of a partially sampled transmission tree in a finished outbreak.

Offspring have the existing negative-binomial law with dispersion `r` and mean
`R = r * p / (1 - p)`. Thus the success parameter used by the distribution library is
`1 - p`. Offspring counts, child generation times, sampling indicators, and sampling
delays are independent, as expressed by the full-tree product and Bernoulli thinning.

The exclusion probability satisfies the sampling fixed-point equation. Thinning gives the
included-offspring law, whereas the likelihood uses the modified offspring function without
the thinning factor. The likelihood is a density in the edge generation times and the
observed sampling delays, for each finite plane shape and sampling pattern; it is not a
singleton-event probability. In `samplingFactor`, `none` and `some t` represent `s = 0`
and `s = 1`, respectively, giving the page's two sampling powers without dummy times.
Every observed node has a sampled descendant (possibly itself). Finite latent completions
express a finished outbreak; the statement imposes no subcriticality assumption. For positive
sampling probability an infinite outbreak with no sampled cases has probability zero.

Complete sampling gives zero exclusion probability and the original offspring function.

Source: X. Didelot, C. Fraser, J. Gardy and C. Colijn, "Genomic infectious disease
epidemiology in partially sampled and ongoing outbreaks", Molecular Biology and Evolution
34 (2017), 997–1007, "Basic Epidemiological Model" and "Finished Outbreak Scenario",
Eqs. (2)–(7), https://doi.org/10.1093/molbev/msw275. -/
public theorem partiallySampledTransmissionTreeLikelihood
    (r p π : ℝ) (hr : 0 < r) (hp : 0 < p) (hp_one : p < 1)
    (hπ : 0 < π) (hπ_one : π ≤ 1) :
    let R := r * p / (1 - p)
    let ω := exclusionProbability R r π
    (ω ∈ Set.Icc (0 : ℝ) 1 ∧ ω = (1 - π) * nbPgf R r ω) ∧
    (∀ d : ℕ, includedOffspringProbability (nbOffspring R r) ω d =
      ∑' m : ℕ, (Nat.choose (d + m) d : ℝ) * nbPmf R r (d + m) *
        ω ^ m * (1 - ω) ^ d) ∧
    (∀ γ σ : ℝ → ℝ, IsDelayDensity γ → IsDelayDensity σ → ∀ T : IncludedTree,
      finishedTreeLikelihood R r π γ σ T =
        ∏ u : Node T.shape,
          samplingFactor π σ (T.infectionTime u) (T.samplingTime u) *
            modifiedOffspring R r ω (children T.shape u).card *
              ∏ v ∈ children T.shape u, γ (T.infectionTime v - T.infectionTime u)) ∧
    (π = 1 → ω = 0 ∧ modifiedOffspring R r ω = nbPmf R r)
    := by
  intro R ω
  have hR : 0 ≤ R := div_nonneg (mul_nonneg hr.le hp.le) (sub_nonneg.2 hp_one.le)
  have hx : 0 ≤ 1 - π := sub_nonneg.2 hπ_one
  set pE : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (nbPmf R r n)
  set xE : ℝ≥0∞ := ENNReal.ofReal (1 - π)
  have hF1 : genF pE xE ≤ 1 :=
    genF_le_one pE xE (tsum_ofReal_nbPmf_le hr hR) (ENNReal.ofReal_le_one.2 (by linarith))
  have hFtop : genF pE xE ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hF1
  have hω : ω = (genF pE xE).toReal := exclusionProbability_eq hr hR hπ_one
  have hω0 : 0 ≤ ω := hω ▸ ENNReal.toReal_nonneg
  have hω1 : ω ≤ 1 := hω ▸ ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hF1)
  have hFω : genF pE xE = ENNReal.ofReal ω := by rw [hω, ENNReal.ofReal_toReal hFtop]
  refine ⟨⟨⟨hω0, hω1⟩, ?_⟩, includedOffspringProbability_eq hr hR ω, ?_, ?_⟩
  · have hpgf := (hasSum_nbPmf_mul_pow hr hR ⟨hω0, hω1⟩).tsum_eq
    conv_lhs => rw [hω, genF_eq, hFω]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hx, ← hpgf,
      ENNReal.tsum_toReal_eq fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    congr 1
    refine tsum_congr fun k => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (nbPmf_nonneg hr hR _),
      ENNReal.toReal_ofReal hω0]
  · intro γ σ _ _ T
    rw [finishedTreeLikelihood, timingFactor, tsum_completionMass_eq hr hR hπ_one, genW_eq,
      treeProd, ENNReal.toReal_prod, ← Finset.prod_coe_sort T.shape.val, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [card_children, modifiedOffspring_eq hr hR hω0 xE hFω]
    ring
  · intro hπ1
    have hω' : ω = 0 := by
      change exclusionProbability R r π = 0
      rw [exclusionProbability, hπ1, sub_self]
      exact (tsum_congr fun T => by
        rw [zero_pow (by have := one_le_card T; omega), mul_zero]).trans tsum_zero
    refine ⟨hω', funext fun d => ?_⟩
    rw [hω', modifiedOffspring, tsum_eq_single 0 fun m hm => by simp [hm]]
    simp


end WantedExt.Biology.PartiallySampledTransmissionTreeLikelihood
