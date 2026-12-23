/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Group.GroupTopology
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Complete refinements of group topologies on countable groups (Kourovka Notebook Problem 10.7)

Let `G` be a countable group with a Hausdorff, first-countable group topology that is not discrete.
The main result, `countableGroupTopologyStrengthening_holds`, gives a finer group topology that is
not discrete either and makes `G` Raikov complete. This is a positive answer to Problem 10.7 of the
Kourovka Notebook, posed by V. I. Arnautov.
-/

@[expose] public section

namespace MathlibExt.Topology.CountableGroupCompleteStrengtheningKourovka10Problem7Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 10.7 (V. I.
Arnautov) (not read; unverified).
UnsolvedMath record UM-00700624 (`KOU-10.7`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

In Mathlib's order on `GroupTopology`, `σ ≤ τ` says that `σ` is finer than `τ`, and the least
element `⊥` is the discrete topology. A topology finer than a Hausdorff one is Hausdorff too.
Completeness is Raikov completeness, for the two-sided uniformity: the weakest of the standard
notions, implied by completeness for the left or the right uniformity.
-/

/-- The group `G` is complete for the topology `t` in Raikov's sense: every proper filter that is
Cauchy for the two-sided uniformity (for every neighbourhood `U` of `1` it contains a set `A` with
`x⁻¹ y ∈ U` and `y x⁻¹ ∈ U` for all `x, y ∈ A`) converges. -/
def IsRaikovComplete {G : Type*} [Group G] (t : TopologicalSpace G) : Prop :=
  ∀ F : Filter G, F.NeBot →
    (∀ U ∈ @nhds G t 1, ∃ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, x⁻¹ * y ∈ U ∧ y * x⁻¹ ∈ U) →
      ∃ g : G, F ≤ @nhds G t g

/-- **Kourovka Problem 10.7 (Arnautov's question on countable groups).**
The statement that whenever $\tau$ is a Hausdorff, first-countable group topology on a countable
group $G$ and $\tau$ is not discrete, there is a group topology $\sigma \supseteq \tau$ on $G$ that
is not discrete either and makes $G$ Raikov complete: every proper filter $\mathcal{F}$ on $G$ that
is Cauchy for the two-sided uniformity (for every $\sigma$-neighbourhood $U$ of $1$ there is
$A \in \mathcal{F}$ with $x^{-1}y \in U$ and $yx^{-1} \in U$ for all $x, y \in A$) converges to some
point of $G$ in $\sigma$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 10.7 (V. I.
Arnautov) (not read; unverified). -/
def countableGroupTopologyStrengthening : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (τ : GroupTopology G),
    @T2Space G τ.toTopologicalSpace → @FirstCountableTopology G τ.toTopologicalSpace → τ ≠ ⊥ →
      ∃ σ : GroupTopology G, σ ≤ τ ∧ σ ≠ ⊥ ∧ IsRaikovComplete σ.toTopologicalSpace

open Filter Function Set TopologicalSpace
open scoped Pointwise _root_.Topology

/-! ### The topology coherent with a sequence of subspaces -/

section CoherentTopology

variable {G : Type*} [TopologicalSpace G] {K : ℕ → Set G}

/-- The topology on `G` coherent with the subspaces `K n`: a set is open when its trace on every
`K n` is relatively open. -/
private abbrev coherentTopology (K : ℕ → Set G) : TopologicalSpace G :=
  ⨆ n, coinduced ((↑) : K n → G) inferInstance

private theorem isOpen_coherentTopology_iff {U : Set G} :
    IsOpen[coherentTopology K] U ↔ ∀ n, ∀ x ∈ K n, x ∈ U → U ∈ 𝓝[K n] x := by
  simp_rw [isOpen_iSup_iff, isOpen_coinduced, isOpen_iff_mem_nhds, Subtype.forall, mem_preimage,
    preimage_coe_mem_nhds_subtype]

private theorem coherentTopology_le : coherentTopology K ≤ ‹TopologicalSpace G› :=
  iSup_le fun _ => continuous_subtype_val.coinduced_le

/-- A compact `K n` stays compact in the coherent topology. -/
private theorem isCompact_coherentTopology {n : ℕ} (hK : IsCompact (K n)) :
    @IsCompact G (coherentTopology K) (K n) := by
  have := isCompact_iff_compactSpace.1 hK
  simpa using @isCompact_range _ _ _ (coherentTopology K) _ _
    (continuous_iSup_rng (i := n) continuous_coinduced_rng)

/-- A continuous map sending each `K n` into some `K m` stays continuous for the coherent
topology. -/
private theorem continuous_coherentTopology {f : G → G} (hf : Continuous f)
    (hK : ∀ n, ∃ m, MapsTo f (K n) (K m)) :
    Continuous[coherentTopology K, coherentTopology K] f := by
  refine continuous_def.2 fun U hU => isOpen_coherentTopology_iff.2 fun n x hxn hx => ?_
  obtain ⟨m, hm⟩ := hK n
  exact hf.continuousWithinAt.tendsto_nhdsWithin hm
    (isOpen_coherentTopology_iff.1 hU m (f x) (hm hxn) hx)

end CoherentTopology

/-! ### Exhaustions of a countable topological group by compact sets -/

section GroupExhaustion

variable {G : Type*} [TopologicalSpace G] [Group G] {g : ℕ → G} {K : ℕ → Set G}

/-- The sequence `g` enumerates the topological group `G`, and `K` is an increasing sequence of
compact subsets of `G` such that `K 0` contains `1` and `K (n + 1)` contains the products and the
inverses of the elements of `K n` and the element `g n`. -/
private structure IsGroupExhaustion (g : ℕ → G) (K : ℕ → Set G) : Prop where
  surjective : Surjective g
  isCompact n : IsCompact (K n)
  monotone : Monotone K
  one_mem : 1 ∈ K 0
  mul_subset n : K n * K n ⊆ K (n + 1)
  inv_subset n : (K n)⁻¹ ⊆ K (n + 1)
  mem n : g n ∈ K (n + 1)

/-- In a topological group enumerated by `g`, every compact set containing `1` is the first term of
a group exhaustion. -/
private theorem exists_isGroupExhaustion [IsTopologicalGroup G] (hg : Surjective g) {S : Set G}
    (hS : IsCompact S) (h1S : 1 ∈ S) : ∃ K, IsGroupExhaustion g K ∧ K 0 = S := by
  let K : ℕ → Set G := fun n => Nat.rec S (fun n A => insert (g n) (A ∪ A * A ∪ A⁻¹)) n
  exact ⟨K, {
    surjective := hg
    isCompact n := by
      induction n with
      | zero => exact hS
      | succ n ih => exact ((ih.union (ih.mul ih)).union ih.inv).insert _
    monotone := monotone_nat_of_le_succ fun _ _ hx => .inr (.inl (.inl hx))
    one_mem := h1S
    mul_subset _ _ hx := .inr (.inl (.inr hx))
    inv_subset _ _ hx := .inr (.inr hx)
    mem _ := mem_insert _ _ }, rfl⟩

/-- A filter that is Cauchy for the two-sided uniformity and has no limit contains the complement
of an open neighbourhood of any given compact set. -/
private theorem exists_isOpen_compl_mem [IsTopologicalGroup G] {F : Filter G}
    (hF : ∀ U ∈ 𝓝 (1 : G), ∃ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, x⁻¹ * y ∈ U ∧ y * x⁻¹ ∈ U)
    (hlim : ∀ x, ¬ F ≤ 𝓝 x) {C : Set G} (hC : IsCompact C) :
    ∃ O : Set G, IsOpen O ∧ C ⊆ O ∧ Oᶜ ∈ F := by
  have h : Disjoint (𝓝ˢ C) F := by
    refine hC.disjoint_nhdsSet_left.2 fun x _ => ?_
    by_contra hx
    refine hlim x fun U hU => ?_
    rw [← nhds_mul_nhds_one] at hU
    obtain ⟨P, hP, W, hW, hPW⟩ := Filter.mem_mul.1 hU
    obtain ⟨A, hA, hAW⟩ := hF W hW
    obtain ⟨a, haP, haA⟩ :=
      (neBot_iff.2 (mt disjoint_iff.2 hx)).nonempty_of_mem (inter_mem_inf hP hA)
    filter_upwards [hA] with b hb
    simpa using hPW (mul_mem_mul haP (hAW a haA b hb).1)
  obtain ⟨O, ⟨hO, hCO⟩, hOF⟩ := (hasBasis_nhdsSet C).disjoint_iff_left.1 h
  exact ⟨O, hO, hCO, hOF⟩

namespace IsGroupExhaustion

private theorem mul_mem (hK : IsGroupExhaustion g K) {i j n : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    {x y : G} (hx : x ∈ K i) (hy : y ∈ K j) : x * y ∈ K (n + 1) :=
  hK.mul_subset n (mul_mem_mul (hK.monotone hi hx) (hK.monotone hj hy))

variable [IsTopologicalGroup G]

private theorem continuous_mul_left (hK : IsGroupExhaustion g K) (a : G) :
    Continuous[coherentTopology K, coherentTopology K] (a * ·) := by
  obtain ⟨i, rfl⟩ := hK.surjective a
  exact continuous_coherentTopology (continuous_const_mul _) fun n =>
    ⟨_, fun _ hx => hK.mul_mem (le_max_left (i + 1) n) (le_max_right _ _) (hK.mem i) hx⟩

/-- Multiplication is continuous at `(1, 1)` for the topology coherent with a group exhaustion. -/
private theorem exists_isOpen_mul_subset (hK : IsGroupExhaustion g K) {U : Set G}
    (hU : IsOpen[coherentTopology K] U) (h1U : (1 : G) ∈ U) :
    ∃ V : Set G, IsOpen[coherentTopology K] V ∧ 1 ∈ V ∧ V * V ⊆ U := by
  have step (n : ℕ) {C : Set G} (hC : IsCompact C) (hCK : C ⊆ K n) (hCU : C * C ⊆ U) :
      ∃ O : Set G, C ⊆ O ∧ IsOpen O ∧ (closure O ∩ K n) * (closure O ∩ K n) ⊆ U := by
    have hmaps : MapsTo (fun p : G × G => p.1 * p.2) (K n ×ˢ K n) (K (n + 1)) := fun p hp =>
      hK.mul_subset n (mul_mem_mul hp.1 hp.2)
    have hn : {p : G × G | p.1 * p.2 ∈ U} ∈ 𝓝ˢ[K n ×ˢ K n] (C ×ˢ C) :=
      mem_nhdsSetWithin_iff_forall.2 fun p hp =>
        continuous_mul.continuousWithinAt.tendsto_nhdsWithin hmaps <|
          isOpen_coherentTopology_iff.1 hU (n + 1) _ (hmaps ⟨hCK hp.1, hCK hp.2⟩)
            (hCU (mul_mem_mul hp.1 hp.2))
    obtain ⟨u, hu, v, hv, huv⟩ := generalized_tube_lemma' hC hC hn
    obtain ⟨O, hO, hCO, hOuv⟩ :=
      hC.exists_isOpen_closure_subset (mem_inf_principal.1 (inter_mem hu hv))
    exact ⟨O, hCO, hO, mul_subset_iff.2 fun x hx y hy =>
      huv (mk_mem_prod (hOuv hx.1 hx.2).1 (hOuv hy.1 hy.2).2)⟩
  obtain ⟨O₀, h1O, hO₀⟩ :=
    step 0 isCompact_singleton (singleton_subset_iff.2 hK.one_mem) (by simpa using h1U)
  choose! O' hO' using fun n (O : Set G) =>
    step (n + 1) ((hK.isCompact n).inter_left (isClosed_closure (s := O)))
      (inter_subset_right.trans (hK.monotone n.le_succ))
  let O : ℕ → Set G := fun n => Nat.rec O₀ O' n
  have hO (n : ℕ) : IsOpen (O n) ∧ (closure (O n) ∩ K n) * (closure (O n) ∩ K n) ⊆ U := by
    induction n with
    | zero => exact hO₀
    | succ n ih => exact (hO' n _ ih.2).2
  have hmono : Monotone fun n => O n ∩ K n := monotone_nat_of_le_succ fun n x hx =>
    ⟨(hO' n _ (hO n).2).1 ⟨subset_closure hx.1, hx.2⟩, hK.monotone n.le_succ hx.2⟩
  refine ⟨⋃ n, O n ∩ K n, isOpen_coherentTopology_iff.2 fun n x hxn hx => ?_,
    mem_iUnion.2 ⟨0, h1O rfl, hK.one_mem⟩, mul_subset_iff.2 fun x hx y hy => ?_⟩
  · obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    have hxO : x ∈ O (max n m) := (hmono (le_max_right n m) hm).1
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hO _).1.mem_nhds hxO), self_mem_nhdsWithin]
      with y hy hyn
    exact mem_iUnion_of_mem (max n m) ⟨hy, hK.monotone (le_max_left n m) hyn⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    have h (n : ℕ) : O n ∩ K n ⊆ closure (O n) ∩ K n := inter_subset_inter_left _ subset_closure
    exact (hO (max i j)).2 <|
      mul_mem_mul (h _ (hmono (le_max_left i j) hi)) (h _ (hmono (le_max_right i j) hj))

/-- The topology coherent with a group exhaustion is a group topology. -/
private theorem isTopologicalGroup (hK : IsGroupExhaustion g K) :
    @IsTopologicalGroup G (coherentTopology K) _ := by
  have hl (a : G) := hK.continuous_mul_left a
  have hr (a : G) : Continuous[coherentTopology K, coherentTopology K] (· * a) := by
    obtain ⟨i, rfl⟩ := hK.surjective a
    exact continuous_coherentTopology (continuous_mul_const _) fun n =>
      ⟨_, fun _ hx => hK.mul_mem (le_max_left n (i + 1)) (le_max_right _ _) hx (hK.mem i)⟩
  have hi : Continuous[coherentTopology K, coherentTopology K] (·⁻¹) :=
    continuous_coherentTopology continuous_inv fun n =>
      ⟨n + 1, fun _ hx => hK.inv_subset n (inv_mem_inv.2 hx)⟩
  have hm {U : Set G} (hU : IsOpen[coherentTopology K] U) (h1U : (1 : G) ∈ U) :=
    hK.exists_isOpen_mul_subset hU h1U
  let := coherentTopology K
  have : SeparatelyContinuousMul G := ⟨hl _, hr _⟩
  refine .of_nhds_one' ?_ (by simpa using hi.tendsto 1)
    (fun x => by simpa using! ((Homeomorph.mulLeft x).map_nhds_eq 1).symm)
    fun x => by simpa using! ((Homeomorph.mulRight x).map_nhds_eq 1).symm
  refine ((nhds_basis_opens (1 : G)).prod_self.tendsto_iff (nhds_basis_opens 1)).2 ?_
  rintro U ⟨h1U, hU⟩
  obtain ⟨V, hV, h1V, hVU⟩ := hm hU h1U
  exact ⟨V, ⟨h1V, hV⟩, fun p hp => hVU (mul_mem_mul hp.1 hp.2)⟩

/-- The topology coherent with a group exhaustion is Raikov complete. -/
private theorem isRaikovComplete (hK : IsGroupExhaustion g K) :
    IsRaikovComplete (coherentTopology K) := by
  intro F hF hFc
  by_contra! hlim
  choose O hO hKO hOF using fun n => @exists_isOpen_compl_mem G (coherentTopology K) _
    hK.isTopologicalGroup F hFc hlim _ (isCompact_coherentTopology (hK.isCompact n))
  have hV : IsOpen[coherentTopology K] {x | ∀ i, g i * x ∈ O (i + 2)} := by
    refine isOpen_coherentTopology_iff.2 fun n x hxn hx => ?_
    have h (i : ℕ) (_ : i ∈ Iio n) : ∀ᶠ y in 𝓝[K n] x, g i * y ∈ O (i + 2) :=
      isOpen_coherentTopology_iff.1 (continuous_def.1 (hK.continuous_mul_left (g i)) _ (hO _))
        n x hxn (hx i)
    filter_upwards [(finite_Iio n).eventually_all.2 h, self_mem_nhdsWithin] with y hy hyn i
    obtain hi | hi := lt_or_ge i n
    · exact hy i hi
    · exact hKO _ (hK.mul_mem le_rfl (by omega) (hK.mem i) hyn)
  have h1V : (1 : G) ∈ {x | ∀ i, g i * x ∈ O (i + 2)} := fun i =>
    hKO _ (hK.monotone (i + 1).le_succ (by simpa using hK.mem i))
  obtain ⟨A, hA, hAV⟩ := hFc _ (@IsOpen.mem_nhds G (coherentTopology K) _ _ hV h1V)
  obtain ⟨a, ha⟩ := hF.nonempty_of_mem hA
  obtain ⟨i, rfl⟩ := hK.surjective a
  obtain ⟨b, hbA, hbO⟩ := hF.nonempty_of_mem (inter_mem hA (hOF (i + 2)))
  exact hbO (by simpa using (hAV _ ha b hbA).1 i)

end IsGroupExhaustion

end GroupExhaustion

/-- **Complete strengthenings of first-countable group topologies on countable groups.**
Let $G$ be a countable group and let $\tau$ be a Hausdorff, first-countable group topology on $G$
that is not discrete. Then there is a group topology $\sigma \supseteq \tau$ on $G$ that is not
discrete either and makes $G$ Raikov complete: every proper filter $\mathcal{F}$ on $G$ that is
Cauchy for the two-sided uniformity (for every $\sigma$-neighbourhood $U$ of $1$ there is
$A \in \mathcal{F}$ with $x^{-1}y \in U$ and $yx^{-1} \in U$ for all $x, y \in A$) converges to some
point of $G$ in $\sigma$. So Kourovka Problem 10.7 has a positive answer.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 10.7 (V. I.
Arnautov) (not read; unverified); resolution: V. I. Arnautov and E. I. Kabanova, Siberian Math. J.
31 (1990), 1-10. -/
public theorem countableGroupTopologyStrengthening_holds :
    countableGroupTopologyStrengthening := by
  intro G _ _ τ _ _ hτ
  let := τ.toTopologicalSpace
  have := τ.toIsTopologicalGroup
  have : (𝓝[≠] (1 : G)).NeBot := by
    refine neBot_iff.2 fun h => hτ ?_
    have := discreteTopology_of_isOpen_singleton_one ((isOpen_singleton_iff_punctured_nhds 1).2 h)
    exact GroupTopology.toTopologicalSpace_injective this.eq_bot
  obtain ⟨a, ha⟩ := exists_seq_tendsto (𝓝[≠] (1 : G))
  obtain ⟨ha1, hne⟩ := tendsto_nhdsWithin_iff.1 ha
  obtain ⟨g, hg⟩ := exists_surjective_nat G
  obtain ⟨K, hK, hK0⟩ := exists_isGroupExhaustion hg ha1.isCompact_insert_range (mem_insert _ _)
  refine ⟨⟨coherentTopology K, hK.isTopologicalGroup⟩, coherentTopology_le, fun h => ?_,
    hK.isRaikovComplete⟩
  have h1 : IsOpen[coherentTopology K] {(1 : G)} := by
    rw [show coherentTopology K = ⊥ from congrArg GroupTopology.toTopologicalSpace h]
    trivial
  have haK : Tendsto a atTop (𝓝[K 0] 1) := tendsto_nhdsWithin_iff.2
    ⟨ha1, .of_forall fun n => hK0 ▸ mem_insert_of_mem _ (mem_range_self n)⟩
  obtain ⟨n, hn, hn1⟩ :=
    ((haK.eventually (isOpen_coherentTopology_iff.1 h1 0 1 hK.one_mem rfl)).and hne).exists
  exact hn1 hn

end MathlibExt.Topology.CountableGroupCompleteStrengtheningKourovka10Problem7Wanted
