/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.GeneDuplicationTriples
public import MathlibExt.Probability.PoissonWeakConvergence

/-!
# Poisson maximum likelihood reconciliation

A reconciliation chooses both a map and a set of speciations. Local compatibility of the
speciation count and the two child totals need not imply joint compatibility across vertices.
The table therefore gives an upper bound; a reconciliation following maximizing choices at
every vertex certifies exactness. The bound works for arbitrary nonnegative branch weights.
-/

@[expose] public noncomputable section

namespace Domains.Biology.ComputationalBiology.PoissonReconciliation

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted
  (RootedBinTree IsReconciliation IsLCAReconciliation child_le depth_child le_depth
    descendants_induction rank rank_child)
open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted renaming
  le_refl → tree_refl, le_trans → tree_trans
open WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted
  (descend_child leaf_descendant children_disjoint)
open MathlibExt.Probability.PoissonWeakConvergence MeasureTheory Finset
open scoped NNReal

variable {G S : Type*} [Fintype G] [Fintype S]

/-- Rooted binary gene and species trees with an LCA map. Species are identified with the
species leaves; several genes may have the same species. -/
structure Instance (G S : Type*) [Fintype G] [Fintype S] where
  /-- Gene tree. -/
  gene : RootedBinTree G
  /-- Species tree. -/
  species : RootedBinTree S
  /-- Gene labels, used only on leaves. -/
  label : G → S
  /-- Each gene leaf has a species label. -/
  leaf : ∀ g, gene.IsLeaf g → species.IsLeaf (label g)
  /-- Least common ancestor map. -/
  lca : G → S
  /-- The map agrees with the labels and takes LCAs of children's images. -/
  isLCA : IsLCAReconciliation gene species label lca

/-- A leaf- and ancestry-preserving map together with a choice of LCA-speciations retained
at their LCA images. All remaining internal vertices are duplications. -/
structure Reconciliation (I : Instance G S) where
  /-- Placement in the species tree. -/
  place : G → S
  /-- Placement respects labels and ancestry. -/
  valid : IsReconciliation I.gene I.species I.label place
  /-- Chosen speciations. -/
  speciations : Finset G
  /-- Both children have different LCA images from their parent, which stays at its LCA. -/
  eligible : ∀ g ∈ speciations, ¬ I.gene.IsLeaf g ∧ place g = I.lca g ∧
    ∀ c ∈ I.gene.children g, I.lca c ≠ I.lca g

open Classical in
/-- Descendants of `s`, including `s`. -/
def subtree (T : RootedBinTree S) (s : S) : Finset S := univ.filter (fun x => T.Le x s)

private theorem subtree_root (T : RootedBinTree S) : subtree T T.root = univ := by
  classical
  exact filter_true_of_mem fun x _ => T.reach_root x

@[to_additive]
private theorem prod_subtree {A : Type*} [CommMonoid A] (T : RootedBinTree S) (s : S) (f : S → A) :
    ∏ x ∈ subtree T s, f x = f s * ∏ c : T.children s, ∏ x ∈ subtree T c, f x := by
  classical
  have hd : (T.children s : Set S).PairwiseDisjoint (subtree T) := by
    intro a ha b hb hab
    exact disjoint_left.mpr fun _ hx hy =>
      children_disjoint T ha hb hab (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have he : (subtree T s).erase s = (T.children s).biUnion (subtree T) := by
    ext x
    simp only [mem_erase, subtree, mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · exact fun ⟨hne, h⟩ => descend_child T h hne
    · rintro ⟨c, hc, h⟩
      refine ⟨?_, tree_trans T h (child_le T hc)⟩
      rintro rfl
      have := le_depth T h
      rw [depth_child T hc] at this
      omega
  have hs : s ∈ subtree T s := mem_filter.mpr ⟨mem_univ s, tree_refl T s⟩
  rw [← mul_prod_erase _ f hs, he, prod_biUnion hd,
    prod_subtype (T.children s) (fun _ => Iff.rfl)]

open Classical in
/-- Number of gene leaves, hence the number of columns indexed from zero. -/
def leaves (T : RootedBinTree G) : ℕ := (univ.filter T.IsLeaf).card

open Classical in
private theorem internal_count (T : RootedBinTree G) :
    (univ.filter fun g => ¬ T.IsLeaf g).card = leaves T - 1 := by
  have h : (∑ g, (T.children g).card) = Fintype.card G - 1 := by
    simp only [RootedBinTree.children, card_filter]
    rw [sum_comm]
    have he (c : G) : (∑ g, if T.parent c = some g then 1 else 0 : ℕ) =
        if c ≠ T.root then 1 else 0 := by
      by_cases hc : c = T.root
      · simp [hc, T.parent_root]
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (T.parent_isSome c hc)
      simp [hp, hc]
    simp_rw [he]
    rw [← card_filter, filter_ne', card_erase_of_mem (mem_univ _), card_univ]
  have hc (g : G) : (T.children g).card = if ¬ T.IsLeaf g then 2 else 0 := by
    by_cases hleaf : T.IsLeaf g
    · simp [hleaf, show T.children g = ∅ from hleaf]
    · rw [ite_eq_left hleaf]
      exact (T.binary g).resolve_left fun hz => hleaf (card_eq_zero.mp hz)
  simp_rw [hc] at h
  rw [← sum_filter, sum_const, smul_eq_mul] at h
  have ht := card_filter_add_card_filter_not (s := univ) T.IsLeaf
  rw [card_univ] at ht
  unfold leaves
  omega

variable {I : Instance G S}

namespace Reconciliation

open Classical in
/-- Internal genes placed at the given vertex. -/
def events (R : Reconciliation I) (s : S) : Finset G :=
  (univ.filter fun g => ¬ I.gene.IsLeaf g).filter fun g => R.place g = s

open Classical in
/-- Number of duplications on the branch ending at `s`. -/
def dup (R : Reconciliation I) (s : S) : ℕ :=
  ((R.events s).filter fun g => g ∉ R.speciations).card

open Classical in
/-- Number of speciations placed at `s`. -/
def spec (R : Reconciliation I) (s : S) : ℕ :=
  ((R.events s).filter fun g => g ∈ R.speciations).card

/-- Number of internal genes placed anywhere in the subtree at `s`. -/
def total (R : Reconciliation I) (s : S) : ℕ :=
  ∑ x ∈ subtree I.species s, (R.events x).card

/-- Each internal gene is counted exactly once at the root. -/
theorem total_root (R : Reconciliation I) : R.total I.species.root = leaves I.gene - 1 := by
  classical
  rw [total, subtree_root, ← internal_count]
  simpa only [events, sum_const, smul_eq_mul, mul_one] using
    sum_fiberwise (univ.filter fun g => ¬ I.gene.IsLeaf g) R.place (fun _ => (1 : ℕ))

/-- Subtree totals split into local events and child totals. -/
theorem total_split (R : Reconciliation I) (s : S) :
    R.total s = R.dup s + (R.spec s + ∑ c : I.species.children s, R.total c) := by
  rw [total, sum_subtree, ← add_assoc, add_comm (R.dup s), spec, dup,
    card_filter_add_card_filter_not]
  rfl

/-- A species leaf cannot host a speciation. -/
theorem spec_leaf (R : Reconciliation I) {s : S} (hs : I.species.IsLeaf s) : R.spec s = 0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro g hg
  obtain ⟨he, hmem⟩ := mem_filter.mp hg
  obtain ⟨hint, hplace, hdiff⟩ := R.eligible g hmem
  obtain ⟨c, hc⟩ := nonempty_iff_ne_empty.mpr hint
  rw [← (mem_filter.mp he).2, hplace] at hs
  exact hdiff c hc (leaf_descendant I.species hs ((I.isLCA.2 g hint).1 c hc))

end Reconciliation

/-- Poisson mass at count `d` for a constant rate and the length of the branch ending at `s`. -/
def poisson (rate : ℝ≥0) (length : S → ℝ≥0) (s : S) (d : ℕ) : ℝ≥0 :=
  ⟨(poissonProbMeasure (rate * length s) : Measure ℝ).real {(d : ℝ)}, measureReal_nonneg⟩

/-- Product of branch weights at the duplication counts, including the branch at the root. -/
def likelihood (p : S → ℕ → ℝ≥0) (R : Reconciliation I) : ℝ≥0 := ∏ s, p s (R.dup s)

/-- A proposed speciation count and one subtotal per child (two at an internal vertex). -/
abbrev Split (I : Instance G S) (s : S) := ℕ × (I.species.children s → ℕ)

open Classical in
/-- Triplets inspected at column `k`, before testing the sum and acceptability. -/
def candidates (I : Instance G S) (s : S) (k : ℕ) : Finset (Split I s) :=
  range (k + 1) ×ˢ Fintype.piFinset fun _ => range (k + 1)

/-- At an internal species vertex, a single reconciliation witnesses the speciation count
and *both* child totals. The number of duplications at `s` is not part of this test. -/
def Acceptable (I : Instance G S) (s : S) (t : Split I s) : Prop :=
  ¬ I.species.IsLeaf s ∧
    ∃ R : Reconciliation I, R.spec s = t.1 ∧ ∀ c : I.species.children s, R.total c = t.2 c

open Classical in
/-- The DP table. At a leaf all `k` events are duplications. Otherwise subtract the
speciations and child totals from `k` to get the local duplication count. A maximum over
no feasible splits is zero. -/
def table (I : Instance G S) (p : S → ℕ → ℝ≥0) (s : S) (k : ℕ) : ℝ≥0 :=
  if I.species.IsLeaf s then p s k else
    ((candidates I s k).filter fun t => t.1 + ∑ c, t.2 c ≤ k ∧ Acceptable I s t).sup
      fun t => p s (k - (t.1 + ∑ c, t.2 c)) * ∏ c, table I p c.val (t.2 c)
termination_by rank I.species s
decreasing_by exact rank_child I.species c.property

variable (p : S → ℕ → ℝ≥0) (R : Reconciliation I)

/-- At a species leaf, all events in the cell are duplications on that branch. -/
theorem table_leaf {s : S} (hs : I.species.IsLeaf s) (k : ℕ) : table I p s k = p s k := by
  rw [table, ite_eq_left hs]

open Classical in
/-- The internal cell maximizes the product of the branch weight and the two child entries
among acceptable triplets whose combined count fits in `k`. -/
theorem table_internal {s : S} (hs : ¬ I.species.IsLeaf s) (k : ℕ) :
    table I p s k =
      ((candidates I s k).filter fun t => t.1 + ∑ c, t.2 c ≤ k ∧ Acceptable I s t).sup
        fun t => p s (k - (t.1 + ∑ c, t.2 c)) * ∏ c, table I p c.val (t.2 c) := by
  rw [table, ite_eq_right hs]

/-- The setting of `R` follows a maximizing choice in each visited cell. Its totals
specify the columns visited when tracing back from the root; ties are allowed. -/
def Reconstructed : Prop :=
  ∀ s, table I p s (R.total s) =
    p s (R.dup s) * ∏ c : I.species.children s, table I p c (R.total c)

private theorem local_bound (s : S) :
    p s (R.dup s) * (∏ c : I.species.children s, table I p c (R.total c)) ≤
      table I p s (R.total s) := by
  classical
  by_cases hs : I.species.IsLeaf s
  · have hempty : IsEmpty (I.species.children s) :=
      ⟨fun c => (notMem_empty c.val) (hs ▸ c.property)⟩
    rw [table_leaf p hs]
    simp [R.total_split s, R.spec_leaf hs]
  · rw [table_internal p hs]
    let t : Split I s := (R.spec s, fun c => R.total c)
    have he : R.total s = R.dup s + (t.1 + ∑ c, t.2 c) := R.total_split s
    apply Finset.le_sup_of_le (b := t)
    · refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
        Fintype.mem_piFinset.mpr ?_⟩, by omega, hs, R, rfl, fun _ => rfl⟩
      intro c
      have := single_le_sum (f := t.2) (fun _ _ => Nat.zero_le _) (mem_univ c)
      exact mem_range.mpr (by omega)
    · rw [show R.total s - (t.1 + ∑ c, t.2 c) = R.dup s by omega]

/-- Any reconciliation scores at most the root entry. -/
theorem likelihood_le_table :
    likelihood p R ≤ table I p I.species.root (leaves I.gene - 1) := by
  rw [likelihood, ← R.total_root, ← subtree_root I.species]
  apply descendants_induction I.species (fun s =>
    ∏ x ∈ subtree I.species s, p x (R.dup x) ≤ table I p s (R.total s))
  intro s ih
  rw [prod_subtree]
  refine le_trans ?_ (local_bound p R s)
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => zero_le)
    fun c _ => ih c c.property) zero_le

/-- When a reconstructed setting is realized, the root score is attained. -/
theorem Reconstructed.likelihood_eq_table {p : S → ℕ → ℝ≥0} {R : Reconciliation I}
    (h : Reconstructed p R) :
    likelihood p R = table I p I.species.root (leaves I.gene - 1) := by
  rw [likelihood, ← R.total_root, ← subtree_root I.species]
  apply descendants_induction I.species (fun s =>
    ∏ x ∈ subtree I.species s, p x (R.dup x) = table I p s (R.total s))
  intro s ih
  rw [prod_subtree, h s]
  exact congrArg _ (prod_congr rfl fun c _ => ih c c.property)

/-- **Poisson maximum likelihood reconciliation.** For constant duplication rate `rate` and
branch lengths `length`, if a reconciliation realizes a setting traced back through maximizing
splits, the table at the species root and the number of gene leaves minus one is the maximum
likelihood over all reconciliations.

Source: the ATLAS roadmap page *Poisson maximum likelihood reconciliation*, which credits
[P. Górecki, G. J. Burleigh and O. Eulenstein, *Maximum likelihood models and algorithms for
gene tree evolution with duplications and losses* (Definitions 1–3, Eqs. 1–2,
Theorem 1)][gorecki2011maximum] (not read; unverified). -/
theorem poisson_maximum_likelihood (rate : ℝ≥0) (length : S → ℝ≥0)
    (h : ∃ R : Reconciliation I, Reconstructed (poisson rate length) R) :
    IsGreatest (Set.range (likelihood (I := I) (poisson rate length)))
      (table I (poisson rate length) I.species.root (leaves I.gene - 1)) := by
  obtain ⟨R, hR⟩ := h
  refine ⟨⟨R, hR.likelihood_eq_table⟩, ?_⟩
  rintro _ ⟨Q, rfl⟩
  exact likelihood_le_table _ Q

open Classical in
/-- Work for a bottom-up evaluation with cached child entries, branch weights and
acceptability queries: one unit per leaf cell or per inspected triplet at an internal cell.
The child sums and products have two terms, and each triplet fixes the duplication count. -/
def tableWork (I : Instance G S) : ℕ :=
  ∑ s, ∑ k ∈ range (leaves I.gene),
    if I.species.IsLeaf s then 1 else (candidates I s k).card

/-- With constant-time lookups, the table takes at most `|S| * |G|⁴` units of work.
This counts a tabulation, not evaluation of the recursive expression without sharing.

Source: the ATLAS roadmap page *Poisson maximum likelihood reconciliation*, which credits
[P. Górecki, G. J. Burleigh and O. Eulenstein, *Maximum likelihood models and algorithms for
gene tree evolution with duplications and losses* (Algorithm DP1,
Lemmas 1–2)][gorecki2011maximum] (not read; unverified). -/
theorem tableWork_le (I : Instance G S) : tableWork I ≤ Fintype.card S * Fintype.card G ^ 4 := by
  classical
  have hl : leaves I.gene ≤ Fintype.card G := (card_filter_le _ _).trans_eq card_univ
  have hc (s : S) (k : ℕ) (hk : k ∈ range (leaves I.gene)) :
      (if I.species.IsLeaf s then 1 else (candidates I s k).card) ≤ Fintype.card G ^ 3 := by
    have hk' : k + 1 ≤ Fintype.card G := (mem_range.mp hk).trans_le hl
    split
    · exact Nat.one_le_pow _ _ (by omega)
    · next hs =>
      have he : (I.species.children s).card = 2 :=
        (I.species.binary s).resolve_left fun hz => hs (card_eq_zero.mp hz)
      simp only [candidates, card_product, card_range, Fintype.card_piFinset, prod_const,
        card_univ, Fintype.card_coe, he]
      rw [mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_left hk' _
  unfold tableWork
  refine (sum_le_sum fun s _ => sum_le_sum (hc s)).trans ?_
  simp only [sum_const, card_range, card_univ, smul_eq_mul]
  rw [show Fintype.card G ^ 4 = Fintype.card G * Fintype.card G ^ 3 from pow_succ' _ 3]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)

open Classical in
/-- Restrict a rerun of the table to duplication counts allowed in a search branch.
Giving forbidden counts zero weight suffices for upper bounds, even with zero-length edges. -/
def restricted (allow : S → ℕ → Prop) (s : S) (d : ℕ) : ℝ≥0 :=
  if allow s d then p s d else 0

/-- The constrained table is a pruning bound for every reconciliation in the branch. -/
theorem branch_bound (allow : S → ℕ → Prop) (h : ∀ s, allow s (R.dup s)) :
    likelihood p R ≤ table I (restricted p allow) I.species.root (leaves I.gene - 1) := by
  simpa only [likelihood, restricted, h, ite_true] using likelihood_le_table (restricted p allow) R

/-- Fully fixing the duplication counts of a feasible reconciliation makes a constrained
rerun exact, even if no unconstrained traceback is realizable. Thus splitting on counts
can continue down to exact bounds on feasible branches. -/
theorem fixed_branch_eq :
    table I (restricted p fun s d => d = R.dup s) I.species.root (leaves I.gene - 1) =
      likelihood p R := by
  refine le_antisymm ?_ (branch_bound p R _ fun _ => rfl)
  let q := restricted p fun s d => d = R.dup s
  have hq (s : S) (d : ℕ) : q s d ≤ p s (R.dup s) := by
    by_cases h : d = R.dup s <;> simp [q, restricted, h]
  suffices ∀ s k, table I q s k ≤ ∏ x ∈ subtree I.species s, p x (R.dup x) by
    simpa only [subtree_root, likelihood] using this I.species.root (leaves I.gene - 1)
  apply descendants_induction I.species
  intro s ih k
  rw [table, prod_subtree]
  split
  · next hs =>
      have hempty : IsEmpty (I.species.children s) :=
        ⟨fun c => (notMem_empty c.val) (hs ▸ c.property)⟩
      simpa using hq s k
  · apply Finset.sup_le
    intro t _
    exact mul_le_mul (hq s _) (prod_le_prod₀ (fun _ _ => zero_le)
      fun c _ => ih c c.property (t.2 c)) zero_le zero_le

/-- Branch-and-bound test that no feasible score exceeds `b`. Prune on a constrained table
bound, otherwise split on the next vertex's duplication count. Test feasibility when `todo`
is empty. For correctness, counts outside `todo` must already be fixed or forbidden. -/
def Pruned (I : Instance G S) (p : S → ℕ → ℝ≥0) (b : ℝ≥0) (todo : List S)
    (allow : S → ℕ → Prop) : Prop :=
  table I (restricted p allow) I.species.root (leaves I.gene - 1) ≤ b ∨
    match todo with
    | [] => ¬ ∃ R : Reconciliation I, ∀ s, allow s (R.dup s)
    | s :: rest => ∀ d ≤ Fintype.card G,
        Pruned I p b rest (fun x n => allow x n ∧ (x = s → n = d))

private theorem pruned_iff (b : ℝ≥0) (todo : List S) (allow : S → ℕ → Prop)
    (hfix : ∀ s ∉ todo, ∀ d e, allow s d → allow s e → d = e) :
    Pruned I p b todo allow ↔
      ∀ R : Reconciliation I, (∀ s, allow s (R.dup s)) → likelihood p R ≤ b := by
  induction todo generalizing allow with
  | nil =>
    rw [Pruned]
    constructor
    · rintro (h | h) Q hQ
      · exact (branch_bound p Q allow hQ).trans h
      · exact False.elim (h ⟨Q, hQ⟩)
    · intro h
      by_cases he : ∃ Q : Reconciliation I, ∀ s, allow s (Q.dup s)
      · obtain ⟨Q, hQ⟩ := he
        have ha : allow = (fun s d => d = Q.dup s) := by
          funext s d
          exact propext ⟨fun hd => hfix s (by simp) d _ hd (hQ s), fun hd => hd ▸ hQ s⟩
        exact Or.inl (by rw [ha, fixed_branch_eq]; exact h Q hQ)
      · exact Or.inr he
  | cons s rest ih =>
    have hstep (d : ℕ) := ih (fun x n => allow x n ∧ (x = s → n = d)) (by
      intro x hx a b ha hb
      by_cases he : x = s
      · exact (ha.2 he).trans (hb.2 he).symm
      · exact hfix x (by simp [he, hx]) a b ha.1 hb.1)
    rw [Pruned]
    constructor
    · rintro (h | h) Q hQ
      · exact (branch_bound p Q allow hQ).trans h
      · have hd : Q.dup s ≤ Fintype.card G := card_le_univ _
        exact (hstep _).mp (h _ hd) Q fun x => ⟨hQ x, fun he => congrArg Q.dup he⟩
    · intro h
      exact Or.inr fun d _ => (hstep d).mpr fun Q hQ => h Q fun x => (hQ x).1

/-- A candidate is optimal exactly when branch and bound rules out all improvements.
No realizability assumption on the unconstrained table's maximizing choices is required. -/
theorem optimal_iff_pruned :
    IsGreatest (Set.range (likelihood (I := I) p)) (likelihood p R) ↔
      Pruned I p (likelihood p R) univ.toList (fun _ _ => True) := by
  rw [pruned_iff p _ _ _ (by simp)]
  constructor
  · exact fun h Q _ => h.2 ⟨Q, rfl⟩
  · intro h
    refine ⟨⟨R, rfl⟩, ?_⟩
    rintro _ ⟨Q, rfl⟩
    exact h Q fun _ => trivial

end Domains.Biology.ComputationalBiology.PoissonReconciliation
