/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpragueGrundyValues
public import MathlibExt.Combinatorics.MaximumNimJosephus
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Tactic

/-!
# Symmetry reduction in face Chomp

Positions are finite sets, not lists of facets. Chomping a face also removes every coface.
Only nonempty faces are playable, so a board with no faces has no move. The fixed complex
can omit ambient vertex labels, as allowed by `PreAbstractSimplicialComplex`.

Source: Tirasan Khandhawit and Lynnelle Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), arXiv v1, January 14, 2011, §3.1, Definition 4 and Theorem 1. The poset generalization is proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FaceChompInvolution

open Finset MetaMathlibExt.SpragueGrundy

variable {α : Type} [PartialOrder α] [DecidableLE α]

/-- **Chomping deletes a principal upper set.**
In a finite board $S$ in a partially ordered set with decidable comparison, choosing $a\in S$
leaves exactly the elements $b\in S$ for which $a\not\le b$.

Source: Khandhawit and Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), January 14, 2011, §2 (poset move). -/
def chomp (s : Finset α) (a : α) : Finset α := s.filter fun b => ¬ a ≤ b

private lemma smaller {s : Finset α} {a : α} (ha : a ∈ s) : chomp s a ⊂ s :=
  filter_ssubset.mpr ⟨a, ha, not_not.mpr le_rfl⟩

/-- **Minimum excluded natural number.**
For a finite set $U$ of natural numbers, return the least natural number not in $U$.
This is the kernel-computable counterpart of `MetaMathlibExt.maximumNimMex`; `mex_eq_maximumNimMex`
shows that the two agree.

Source: Khandhawit and Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), January 14, 2011, §2 (mex in the definition of nim-value); the bounded minimum implementation is used here. -/
def mex (u : Finset ℕ) : ℕ := ((range (u.card + 1)) \ u).min' (by
  obtain ⟨i, hi, hn⟩ := exists_mem_notMem_of_card_lt_card
    (show u.card < (range (u.card + 1)).card by simp)
  exact ⟨i, mem_sdiff.mpr ⟨hi, hn⟩⟩)

private lemma mex_rules (u : Finset ℕ) : mex u ∉ u ∧ ∀ j < mex u, j ∈ u := by
  let t := range (u.card + 1) \ u
  have hm : mex u ∈ t := min'_mem ..
  refine ⟨(mem_sdiff.mp hm).2, fun j hj => ?_⟩
  by_contra hn
  have h := mem_range.mp (mem_sdiff.mp hm).1
  have hmem : j ∈ t := mem_sdiff.mpr ⟨mem_range.mpr (hj.trans h), hn⟩
  exact hj.not_ge (min'_le _ _ hmem)

/-- **The bounded mex is the minimum excludant.** For every finite set $U$ of natural numbers,
`mex U` equals `MetaMathlibExt.maximumNimMex U`, the least natural number not in $U$. -/
theorem mex_eq_maximumNimMex (u : Finset ℕ) : mex u = MetaMathlibExt.maximumNimMex u :=
  ((MetaMathlibExt.maximumNimMex_eq_iff u (mex u)).mpr (mex_rules u)).symm

/-- **Chomp nimber with a turn limit.**
For a finite board in a poset with decidable comparison and a natural turn limit $n$, use
value zero at the limit and take mex over all legal choices at each earlier turn.

Source: Khandhawit and Ye, [*Chomp on Graphs and Subsets*](
https://arxiv.org/abs/1101.2718v1),
January 14, 2011, §2 (recursion without truncation); the turn-limited evaluation is defined here. -/
def eval : ℕ → Finset α → ℕ
  | 0, _ => 0
  | n+1, s => mex (s.image fun a => eval n (chomp s a))

private lemma stable (k : ℕ) (s : Finset α) (h : s.card ≤ k) : eval (k+1) s = eval k s := by
  induction k generalizing s with
  | zero =>
    have hs : s = ∅ := card_eq_zero.mp (by omega)
    subst s; simp [eval, mex]
  | succ k ih =>
    change mex _ = mex _
    congr 1
    apply image_congr; intro a ha
    exact ih _ (by have := card_lt_card (smaller ha); omega)

/-- **The nimber is the mex value of the board's legal followers.**
For a finite board $S$ in a partially ordered set with decidable comparison, this computes the
normal-play Chomp value, counting at most $|S|$ successive deletions. An empty board has value zero.

Source: Khandhawit and Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), January 14, 2011, §2 (nim-values); the finite evaluator and its heap interpretation are proved here. -/
def nimber (s : Finset α) : ℕ := eval s.card s

private lemma option_rules (s : Finset α) :
    (∀ a ∈ s, nimber (chomp s a) ≠ nimber s) ∧
      ∀ j < nimber s, ∃ a ∈ s, nimber (chomp s a) = j := by
  have enough (t : Finset α) (k : ℕ) (hk : t.card ≤ k) : eval k t = nimber t := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (stable k t hk).trans ih
  have eq : nimber s = mex (s.image fun a => nimber (chomp s a)) := by
    rw [nimber, ← stable s.card s le_rfl, eval]
    congr 1
    exact image_congr fun a ha => enough _ _ (card_lt_card (smaller ha)).le
  have h := mex_rules (s.image fun a => nimber (chomp s a))
  rw [← eq] at h
  exact ⟨fun a ha he => h.1 (mem_image.mpr ⟨a, ha, he⟩), fun j hj => mem_image.mp (h.2 j hj)⟩

variable [DecidableEq α]

/-- **Normal-play poset Chomp on a finite board.**
Start with a finite subset $S$ of a partially ordered set with decidable equality and comparison.
Either player can choose any remaining element and delete it together with everything above it;
the player unable to choose loses.

Source: Khandhawit and Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), January 14, 2011, §2 (impartial poset game); the ranked game encoding is used here. -/
def game (s : Finset α) : ImpartialGame where
  Pos := Finset α
  eqDec := inferInstance
  start := s
  moves t := t.image (chomp t)
  rank := Finset.card
  rank_lt := by rintro t _ h; obtain ⟨a, ha, rfl⟩ := mem_image.mp h; exact card_lt_card (smaller ha)

/-- **The computed nimber is the size of the equivalent Nim heap.**
For every finite board $S$ in a poset with decidable equality and comparison, normal-play Chomp
on $S$ is interchangeable with a heap of size $g(S)$ in sums with arbitrary impartial games.

Source: Khandhawit and Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), January 14, 2011, §2 (Sprague–Grundy interpretation); the evaluator connection is proved here. -/
theorem equiv_heap (s : Finset α) :
    MetaMathlibExt.SpragueGrundy.Equiv (game s) (nimHeap (nimber s)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨n, hn⟩ := sprague_grundy (game s)
    obtain ⟨ha, hr⟩ := MetaMathlibExt.spragueGrundyValue_eq_mex_options _ _ hn
    rcases lt_trichotomy n (nimber s) with h | h | h
    · obtain ⟨a, hmem, he⟩ := (option_rules s).2 n h
      have hm : chomp s a ∈ s.image (chomp s) := mem_image_of_mem _ hmem
      exact (ha _ hm (he ▸ ih _ (smaller hmem))).elim
    · exact h ▸ hn
    · obtain ⟨t, ht, he⟩ := hr _ h
      change Finset α at t
      change t ∈ s.image (chomp s) at ht
      obtain ⟨a, hmem, rfl⟩ := mem_image.mp ht
      have hh := (MetaMathlibExt.equiv_nimHeap_iff_eq_of_equiv_nimHeap
        (ih _ (smaller hmem)) _).mp he
      exact ((option_rules s).1 a hmem hh.symm).elim

private abbrev fixed (s : Finset α) (τ : α ≃o α) := s.filter fun x => τ x = x

/-- **An involution with a downward-closed fixed set preserves the poset nimber.**
Let $S$ be a finite board in a poset with decidable equality and comparison, and let $\tau$ be
an involutive order automorphism taking $S$ into itself. If every element of $S$ below a fixed
element of $S$ is fixed, the Chomp nimber of $S$ equals that of its fixed elements alone.

Source: Khandhawit and Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), January 14, 2011, §3.1, Theorem 1 (face posets); the general finite-board formulation is proved here. -/
theorem poset_fixed_nimber (τ : α ≃o α) (hi : Function.Involutive τ) (s : Finset α)
    (hs : ∀ x ∈ s, τ x ∈ s) (hd : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → τ y = y → τ x = x) :
    nimber s = nimber (s.filter fun x => τ x = x) := by
  have flip (x y : α) : x ≤ τ y ↔ τ x ≤ y := by rw [← τ.le_iff_le, hi]
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have restrict (t : Finset α) (ht : t ⊆ s) := fun x (hx : x ∈ t) y (hy : y ∈ t) =>
      hd x (ht hx) y (ht hy)
    have single (x : α) (hx : x ∈ s) (he : τ x = x) :
        nimber (chomp s x) = nimber (chomp (fixed s τ) x) := by
      have istab (y : α) (hy : y ∈ chomp s x) : τ y ∈ chomp s x := by
        obtain ⟨hy, hn⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hs y hy, fun h => hn (he ▸ (flip x y).mp h)⟩
      rw [ih _ (smaller hx) istab (restrict _ (filter_subset ..))]
      congr 1; ext y; simp [chomp, and_assoc, and_comm]
    rcases lt_trichotomy (nimber s) (nimber (fixed s τ)) with h | h | h
    · obtain ⟨x, hx, he⟩ := (option_rules (fixed s τ)).2 _ h
      obtain ⟨hm, hf⟩ := mem_filter.mp hx
      exact ((option_rules s).1 x hm ((single x hm hf).trans he)).elim
    · exact h
    · obtain ⟨x, hx, he⟩ := (option_rules s).2 _ h
      by_cases hf : τ x = x
      · exact ((option_rules (fixed s τ)).1 x (mem_filter.mpr ⟨hx, hf⟩)
          ((single x hx hf).symm.trans he)).elim
      · have hlegal : τ x ∈ chomp s x := mem_filter.mpr ⟨hs x hx, fun hle =>
          hf (le_antisymm ((flip x x).mp hle) hle)⟩
        let t := chomp (chomp s x) (τ x)
        have sub : t ⊆ s := (filter_subset ..).trans (filter_subset ..)
        have ht : t ⊂ s :=
          Finset.ssubset_of_subset_of_ssubset (filter_subset ..) (smaller hx)
        have hstable (y : α) (hy : y ∈ t) : τ y ∈ t := by
          obtain ⟨hy, hb⟩ := mem_filter.mp hy
          obtain ⟨hy, ha⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs y hy, fun h => hb ((flip x y).mp h)⟩,
            fun h => ha (τ.le_iff_le.mp h)⟩
        have keep : fixed t τ = fixed s τ := by
          ext y; simp only [fixed, mem_filter]
          constructor
          · rintro ⟨hy, eq⟩; exact ⟨sub hy, eq⟩
          · rintro ⟨hy, eq⟩
            have h1 : ¬ x ≤ y := fun hle => hf (hd x hx y hy hle eq)
            have h2 : ¬ τ x ≤ y := fun hle => h1 (eq ▸ (flip x y).mpr hle)
            exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hy, h1⟩, h2⟩, eq⟩
        have hmirror := ih t ht hstable (restrict t sub)
        rw [show (t.filter fun a => τ a = a) = fixed s τ from keep] at hmirror
        exact ((option_rules (chomp s x)).1 (τ x) hlegal (hmirror.trans he.symm)).elim

variable {V : Type} [DecidableEq V]

/-- **Restrict a complex to the vertices fixed by a permutation.**
For a family $K$ of nonempty finite faces closed under nonempty subfaces and any vertex-label
permutation $\tau$, keep precisely those faces of $K$ whose vertices are all fixed individually.
No finiteness or invariance of the entire family is needed for this definition.

Source: Khandhawit and Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), January 14, 2011, §3.1, Definition 4 and Theorem 1 (fixed subcomplex under the theorem's assumptions); the pointwise restriction is defined here. -/
def fixedComplex (K : PreAbstractSimplicialComplex V) (τ : Equiv.Perm V) :
    PreAbstractSimplicialComplex V where
  faces := {s | s ∈ K ∧ ∀ v ∈ s, τ v = v}
  isRelLowerSet_faces := fun _ hs => ⟨(K.isRelLowerSet_faces hs.1).1, fun _ hsub hne =>
    ⟨(K.isRelLowerSet_faces hs.1).2 hsub hne, fun v hv => hs.2 v (hsub hv)⟩⟩

private def facePerm (τ : Equiv.Perm V) : Finset V ≃o Finset V where
  toEquiv := τ.finsetCongr
  map_rel_iff' := map_subset_map

omit [DecidableEq V] in
private lemma all_fixed {s : Finset V} {τ : Equiv.Perm V} (h : ∀ v ∈ s, τ v = v) :
    s.map τ.toEmbedding = s := by
  ext v
  constructor
  · intro hv; obtain ⟨w, hw, rfl⟩ := mem_map.mp hv; simpa only [Equiv.toEmbedding_apply, h w hw]
  · intro hv; exact mem_map.mpr ⟨v, hv, h v hv⟩

private lemma vertices_fixed {K : PreAbstractSimplicialComplex V} {τ : Equiv.Perm V}
    (hno : ∀ v, τ v ≠ v → {v, τ v} ∉ K) {s : Finset V} (hs : s ∈ K)
    (he : s.map τ.toEmbedding = s) : ∀ v ∈ s, τ v = v := by
  intro v hv
  by_contra hn
  apply hno v hn
  apply (K.isRelLowerSet_faces hs).2 _ (insert_nonempty ..)
  exact insert_subset hv (singleton_subset_iff.mpr (he ▸ mem_map_of_mem _ hv))

/-- **Closure of the fixed faces is equivalent to the absence of an exchanged edge.**
Let $K$ be a family of nonempty finite vertex sets closed under nonempty subfaces, and $\tau$
an involutive permutation of the vertex labels, with decidable vertex equality. Every nonempty
subface of each setwise fixed face is setwise fixed exactly when no edge joins two distinct
vertices exchanged by $\tau$. The family need not be finite or invariant for this equivalence.

Source: Khandhawit and Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), January 14, 2011, §3.1, Theorem 1 (hypothesis on the fixed faces); the two-way local criterion is proved here. -/
theorem fixed_faces_closed_iff (K : PreAbstractSimplicialComplex V) (τ : Equiv.Perm V)
    (hi : Function.Involutive τ) :
    (∀ s ∈ K, s.map τ.toEmbedding = s → ∀ t : Finset V, t.Nonempty → t ⊆ s →
      t.map τ.toEmbedding = t) ↔ ∀ v, τ v ≠ v → {v, τ v} ∉ K := by
  constructor
  · intro h v hn hedge
    have hp : ({v, τ v} : Finset V).map τ.toEmbedding = {v, τ v} := by
      simp only [map_insert, map_singleton, Equiv.toEmbedding_apply, hi v, pair_comm]
    have hs := h _ hedge hp {v} (singleton_nonempty v)
      (singleton_subset_iff.mpr (mem_insert_self ..))
    exact hn (by simpa using hs)
  · intro hno s hs he t _ ht
    exact all_fixed fun v hv => vertices_fixed hno hs he v (ht hv)

/-- **Face Chomp has the same nimber on a complex and its fixed subcomplex.**
Let $K$ have finitely many nonempty faces, each a finite set of vertex labels with decidable
equality, and contain all their nonempty subfaces. Let $\tau$ be an involutive permutation of
the labels carrying faces to faces. Assume no moved vertex $v$ forms an edge with $\tau(v)$.
Then the setwise fixed faces form the complex on the individually fixed vertices, and Chomp
has the same Nim value before and after restriction. A move deletes a face and all its cofaces.

Source: Tirasan Khandhawit and Lynnelle Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), author preprint v1, January 14, 2011, §3.1, Definition 4 and Theorem 1 (finite nonempty-face convention). -/
theorem face_chomp_fixed_nimber (K : PreAbstractSimplicialComplex V) (hfin : K.faces.Finite)
    (τ : Equiv.Perm V) (hi : Function.Involutive τ) (hK : ∀ s ∈ K, s.map τ.toEmbedding ∈ K)
    (hno : ∀ v, τ v ≠ v → {v, τ v} ∉ K) :
    let F := hfin.toFinset.filter (fun s => s.map τ.toEmbedding = s)
    (↑F : Set (Finset V)) = (fixedComplex K τ).faces ∧ nimber hfin.toFinset = nimber F := by
  let e := facePerm τ
  have hsym : τ.symm = τ := by
    ext v; exact τ.injective ((τ.apply_symm_apply v).trans (hi v).symm)
  have hinv : Function.Involutive e := by
    intro s; ext v
    change v ∈ (s.map τ.toEmbedding).map τ.toEmbedding ↔ v ∈ s
    simp only [mem_map_equiv, hsym, hi v]
  have hclosed (s : Finset V) (hs : s ∈ hfin.toFinset) : e s ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr (hK s (hfin.mem_toFinset.mp hs))
  dsimp only
  constructor
  · ext s; change (s ∈ hfin.toFinset.filter _) ↔ s ∈ K ∧ ∀ v ∈ s, τ v = v
    simp only [mem_filter, hfin.mem_toFinset]
    exact and_congr_right fun hs => ⟨vertices_fixed hno hs, all_fixed⟩
  · apply poset_fixed_nimber e hinv _ hclosed
    intro x _ y hy hxy hfy
    exact all_fixed fun v hv => vertices_fixed hno (hfin.mem_toFinset.mp hy) hfy v (hxy hv)

/-- **The fixed-face reduction preserves equivalence in every impartial sum.**
Let $K$ consist of finitely many nonempty finite faces, closed under nonempty subfaces, on
vertex labels with decidable equality. Suppose an involutive permutation $\tau$ takes faces to
faces, and each nonempty subface of every setwise fixed face is setwise fixed. Then normal-play
Chomp on $K$ and on its fixed faces have identical outcomes when added to any impartial game.

Source: Tirasan Khandhawit and Lynnelle Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), author preprint v1, January 14, 2011, §3.1, Theorem 1 (fixed subcomplex), with the equivalence interpretation of §2. -/
theorem face_game_equiv_fixed (K : PreAbstractSimplicialComplex V) (hfin : K.faces.Finite)
    (τ : Equiv.Perm V) (hi : Function.Involutive τ) (hK : ∀ s ∈ K, s.map τ.toEmbedding ∈ K)
    (hd : ∀ s ∈ K, s.map τ.toEmbedding = s → ∀ t : Finset V, t.Nonempty → t ⊆ s →
      t.map τ.toEmbedding = t) : MetaMathlibExt.SpragueGrundy.Equiv (game hfin.toFinset)
        (game (hfin.toFinset.filter fun s => s.map τ.toEmbedding = s)) := by
  have he := (face_chomp_fixed_nimber K hfin τ hi hK ((fixed_faces_closed_iff K τ hi).mp hd)).2
  have hh := equiv_heap hfin.toFinset
  rw [he] at hh
  intro H
  exact (hh H).trans ((equiv_heap _ H).symm)

end MathlibExt.GameTheory.FaceChompInvolution
