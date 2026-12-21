/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.SubsplitDAGPruning
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field

/-! # Conditional clade probabilities

The conditional clade estimate on rooted binary topologies, normalisation,
factorisation under conditional clade independence and recursions for score sums and
extrema. The taxon order selects a representative of each unordered split, with the least
taxon on the left.

The definitions and results follow the ATLAS roadmap page *Conditional clade probability
estimate of tree posteriors* (Definition and Properties 1–3).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Phylogenetics.ConditionalClade

open Finset SubsplitDAGPruning SubsplitDAGPruning.Topology

variable {X : Type*} [LinearOrder X] {W : Finset X} {n : ℕ}

/-- The split at clade `C` in a canonical tree, or `none` if the clade is absent.
The leaf marker is the pair consisting of the singleton and the empty set. -/
def splitAt (C : Finset X) : Topology X → Option (Finset X × Finset X)
  | leaf x => if C = {x} then some ({x}, ∅) else none
  | node l r => if C = l.taxa ∪ r.taxa then some (l.taxa, r.taxa)
      else if C ⊆ l.taxa then splitAt C l else splitAt C r

variable (T : Fin n → {t // t ∈ topologies W})

/-- The distinct splits seen at `C` in the indexed sample, including the leaf marker for
an observed singleton. A clade absent from the sample gives the empty set. -/
def observed (C : Finset X) : Finset (Finset X × Finset X) :=
  univ.biUnion fun i => (splitAt C (T i).val).toFinset

/-- The fraction of sample indices with clade `C` that show split `s` there. Repeated trees
count with multiplicity. A missing clade has frequency zero by the division convention. -/
noncomputable def frequency (C : Finset X) (s : Finset X × Finset X) : ℝ :=
  ((univ.filter fun i => splitAt C (T i).val = some s).card : ℝ) /
    (univ.filter fun i => (splitAt C (T i).val).isSome).card

/-- Product of local factors on a rooted tree, with `tip` at leaves and `f` at each
internal node, indexed by the two child clades in canonical order. -/
def cladeProduct (tip : X → ℝ) (f : Finset X × Finset X → ℝ) : Topology X → ℝ
  | leaf x => tip x
  | node l r => f (l.taxa, r.taxa) * cladeProduct tip f l * cladeProduct tip f r

/-- The conditional clade probability estimate for a canonical rooted binary tree on the
sample's taxa. Each internal clade contributes the frequency of its unordered split among
sample trees containing the clade. Leaves contribute one. The formula extends to trees
with unseen internal clades or unseen splits by assigning them zero.

Source: ATLAS roadmap, *Conditional clade probability estimate of tree posteriors*
(Definition, CCP estimate). The page cites B. Larget, *The estimation of tree posterior
probabilities using conditional clade probability distributions*, Systematic Biology 62
(2013), 501–511 (not read; unverified). -/
noncomputable def estimate : Topology X → ℝ :=
  cladeProduct (fun _ => 1) fun s => frequency T (s.1 ∪ s.2) s

/-- A tree can be amalgamated if every clade occurs in the sample. This does not require
its particular split at each clade to have been observed. -/
def amalgamable : Topology X → Bool
  | leaf x => decide (observed T {x}).Nonempty
  | node l r => decide (observed T (l.taxa ∪ r.taxa)).Nonempty && amalgamable l && amalgamable r

theorem mem_observed {C : Finset X} {s : Finset X × Finset X} :
    s ∈ observed T C ↔ ∃ i, splitAt C (T i).val = some s := by
  simp [observed]

theorem frequency_nonneg (C : Finset X) (s : Finset X × Finset X) : 0 ≤ frequency T C s :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem frequency_eq_zero {C : Finset X} {s : Finset X × Finset X}
    (hs : s ∉ observed T C) : frequency T C s = 0 := by
  rw [mem_observed, not_exists] at hs
  simp [frequency, hs]

/-- At any observed clade the frequencies of the distinct observed splits sum to one,
including the single leaf marker at a singleton. -/
theorem sum_frequency (C : Finset X) (h : (observed T C).Nonempty) :
    ∑ s ∈ observed T C, frequency T C s = 1 := by
  let I := univ.filter fun i => (splitAt C (T i).val).isSome
  obtain ⟨s, hs⟩ := h
  obtain ⟨i, hi⟩ := (mem_observed T).mp hs
  have hI : I.Nonempty := ⟨i, by simp [I, hi]⟩
  unfold frequency
  rw [← sum_div, div_eq_iff (Nat.cast_ne_zero.mpr hI.card_pos.ne'), one_mul]
  simp only [← sum_boole, sum_comm (s := observed T C)]
  refine sum_congr rfl fun j _ => ?_
  cases hj : splitAt C (T j).val with
  | none => simp
  | some a => simp [show a ∈ observed T C from (mem_observed T).mpr ⟨j, hj⟩]

private theorem at_root (t : Topology X) : splitAt t.taxa t = some t.rootSplit := by
  cases t <;> simp [splitAt, taxa, rootSplit]

private theorem descend {l r : Topology X} (hd : Disjoint l.taxa r.taxa) {D : Finset X}
    (hD : D.Nonempty) :
    (D ⊆ l.taxa → splitAt D (node l r) = splitAt D l) ∧
    (D ⊆ r.taxa → splitAt D (node l r) = splitAt D r) := by
  obtain ⟨x, hx⟩ := hD
  constructor
  · intro hl
    obtain ⟨y, hy⟩ := taxa_nonempty r
    have hn : D ≠ l.taxa ∪ r.taxa := fun h =>
      disjoint_left.mp hd (hl (h ▸ mem_union_right _ hy)) hy
    simp [splitAt, hn, hl]
  · intro hr
    obtain ⟨y, hy⟩ := taxa_nonempty l
    have hn : D ≠ l.taxa ∪ r.taxa := fun h =>
      disjoint_left.mp hd hy (hr (h ▸ mem_union_left _ hy))
    have hl : ¬ D ⊆ l.taxa := fun h => disjoint_left.mp hd (h hx) (hr hx)
    simp [splitAt, hn, hl]

private theorem split_spec {C A B : Finset X} (hC : 1 < C.card) {t : Topology X}
    (hc : t.IsCanonical) (hs : splitAt C t = some (A, B)) :
    C ⊆ t.taxa ∧ A ∪ B = C ∧ Disjoint A B ∧ A.min < B.min ∧ A.Nonempty ∧ B.Nonempty ∧
      (splitAt A t).isSome ∧ (splitAt B t).isSome := by
  induction t with
  | leaf x =>
    have hn : C ≠ {x} := by rintro rfl; simp at hC
    simp [splitAt, hn] at hs
  | node l r ihl ihr =>
    obtain ⟨hl, hr, hd, hm⟩ := hc
    rw [splitAt] at hs
    split_ifs at hs with h h'
    · cases Option.some.inj hs
      subst C
      refine ⟨Subset.rfl, rfl, hd, hm, taxa_nonempty _, taxa_nonempty _, ?_, ?_⟩
      · rw [(descend hd (taxa_nonempty l)).1 Subset.rfl, at_root]; rfl
      · rw [(descend hd (taxa_nonempty r)).2 Subset.rfl, at_root]; rfl
    · obtain ⟨hlC, hu, d, m, a, b, ha, hb⟩ := ihl hl hs
      subst C
      exact ⟨hlC.trans subset_union_left, rfl, d, m, a, b,
        (descend hd a).1 (subset_union_left.trans hlC) |>.symm ▸ ha,
        (descend hd b).1 (subset_union_right.trans hlC) |>.symm ▸ hb⟩
    · obtain ⟨hrC, hu, d, m, a, b, ha, hb⟩ := ihr hr hs
      subst C
      exact ⟨hrC.trans subset_union_right, rfl, d, m, a, b,
        (descend hd a).2 (subset_union_left.trans hrC) |>.symm ▸ ha,
        (descend hd b).2 (subset_union_right.trans hrC) |>.symm ▸ hb⟩

private theorem observed_spec {C A B : Finset X} (hC : 1 < C.card)
    (hs : (A, B) ∈ observed T C) :
    A ∪ B = C ∧ Disjoint A B ∧ A.min < B.min ∧ A ⊂ C ∧ B ⊂ C ∧
      (observed T A).Nonempty ∧ (observed T B).Nonempty := by
  obtain ⟨i, hi⟩ := (mem_observed T).mp hs
  obtain ⟨-, hu, d, m, a, b, ha, hb⟩ := split_spec hC (mem_topologies.mp (T i).prop).1 hi
  subst C
  have hk := card_union_of_disjoint d
  have := a.card_pos
  have := b.card_pos
  refine ⟨rfl, d, m, ⟨subset_union_left, fun h => ?_⟩,
    ⟨subset_union_right, fun h => ?_⟩, ?_, ?_⟩
  · have := card_le_card h; omega
  · have := card_le_card h; omega
  · obtain ⟨s, h⟩ := Option.isSome_iff_exists.mp ha
    exact ⟨s, (mem_observed T).mpr ⟨i, h⟩⟩
  · obtain ⟨s, h⟩ := Option.isSome_iff_exists.mp hb
    exact ⟨s, (mem_observed T).mpr ⟨i, h⟩⟩

variable (tip : X → ℝ) (f : Finset X × Finset X → ℝ)

/-- Total estimated mass weighted by a product of tip and split scores over all canonical
trees on `C` whose clades occur in the sample. Scores may be signed. -/
noncomputable def total (C : Finset X) : ℝ :=
  ∑ t ∈ topologies C with amalgamable T t, estimate T t * cladeProduct tip f t

theorem total_singleton (x : X) (h : (observed T {x}).Nonempty) :
    total T tip f {x} = tip x := by
  simp [total, topologies_singleton, filter_singleton, amalgamable, estimate, cladeProduct, h]

/-- For an internal clade the score sum is a sum over its distinct observed splits. Each
term multiplies the conditional frequency, the split score and the two child sums. -/
theorem total_eq_sum (C : Finset X) (hC : 1 < C.card) :
    total T tip f C = ∑ s ∈ observed T C,
      frequency T C s * f s * total T tip f s.1 * total T tip f s.2 := by
  let g (t : Topology X) := estimate T t * cladeProduct tip f t
  let U (D : Finset X) := (topologies D).filter fun t => amalgamable T t
  calc
    _ = ∑ s ∈ observed T C, ∑ t ∈ U C with t.rootSplit = s, g t := by
      simp only [sum_filter (s := U C)]
      rw [sum_comm]
      refine sum_congr rfl fun t ht => ?_
      rw [sum_ite_eq]
      split_ifs with hs
      · rfl
      obtain ⟨-, he⟩ := mem_topologies.mp (mem_filter.mp ht).1
      cases t with
      | leaf x => simp [← he, taxa] at hC
      | node l r =>
        rw [← he, taxa, rootSplit] at hs
        simp [estimate, cladeProduct, frequency_eq_zero T hs]
    _ = _ := by
      refine sum_congr rfl ?_
      rintro ⟨A, B⟩ hs
      obtain ⟨hu, d, m, -, -, -, -⟩ := observed_spec T hC hs
      have hobs : (observed T C).Nonempty := ⟨_, hs⟩
      change _ = frequency T C (A, B) * f (A, B) * (∑ l ∈ U A, g l) * ∑ r ∈ U B, g r
      rw [mul_sum (U A), sum_mul_sum, ← sum_product']
      symm
      refine sum_bij (fun p _ => node p.1 p.2) ?_ ?_ ?_ ?_
      · rintro ⟨l, r⟩ hp
        obtain ⟨hl, hr⟩ := mem_product.mp hp
        obtain ⟨hlc, hle⟩ := mem_topologies.mp (mem_filter.mp hl).1
        obtain ⟨hrc, hre⟩ := mem_topologies.mp (mem_filter.mp hr).1
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_topologies.mpr ?_, ?_⟩, ?_⟩
        · simpa only [IsCanonical, taxa, hle, hre] using And.intro ⟨hlc, hrc, d, m⟩ hu
        · simp [amalgamable, hle, hre, hu, hobs, (mem_filter.mp hl).2, (mem_filter.mp hr).2]
        · simp [rootSplit, hle, hre]
      · rintro ⟨l, r⟩ _ ⟨l', r'⟩ _ he
        simpa using he
      · rintro (_ | ⟨l, r⟩) ht
        · have he := taxa_eq_of_mem_topologies (mem_filter.mp (mem_filter.mp ht).1).1
          simp [← he, taxa] at hC
        · obtain ⟨ht', he⟩ := mem_filter.mp ht
          obtain ⟨htop, ham⟩ := mem_filter.mp ht'
          obtain ⟨hlc, hrc, -, -⟩ := (mem_topologies.mp htop).1
          simp only [rootSplit, Prod.mk.injEq] at he
          simp only [amalgamable, Bool.and_eq_true] at ham
          exact ⟨(l, r), mem_product.mpr ⟨mem_filter.mpr ⟨mem_topologies.mpr ⟨hlc, he.1⟩,
            ham.1.2⟩, mem_filter.mpr ⟨mem_topologies.mpr ⟨hrc, he.2⟩, ham.2⟩⟩, rfl⟩
      · rintro ⟨l, r⟩ hp
        obtain ⟨hl, hr⟩ := mem_product.mp hp
        have hle := taxa_eq_of_mem_topologies (mem_filter.mp hl).1
        have hre := taxa_eq_of_mem_topologies (mem_filter.mp hr).1
        simp only [g, estimate, cladeProduct, hle, hre, hu]
        ring

/-- On every observed clade the estimates on amalgamable trees sum to one. -/
theorem sum_estimate (C : Finset X) (h : (observed T C).Nonempty) :
    ∑ t ∈ topologies C with amalgamable T t, estimate T t = 1 := by
  have hone (t : Topology X) : cladeProduct (fun _ => 1) (fun _ => 1) t = 1 := by
    induction t <;> simp_all [cladeProduct]
  suffices total T (fun _ => 1) (fun _ => 1) C = 1 by simpa [total, hone] using this
  induction C using Finset.strongInduction with
  | H C ih =>
    by_cases hc : 1 < C.card
    · rw [total_eq_sum T _ _ C hc]
      refine Eq.trans ?_ (sum_frequency T C h)
      refine sum_congr rfl ?_
      rintro ⟨A, B⟩ hs
      obtain ⟨-, -, -, ha, hb, oa, ob⟩ := observed_spec T hc hs
      simp [ih A ha oa, ih B hb ob]
    · have empty (t : Topology X) : splitAt ∅ t = none := by
        induction t with
        | leaf x => simp [splitAt]
        | node l r ihl _ =>
          have hn := ((taxa_nonempty l).mono (subset_union_left (s₂ := r.taxa))).ne_empty
          simp [splitAt, hn.symm, ihl]
      have hne : C ≠ ∅ := by
        rintro rfl
        obtain ⟨s, hs⟩ := h
        simp [mem_observed, empty] at hs
      have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
      have he : C.card = 1 := by omega
      obtain ⟨x, rfl⟩ := card_eq_one.mp he
      exact total_singleton T _ _ x h

theorem estimate_nonneg (t : Topology X) : 0 ≤ estimate T t := by
  unfold estimate
  induction t with
  | leaf x => exact zero_le_one
  | node l r hl hr => exact mul_nonneg (mul_nonneg (frequency_nonneg T _ _) hl) hr

/-- For a nonempty sample the estimate is a probability distribution on the amalgamable
rooted binary trees on the full taxon set. -/
theorem estimate_distribution (hn : 0 < n) :
    (∀ t ∈ topologies W, 0 ≤ estimate T t) ∧
      ∑ t ∈ topologies W with amalgamable T t, estimate T t = 1 := by
  refine ⟨fun t _ => estimate_nonneg T t, sum_estimate T W ?_⟩
  let i : Fin n := ⟨0, hn⟩
  refine ⟨(T i).val.rootSplit, (mem_observed T).mpr ⟨i, ?_⟩⟩
  simpa only [taxa_eq_of_mem_topologies (T i).prop] using at_root (T i).val

/-- The posterior probability of a split conditional on its clade. The numerator sums
the masses of trees exhibiting that split at that clade. The denominator sums the masses
of trees containing the clade; a null conditioning event gives zero. -/
noncomputable def conditional (W : Finset X) (p : Topology X → ℝ)
    (s : Finset X × Finset X) : ℝ :=
  (∑ t ∈ topologies W with splitAt (s.1 ∪ s.2) t = some s, p t) /
    ∑ t ∈ topologies W with (splitAt (s.1 ∪ s.2) t).isSome, p t

/-- Put a subtree into a fixed exterior specified by siblings from the hole to the root.
A true flag places the current subtree on the left. -/
def graft (k : List (Bool × Topology X)) (t : Topology X) : Topology X :=
  k.foldl (fun u b => if b.1 then node u b.2 else node b.2 u) t

/-- Conditional clade independence gives exact posterior factorisation. For a probability
mass function on the canonical trees on `W`, extended by zero elsewhere, assume that in
every fixed exterior the mass with a given canonical split of the missing clade equals
its conditional split probability times the mass with any resolution of that clade.
Then every canonical tree on `W` has mass the product of its conditional probabilities
at internal clades. Nonnegativity and zero extension specify the posterior; the algebraic
identity only needs normalisation and the exterior equalities. -/
theorem posterior_eq_product (p : Topology X → ℝ) (_hn : ∀ t, 0 ≤ p t)
    (_hz : ∀ t ∉ topologies W, p t = 0) (hp : ∑ t ∈ topologies W, p t = 1)
    (hind : ∀ (k : List (Bool × Topology X)) (A B : Finset X),
      A.Nonempty → B.Nonempty → Disjoint A B → A.min < B.min →
      (∑ l ∈ topologies A, ∑ r ∈ topologies B, p (graft k (node l r))) =
        conditional W p (A, B) * ∑ t ∈ topologies (A ∪ B), p (graft k t))
    {t : Topology X} (ht : t ∈ topologies W) :
    p t = cladeProduct (fun _ => 1) (conditional W p) t := by
  let q := cladeProduct (fun _ => 1) (conditional W p)
  have aux (u : Topology X) (hu : u.IsCanonical) (k : List (Bool × Topology X)) :
      p (graft k u) = q u * ∑ v ∈ topologies u.taxa, p (graft k v) := by
    induction u generalizing k with
    | leaf x => simp [taxa, topologies_singleton, q, cladeProduct]
    | node l r hl hr =>
      obtain ⟨lc, rc, d, m⟩ := hu
      change p (graft ((true, r) :: k) l) = _
      rw [hl lc, mul_sum]
      have right (v : Topology X) : p (graft k (node v r)) =
          q r * ∑ w ∈ topologies r.taxa, p (graft k (node v w)) := hr rc ((false, v) :: k)
      change (∑ v ∈ topologies l.taxa, q l * p (graft k (node v r))) = _
      simp_rw [right]
      rw [← mul_sum, ← mul_sum]
      change q l * (q r * ∑ v ∈ topologies l.taxa, ∑ w ∈ topologies r.taxa,
        p (graft k (node v w))) = _
      rw [hind k _ _ (taxa_nonempty l) (taxa_nonempty r) d m]
      simp only [q, cladeProduct, taxa]
      ring
  specialize aux t (mem_topologies.mp ht).1 []
  rw [taxa_eq_of_mem_topologies ht] at aux
  simpa [graft, hp] using aux

/-- Minimum or maximum weighted score on amalgamable trees on `C`. Both endpoints are
included, even for signed local factors. -/
def IsEndpoint (C : Finset X) (x : ℝ) : Prop :=
  let scores := ((topologies C).filter fun t => amalgamable T t).image
    fun t => estimate T t * cladeProduct tip f t
  x ∈ scores ∧ ((∀ y ∈ scores, y ≤ x) ∨ (∀ y ∈ scores, x ≤ y))

theorem isEndpoint_singleton (x : X) (ho : (observed T {x}).Nonempty) (y : ℝ) :
    IsEndpoint T tip f {x} y ↔ y = tip x := by
  simpa [IsEndpoint, topologies_singleton, filter_singleton, amalgamable, ho, estimate,
    cladeProduct] using show y = tip x → tip x ≤ y ∨ y ≤ tip x from fun _ => le_total _ _

private theorem dominates {C : Finset X} {t : Topology X} (ht : t ∈ topologies C)
    (ha : amalgamable T t) (k : ℝ) :
    ∃ x, IsEndpoint T tip f C x ∧ k * (estimate T t * cladeProduct tip f t) ≤ k * x := by
  let S := ((topologies C).filter fun u => amalgamable T u).image
    fun u => estimate T u * cladeProduct tip f u
  have hm : estimate T t * cladeProduct tip f t ∈ S := mem_image_of_mem _ (mem_filter.mpr ⟨ht, ha⟩)
  rcases le_total 0 k with hk | hk
  · obtain ⟨x, hx, h⟩ := S.exists_max_image id ⟨_, hm⟩
    exact ⟨x, ⟨hx, Or.inl h⟩, mul_le_mul_of_nonneg_left (h _ hm) hk⟩
  · obtain ⟨x, hx, h⟩ := S.exists_min_image id ⟨_, hm⟩
    exact ⟨x, ⟨hx, Or.inr h⟩, mul_le_mul_of_nonpos_left (h _ hm) hk⟩

/-- Extremum recursion at an observed internal clade `C`, in terms of upper bounds on
the scaled scores. The same bounds hold for the products of child endpoints over all
canonical bipartitions of `C` into observed clades. The scale `k` can be one for maxima
or minus one for minima. Unseen splits of observed clades contribute zero. -/
theorem score_bound_iff (C : Finset X) (hc : 1 < C.card) (ho : (observed T C).Nonempty)
    (k z : ℝ) :
    (∀ t ∈ topologies C, amalgamable T t → k * (estimate T t * cladeProduct tip f t) ≤ z) ↔
      ∀ A B : Finset X, A ⊂ C → B ⊂ C → (observed T A).Nonempty → (observed T B).Nonempty →
        A ∪ B = C → Disjoint A B → A.min < B.min →
        ∀ x y, IsEndpoint T tip f A x → IsEndpoint T tip f B y →
          k * frequency T C (A, B) * f (A, B) * x * y ≤ z := by
  have factor (l r : Topology X) (he : l.taxa ∪ r.taxa = C) :
      k * (estimate T (node l r) * cladeProduct tip f (node l r)) =
        k * frequency T C (l.taxa, r.taxa) * f (l.taxa, r.taxa) *
          (estimate T l * cladeProduct tip f l) * (estimate T r * cladeProduct tip f r) := by
    simp only [estimate, cladeProduct, he]
    ring
  constructor
  · intro h A B _ _ _ _ hu hd hm x y hx hy
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hx.1
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hy.1
    obtain ⟨hlc, rfl⟩ := mem_topologies.mp (mem_filter.mp hl).1
    obtain ⟨hrc, rfl⟩ := mem_topologies.mp (mem_filter.mp hr).1
    rw [← factor l r hu]
    apply h (node l r) (mem_topologies.mpr ⟨⟨hlc, hrc, hd, hm⟩, hu⟩)
    simp [amalgamable, hu, ho, (mem_filter.mp hl).2, (mem_filter.mp hr).2]
  · intro h t ht ha
    obtain ⟨htc, he⟩ := mem_topologies.mp ht
    cases t with
    | leaf x => simp [← he, taxa] at hc
    | node l r =>
      obtain ⟨hl, hr, hd, hm⟩ := htc
      simp only [amalgamable, Bool.and_eq_true] at ha
      let a := k * frequency T C (l.taxa, r.taxa) * f (l.taxa, r.taxa)
      obtain ⟨x, hx, h₁⟩ := dominates T tip f (mem_topologies.mpr ⟨hl, rfl⟩) ha.1.2
        (a * (estimate T r * cladeProduct tip f r))
      obtain ⟨y, hy, h₂⟩ := dominates T tip f (mem_topologies.mpr ⟨hr, rfl⟩) ha.2 (a * x)
      rw [factor l r he, mul_right_comm]
      refine h₁.trans ?_
      rw [mul_right_comm]
      have obs (u : Topology X) (hu : amalgamable T u) : (observed T u.taxa).Nonempty := by
        cases u <;> simp only [taxa, amalgamable, Bool.and_eq_true, decide_eq_true_eq] at hu ⊢
        · exact hu
        · exact hu.1.1
      refine h₂.trans (h _ _ ?_ ?_ (obs l ha.1.2) (obs r ha.2) he hd hm x y hx hy)
      · rw [← he, taxa]
        obtain ⟨b, hb⟩ := taxa_nonempty r
        exact ⟨subset_union_left, fun hs => disjoint_left.mp hd (hs (mem_union_right _ hb)) hb⟩
      · rw [← he, taxa]
        obtain ⟨a, ha'⟩ := taxa_nonempty l
        exact ⟨subset_union_right, fun hs => disjoint_left.mp hd ha' (hs (mem_union_left _ ha'))⟩

end Cslib.Bioinformatics.Phylogenetics.ConditionalClade
