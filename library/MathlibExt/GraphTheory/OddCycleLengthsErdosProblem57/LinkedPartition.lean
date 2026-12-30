/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.GraphTheory.OddCycleLengthsErdosProblem57.PathLengths

/-!
# Partitions into richly linked sets and finite colourings

If the odd cycle lengths of a graph are sparse with threshold `k`, and every finite set of vertices
whose induced graph is not `n`-colourable has a subset with at least two vertices that is richly
linked with threshold `k`, then every finite set of vertices induces an `(n + 20)`-colourable graph
(`colorable_induce_of_sparseOddCycles`).
-/

@[expose] public section

open Finset SimpleGraph SimpleGraph.Walk

namespace MathlibExt.GraphTheory.OddCycleLengths

variable {V : Type*} {G : SimpleGraph V} {k p q : ℕ} {d : ℤ} {s t : Set V} {a b c r x y : V}
  {f : V → ℕ} {B C T : Set (Set V)}

/-! ### End-linked sets -/

/-- A set $s$ of vertices is *end-linked* between two of its vertices $a$ and $b$ with surplus $d$
and parity function $f$ if $a$ and $b$ have path lengths with surplus $d$ inside $s$, every $x \in
s$ has path lengths to $a$ and to $b$ inside $s$ whose surpluses add up to at least $d - 10$, and
any two distinct vertices of $s$ have path lengths with surplus 10 inside $s$ or are, in one of the
two orders, separately linked to $a$ and $b$ inside $s$ with parameter $d$. All thresholds are $k$,
and all parities are sums of the values of $f$ at the two ends. -/
private structure EndLinked (G : SimpleGraph V) (k : ℕ) (s : Set V) (a b : V) (d : ℤ)
    (f : V → ℕ) : Prop where
  /-- The first end lies in the set. -/
  left_mem : a ∈ s
  /-- The second end lies in the set. -/
  right_mem : b ∈ s
  /-- The two ends have path lengths with surplus `d`. -/
  ends : PathLengths G s a b (f a + f b) k d
  /-- Every vertex has path lengths to both ends, with surpluses that add up to at least `d - 10`.
  -/
  access : ∀ x ∈ s, ∃ i j : ℤ, d - 10 ≤ i + j ∧
    PathLengths G s x a (f x + f a) k i ∧ PathLengths G s x b (f x + f b) k j
  /-- Two distinct vertices have path lengths with surplus 10 or are separately linked to the ends.
  -/
  pair : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → PathLengths G s x y (f x + f y) k 10 ∨
    SeparatedLinks G k s a b x y (f x + f a) (f y + f b) d ∨
    SeparatedLinks G k s a b y x (f y + f a) (f x + f b) d

/-- A vertex of $s$ has path lengths to itself inside $s$ with surplus 0 and even parity. -/
private lemma PathLengths.refl (hx : x ∈ s) (hp : p % 2 = 0) : PathLengths G s x x p k 0 := by
  refine ⟨{0}, by simp, by simp, ?_⟩
  simp only [mem_singleton, forall_eq, card_singleton]
  exact ⟨by simp, hp.symm, .nil, by simp, rfl, by simpa⟩

/-- If any two distinct vertices of $s$ have path lengths with surplus 10 inside $s$, with parity
given by $f$, then any two vertices of $s$, equal or not, have such path lengths with surplus 0. -/
private lemma pathLengths_of_pairwise
    (hf : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → PathLengths G s x y (f x + f y) k 10) (hx : x ∈ s)
    (hy : y ∈ s) : PathLengths G s x y (f x + f y) k 0 := by
  by_cases h : x = y
  · subst y; exact PathLengths.refl hx (by omega)
  exact (hf x hx y hy h).weaken (Set.Subset.refl _) rfl (by decide)

/-- A richly linked set is end-linked with surplus 0 between any two of its vertices. -/
private lemma RichlyLinked.endLinked (h : RichlyLinked G k s) (ha : a ∈ s) (hb : b ∈ s) :
    ∃ f, EndLinked G k s a b 0 f := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, ha, hb, pathLengths_of_pairwise hf ha hb, fun x hx ↦ ⟨0, 0, by decide,
    pathLengths_of_pairwise hf hx ha, pathLengths_of_pairwise hf hx hb⟩, fun x hx y hy hn ↦ .inl
      (hf x hx y hy hn)⟩

/-- Let $x$ and $y$ be separately linked to $a$ and $b$ inside $s$ with parameter $d \ge 41$ and
parities $f(x) + f(a)$ and $f(y) + f(b)$, where $ab$ is an edge and $f(a) + f(b)$ is odd. Then $x$
and $y$ have path lengths inside $s$ with parity $f(x) + f(y)$ and surplus 10. -/
private lemma SeparatedLinks.pathLengths
    (h : SeparatedLinks G k s a b x y (f x + f a) (f y + f b) d) (hd : 41 ≤ d) (hab : G.Adj a b)
    (hp : (f a + f b) % 2 = 1) : PathLengths G s x y (f x + f y) k 10 := by
  obtain ⟨u, hu, v, hv, huv, _, ha, i, j, hij, h₁, h₂⟩ := h
  exact (h₁.trans_adj h₂.symm ha huv hab).weaken (Set.union_subset hu hv) (by omega) (by omega)

/-- If the odd cycle lengths of $G$ are sparse with threshold $k$, then a set that is end-linked
with threshold $k$ and surplus $d \ge 41$ between two adjacent vertices is richly linked with
threshold $k$. -/
private lemma EndLinked.richlyLinked (h : EndLinked G k s a b d f) (hs : SparseOddCycles G k)
    (hd : 41 ≤ d) (hab : G.Adj a b) : RichlyLinked G k s := by
  have hp := hs.odd_of_adj h.ends (by omega) hab
  refine ⟨f, fun x hx y hy hn ↦ ?_⟩
  rcases h.pair x hx y hy hn with H | H | H
  · exact H
  · exact H.pathLengths hd hab hp
  · exact (H.pathLengths hd hab hp).symm.weaken (Set.Subset.refl _) (by omega) le_rfl

/-- Let $x$ and $y$ be separately linked to $a$ and $b$ inside $s$ with parameter $d$ and parities
$p$ and $q$. If $t$ is disjoint from $s$, $bc$ is an edge, $r \in t$, and $c$ and $r$ have path
lengths inside $t$ with parity $m$ and surplus 10, then $x$ and $y$ are separately linked to $a$ and
$r$ inside $s \cup t$ with parameter $d + 9$ and parities $p$ and $q + m + 1$. -/
private lemma SeparatedLinks.extend (h : SeparatedLinks G k s a b x y p q d) (hd : Disjoint s t)
    (hbc : G.Adj b c) (hr : r ∈ t) {m : ℕ} (hc : PathLengths G t c r m k 10) {P Q : ℕ}
    (hP : p % 2 = P % 2) (hQ : (q + (m + 1)) % 2 = Q % 2) :
    SeparatedLinks G k (s ∪ t) a r x y P Q (d + 9) := by
  obtain ⟨u, hu, v, hv, huv, hb, ha, i, j, hij, h₁, h₂⟩ := h
  refine ⟨u, hu.trans Set.subset_union_left, v ∪ t, Set.union_subset_union_left _ hv,
    Disjoint.union_right huv (hd.mono_left hu), .inr hr, ha, i, j + 9, by omega,
    h₁.weaken (Set.Subset.refl _) hP le_rfl, ?_⟩
  exact (h₂.trans_adj hc hb (hd.mono_left hv) hbc).weaken (Set.Subset.refl _) hQ (by omega)

/-- If $s$ is end-linked between $a$ and $b$ with surplus $d$, the set $t$ is richly linked and
disjoint from $s$, and $b$ is adjacent to a vertex $c \in t$ other than $r \in t$, then $s \cup t$
is end-linked between $a$ and $r$ with surplus $d + 9$. -/
private lemma EndLinked.extend (h : EndLinked G k s a b d f) (ht : RichlyLinked G k t)
    (hd : Disjoint s t) (hbc : G.Adj b c) (hc : c ∈ t) (hr : r ∈ t) (hn : c ≠ r) :
    ∃ F, EndLinked G k (s ∪ t) a r (d + 9) F := by
  classical
  obtain ⟨g, hg⟩ := ht
  let F := fun z ↦ if z ∈ s then f z else g z + (g c + f b + 1)
  have fs : ∀ z ∈ s, F z = f z := fun z hz ↦ ite_eq_left hz
  have ft : ∀ z ∈ t, F z = g z + (g c + f b + 1) := fun z hz ↦
    ite_eq_right (Set.disjoint_right.mp hd hz)
  have fa := fs a h.left_mem
  have fr := ft r hr
  have hcr := hg c hc r hr hn
  have cross : ∀ x ∈ s, ∀ y ∈ t, PathLengths G (s ∪ t) x y (F x + F y) k 10 ∨
      SeparatedLinks G k (s ∪ t) a r x y (F x + F a) (F y + F r) (d + 9) := by
    intro x hx y hy
    have fx := fs x hx
    have fy := ft y hy
    obtain ⟨i, j, hij, hi, hj⟩ := h.access x hx
    by_cases hj' : 11 ≤ j
    · exact .inl ((hj.trans_adj (pathLengths_of_pairwise hg hy hc).symm h.right_mem hd hbc).weaken
        (Set.Subset.refl _) (by omega) (by omega))
    exact .inr ⟨s, Set.subset_union_left, t, Set.subset_union_right, hd, hr, h.left_mem,
      i, 0, by omega, hi.weaken (Set.Subset.refl _) (by omega) le_rfl,
      (pathLengths_of_pairwise hg hy hr).weaken (Set.Subset.refl _) (by omega) le_rfl⟩
  refine ⟨F, .inl h.left_mem, .inr hr, (h.ends.trans_adj hcr h.right_mem hd hbc).weaken
    (Set.Subset.refl _) (by omega) (by omega), ?_, ?_⟩
  · rintro x (hx | hx)
    · have fx := fs x hx
      obtain ⟨i, j, hij, hi, hj⟩ := h.access x hx
      exact ⟨i, j + 9, by omega, hi.weaken Set.subset_union_left (by omega) le_rfl,
        (hj.trans_adj hcr h.right_mem hd hbc).weaken (Set.Subset.refl _) (by omega) (by omega)⟩
    · have fx := ft x hx
      exact ⟨d - 1, 0, by omega,
        (h.ends.trans_adj (pathLengths_of_pairwise hg hc hx) h.right_mem hd hbc).symm.weaken
        (Set.Subset.refl _) (by omega) (by omega),
        (pathLengths_of_pairwise hg hx hr).weaken Set.subset_union_right (by omega) le_rfl⟩
  · rintro x (hx | hx) y (hy | hy) hxy
    · have fx := fs x hx
      have fy := fs y hy
      rcases h.pair x hx y hy hxy with H | H | H
      · exact .inl (H.weaken Set.subset_union_left (by omega) le_rfl)
      · exact .inr (.inl (H.extend hd hbc hr hcr (by omega) (by omega)))
      · exact .inr (.inr (H.extend hd hbc hr hcr (by omega) (by omega)))
    · exact (cross x hx y hy).imp_right Or.inl
    · rcases cross y hy x hx with H | H
      · exact .inl (H.symm.weaken (Set.Subset.refl _) (by omega) le_rfl)
      · exact .inr (.inr H)
    · have fx := ft x hx
      have fy := ft y hy
      exact .inl ((hg x hx y hy hxy).weaken Set.subset_union_right (by omega) le_rfl)

/-! ### Linked partitions -/

/-- The union of two richly linked sets with exactly one common vertex is richly linked. -/
private lemma RichlyLinked.union (hs : RichlyLinked G k s) (ht : RichlyLinked G k t) (ha : a ∈ s)
    (hb : a ∈ t) (hd : ∀ z ∈ s, z ∈ t → z = a) : RichlyLinked G k (s ∪ t) := by
  classical
  obtain ⟨f, hf⟩ := hs
  obtain ⟨g, hg⟩ := ht
  let F := fun z ↦ if z ∈ s then f z else g z + g a + f a
  have fs : ∀ z ∈ s, F z = f z := fun z hz ↦ by simp [F, hz]
  have ft : ∀ z ∈ t, F z % 2 = (g z + g a + f a) % 2 := by
    intro z hz
    by_cases hz' : z ∈ s
    · have := hd z hz' hz
      subst z; rw [fs a ha]; omega
    simp [F, hz']
  have cross : ∀ x ∈ s, ∀ y ∈ t, x ≠ y → PathLengths G (s ∪ t) x y (F x + F y) k 10 := by
    intro x hx y hy hn
    have fx := fs x hx
    have fy := ft y hy
    by_cases he : x = a
    · subst x
      have := ft a hb
      exact (hg a hb y hy hn).weaken Set.subset_union_right (by omega) le_rfl
    exact ((hf x hx a ha he).trans (pathLengths_of_pairwise hg hb hy) hd).weaken (Set.Subset.refl _)
      (by omega) (by decide)
  refine ⟨F, ?_⟩
  rintro x (hx | hx) y (hy | hy) hn
  · rw [fs x hx, fs y hy]; exact (hf x hx y hy hn).weaken Set.subset_union_left rfl le_rfl
  · exact cross x hx y hy hn
  · exact (cross y hy x hx hn.symm).symm.weaken (Set.Subset.refl _) (by omega) le_rfl
  · have := ft x hx; have := ft y hy
    exact (hg x hx y hy hn).weaken Set.subset_union_right (by omega) le_rfl

/-- A finite family $B$ of pairwise disjoint nonempty richly linked sets of vertices is a *linked
partition* (of its union) if no subfamily with at least two members has a richly linked union, and
no richly linked set of at least two vertices of the union has at most one vertex in each member.
All these sets are richly linked with the same threshold $k$. -/
private structure LinkedPartition (G : SimpleGraph V) (k : ℕ) (B : Set (Set V)) : Prop where
  /-- The family is finite. -/
  finite : B.Finite
  /-- The members are nonempty. -/
  nonempty : ∀ u ∈ B, Set.Nonempty u
  /-- The members are pairwise disjoint. -/
  disjoint : B.PairwiseDisjoint id
  /-- The members are richly linked. -/
  rich : ∀ u ∈ B, RichlyLinked G k u
  /-- A subfamily whose union is richly linked has at most one member. -/
  maximal : ∀ C ⊆ B, RichlyLinked G k (⋃₀ C) → C.Subsingleton
  /-- A richly linked subset of the union with at most one vertex in each member has at most one
  vertex. -/
  transversal : ∀ u ⊆ ⋃₀ B, (∀ t ∈ B, (u ∩ t).Subsingleton) → RichlyLinked G k u → u.Subsingleton

/-- Every finite set of vertices is the union of a linked partition. -/
private lemma exists_linkedPartition (G : SimpleGraph V) (k : ℕ) (s : Set V) (hs : s.Finite) :
    ∃ B : Set (Set V), ⋃₀ B = s ∧ LinkedPartition G k B := by
  classical
  induction s using WellFounded.induction (measure (fun u : Set V ↦ u.ncard)).wf with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, by simp, by constructor <;> simp [Set.subsingleton_empty]⟩
    let A := {t : Set V | t ⊆ s ∧ RichlyLinked G k t ∧ t.Nonempty}
    have hA : A.Finite := hs.finite_subsets.subset fun _ h ↦ h.1
    have hAn : A.Nonempty := by
      refine ⟨{x}, Set.singleton_subset_iff.mpr hx, ⟨fun _ ↦ 0, ?_⟩, Set.singleton_nonempty _⟩
      simp
    obtain ⟨t, ⟨hts, ht, htn⟩, hmax⟩ := hA.exists_maximalFor id A hAn
    have hst : s \ t ⊂ s := by
      obtain ⟨z, hz⟩ := htn
      exact ⟨Set.sdiff_subset, fun h ↦ (h (hts hz)).2 hz⟩
    obtain ⟨B, hB, P⟩ := ih (s \ t) (Set.ncard_lt_ncard hst hs) hs.sdiff
    have sub : ∀ u ∈ B, u ⊆ s \ t := fun u hu ↦ hB ▸ Set.subset_sUnion_of_mem hu
    have dis : ∀ u ∈ B, Disjoint t u := fun u hu ↦ Set.disjoint_left.mpr
      fun _ hz hz' ↦ (sub u hu hz').2 hz
    have eq : ⋃₀ insert t B = s := by rw [Set.sUnion_insert, hB, Set.union_sdiff_cancel hts]
    have mx : ∀ u ⊆ s, RichlyLinked G k u → t ⊆ u → u ⊆ t := fun u hu hr htu ↦
      hmax (show u ∈ A from ⟨hu, hr, htn.mono htu⟩) htu
    refine ⟨insert t B, eq, P.finite.insert _, ?_, ?_, ?_, ?_, ?_⟩
    · rintro u (rfl | hu)
      · exact htn
      · exact P.nonempty u hu
    · rintro u (rfl | hu) v (rfl | hv) hn
      · exact (hn rfl).elim
      · exact dis _ hv
      · exact (dis _ hu).symm
      · exact P.disjoint hu hv hn
    · rintro u (rfl | hu)
      · exact ht
      · exact P.rich u hu
    · intro C hC hr
      by_cases hm : t ∈ C
      · have hsub := mx _ ((Set.sUnion_mono hC).trans_eq eq) hr (Set.subset_sUnion_of_mem hm)
        have he : ∀ u ∈ C, u = t := by
          intro u hu
          rcases hC hu with e | hu'
          · exact e
          obtain ⟨z, hz⟩ := P.nonempty u hu'
          exact ((sub u hu' hz).2 (hsub (Set.mem_sUnion_of_mem hz hu))).elim
        exact fun u hu v hv ↦ (he u hu).trans (he v hv).symm
      · exact P.maximal _ (fun u hu ↦ (hC hu).resolve_left fun e ↦ hm (e ▸ hu)) hr
    · intro u hu htr hr
      rw [eq] at hu
      by_cases h : (u ∩ t).Nonempty
      · obtain ⟨z, hzu, hzt⟩ := h
        have h' := htr t (Set.mem_insert _ _)
        have H := mx _ (Set.union_subset hts hu) (ht.union hr hzt hzu
          (fun w hw hw' ↦ h' ⟨hw', hw⟩ ⟨hzu, hzt⟩)) Set.subset_union_left
        exact fun _ hx _ hy ↦ h' ⟨hx, H (.inr hx)⟩ ⟨hy, H (.inr hy)⟩
      · apply P.transversal u _ (fun v hv ↦ htr v (.inr hv)) hr
        rw [hB]
        exact fun z hz ↦ ⟨hu hz, fun hzt ↦ h ⟨z, hz, hzt⟩⟩

/-! ### Chains of parts -/

/-- A family $T$ of sets of vertices with a member $s$, a vertex $a \in s$ and a function `age` on
sets, injective on $T$ and zero at $s$, is a *chain of parts* if for all $u \in T$, $x \in u$ and $y
\in s$ with $y \ne a$ some subfamily of $T$ that contains $u$ and $s$ has a union that is end-linked
between $x$ and $y$ with surplus $9 \cdot \mathrm{age}(u)$. -/
private structure PartChain (G : SimpleGraph V) (k : ℕ) (T : Set (Set V)) (s : Set V) (a : V)
    (age : Set V → ℕ) : Prop where
  /-- The last member belongs to the family. -/
  last_mem : s ∈ T
  /-- The entry lies in the last member. -/
  entry_mem : a ∈ s
  /-- Different members have different ages. -/
  age_injOn : Set.InjOn age T
  /-- The last member has age 0. -/
  age_last : age s = 0
  /-- Every vertex of a member `u` is linked with every vertex of the last member other than the
  entry, inside the union of a subfamily, with surplus nine times the age of `u`. -/
  endLinked : ∀ u ∈ T, ∀ x ∈ u, ∀ y ∈ s, a ≠ y →
    ∃ U ⊆ T, u ∈ U ∧ s ∈ U ∧ ∃ f, EndLinked G k (⋃₀ U) x y (9 * age u) f

/-- Let $T$ be a chain of members of a linked partition with last member $s$ and entry $a$. If $y
\in s$, $y \ne a$, is adjacent to a vertex $c$ of a member $t$ of the partition outside $T$, then $T
\cup \{t\}$ is a chain with last member $t$ and entry $c$. -/
private lemma PartChain.extend {age : Set V → ℕ} (h : PartChain G k T s a age)
    (P : LinkedPartition G k B) (hT : T ⊆ B) (ht : t ∈ B) (hn : t ∉ T) (hy : y ∈ s) (hay : a ≠ y)
    (hc : c ∈ t) (hyc : G.Adj y c) : ∃ F, PartChain G k (insert t T) t c F := by
  classical
  let F := fun u ↦ if u = t then 0 else age u + 1
  have Ft : F t = 0 := by simp [F]
  have Fu : ∀ u ∈ T, F u = age u + 1 := fun u hu ↦ by
    have : u ≠ t := fun e ↦ hn (e ▸ hu)
    simp [F, this]
  refine ⟨F, Set.mem_insert _ _, hc, ?_, Ft, ?_⟩
  · rintro u (rfl | hu) v (rfl | hv) he
    · rfl
    · rw [Ft, Fu v hv] at he; omega
    · rw [Fu u hu, Ft] at he; omega
    · rw [Fu u hu, Fu v hv] at he
      exact h.age_injOn hu hv (by omega)
  · rintro u (rfl | hu) x hx z hz hcz
    · refine ⟨{u}, Set.singleton_subset_iff.mpr (Set.mem_insert _ _), by simp, by simp, ?_⟩
      rw [Set.sUnion_singleton, Ft]; simpa using (P.rich _ ht).endLinked hx hz
    obtain ⟨U, hU, huU, _, f, hf⟩ := h.endLinked u hu x hx y hy hay
    have hd : Disjoint (⋃₀ U) t := by
      refine Set.disjoint_left.mpr fun w hw hwt ↦ ?_
      obtain ⟨v, hv, hwv⟩ := hw
      exact Set.disjoint_left.mp (P.disjoint (hT (hU hv)) ht (fun e ↦ hn (e ▸ hU hv))) hwv hwt
    refine ⟨insert t U, Set.insert_subset_insert hU, .inr huU, .inl rfl, ?_⟩
    rw [Set.sUnion_insert, Set.union_comm, Fu u hu, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact hf.extend (P.rich _ ht) hd hyc hc hz hcz

/-- If the odd cycle lengths of $G$ are sparse with threshold $k$, then every nonempty subfamily $C$
of a linked partition, for the same $k$, has a member $s$ and a vertex $a \in s$ such that at most
five members of $C$ contain a neighbour of a vertex of $s$ other than $a$. -/
private lemma LinkedPartition.exists_part_few_neighbors (P : LinkedPartition G k B)
    (hs : SparseOddCycles G k) (hC : C ⊆ B) (hCn : C.Nonempty) :
    ∃ s ∈ C, ∃ a ∈ s, ∃ D : Set (Set V), D.Finite ∧ D.ncard ≤ 5 ∧
      ∀ y ∈ s, y ≠ a → ∀ t ∈ C, ∀ c ∈ t, G.Adj y c → t ∈ D := by
  classical
  let M := {T : Set (Set V) | T ⊆ C ∧ ∃ s a age, PartChain G k T s a age}
  have hM : M.Finite := (P.finite.subset hC).finite_subsets.subset fun _ h ↦ h.1
  have hMn : M.Nonempty := by
    obtain ⟨s, hs⟩ := hCn
    obtain ⟨a, ha⟩ := P.nonempty s (hC hs)
    refine ⟨{s}, Set.singleton_subset_iff.mpr hs, s, a, fun _ ↦ 0, by simp, ha,
      Set.injOn_singleton _ _, rfl, ?_⟩
    rintro u (hu : u = s) x hx y hy _
    subst u
    refine ⟨{s}, Set.Subset.refl _, by simp, by simp, ?_⟩
    simpa using (P.rich _ (hC hs)).endLinked hx hy
  obtain ⟨T, ⟨hT, s, a, age, h⟩, hmax⟩ := hM.exists_maximalFor id M hMn
  let D := {u ∈ T | age u < 5}
  have ds : D ⊆ T := fun _ hu ↦ hu.1
  have df := P.finite.subset (ds.trans (hT.trans hC))
  refine ⟨s, hT h.last_mem, a, h.entry_mem, D, df, ?_, ?_⟩
  · have hh : age '' D ⊆ ↑(range 5) := by
      rintro _ ⟨u, hu, rfl⟩; exact mem_range.mpr hu.2
    rw [← (h.age_injOn.mono ds).ncard_image]
    simpa only [Set.ncard_coe_finset, card_range] using Set.ncard_le_ncard hh (finite_toSet _)
  intro y hy hya t ht c hc hyc
  have hm : t ∈ T := by
    by_contra hn
    obtain ⟨F, H⟩ := h.extend P (hT.trans hC) (hC ht) hn hy hya.symm hc hyc
    exact hn (hmax (show insert t T ∈ M from ⟨Set.insert_subset ht hT, t, c, F, H⟩)
      (Set.subset_insert _ _) (Set.mem_insert _ _))
  refine ⟨hm, ?_⟩
  by_contra! hbad
  obtain ⟨U, hU, htU, hsU, f, hf⟩ := h.endLinked t hm c hc y hy hya.symm
  have he := P.maximal U (hU.trans (hT.trans hC)) (hf.richlyLinked hs (by omega) hyc.symm) htU hsU
  have := h.age_last
  rw [he] at hbad
  omega

/-! ### Colourings -/

/-- If the odd cycle lengths of $G$ are sparse with threshold $k$, then for every subfamily $C$ of a
linked partition, for the same $k$, there are a colouring of the sets of vertices with ten colours
and a set $R$ of vertices with at most one vertex in each member of $C$, such that two different
members of $C$ have different colours if an edge joins a vertex of one to a vertex of the other,
both outside $R$. -/
private lemma LinkedPartition.exists_partColoring (P : LinkedPartition G k B)
    (hs : SparseOddCycles G k) (C : Set (Set V)) (hC : C ⊆ B) :
    ∃ (col : Set V → Fin 10) (R : Set V), (∀ u ∈ C, (R ∩ u).Subsingleton) ∧
      ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ∀ x ∈ u, x ∉ R → ∀ y ∈ v, y ∉ R → G.Adj x y → col u ≠ col v := by
  classical
  induction C using WellFounded.induction (measure (fun U : Set (Set V) ↦ U.ncard)).wf with
  | h C ih =>
    rcases C.eq_empty_or_nonempty with rfl | hCn
    · exact ⟨fun _ ↦ 0, ∅, by simp⟩
    obtain ⟨s, hsC, a, ha, D, hD, hcard, hn⟩ := P.exists_part_few_neighbors hs hC hCn
    have hlt : C \ {s} ⊂ C := ⟨Set.sdiff_subset, fun e ↦ (e hsC).2 rfl⟩
    obtain ⟨col, R, hR, H⟩ := ih (C \ {s}) (Set.ncard_lt_ncard hlt (P.finite.subset hC))
      (Set.sdiff_subset.trans hC)
    have choice : ∃ i : Fin 10, i ∉ col '' D := by
      by_contra! hbad
      have he : col '' D = Set.univ := Set.eq_univ_of_forall hbad
      have := Set.ncard_image_le (f := col) hD
      rw [he] at this
      simp at this
      omega
    obtain ⟨i, hi⟩ := choice
    let R' := insert a (R \ s)
    let F := fun u ↦ if u = s then i else col u
    have rem : ∀ u ∈ C, u ≠ s → ∀ x ∈ u, x ∉ R' → x ∉ R :=
      fun u hu hne x hx hx' hxR ↦ hx' (.inr ⟨hxR, Set.disjoint_left.mp
        (P.disjoint (hC hu) (hC hsC) hne) hx⟩)
    have edge : ∀ v ∈ C, v ≠ s → ∀ x ∈ s, x ∉ R' → ∀ y ∈ v, G.Adj x y → F s ≠ F v := by
      intro v hv hv' x hx hx' y hy hxy he
      simp [F, hv'] at he
      exact hi ⟨v, hn x hx (fun h ↦ hx' (.inl h)) v hv y hy hxy, he.symm⟩
    refine ⟨F, R', ?_, ?_⟩
    · intro u hu
      by_cases e : u = s
      · subst u
        have hsub : R' ∩ s ⊆ {a} := fun z hz ↦ hz.1.resolve_right (fun h ↦ h.2 hz.2)
        exact (Set.subsingleton_singleton).anti hsub
      apply (hR u ⟨hu, e⟩).anti
      rintro x ⟨(rfl | h), hx⟩
      · exact (Set.disjoint_left.mp (P.disjoint (hC hu) (hC hsC) e) hx ha).elim
      exact ⟨h.1, hx⟩
    · intro u hu v hv hne x hx hx' y hy hy' hxy
      by_cases eu : u = s
      · subst u; exact edge v hv hne.symm x hx hx' y hy hxy
      by_cases ev : v = s
      · subst v; exact (edge u hu hne y hy hy' x hx hxy.symm).symm
      simpa only [F, ite_eq_right eu, ite_eq_right ev] using H u ⟨hu, eu⟩ v ⟨hv, ev⟩ hne x hx
        (rem u hu eu x hx hx') y hy (rem v hv ev y hy hy') hxy

/-- Let the odd cycle lengths of $G$ be sparse with threshold $k$, and let every finite set of
vertices whose induced graph is not $n$-colourable have a subset with at least two vertices that is
richly linked with threshold $k$. Then the graph induced on every finite set of vertices is $(n +
20)$-colourable. -/
lemma colorable_induce_of_sparseOddCycles {k : ℕ} (hs : SparseOddCycles G k) {n : ℕ}
    (hseed : ∀ s : Set V, s.Finite → ¬ (G.induce s).Colorable n →
      ∃ u ⊆ s, u.Nontrivial ∧ RichlyLinked G k u) :
    ∀ s : Set V, s.Finite → (G.induce s).Colorable (n + 20) := by
  classical
  intro s hfin
  obtain ⟨B, rfl, P⟩ := exists_linkedPartition G k s hfin
  obtain ⟨col, R, hR, H⟩ := P.exists_partColoring hs B (Set.Subset.refl _)
  have hsmall : (G.induce (R ∩ ⋃₀ B)).Colorable n := by
    by_contra hn
    obtain ⟨u, hu, hne, hr⟩ := hseed _ (hfin.subset Set.inter_subset_right) hn
    have huR : u ⊆ R := hu.trans Set.inter_subset_left
    exact hne.not_subsingleton (P.transversal u (hu.trans Set.inter_subset_right)
      (fun t ht ↦ (hR t ht).anti (Set.inter_subset_inter_left _ huR)) hr)
  obtain ⟨g⟩ := hsmall
  have hchoice : ∀ x : V, ∃ t : Set V, x ∈ ⋃₀ B → t ∈ B ∧ x ∈ t := by
    intro x
    by_cases hx : x ∈ ⋃₀ B
    · obtain ⟨t, ht, hxt⟩ := hx
      exact ⟨t, fun _ ↦ ⟨ht, hxt⟩⟩
    exact ⟨∅, fun h ↦ (hx h).elim⟩
  choose U hU using hchoice
  have hfun : ∀ t : Set V, ∃ f : V → ℕ, t ∈ B →
      ∀ x ∈ t, ∀ y ∈ t, x ≠ y → PathLengths G t x y (f x + f y) k 10 := by
    intro t
    by_cases ht : t ∈ B
    · obtain ⟨f, hf⟩ := P.rich t ht
      exact ⟨f, fun _ ↦ hf⟩
    exact ⟨fun _ ↦ 0, fun h ↦ (ht h).elim⟩
  choose f hf using hfun
  let F (x : V) := n + 2 * (col (U x)).val + f (U x) x % 2
  have bound (x : V) : F x < n + 20 := by unfold F; omega
  refine ⟨Coloring.mk (fun x ↦ if hx : x.val ∈ R then
    ⟨(g ⟨x, hx, x.property⟩).val, (g _).isLt.trans_le (by omega)⟩ else ⟨F x, bound x⟩) ?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy he
  replace hxy : G.Adj x y := hxy
  have he' := congrArg Fin.val he
  dsimp only at he'
  split_ifs at he' with hxr hyr hyr <;> simp only at he'
  · exact g.valid (v := ⟨x, hxr, hx⟩) (w := ⟨y, hyr, hy⟩) hxy (Fin.ext he')
  · unfold F at he'; omega
  · unfold F at he'; omega
  obtain ⟨htu, hxu⟩ := hU x hx
  obtain ⟨htv, hyv⟩ := hU y hy
  unfold F at he'
  by_cases heq : U x = U y
  · rw [← heq] at hyv he'
    have := hs.odd_of_adj (hf _ htu x hxu y hyv hxy.ne) (by decide) hxy
    omega
  exact H _ htu _ htv heq x hxu hxr y hyv hyr hxy (Fin.ext (by omega))

end MathlibExt.GraphTheory.OddCycleLengths
