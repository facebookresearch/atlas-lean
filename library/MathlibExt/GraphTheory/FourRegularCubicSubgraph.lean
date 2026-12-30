/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Every 4-regular graph contains a 3-regular subgraph

`fourRegularContainsCubicSubgraph_holds` answers the first question of Erdős Problem 715: every
finite nonempty simple graph in which every vertex has exactly four neighbours has a subgraph with a
nonempty vertex set in which every vertex has exactly three neighbours. The proof is derived here,
from Mathlib's versions of Tutte's theorem on perfect matchings, Hall's theorem and the
Chevalley-Warning theorem.

## Notation

A finite graph that may have multiple edges is written as a symmetric weight `m : V → V → ℕ` on a
finite set `A`:

* `wt m S T` is the total weight of the pairs in `S × T`, so `wt m S (A \ S)` is the number of edges
  leaving `S`;
* `IsFour A m`: there are no loops, and all weighted degrees on `A` are `4`;
* `Conn A m`: at least four edges leave every nonempty proper subset of `A`;
* `HasCubic A m`: some nonzero symmetric weight below `m` has all degrees on `A` in `{0, 3}`.

## Intermediate results

All of them assume `IsFour A m`.

* `exists_pairs`: if `Conn A m`, then every even subset of `A` that at most seven edges leave has a
  perfect matching.
* `cubic_of_even`: if `Conn A m` and `A` is nonempty with an even number of elements, then
  `HasCubic A m`.
* `cubic_of_odd`: if `Conn A m`, `|A|` is odd and at least `3`, and at most one pair of elements is
  joined by more than one edge, then `HasCubic A m`.
* `cubic_of_prime`: the induction step of `cubic_of_odd` when `m` is a simple graph and at least six
  edges leave every set of at least two elements whose complement in `A` has at least two elements.
* `cubic_of_simple`: if `m` is a simple graph and `A` is nonempty, then `HasCubic A m`.

## Attribution

Source: T. F. Bloom, Erdős Problems, Problem #715, https://www.erdosproblems.com/715 (status
PROVED). UnsolvedMath record UM-30006988 (`EP-715`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.FourRegularCubicSubgraph

variable {V : Type*}

/-- The total weight of the ordered pairs from `S` to `T`. -/
private def wt (m : V → V → ℕ) (S T : Finset V) : ℕ := ∑ x ∈ S, ∑ y ∈ T, m x y

/-- `m` is a loopless symmetric weight with all weighted degrees on `A` equal to `4`. -/
private structure IsFour (A : Finset V) (m : V → V → ℕ) : Prop where
  symm : ∀ x y, m x y = m y x
  loopless : ∀ x, m x x = 0
  deg : ∀ x ∈ A, ∑ y ∈ A, m x y = 4

/-- Every nonempty proper subset of `A` sends weight at least `4` to the rest of `A`. -/
private def Conn [DecidableEq V] (A : Finset V) (m : V → V → ℕ) : Prop :=
  ∀ S ⊆ A, S.Nonempty → S ≠ A → 4 ≤ wt m S (A \ S)

/-- Some nonzero symmetric weight below `m` has all weighted degrees on `A` equal to `0` or `3`. -/
private def HasCubic (A : Finset V) (m : V → V → ℕ) : Prop :=
  ∃ h : V → V → ℕ, (∀ x y, h x y = h y x) ∧ (∀ x y, h x y ≤ m x y) ∧
    (∀ x ∈ A, ∑ y ∈ A, h x y = 0 ∨ ∑ y ∈ A, h x y = 3) ∧ ∃ x ∈ A, ∑ y ∈ A, h x y = 3

/-- `f` pairs up the elements of `B` along positive weights. -/
private def Pairs (B : Finset V) (m : V → V → ℕ) (f : V → V) : Prop :=
  ∀ x ∈ B, f x ∈ B ∧ f (f x) = x ∧ f x ≠ x ∧ 0 < m x (f x)

section weights

variable {m : V → V → ℕ} {A B S T U : Finset V}

private lemma wt_comm (hm : ∀ x y, m x y = m y x) (S T : Finset V) : wt m S T = wt m T S := by
  unfold wt
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hm x y

variable [DecidableEq V]

private lemma wt_union_left (h : Disjoint S T) (U : Finset V) :
    wt m (S ∪ T) U = wt m S U + wt m T U := by
  unfold wt; rw [Finset.sum_union h]

private lemma wt_union_right (S : Finset V) (h : Disjoint T U) :
    wt m S (T ∪ U) = wt m S T + wt m S U := by
  unfold wt; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_union h

omit [DecidableEq V] in
private lemma wt_mono (h1 : S ⊆ T) (h2 : U ⊆ B) : wt m S U ≤ wt m T B := by
  unfold wt
  calc ∑ x ∈ S, ∑ y ∈ U, m x y ≤ ∑ x ∈ S, ∑ y ∈ B, m x y :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset h2
    _ ≤ _ := Finset.sum_le_sum_of_subset h1

omit [DecidableEq V] in
private lemma wt_deg (hA : IsFour A m) (hS : S ⊆ A) : wt m S A = 4 * S.card := by
  unfold wt
  rw [Finset.sum_congr rfl fun x hx => hA.deg x (hS hx)]
  simp [mul_comm]

private lemma wt_split (S : Finset V) (hT : T ⊆ A) : wt m S A = wt m S T + wt m S (A \ T) := by
  rw [← wt_union_right S Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hT]

omit [DecidableEq V] in
private lemma even_wt_self (hs : ∀ x y, m x y = m y x) (hl : ∀ x, m x x = 0) (S : Finset V) :
    Even (wt m S S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [wt]
  | insert a S ha ih =>
    have h1 : wt m (insert a S) (insert a S) = wt m S S + 2 * ∑ y ∈ S, m a y := by
      unfold wt
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hl, zero_add]
      have : ∀ x ∈ S, ∑ y ∈ insert a S, m x y = m a x + ∑ y ∈ S, m x y := fun x _ => by
        rw [Finset.sum_insert ha, hs x a]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]; ring
    rw [h1]; exact ih.add (even_two_mul _)

/-- Cuts of a weight with all degrees `4` are even. -/
private lemma even_cut (hA : IsFour A m) (hS : S ⊆ A) : Even (wt m S (A \ S)) := by
  have h1 := wt_deg hA hS
  rw [wt_split S hS] at h1
  have h2 := even_wt_self hA.symm hA.loopless S
  have h3 : Even (wt m S S + wt m S (A \ S)) := by rw [h1]; exact ⟨2 * S.card, by ring⟩
  exact (Nat.even_add.mp h3).mp h2

private lemma cut_compl (hA : IsFour A m) (hS : S ⊆ A) :
    wt m (A \ S) (A \ (A \ S)) = wt m S (A \ S) := by
  rw [Finset.sdiff_sdiff_eq_self hS, wt_comm hA.symm]

end weights

section matching

variable [DecidableEq V] {m : V → V → ℕ} {A B : Finset V}

/-- **Tutte's theorem for weights.** If `B` cannot be paired up along positive weights, then some
`U ⊆ B` leaves more than `|U|` odd pieces of `B \ U` that are pairwise not joined. -/
private lemma exists_barrier (hs : ∀ x y, m x y = m y x) (hB : ¬ ∃ f, Pairs B m f) :
    ∃ U ⊆ B, ∃ C : Finset (Finset V), U.card < C.card ∧
      (Even B.card → (Even C.card ↔ Even U.card)) ∧
      (∀ K ∈ C, K ⊆ B \ U ∧ Odd K.card ∧ ∀ x ∈ K, ∀ y ∈ B \ U, y ∉ K → m x y = 0) ∧
      ∀ K ∈ C, ∀ L ∈ C, K ≠ L → Disjoint K L := by
  classical
  let G : SimpleGraph B :=
    { Adj := fun x y => x ≠ y ∧ 0 < m x y
      symm := ⟨fun x y h => ⟨h.1.symm, by rw [hs]; exact h.2⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have hviol : ∃ u : Set B, G.IsTutteViolator u := by
    by_contra hno
    push Not at hno
    obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hno
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
    choose g hg hg' using hM
    refine hB ⟨fun x => if hx : x ∈ B then g ⟨x, hx⟩ else x, ?_⟩
    intro x hx
    have h1 : M.Adj ⟨x, hx⟩ (g ⟨x, hx⟩) := hg _
    have h2 := h1.adj_sub
    have h3 : g (g ⟨x, hx⟩) = ⟨x, hx⟩ := (hg' _ _ h1.symm).symm
    simp only [hx, ↓reduceDIte]
    refine ⟨(g ⟨x, hx⟩).property, ?_, ?_, h2.2⟩
    · simp [h3]
    · intro h
      exact h2.1 (Subtype.val_injective h.symm)
  obtain ⟨u, hu⟩ := hviol
  unfold SimpleGraph.IsTutteViolator at hu
  set H := ((⊤ : G.Subgraph).deleteVerts u).coe with hH
  have hmemv : ∀ z : ((⊤ : G.Subgraph).deleteVerts u).verts, (z : B) ∉ u := by
    intro z hz
    exact ((Set.mem_sdiff _).mp z.property).2 hz
  let φ : ((⊤ : G.Subgraph).deleteVerts u).verts → V := fun z => ((z : B) : V)
  have hφ : Function.Injective φ := Subtype.val_injective.comp Subtype.val_injective
  let U : Finset V := Finset.univ.filter (fun x : B => x ∈ u) |>.image Subtype.val
  have hUB : U ⊆ B := by
    intro x hx
    simp only [U, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.property
  have hUcard : U.card = u.ncard := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
    congr 1; ext x; simp
  let C : H.ConnectedComponent → Finset V := fun c =>
    (Finset.univ.filter (fun z => H.connectedComponentMk z = c)).image φ
  have hCmem : ∀ c x, x ∈ C c ↔ ∃ z, H.connectedComponentMk z = c ∧ φ z = x := by
    intro c x; simp [C]
  have hCB : ∀ c, C c ⊆ B \ U := by
    intro c x hx
    obtain ⟨z, -, rfl⟩ := (hCmem c x).mp hx
    refine Finset.mem_sdiff.mpr ⟨(z : B).property, ?_⟩
    intro h
    simp only [U, Finset.mem_image, Finset.mem_filter] at h
    obtain ⟨y, ⟨_, hy⟩, hyz⟩ := h
    have : y = (z : B) := Subtype.val_injective hyz
    exact hmemv z (this ▸ hy)
  have hCdisj : ∀ c d, c ≠ d → Disjoint (C c) (C d) := by
    intro c d hcd
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨z, hz, rfl⟩ := (hCmem c x).mp hx
    obtain ⟨z', hz', h⟩ := (hCmem d _).mp hx'
    exact hcd (by rw [← hz, ← hz', hφ h])
  have hCout : ∀ c, ∀ x ∈ C c, ∀ y ∈ B \ U, y ∉ C c → m x y = 0 := by
    intro c x hx y hy hyC
    by_contra hne
    obtain ⟨hyB, hyU⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨z, hz, rfl⟩ := (hCmem c x).mp hx
    have hyu : (⟨y, hyB⟩ : B) ∉ u := fun h => hyU (by
      simp only [U, Finset.mem_image, Finset.mem_filter]
      exact ⟨⟨y, hyB⟩, ⟨Finset.mem_univ _, h⟩, rfl⟩)
    have hyv : (⟨y, hyB⟩ : B) ∈ ((⊤ : G.Subgraph).deleteVerts u).verts := by
      simp [hyu]
    have hadj : H.Adj z ⟨⟨y, hyB⟩, hyv⟩ := by
      rw [hH, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj]
      refine ⟨by simp, hmemv z, by simp, hyu, ?_⟩
      rw [SimpleGraph.Subgraph.top_adj]
      refine ⟨?_, Nat.pos_of_ne_zero hne⟩
      intro h
      apply hyC
      rw [hCmem]
      exact ⟨z, hz, by simp [φ, h]⟩
    apply hyC
    rw [hCmem]
    exact ⟨⟨⟨y, hyB⟩, hyv⟩,
      by rw [← hz]; exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm, rfl⟩
  let O : Finset H.ConnectedComponent := Finset.univ.filter (fun c => c ∈ H.oddComponents)
  have hOcard : O.card = H.oddComponents.ncard := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext c; simp [O]
  have hOodd : ∀ c ∈ O, Odd (C c).card := by
    intro c hc
    have h1 : Odd c.supp.ncard := by
      have := (Finset.mem_filter.mp hc).2
      simpa [SimpleGraph.oddComponents] using this
    have h2 : (C c).card = c.supp.ncard := by
      rw [Finset.card_image_of_injective _ hφ, Set.ncard_eq_toFinset_card']
      congr 1; ext z; simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
    rw [h2]; exact h1
  have hCinj : Set.InjOn C O := by
    intro c hc d hd hcd
    by_contra hne
    have h1 := hCdisj c d hne
    rw [← hcd, disjoint_self] at h1
    have h2 := hOodd c hc
    rw [Finset.bot_eq_empty] at h1
    rw [h1] at h2
    simp at h2
  have hpar : Odd H.oddComponents.ncard ↔ Odd (Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts) :=
    H.odd_ncard_oddComponents
  have hcardv : Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts + u.ncard = B.card := by
    have h1 : ((⊤ : G.Subgraph).deleteVerts u).verts = uᶜ := by ext; simp
    rw [h1, Nat.card_coe_set_eq, add_comm, Set.ncard_add_ncard_compl]
    simp
  refine ⟨U, hUB, O.image C, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hCinj, hOcard, hUcard]; exact hu
  · intro he
    rw [Finset.card_image_of_injOn hCinj, hOcard, hUcard]
    rw [← hcardv] at he
    rw [← Nat.not_odd_iff_even, hpar, Nat.not_odd_iff_even]
    exact Nat.even_add.mp he
  · intro K hK
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
    exact ⟨hCB c, hOodd c hc, hCout c⟩
  · intro K hK L hL hne
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hL
    exact hCdisj c d fun h => hne (h ▸ rfl)

/-- Pieces that are not joined to the rest of `B \ U` send weight only to `U` and out of `B`. -/
private lemma cut_piece {U K : Finset V} (hUB : U ⊆ B)
    (h : ∀ x ∈ K, ∀ y ∈ B \ U, y ∉ K → m x y = 0) :
    wt m K (A \ K) ≤ wt m K U + wt m K (A \ B) := by
  rw [← wt_union_right K (Finset.disjoint_sdiff.mono_left hUB)]
  unfold wt
  refine Finset.sum_le_sum fun x hx => ?_
  have : ∑ y ∈ A \ K, m x y = ∑ y ∈ (A \ K).filter (fun y => y ∈ U ∪ (A \ B)), m x y := by
    rw [Finset.sum_filter_of_ne]
    intro y hy hne
    obtain ⟨hyA, hyC⟩ := Finset.mem_sdiff.mp hy
    by_contra hcon
    simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hcon
    exact hne (h x hx y (Finset.mem_sdiff.mpr ⟨hcon.2 hyA, hcon.1⟩) hyC)
  rw [this]
  exact Finset.sum_le_sum_of_subset (fun y hy => (Finset.mem_filter.mp hy).2)

omit [DecidableEq V] in
/-- The total weight from pairwise disjoint pieces of `T` to `S`. -/
private lemma sum_wt_le {T : Finset V} (S : Finset V) {C : Finset (Finset V)} (hC : ∀ K ∈ C, K ⊆ T)
    (hd : ∀ K ∈ C, ∀ L ∈ C, K ≠ L → Disjoint K L) : ∑ K ∈ C, wt m K S ≤ wt m T S := by
  classical
  unfold wt
  rw [← Finset.sum_biUnion (t := fun K => K) fun K hK L hL h => hd K hK L hL h]
  exact Finset.sum_le_sum_of_subset (Finset.biUnion_subset.mpr hC)

/-- **Perfect matchings.** If `m` is `4`-connected on `A`, `B ⊆ A` has an even number of elements
and the weight leaving `B` is at most `7`, then `B` can be paired up along positive weights. -/
private lemma exists_pairs (hA : IsFour A m) (hc : Conn A m) (hB : B ⊆ A) (he : Even B.card)
    (hcut : wt m B (A \ B) ≤ 7) : ∃ f, Pairs B m f := by
  by_contra hno
  obtain ⟨U, hUB, C, hcard, hpar, hC, hdis⟩ := exists_barrier hA.symm hno
  have h4 : ∀ K ∈ C, 4 ≤ wt m K (A \ K) := by
    intro K hK
    obtain ⟨h1, hodd, -⟩ := hC K hK
    refine hc K ((h1.trans Finset.sdiff_subset).trans hB) (Finset.card_pos.mp hodd.pos) ?_
    rintro rfl
    have h2 : B = K := Finset.Subset.antisymm hB (h1.trans Finset.sdiff_subset)
    rw [h2] at he
    exact (Nat.not_odd_iff_even.mpr he) hodd
  have hsum : 4 * C.card ≤ wt m (B \ U) U + wt m (B \ U) (A \ B) := by
    calc 4 * C.card = ∑ _K ∈ C, 4 := by simp [mul_comm]
      _ ≤ ∑ K ∈ C, wt m K (A \ K) := Finset.sum_le_sum h4
      _ ≤ ∑ K ∈ C, (wt m K U + wt m K (A \ B)) :=
          Finset.sum_le_sum fun K hK => cut_piece hUB (hC K hK).2.2
      _ = ∑ K ∈ C, wt m K U + ∑ K ∈ C, wt m K (A \ B) := Finset.sum_add_distrib
      _ ≤ _ := add_le_add (sum_wt_le U (fun K hK => (hC K hK).1) hdis)
          (sum_wt_le _ (fun K hK => (hC K hK).1) hdis)
  have hUdeg : wt m (B \ U) U + wt m U U + wt m U (A \ B) = 4 * U.card := by
    rw [← wt_deg hA (hUB.trans hB), wt_split U hB, wt_comm hA.symm (B \ U) U,
      wt_split (A := B) (T := U) U hUB]
    ring
  have hBU : wt m (B \ U) (A \ B) ≤ wt m B (A \ B) := wt_mono Finset.sdiff_subset subset_rfl
  have h5 : C.card = U.card + 1 := by omega
  have h6 := hpar he
  rw [h5, Nat.even_add_one] at h6
  tauto

end matching

section contraction

variable [DecidableEq V] {m : V → V → ℕ} {A K : Finset V} {k : V}

/-- The weight obtained by contracting `K` to the single vertex `k`. -/
private def contr (K : Finset V) (k : V) (m : V → V → ℕ) (x y : V) : ℕ :=
  if x = k then (if y = k then 0 else ∑ z ∈ K, m z y)
  else if y = k then ∑ z ∈ K, m z x else m x y

private lemma sum_sub_single {s : Finset V} {a : V} (ha : a ∈ s) (g : V → ℕ) (hg : 0 < g a) :
    ∑ y ∈ s, (g y - if y = a then 1 else 0) + 1 = ∑ y ∈ s, g y := by
  rw [← Finset.add_sum_erase s _ ha, ← Finset.add_sum_erase s g ha]
  have : ∑ y ∈ s.erase a, (g y - if y = a then 1 else 0) = ∑ y ∈ s.erase a, g y :=
    Finset.sum_congr rfl fun y hy => by simp [Finset.ne_of_mem_erase hy]
  rw [this]; simp; omega

private lemma contr_isFour (hA : IsFour A m) (hK : K ⊆ A) (hk : k ∈ K)
    (h4 : wt m K (A \ K) = 4) : IsFour (insert k (A \ K)) (contr K k m) := by
  have hk' : k ∉ A \ K := fun h => (Finset.mem_sdiff.mp h).2 hk
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold contr
    by_cases hx : x = k <;> by_cases hy : y = k <;> simp [hx, hy, hA.symm x y]
  · intro x
    unfold contr
    by_cases hx : x = k <;> simp [hx, hA.loopless]
  · intro x hx
    rw [Finset.sum_insert hk']
    rcases Finset.mem_insert.mp hx with rfl | hx
    · have : ∑ y ∈ A \ K, contr K x m x y = ∑ y ∈ A \ K, ∑ z ∈ K, m z y :=
        Finset.sum_congr rfl fun y hy => by
          have : y ≠ x := fun h => hk' (h ▸ hy)
          simp [contr, this]
      rw [this, Finset.sum_comm]
      simpa [contr, wt] using h4
    · have hxk : x ≠ k := fun h => hk' (h ▸ hx)
      have : ∑ y ∈ A \ K, contr K k m x y = ∑ y ∈ A \ K, m x y :=
        Finset.sum_congr rfl fun y hy => by
          have : y ≠ k := fun h => hk' (h ▸ hy)
          simp [contr, this, hxk]
      rw [this]
      have h1 := hA.deg x (Finset.mem_sdiff.mp hx).1
      rw [← Finset.union_sdiff_of_subset hK, Finset.sum_union Finset.disjoint_sdiff] at h1
      simp only [contr, hxk, ↓reduceIte]
      rw [Finset.sum_congr rfl fun z _ => hA.symm z x]
      exact h1

private lemma contr_conn (hA : IsFour A m) (hc : Conn A m) (hK : K ⊆ A) (hk : k ∈ K)
    (h4 : wt m K (A \ K) = 4) : Conn (insert k (A \ K)) (contr K k m) := by
  have hA' := contr_isFour hA hK hk h4
  have hk' : k ∉ A \ K := fun h => (Finset.mem_sdiff.mp h).2 hk
  -- the case of a set avoiding `k`
  have main : ∀ T ⊆ A \ K, T.Nonempty →
      4 ≤ wt (contr K k m) T (insert k (A \ K) \ T) := by
    intro T hT hTn
    have hTA : T ⊆ A := hT.trans Finset.sdiff_subset
    have h1 := hc T hTA hTn (fun h => hk' (hT (h ▸ hK hk)))
    refine h1.trans (le_of_eq ?_)
    unfold wt
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxk : x ≠ k := fun h => hk' (h ▸ hT hx)
    have hkT : k ∉ T := fun h => hk' (hT h)
    rw [Finset.insert_sdiff_of_notMem _ hkT, Finset.sum_insert (by simp [hk])]
    have h2 : ∑ y ∈ (A \ K) \ T, contr K k m x y = ∑ y ∈ (A \ K) \ T, m x y :=
      Finset.sum_congr rfl fun y hy => by
        have : y ≠ k := fun h => hk' (h ▸ (Finset.mem_sdiff.mp hy).1)
        simp [contr, this, hxk]
    have h3 : A \ T = K ∪ ((A \ K) \ T) := by
      ext y
      have h4 : y ∈ K → y ∉ T := fun h h' => (Finset.mem_sdiff.mp (hT h')).2 h
      have h5 : y ∈ K → y ∈ A := fun h => hK h
      simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    have h4 : Disjoint K ((A \ K) \ T) :=
      Finset.disjoint_sdiff.mono_right Finset.sdiff_subset
    rw [h2, h3, Finset.sum_union h4]
    simp only [contr, hxk, ↓reduceIte]
    rw [Finset.sum_congr rfl fun z _ => hA.symm z x]
  intro S hS hSn hSne
  by_cases hkS : k ∈ S
  · have hT : insert k (A \ K) \ S ⊆ A \ K := by
      intro y hy
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hy
      rcases Finset.mem_insert.mp h1 with rfl | h1
      · exact absurd hkS h2
      · exact h1
    have hTn : (insert k (A \ K) \ S).Nonempty := by
      rw [Finset.sdiff_nonempty]
      exact fun h => hSne (Finset.Subset.antisymm hS h)
    have := main _ hT hTn
    rwa [cut_compl hA' hS] at this
  · refine main S (fun y hy => ?_) hSn
    rcases Finset.mem_insert.mp (hS hy) with rfl | h1
    · exact absurd hy hkS
    · exact h1

/-- Cubic weights lift from the contraction of an odd set whose cut is `4`. -/
private lemma cubic_of_contr (hA : IsFour A m) (hc : Conn A m) (hK : K ⊆ A) (hk : k ∈ K)
    (hodd : Odd K.card) (h4 : wt m K (A \ K) = 4)
    (h : HasCubic (insert k (A \ K)) (contr K k m)) : HasCubic A m := by
  obtain ⟨g, gs, gle, gdeg, x1, hx1, gx1⟩ := h
  have hk' : k ∉ A \ K := fun h => (Finset.mem_sdiff.mp h).2 hk
  have hA' := contr_isFour hA hK hk h4
  have hgsum : ∀ x, ∑ y ∈ insert k (A \ K), g x y = g k x + ∑ y ∈ A \ K, g x y := fun x => by
    rw [Finset.sum_insert hk', gs x k]
  have hgkk : g k k = 0 := Nat.le_zero.mp ((gle k k).trans (le_of_eq (hA'.loopless k)))
  have hAK : ∀ f : V → ℕ, ∑ y ∈ A, f y = ∑ y ∈ K, f y + ∑ y ∈ A \ K, f y := fun f => by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hK]
  rcases gdeg k (Finset.mem_insert_self _ _) with h0 | h3
  · -- the contracted vertex is not used
    rw [hgsum, hgkk, zero_add, Finset.sum_eq_zero_iff] at h0
    let h : V → V → ℕ := fun x y => if x ∈ A \ K ∧ y ∈ A \ K then g x y else 0
    have h1 : ∀ x ∈ A \ K, ∀ y ∈ A \ K, h x y = g x y := fun x hx y hy => by
      simp only [h, hx, hy, and_self, ↓reduceIte]
    have h2 : ∀ x y, ¬ (x ∈ A \ K ∧ y ∈ A \ K) → h x y = 0 := fun x y hxy => by
      simp only [h, hxy, ↓reduceIte]
    have h3 : ∀ x ∈ A \ K, ∑ y ∈ A, h x y = ∑ y ∈ insert k (A \ K), g x y := fun x hx => by
      rw [hgsum, h0 x hx, zero_add, hAK, Finset.sum_eq_zero (s := K) fun y hy =>
        h2 x y fun hxy => (Finset.mem_sdiff.mp hxy.2).2 hy, zero_add]
      exact Finset.sum_congr rfl fun y hy => h1 x hx y hy
    refine ⟨h, ?_, ?_, ?_, ?_⟩
    · intro x y; simp only [h, gs x y, and_comm]
    · intro x y
      by_cases hxy : x ∈ A \ K ∧ y ∈ A \ K
      · have hx : x ≠ k := fun h => hk' (h ▸ hxy.1)
        have hy : y ≠ k := fun h => hk' (h ▸ hxy.2)
        rw [h1 x hxy.1 y hxy.2]
        exact (gle x y).trans (le_of_eq (by simp [contr, hx, hy]))
      · rw [h2 x y hxy]; exact Nat.zero_le _
    · intro x hx
      by_cases hxK : x ∈ A \ K
      · rw [h3 x hxK]; exact gdeg x (Finset.mem_insert_of_mem hxK)
      · exact Or.inl (Finset.sum_eq_zero fun y _ => h2 x y fun h => hxK h.1)
    · have hx1k : x1 ≠ k := by
        rintro rfl
        rw [hgsum, hgkk, zero_add, Finset.sum_eq_zero h0] at gx1
        omega
      have hx1K : x1 ∈ A \ K := (Finset.mem_insert.mp hx1).resolve_left hx1k
      exact ⟨x1, (Finset.mem_sdiff.mp hx1K).1, by rw [h3 x1 hx1K]; exact gx1⟩
  · -- exactly one boundary edge is not used
    rw [hgsum, hgkk, zero_add] at h3
    have hck : ∀ y ∈ A \ K, contr K k m k y = ∑ z ∈ K, m z y := fun y hy => by
      have : y ≠ k := fun h => hk' (h ▸ hy)
      simp [contr, this]
    have hcsum : ∑ y ∈ A \ K, contr K k m k y = 4 := by
      have := hA'.deg k (Finset.mem_insert_self _ _)
      rwa [Finset.sum_insert hk', hA'.loopless, zero_add] at this
    have hd : ∑ y ∈ A \ K, (contr K k m k y - g k y) = 1 := by
      have : ∑ y ∈ A \ K, (contr K k m k y - g k y) + ∑ y ∈ A \ K, g k y = 4 := by
        rw [← Finset.sum_add_distrib, ← hcsum]
        exact Finset.sum_congr rfl fun y _ => Nat.sub_add_cancel (gle k y)
      omega
    obtain ⟨y0, hy0, hy01, hy02⟩ : ∃ y0 ∈ A \ K, contr K k m k y0 - g k y0 = 1 ∧
        ∀ y ∈ A \ K, y0 ≠ y → contr K k m k y - g k y = 0 := by
      obtain ⟨y0, hy0, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hd]; exact one_ne_zero)
      rw [← Finset.add_sum_erase _ _ hy0] at hd
      refine ⟨y0, hy0, by omega, fun y hy hyy => ?_⟩
      have h1 : ∑ y ∈ (A \ K).erase y0, (contr K k m k y - g k y) = 0 := by omega
      exact Finset.sum_eq_zero_iff.mp h1 y (Finset.mem_erase.mpr ⟨fun h => hyy h.symm, hy⟩)
    have hy0k : 0 < ∑ z ∈ K, m z y0 := by rw [← hck y0 hy0]; omega
    obtain ⟨x0, hx0, hx0m⟩ := Finset.sum_pos_iff.mp hy0k
    have hx0A := hK hx0
    obtain ⟨hy0A, hy0K⟩ := Finset.mem_sdiff.mp hy0
    -- pair up the rest of `K`
    have hBA : K.erase x0 ⊆ A := (Finset.erase_subset _ _).trans hK
    have hBeven : Even (K.erase x0).card := by
      rw [Finset.card_erase_of_mem hx0]
      exact Nat.Odd.sub_odd hodd odd_one
    have hBcut : wt m (K.erase x0) (A \ K.erase x0) ≤ 7 := by
      have e1 : A \ K.erase x0 = insert x0 (A \ K) := by
        rw [Finset.sdiff_erase hx0A]
      have e2 : x0 ∉ A \ K := fun h => (Finset.mem_sdiff.mp h).2 hx0
      have e3 : wt m K (A \ K) = ∑ y ∈ A \ K, m x0 y + wt m (K.erase x0) (A \ K) := by
        unfold wt; rw [Finset.add_sum_erase K (fun x => ∑ y ∈ A \ K, m x y) hx0]
      have e4 : wt m (K.erase x0) (insert x0 (A \ K)) =
          ∑ x ∈ K.erase x0, m x x0 + wt m (K.erase x0) (A \ K) := by
        unfold wt; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_insert e2
      have e5 := hA.deg x0 hx0A
      rw [hAK, ← Finset.add_sum_erase K _ hx0, hA.loopless, zero_add] at e5
      have e6 : ∑ x ∈ K.erase x0, m x x0 + ∑ y ∈ A \ K, m x0 y = 4 := by
        rw [Finset.sum_congr rfl fun x _ => hA.symm x x0]; exact e5
      have e7 : m x0 y0 ≤ ∑ y ∈ A \ K, m x0 y :=
        Finset.single_le_sum (f := fun y => m x0 y) (fun _ _ => Nat.zero_le _) hy0
      rw [e1, e4]
      omega
    obtain ⟨f, hf⟩ := exists_pairs hA hc hBA hBeven hBcut
    let h : V → V → ℕ := fun x y =>
      if x ∈ K then
        if y ∈ K then m x y - (if x ≠ x0 ∧ y ≠ x0 ∧ y = f x then 1 else 0)
        else if y ∈ A then m x y - (if x = x0 ∧ y = y0 then 1 else 0) else 0
      else if y ∈ K then
        if x ∈ A then m x y - (if y = x0 ∧ x = y0 then 1 else 0) else 0
      else g x y
    have hKK : ∀ x ∈ K, ∑ y ∈ A \ K, h x y =
        ∑ y ∈ A \ K, (m x y - (if x = x0 ∧ y = y0 then 1 else 0)) := fun x hx =>
      Finset.sum_congr rfl fun y hy => by
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hy
        simp [h, hx, h1, h2]
    have hdegK : ∀ x ∈ K, ∑ y ∈ A, h x y = 3 := by
      intro x hx
      have hxd := hA.deg x (hK hx)
      rw [hAK] at hxd
      rw [hAK, hKK x hx]
      have e1 : ∑ y ∈ K, h x y =
          ∑ y ∈ K, (m x y - (if x ≠ x0 ∧ y ≠ x0 ∧ y = f x then 1 else 0)) :=
        Finset.sum_congr rfl fun y hy => by simp [h, hx, hy]
      rw [e1]
      by_cases hxx : x = x0
      · subst hxx
        have e2 := sum_sub_single hy0 (m x) hx0m
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Nat.sub_zero, true_and]
        omega
      · obtain ⟨f1, f2, f3, f4⟩ := hf x (Finset.mem_erase.mpr ⟨hxx, hx⟩)
        have e2 := sum_sub_single (Finset.mem_of_mem_erase f1) (m x) f4
        have e3 : ∀ y, (x ≠ x0 ∧ y ≠ x0 ∧ y = f x) ↔ y = f x := fun y =>
          ⟨fun h => h.2.2, fun h => ⟨hxx, h ▸ Finset.ne_of_mem_erase f1, h⟩⟩
        simp only [e3, hxx, false_and, ↓reduceIte, Nat.sub_zero]
        omega
    refine ⟨h, ?_, ?_, ?_, x0, hx0A, hdegK x0 hx0⟩
    · intro x y
      by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
      · simp only [h, hx, hy, ↓reduceIte, hA.symm x y]
        congr 1
        have : (x ≠ x0 ∧ y ≠ x0 ∧ y = f x) ↔ (y ≠ x0 ∧ x ≠ x0 ∧ x = f y) := by
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h2, h1, by rw [h3, (hf x (Finset.mem_erase.mpr ⟨h1, hx⟩)).2.1]⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h2, h1, by rw [h3, (hf y (Finset.mem_erase.mpr ⟨h1, hy⟩)).2.1]⟩
        simp only [this]
      · simp only [h, hx, hy, ↓reduceIte, hA.symm x y]
      · simp only [h, hx, hy, ↓reduceIte, hA.symm x y]
      · simp only [h, hx, hy, ↓reduceIte, gs x y]
    · intro x y
      by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
      · simp only [h, hx, hy, ↓reduceIte]; exact Nat.sub_le _ _
      · simp only [h, hx, hy, ↓reduceIte]
        split_ifs <;> first | exact Nat.sub_le _ _ | exact Nat.zero_le _
      · simp only [h, hx, hy, ↓reduceIte]
        split_ifs <;> first | exact Nat.sub_le _ _ | exact Nat.zero_le _
      · simp only [h, hx, hy, ↓reduceIte]
        have h1 : x ≠ k := fun h => hx (h ▸ hk)
        have h2 : y ≠ k := fun h => hy (h ▸ hk)
        exact (gle x y).trans (le_of_eq (by simp [contr, h1, h2]))
    · intro x hxA
      by_cases hx : x ∈ K
      · exact Or.inr (hdegK x hx)
      · have hxK : x ∈ A \ K := Finset.mem_sdiff.mpr ⟨hxA, hx⟩
        have h1 := gdeg x (Finset.mem_insert_of_mem hxK)
        rw [hgsum] at h1
        have e1 : ∑ y ∈ A \ K, h x y = ∑ y ∈ A \ K, g x y :=
          Finset.sum_congr rfl fun y hy => by simp [h, hx, (Finset.mem_sdiff.mp hy).2]
        have e2 : ∑ y ∈ K, h x y = g k x := by
          have e3 : ∑ y ∈ K, h x y =
              ∑ y ∈ K, (m x y - (if y = x0 ∧ x = y0 then 1 else 0)) :=
            Finset.sum_congr rfl fun y hy => by simp [h, hx, hy, hxA]
          rw [e3]
          have e4 : contr K k m k x = ∑ y ∈ K, m x y := by
            rw [hck x hxK]; exact Finset.sum_congr rfl fun z _ => hA.symm z x
          have e6 := gle k x
          by_cases hxy : x = y0
          · have e5 := sum_sub_single hx0 (fun y => m x y) (by rw [hA.symm, hxy]; exact hx0m)
            have e7 : ∑ y ∈ K, (m x y - (if y = x0 ∧ x = y0 then 1 else 0)) =
                ∑ y ∈ K, (m x y - (if y = x0 then 1 else 0)) :=
              Finset.sum_congr rfl fun y _ => by simp only [hxy, and_true]
            rw [hxy] at e4 e5 e6 e7 ⊢
            rw [e7]
            omega
          · have e5 := hy02 x hxK (fun h => hxy h.symm)
            have e7 : ∑ y ∈ K, (m x y - (if y = x0 ∧ x = y0 then 1 else 0)) = ∑ y ∈ K, m x y :=
              Finset.sum_congr rfl fun y _ => by
                simp only [hxy, and_false, ↓reduceIte, Nat.sub_zero]
            rw [e7]
            omega
        rw [hAK, e1, e2]
        exact h1

end contraction

section doublePair

variable [DecidableEq V] {m : V → V → ℕ} {A S T : Finset V} {a b c d u v : V}

/-- `m` with one more edge between `a` and `c`. -/
private def addE (a c : V) (m : V → V → ℕ) (x y : V) : ℕ :=
  m x y + if (x = a ∧ y = c) ∨ (x = c ∧ y = a) then 1 else 0

private lemma addE_symm (hm : ∀ x y, m x y = m y x) (x y : V) :
    addE a c m x y = addE a c m y x := by
  unfold addE
  rw [hm x y]; congr 1
  have : ((x = a ∧ y = c) ∨ (x = c ∧ y = a)) ↔ ((y = a ∧ x = c) ∨ (y = c ∧ x = a)) := by tauto
  simp only [this]

private lemma addE_loopless (hac : a ≠ c) (hm : ∀ x, m x x = 0) (x : V) : addE a c m x x = 0 := by
  unfold addE
  rw [hm, zero_add, ite_eq_right]
  rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
  · exact hac h
  · exact hac h.symm

private lemma addE_sum (hac : a ≠ c) (x : V) (T : Finset V) :
    ∑ y ∈ T, addE a c m x y = ∑ y ∈ T, m x y +
      ((if x = a ∧ c ∈ T then 1 else 0) + (if x = c ∧ a ∈ T then 1 else 0)) := by
  unfold addE
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases hxa : x = a
  · have h1 : ¬ x = c := fun h => hac (hxa.symm.trans h)
    simp only [hxa, true_and, hac, false_and, or_false, ↓reduceIte, add_zero]
    simp
  · by_cases hxc : x = c
    · simp only [hxc, true_and, hac.symm, false_and, false_or, ↓reduceIte, zero_add]
      simp
    · simp [hxa, hxc]

private lemma wt_addE (hac : a ≠ c) (S T : Finset V) :
    wt (addE a c m) S T = wt m S T +
      ((if a ∈ S ∧ c ∈ T then 1 else 0) + (if c ∈ S ∧ a ∈ T then 1 else 0)) := by
  unfold wt
  rw [Finset.sum_congr rfl fun x _ => addE_sum hac x T, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  congr 2
  · by_cases hc : c ∈ T <;> simp [hc]
  · by_cases ha : a ∈ T <;> simp [ha]

/-- The two vertices `u`, `v` are joined by weight `2`, the other neighbours of `u` are `a`, `b`
and those of `v` are `c`, `d`. -/
private structure DoublePair (A : Finset V) (m : V → V → ℕ) (u v a b c d : V) : Prop where
  hu : u ∈ A
  hv : v ∈ A
  ha : a ∈ A \ {u, v}
  hb : b ∈ A \ {u, v}
  hc : c ∈ A \ {u, v}
  hd : d ∈ A \ {u, v}
  huv : u ≠ v
  hab : a ≠ b
  hcd : c ≠ d
  hac : a ≠ c
  had : a ≠ d
  hbc : b ≠ c
  hbd : b ≠ d
  mu : ∀ y ∈ A, m u y =
    (if y = v then 2 else 0) + ((if y = a then 1 else 0) + (if y = b then 1 else 0))
  mv : ∀ y ∈ A, m v y =
    (if y = u then 2 else 0) + ((if y = c then 1 else 0) + (if y = d then 1 else 0))

private lemma DoublePair.swap (h : DoublePair A m u v a b c d) : DoublePair A m u v a b d c where
  hu := h.hu
  hv := h.hv
  ha := h.ha
  hb := h.hb
  hc := h.hd
  hd := h.hc
  huv := h.huv
  hab := h.hab
  hcd := h.hcd.symm
  hac := h.had
  had := h.hac
  hbc := h.hbd
  hbd := h.hbc
  mu := h.mu
  mv := fun y hy => by rw [h.mv y hy, add_comm (if y = c then 1 else 0)]

private lemma DoublePair.sum_split (h : DoublePair A m u v a b c d) (f : V → ℕ) :
    ∑ y ∈ A, f y = ∑ y ∈ A \ {u, v}, f y + (f u + f v) := by
  have h1 : ({u, v} : Finset V) ⊆ A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h.hu
    · rw [Finset.mem_singleton.mp hx]; exact h.hv
  rw [← Finset.sum_sdiff h1, Finset.sum_pair h.huv]

private lemma DoublePair.isFour (h : DoublePair A m u v a b c d) (hA : IsFour A m) :
    IsFour (A \ {u, v}) (addE a c (addE b d m)) := by
  refine ⟨addE_symm (addE_symm hA.symm), addE_loopless h.hac (addE_loopless h.hbd hA.loopless), ?_⟩
  intro x hx
  have hxA := (Finset.mem_sdiff.mp hx).1
  have hxu : x ≠ u := fun h' => (Finset.mem_sdiff.mp hx).2 (by simp [h'])
  have hxv : x ≠ v := fun h' => (Finset.mem_sdiff.mp hx).2 (by simp [h'])
  have h1 := hA.deg x hxA
  rw [h.sum_split, hA.symm x u, hA.symm x v, h.mu x hxA, h.mv x hxA] at h1
  rw [addE_sum h.hac, addE_sum h.hbd]
  simp only [hxu, hxv, h.ha, h.hb, h.hc, h.hd, and_true, ↓reduceIte] at h1 ⊢
  omega

private lemma DoublePair.cut (h : DoublePair A m u v a b c d) (hA : IsFour A m)
    (hS : S ⊆ A \ {u, v}) :
    wt (addE a c (addE b d m)) S ((A \ {u, v}) \ S) +
      2 * ((if a ∈ S ∧ c ∈ S then 1 else 0) + (if b ∈ S ∧ d ∈ S then 1 else 0)) =
      wt m S (A \ S) := by
  have huS : u ∉ S := fun h' => (Finset.mem_sdiff.mp (hS h')).2 (by simp)
  have hvS : v ∉ S := fun h' => (Finset.mem_sdiff.mp (hS h')).2 (by simp)
  have h1 : A \ S = ((A \ {u, v}) \ S) ∪ {u, v} := by
    ext y
    have := h.hu; have := h.hv
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; tauto
    · rintro (⟨⟨h1, h2⟩, h3⟩ | (rfl | rfl)) <;> tauto
  have h2 : Disjoint ((A \ {u, v}) \ S) {u, v} :=
    Finset.sdiff_disjoint.mono_left Finset.sdiff_subset
  have h3 : wt m S {u, v} = ((if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0)) +
      ((if c ∈ S then 1 else 0) + (if d ∈ S then 1 else 0)) := by
    unfold wt
    have : ∀ x ∈ S, ∑ y ∈ {u, v}, m x y =
        ((if x = a then 1 else 0) + (if x = b then 1 else 0)) +
        ((if x = c then 1 else 0) + (if x = d then 1 else 0)) := fun x hx => by
      have hxA := (Finset.mem_sdiff.mp (hS hx)).1
      have hxu : x ≠ u := fun h' => huS (h' ▸ hx)
      have hxv : x ≠ v := fun h' => hvS (h' ▸ hx)
      rw [Finset.sum_pair h.huv, hA.symm x u, hA.symm x v, h.mu x hxA, h.mv x hxA]
      simp only [hxu, hxv, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [h1, wt_union_right S h2, h3, wt_addE h.hac, wt_addE h.hbd]
  have ha := h.ha; have hb := h.hb; have hc := h.hc; have hd := h.hd
  simp only [Finset.mem_sdiff (t := S), ha, hb, hc, hd, true_and]
  by_cases h1 : a ∈ S <;> by_cases h2 : b ∈ S <;> by_cases h3 : c ∈ S <;> by_cases h4 : d ∈ S <;>
    simp [h1, h2, h3, h4]

/-- If no odd set with cut `4` contains both `u` and `v`, the reduced weight is `4`-connected. -/
private lemma DoublePair.conn (h : DoublePair A m u v a b c d) (hA : IsFour A m) (hcon : Conn A m)
    (hodd : Odd A.card)
    (hno : ∀ K ⊆ A, u ∈ K → v ∈ K → Odd K.card → K.card + 2 ≤ A.card → wt m K (A \ K) ≠ 4) :
    Conn (A \ {u, v}) (addE a c (addE b d m)) := by
  have hA' := h.isFour hA
  have hsub : A \ {u, v} ⊆ A := Finset.sdiff_subset
  -- a set with cut `4` avoiding `u` and `v` has odd cardinality
  have hoddT : ∀ T ⊆ A \ {u, v}, T.Nonempty → wt m T (A \ T) = 4 → Odd T.card := by
    intro T hT hTn h4
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    have hTA := hT.trans hsub
    have hc1 : (A \ T).card + T.card = A.card := Finset.card_sdiff_add_card_eq_card hTA
    refine hno (A \ T) Finset.sdiff_subset ?_ ?_ ?_ ?_ ?_
    · exact Finset.mem_sdiff.mpr ⟨h.hu, fun h' => (Finset.mem_sdiff.mp (hT h')).2 (by simp)⟩
    · exact Finset.mem_sdiff.mpr ⟨h.hv, fun h' => (Finset.mem_sdiff.mp (hT h')).2 (by simp)⟩
    · rw [← hc1] at hodd
      exact (Nat.odd_add.mp hodd).mpr hev
    · have h1 : 0 < T.card := Finset.card_pos.mpr hTn
      obtain ⟨r, hr⟩ := hev
      omega
    · rw [cut_compl hA hTA]; exact h4
  have hcardA : (A \ {u, v}).card + 2 = A.card := by
    have h1 : ({u, v} : Finset V) ⊆ A := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h.hu
      · rw [Finset.mem_singleton.mp hx]; exact h.hv
    rw [← Finset.card_sdiff_add_card_eq_card h1, Finset.card_pair h.huv]
  intro S hS hSn hSne
  have hTS : (A \ {u, v}) \ S ⊆ A \ {u, v} := Finset.sdiff_subset
  have hTn : ((A \ {u, v}) \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]
    exact fun h' => hSne (Finset.Subset.antisymm hS h')
  have hneA : ∀ T ⊆ A \ {u, v}, T ≠ A := fun T hT h' => by
    have := hT (h' ▸ h.hu : u ∈ T); simp at this
  have c1 := hcon S (hS.trans hsub) hSn (hneA S hS)
  have c2 := hcon _ (hTS.trans hsub) hTn (hneA _ hTS)
  have e1 := h.cut hA hS
  have e2 := h.cut hA hTS
  rw [cut_compl hA' hS] at e2
  have p1 := even_cut hA (hS.trans hsub)
  have p2 := even_cut hA (hTS.trans hsub)
  have o1 := hoddT S hS hSn
  have o2 := hoddT _ hTS hTn
  have hcS : ((A \ {u, v}) \ S).card + S.card = (A \ {u, v}).card :=
    Finset.card_sdiff_add_card_eq_card hS
  have ha := h.ha; have hb := h.hb; have hc := h.hc; have hd := h.hd
  simp only [Finset.mem_sdiff (t := S), ha, hb, hc, hd, true_and] at e2
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨r1, hr1⟩ := p1
  obtain ⟨r2, hr2⟩ := p2
  obtain ⟨r3, hr3⟩ := hodd
  have key : wt m S (A \ S) = 4 ∧ wt m ((A \ {u, v}) \ S) (A \ ((A \ {u, v}) \ S)) = 4 := by
    by_cases h1 : a ∈ S <;> by_cases h2 : b ∈ S <;> by_cases h3 : c ∈ S <;>
      by_cases h4 : d ∈ S <;> simp [h1, h2, h3, h4] at e1 e2 <;> omega
  obtain ⟨s1, hs1⟩ := o1 key.1
  obtain ⟨s2, hs2⟩ := o2 key.2
  omega

/-- Cubic weights lift through a double pair. -/
private lemma DoublePair.lift (h : DoublePair A m u v a b c d) (hA : IsFour A m)
    (hq : HasCubic (A \ {u, v}) (addE a c (addE b d m))) : HasCubic A m := by
  obtain ⟨g, gs, gle, gdeg, x1, hx1, gx1⟩ := hq
  have ha := h.ha; have hb := h.hb; have hc := h.hc; have hd := h.hd
  have hab := h.hab; have hcd := h.hcd; have hac := h.hac; have had := h.had
  have hbc := h.hbc; have hbd := h.hbd; have huv := h.huv
  have hA' : ∀ x ∈ A \ {u, v}, x ∈ A ∧ x ≠ u ∧ x ≠ v := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
    exact ⟨h1, fun h' => h2 (by simp [h']), fun h' => h2 (by simp [h'])⟩
  obtain ⟨haA, hau, hav⟩ := hA' a ha
  obtain ⟨hbA, hbu, hbv⟩ := hA' b hb
  obtain ⟨hcA, hcu, hcv⟩ := hA' c hc
  obtain ⟨hdA, hdu, hdv⟩ := hA' d hd
  -- how often the two new edges are used
  obtain ⟨α, hα1, hα⟩ : ∃ α ≤ 1, g a c = min (g a c) (m a c) + α := by
    have h1 := gle a c
    have h2 : addE a c (addE b d m) a c = m a c + 1 := by simp [addE, hab, had]
    rw [h2] at h1
    exact ⟨g a c - min (g a c) (m a c), by omega, by omega⟩
  obtain ⟨β, hβ1, hβ⟩ : ∃ β ≤ 1, g b d = min (g b d) (m b d) + β := by
    have h1 := gle b d
    have h2 : addE a c (addE b d m) b d = m b d + 1 := by simp [addE, hab.symm, hbc]
    rw [h2] at h1
    exact ⟨g b d - min (g b d) (m b d), by omega, by omega⟩
  have hg : ∀ x y, g x y = min (g x y) (m x y) +
      (α * (if (x = a ∧ y = c) ∨ (x = c ∧ y = a) then 1 else 0) +
        β * (if (x = b ∧ y = d) ∨ (x = d ∧ y = b) then 1 else 0)) := by
    intro x y
    by_cases h1 : (x = a ∧ y = c) ∨ (x = c ∧ y = a)
    · have h2 : ¬ ((x = b ∧ y = d) ∨ (x = d ∧ y = b)) := by
        rintro (⟨r1, r2⟩ | ⟨r1, r2⟩) <;> rcases h1 with ⟨r3, r4⟩ | ⟨r3, r4⟩
        · exact hab (r3.symm.trans r1)
        · exact hbc (r1.symm.trans r3)
        · exact had (r3.symm.trans r1)
        · exact hcd (r3.symm.trans r1)
      simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, add_zero]
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hα
      · rw [gs, hA.symm]; exact hα
    · by_cases h2 : (x = b ∧ y = d) ∨ (x = d ∧ y = b)
      · simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, zero_add]
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hβ
        · rw [gs, hA.symm]; exact hβ
      · have h3 := gle x y
        simp only [addE, h1, h2, ↓reduceIte, add_zero] at h3 ⊢
        simp [h3]
  let t : ℕ := if α + β = 0 then 0 else 3 - (α + β)
  have ht : α + β + t = 0 ∨ α + β + t = 3 := by
    by_cases h0 : α + β = 0
    · left; simp [t, h0]
    · right; simp only [t, h0, ↓reduceIte]; omega
  have ht2 : t ≤ 2 := by
    by_cases h0 : α + β = 0
    · simp [t, h0]
    · simp only [t, h0, ↓reduceIte]; omega
  let P : V → ℕ := fun y => if y = v then t else if y = a then α else if y = b then β else 0
  let Q : V → ℕ := fun y => if y = c then α else if y = d then β else 0
  let k : V → V → ℕ := fun x y =>
    if x = u then P y else if y = u then P x
    else if x = v then Q y else if y = v then Q x else min (g x y) (m x y)
  have hPA : ∀ y ∈ A \ {u, v}, P y = (if y = a then α else 0) + (if y = b then β else 0) := by
    intro y hy
    obtain ⟨-, -, h2⟩ := hA' y hy
    by_cases h3 : y = a
    · simp [P, h3, hav, hab]
    · simp [P, h2, h3]
  have hQA : ∀ y, Q y = (if y = c then α else 0) + (if y = d then β else 0) := by
    intro y
    by_cases h3 : y = c
    · simp [Q, h3, hcd]
    · simp [Q, h3]
  have hsumP : ∑ y ∈ A \ {u, v}, P y = α + β := by
    rw [Finset.sum_congr rfl hPA, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [ha, hb, ↓reduceIte]
  have hsumQ : ∑ y ∈ A \ {u, v}, Q y = α + β := by
    rw [Finset.sum_congr rfl fun y _ => hQA y, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp only [hc, hd, ↓reduceIte]
  have hPu : P u = 0 := by simp [P, huv, hau.symm, hbu.symm]
  have hPv : P v = t := by simp [P]
  have hQv : Q v = 0 := by simp [Q, hcv.symm, hdv.symm]
  -- weighted degrees
  have hku : ∑ y ∈ A, k u y = α + β + t := by
    rw [h.sum_split]
    have : ∀ y, k u y = P y := fun y => by simp [k]
    rw [Finset.sum_congr rfl fun y _ => this y, this, this, hsumP, hPu, hPv, zero_add]
  have hkv : ∑ y ∈ A, k v y = α + β + t := by
    rw [h.sum_split]
    have h1 : ∀ y ∈ A \ {u, v}, k v y = Q y := fun y hy => by
      simp [k, huv.symm, (hA' y hy).2.1]
    have h2 : k v u = t := by simp [k, huv.symm, hPv]
    have h3 : k v v = 0 := by simp [k, huv.symm, hQv]
    rw [Finset.sum_congr rfl h1, hsumQ, h2, h3, add_zero]
  have hkx : ∀ x ∈ A \ {u, v}, ∑ y ∈ A, k x y = ∑ y ∈ A \ {u, v}, g x y := by
    intro x hx
    obtain ⟨-, hxu, hxv⟩ := hA' x hx
    have h1 : ∀ y ∈ A \ {u, v}, k x y = min (g x y) (m x y) := fun y hy => by
      obtain ⟨-, hyu, hyv⟩ := hA' y hy
      simp [k, hxu, hxv, hyu, hyv]
    have h2 : k x u = P x := by simp [k, hxu]
    have h3 : k x v = Q x := by simp [k, hxu, hxv, huv.symm]
    have h4 := addE_sum (m := fun _ _ => 0) hac x (A \ {u, v})
    have h5 := addE_sum (m := fun _ _ => 0) hbd x (A \ {u, v})
    simp only [addE, zero_add, Finset.sum_const_zero, ha, hb, hc, hd, and_true] at h4 h5
    rw [h.sum_split, Finset.sum_congr rfl h1, h2, h3, hPA x hx, hQA,
      Finset.sum_congr rfl fun y _ => hg x y, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, h4, h5]
    congr 1
    split_ifs <;> ring
  refine ⟨k, ?_, ?_, ?_, x1, (hA' x1 hx1).1, by rw [hkx x1 hx1]; exact gx1⟩
  · intro x y
    simp only [k]
    by_cases h1 : x = u <;> by_cases h2 : y = u <;> by_cases h3 : x = v <;> by_cases h4 : y = v <;>
      simp only [h1, h2, h3, h4, huv.symm, ↓reduceIte, gs x y, hA.symm x y]
  · have hP : ∀ y, P y ≤ m u y := by
      intro y
      simp only [P]
      by_cases h1 : y = v
      · have := h.mu v h.hv
        simp only [h1, hav.symm, hbv.symm, ↓reduceIte] at this ⊢
        omega
      · by_cases h2 : y = a
        · have := h.mu a haA
          simp only [h2, hav, hab, ↓reduceIte] at this ⊢
          omega
        · by_cases h3 : y = b
          · have := h.mu b hbA
            simp only [h3, hbv, hab.symm, ↓reduceIte] at this ⊢
            omega
          · simp [h1, h2, h3]
    have hQ : ∀ y, Q y ≤ m v y := by
      intro y
      simp only [Q]
      by_cases h2 : y = c
      · have := h.mv c hcA
        simp only [h2, hcu, hcd, ↓reduceIte] at this ⊢
        omega
      · by_cases h3 : y = d
        · have := h.mv d hdA
          simp only [h3, hdu, hcd.symm, ↓reduceIte] at this ⊢
          omega
        · simp [h2, h3]
    intro x y
    simp only [k]
    split_ifs with h1 h2 h3 h4
    · rw [h1]; exact hP y
    · rw [h2, hA.symm]; exact hP x
    · rw [h3]; exact hQ y
    · rw [h4, hA.symm]; exact hQ x
    · exact min_le_right _ _
  · intro x hx
    by_cases h1 : x = u
    · rw [h1, hku]; exact ht
    · by_cases h2 : x = v
      · rw [h2, hkv]; exact ht
      · have h3 : x ∈ A \ {u, v} := Finset.mem_sdiff.mpr ⟨hx, by simp [h1, h2]⟩
        rw [hkx x h3]; exact gdeg x h3

/-- A double pair whose four outer neighbours form a four-cycle gives a `K_{3,3}`. -/
private lemma DoublePair.k33 (h : DoublePair A m u v a b c d) (hA : IsFour A m)
    (h1 : 0 < m a c) (h2 : 0 < m a d) (h3 : 0 < m b c) (h4 : 0 < m b d) : HasCubic A m := by
  have hA' : ∀ x ∈ A \ {u, v}, x ∈ A ∧ x ≠ u ∧ x ≠ v := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
    exact ⟨h1, fun h' => h2 (by simp [h']), fun h' => h2 (by simp [h'])⟩
  have hab := h.hab; have hcd := h.hcd; have hac := h.hac; have had := h.had
  have hbc := h.hbc; have hbd := h.hbd; have huv := h.huv
  obtain ⟨haA, hau, hav⟩ := hA' a h.ha
  obtain ⟨hbA, hbu, hbv⟩ := hA' b h.hb
  obtain ⟨hcA, hcu, hcv⟩ := hA' c h.hc
  obtain ⟨hdA, hdu, hdv⟩ := hA' d h.hd
  let P : Finset V := {u, c, d}
  let Q : Finset V := {v, a, b}
  have hPA : P ⊆ A := by
    intro x hx; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> [exact h.hu; exact hcA; exact hdA]
  have hQA : Q ⊆ A := by
    intro x hx; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> [exact h.hv; exact haA; exact hbA]
  have hPc : P.card = 3 := by simp [P, hcu.symm, hdu.symm, hcd]
  have hQc : Q.card = 3 := by simp [Q, hav.symm, hbv.symm, hab]
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [P, Q, Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl | rfl <;> rcases hx' with r | r | r
    · exact huv r
    · exact hau r.symm
    · exact hbu r.symm
    · exact hcv r
    · exact hac r.symm
    · exact hbc r.symm
    · exact hdv r
    · exact had r.symm
    · exact hbd r.symm
  have hpos : ∀ x ∈ P, ∀ y ∈ Q, 0 < m x y := by
    have e1 := h.mu v h.hv
    have e2 := h.mu a haA
    have e3 := h.mu b hbA
    have e4 := h.mv c hcA
    have e5 := h.mv d hdA
    simp only [↓reduceIte] at e1 e2 e3 e4 e5
    intro x hx y hy
    simp only [P, Q, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · omega
    · omega
    · omega
    · rw [hA.symm]; omega
    · rw [hA.symm]; exact h1
    · rw [hA.symm]; exact h3
    · rw [hA.symm]; omega
    · rw [hA.symm]; exact h2
    · rw [hA.symm]; exact h4
  let k : V → V → ℕ := fun x y => if (x ∈ P ∧ y ∈ Q) ∨ (x ∈ Q ∧ y ∈ P) then 1 else 0
  have hkP : ∀ x ∈ P, ∑ y ∈ A, k x y = 3 := by
    intro x hx
    have hx' : x ∉ Q := Finset.disjoint_left.mp hPQ hx
    simp only [k, hx, hx', true_and, false_and, or_false]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hQA]
    simp [hQc]
  have hkQ : ∀ x ∈ Q, ∑ y ∈ A, k x y = 3 := by
    intro x hx
    have hx' : x ∉ P := Finset.disjoint_right.mp hPQ hx
    simp only [k, hx, hx', true_and, false_and, false_or]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hPA]
    simp [hPc]
  refine ⟨k, ?_, ?_, ?_, u, h.hu, hkP u (by simp [P])⟩
  · intro x y
    have : ((x ∈ P ∧ y ∈ Q) ∨ (x ∈ Q ∧ y ∈ P)) ↔ ((y ∈ P ∧ x ∈ Q) ∨ (y ∈ Q ∧ x ∈ P)) := by tauto
    simp only [k, this]
  · intro x y
    simp only [k]
    split_ifs with h5
    · rcases h5 with ⟨h6, h7⟩ | ⟨h6, h7⟩
      · exact hpos x h6 y h7
      · rw [hA.symm]; exact hpos y h7 x h6
    · exact Nat.zero_le _
  · intro x _
    by_cases h5 : x ∈ P
    · exact Or.inr (hkP x h5)
    · by_cases h6 : x ∈ Q
      · exact Or.inr (hkQ x h6)
      · left; exact Finset.sum_eq_zero fun y _ => by simp [k, h5, h6]

end doublePair

section good

variable [DecidableEq V] {m : V → V → ℕ} {A B X Z : Finset V} {v : V}

/-- The elements of `A` joined to `X`. -/
private def Nb (A : Finset V) (m : V → V → ℕ) (X : Finset V) : Finset V :=
  A.filter fun y => ∃ x ∈ X, 0 < m x y

/-- No two elements of `X` are joined. -/
private def Ind (m : V → V → ℕ) (X : Finset V) : Prop := ∀ x ∈ X, ∀ y ∈ X, m x y = 0

omit [DecidableEq V] in
private lemma mem_nb {y : V} : y ∈ Nb A m X ↔ y ∈ A ∧ ∃ x ∈ X, 0 < m x y := by
  simp [Nb]

/-- The elements of `A` other than `v` and not joined to `v`. -/
private def far (A : Finset V) (m : V → V → ℕ) (v : V) : Finset V :=
  A.filter fun y => y ≠ v ∧ m v y = 0

/-- If the elements of `A` that are not joined to `v` can be paired up, then deleting `v` and the
pairs leaves a cubic weight. -/
private lemma cubic_of_far (hA : IsFour A m) (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1) (hv : v ∈ A)
    {f : V → V} (hf : Pairs (far A m v) m f) : HasCubic A m := by
  classical
  set B := far A m v with hB
  have hmB : ∀ x, x ∈ B ↔ x ∈ A ∧ x ≠ v ∧ m v x = 0 := fun x => by simp [hB, far]
  let c : V → V → ℕ := fun x y => if x = v ∨ y = v ∨ (x ∈ B ∧ y = f x) then 0 else m x y
  have hiff : ∀ x y, (x ∈ B ∧ y = f x) ↔ (y ∈ B ∧ x = f y) := by
    intro x y
    constructor
    · rintro ⟨hx, rfl⟩; exact ⟨(hf x hx).1, (hf x hx).2.1.symm⟩
    · rintro ⟨hy, rfl⟩; exact ⟨(hf y hy).1, (hf y hy).2.1.symm⟩
  have hsum : ∀ x ∈ A, x ≠ v → ∑ y ∈ A, c x y = 3 := by
    intro x hx hxv
    have h1 := hA.deg x hx
    by_cases hxB : x ∈ B
    · obtain ⟨hfB, -, hne, hpos⟩ := hf x hxB
      have hfA := ((hmB _).mp hfB).1
      have hfv := ((hmB _).mp hfB).2.1
      have hle := hs x hx _ hfA
      have h0 : m x v = 0 := by rw [hA.symm]; exact ((hmB x).mp hxB).2.2
      have h2 : ∀ y ∈ A, c x y + (if y = f x then 1 else 0) = m x y := by
        intro y _
        by_cases hy : y = f x
        · subst hy; simp [c, hxB]; omega
        · by_cases hyv : y = v
          · subst hyv; simp [c, hy, h0]
          · simp [c, hxv, hy, hyv]
      rw [← Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq' A (f x)] at h1
      simp only [hfA, ↓reduceIte] at h1
      omega
    · have h0 : 0 < m x v := by
        rw [hA.symm]
        by_contra h
        exact hxB ((hmB x).mpr ⟨hx, hxv, by omega⟩)
      have hle := hs x hx v hv
      have h2 : ∀ y ∈ A, c x y + (if y = v then 1 else 0) = m x y := by
        intro y _
        by_cases hyv : y = v
        · subst hyv; simp [c]; omega
        · simp [c, hxv, hxB, hyv]
      rw [← Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq' A v] at h1
      simp only [hv, ↓reduceIte] at h1
      omega
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro x y
    have h := hiff x y
    simp only [c, hA.symm x y]
    congr 1
    rw [h]
    exact propext ⟨by rintro (h | h | h) <;> simp [h], by rintro (h | h | h) <;> simp [h]⟩
  · intro x y
    simp only [c]
    split_ifs
    · exact Nat.zero_le _
    · exact le_rfl
  · intro x hx
    by_cases hxv : x = v
    · left; exact Finset.sum_eq_zero fun y _ => by simp [c, hxv]
    · exact Or.inr (hsum x hx hxv)
  · have h1 := hA.deg v hv
    obtain ⟨y, hy, hy0⟩ : ∃ y ∈ A, m v y ≠ 0 := by
      by_contra hno
      push Not at hno
      rw [Finset.sum_eq_zero hno] at h1; omega
    exact ⟨y, hy, hsum y hy fun h => hy0 (by rw [h]; exact hA.loopless v)⟩

omit [DecidableEq V] in
/-- **Hall's theorem for weights.** -/
private lemma hall (hcard : X.card = Z.card)
    (hH : ∀ S ⊆ X, S.Nonempty → S.card ≤ (Nb Z m S).card) :
    ∃ g : V → V, (∀ x ∈ X, g x ∈ Z ∧ 0 < m x (g x)) ∧ (∀ x ∈ X, ∀ y ∈ X, g x = g y → x = y) ∧
      ∀ z ∈ Z, ∃ x ∈ X, g x = z := by
  classical
  have h1 : ∀ s : Finset X, s.card ≤ (s.biUnion fun x => Z.filter fun y => 0 < m x y).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hsn
    · simp
    · have h2 := hH (s.image Subtype.val) (fun x hx => by
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx; exact y.property) (hsn.image _)
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at h2
      refine h2.trans (Finset.card_le_card fun y hy => ?_)
      obtain ⟨hyZ, x, hx, hxy⟩ := mem_nb.mp hy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨x', hx', Finset.mem_filter.mpr ⟨hyZ, hxy⟩⟩
  obtain ⟨g, hgi, hg⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp h1
  refine ⟨fun x => if hx : x ∈ X then g ⟨x, hx⟩ else x, ?_, ?_, ?_⟩
  · intro x hx
    simp only [hx, ↓reduceDIte]
    exact Finset.mem_filter.mp (hg ⟨x, hx⟩)
  · intro x hx y hy hxy
    simp only [hx, hy, ↓reduceDIte] at hxy
    exact congrArg Subtype.val (hgi hxy)
  · intro z hz
    have h3 : (Finset.univ.image g) = Z := by
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp (hg x)).1
      · rw [Finset.card_image_of_injective _ hgi, Finset.card_univ, Fintype.card_coe, hcard]
    rw [← h3] at hz
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨x, x.property, by simp [x.property]⟩

/-- A matching between disjoint sets pairs up their union. -/
private lemma pairs_of_hall (hs : ∀ x y, m x y = m y x) (hd : Disjoint X Z)
    (hcard : X.card = Z.card) (hH : ∀ S ⊆ X, S.Nonempty → S.card ≤ (Nb Z m S).card) :
    ∃ f, Pairs (X ∪ Z) m f := by
  classical
  obtain ⟨g, hg, hinj, hsur⟩ := hall hcard hH
  choose! k hk hgk using hsur
  have hXZ : ∀ x ∈ X, x ∉ Z := fun x hx hz => Finset.disjoint_left.mp hd hx hz
  refine ⟨fun x => if x ∈ X then g x else k x, fun x hx => ?_⟩
  rcases Finset.mem_union.mp hx with hx | hx
  · have h1 := (hg x hx).1
    have h2 : g x ∉ X := fun h => hXZ _ h h1
    simp only [hx, h2, ↓reduceIte]
    exact ⟨Finset.mem_union_right _ h1, hinj _ (hk _ h1) _ hx (hgk _ h1),
      fun h => h2 (h.symm ▸ hx), (hg x hx).2⟩
  · have h2 : x ∉ X := fun h => hXZ _ h hx
    have h1 := hk x hx
    simp only [h1, h2, ↓reduceIte]
    refine ⟨Finset.mem_union_left _ h1, hgk x hx, fun h => h2 (h ▸ h1), ?_⟩
    have := (hg _ h1).2
    rwa [hgk x hx, hs] at this

/-- Neighbours are in `T` or use up weight leaving `T`. -/
private lemma card_nb_le (X T : Finset V) : (Nb A m X).card ≤ T.card + wt m X (A \ T) := by
  classical
  have h1 : Nb A m X ⊆ T ∪ Nb (A \ T) m X := by
    intro y hy
    obtain ⟨hyA, h⟩ := mem_nb.mp hy
    by_cases hyT : y ∈ T
    · exact Finset.mem_union_left _ hyT
    · exact Finset.mem_union_right _ (mem_nb.mpr ⟨Finset.mem_sdiff.mpr ⟨hyA, hyT⟩, h⟩)
  have h2 : (Nb (A \ T) m X).card ≤ wt m X (A \ T) := by
    unfold wt
    rw [Finset.sum_comm, Finset.card_eq_sum_ones]
    refine (Finset.sum_le_sum (g := fun y => ∑ x ∈ X, m x y) fun y hy => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    obtain ⟨-, x, hx, hxy⟩ := mem_nb.mp hy
    exact (Nat.succ_le_of_lt hxy).trans
      (Finset.single_le_sum (f := fun x => m x y) (fun _ _ => Nat.zero_le _) hx)
  exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (by omega))

end good

section tight

variable [DecidableEq V] {m : V → V → ℕ} {A S T Y K L : Finset V} {v : V}

/-- Cuts of intersections and unions. -/
private lemma cut_inter_union (hS : S ⊆ A) (hT : T ⊆ A) :
    wt m (S ∩ T) (A \ (S ∩ T)) + wt m (S ∪ T) (A \ (S ∪ T)) ≤
      wt m S (A \ S) + wt m T (A \ T) := by
  have d1 : Disjoint (S ∩ T) (S \ T) := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2; tauto
  have d2 : Disjoint (S ∩ T) (T \ S) := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2; tauto
  have d3 : Disjoint (S \ T) (T \ S) := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [Finset.mem_sdiff] at h1 h2; tauto
  have d4 : Disjoint (S \ T) (A \ (S ∪ T)) := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [Finset.mem_union, Finset.mem_sdiff] at h1 h2; tauto
  have d5 : Disjoint (T \ S) (A \ (S ∪ T)) := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [Finset.mem_union, Finset.mem_sdiff] at h1 h2; tauto
  have d6 : Disjoint (S \ T ∪ T \ S) (A \ (S ∪ T)) := Finset.disjoint_union_left.mpr ⟨d4, d5⟩
  have d7 : Disjoint (S ∩ T) (S \ T ∪ T \ S) := Finset.disjoint_union_right.mpr ⟨d1, d2⟩
  have e1 : A \ (S ∩ T) = (S \ T ∪ T \ S) ∪ (A \ (S ∪ T)) := by
    ext x; have := @hS x; have := @hT x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have e2 : A \ S = (T \ S) ∪ (A \ (S ∪ T)) := by
    ext x; have := @hS x; have := @hT x
    simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have e3 : A \ T = (S \ T) ∪ (A \ (S ∪ T)) := by
    ext x; have := @hS x; have := @hT x
    simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have e4 : S ∪ T = (S ∩ T) ∪ (S \ T ∪ T \ S) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have e5 : wt m S (A \ S) = wt m (S ∩ T) (A \ S) + wt m (S \ T) (A \ S) := by
    rw [← wt_union_left d1]; congr 1
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have e6 : wt m T (A \ T) = wt m (S ∩ T) (A \ T) + wt m (T \ S) (A \ T) := by
    rw [← wt_union_left d2]; congr 1
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have e7 : wt m (S ∪ T) (A \ (S ∪ T)) = wt m (S ∩ T) (A \ (S ∪ T)) +
      (wt m (S \ T) (A \ (S ∪ T)) + wt m (T \ S) (A \ (S ∪ T))) := by
    rw [← wt_union_left d3, ← wt_union_left d7]; congr 1
  rw [e7, e5, e6, e1, e2, e3, wt_union_right _ d6, wt_union_right _ d3, wt_union_right _ d5,
    wt_union_right _ d5, wt_union_right _ d4, wt_union_right _ d4]
  omega

private lemma cut_sdiff (hA : IsFour A m) (hS : S ⊆ A) (hT : T ⊆ A) :
    wt m (S \ T) (A \ (S \ T)) + wt m (T \ S) (A \ (T \ S)) ≤
      wt m S (A \ S) + wt m T (A \ T) := by
  have h1 := cut_inter_union (S := S) (m := m) (T := A \ T) hS Finset.sdiff_subset
  rw [cut_compl hA hT] at h1
  have e1 : S ∩ (A \ T) = S \ T := by
    ext x; have := @hS x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have e2 : S ∪ (A \ T) = A \ (T \ S) := by
    ext x; have := @hS x; have := @hT x
    simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  rwa [e1, e2, cut_compl hA (Finset.sdiff_subset.trans hT)] at h1

omit [DecidableEq V] in
private lemma card_nbrs (hA : IsFour A m) (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1) (hv : v ∈ A) :
    (Nb A m {v}).card = 4 := by
  rw [← hA.deg v hv, Nb, Finset.card_filter]
  refine Finset.sum_congr rfl fun y hy => ?_
  have := hs v hv y hy
  simp only [Finset.mem_singleton, exists_eq_left]
  split_ifs <;> omega

/-- The structure of `A` when the elements that are not joined to `v` cannot be paired up. -/
private lemma far_cases (hA : IsFour A m) (hc : Conn A m) (hodd : Odd A.card)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1)
    (h6 : ∀ S ⊆ A, 2 ≤ S.card → S.card + 2 ≤ A.card → 6 ≤ wt m S (A \ S)) (hv : v ∈ A)
    (hbad : ¬ ∃ f, Pairs (far A m v) m f) :
    (∃ X ⊆ A, X.Nonempty ∧ Ind m X ∧ (Nb A m X).card ≤ X.card + 2) ∨
    ∃ Y ⊆ A, Ind m Y ∧ v ∉ Y ∧ (∀ y ∈ A, 0 < m v y → y ∈ Y) ∧ ∃ K ⊆ A \ Y, ∃ L ⊆ A \ Y,
      K ≠ L ∧ Disjoint K L ∧ Odd K.card ∧ Odd L.card ∧ 3 ≤ K.card ∧ 3 ≤ L.card ∧
      wt m K (A \ K) = 6 ∧ wt m L (A \ L) = 6 ∧ v ∉ K ∧ v ∉ L ∧
      ∀ x ∈ A \ Y, ∀ y ∈ A \ Y, 0 < m x y → (x ∈ K ∧ y ∈ K) ∨ (x ∈ L ∧ y ∈ L) := by
  classical
  obtain ⟨U, hUB, C, hcard, hpar, hC, hdis⟩ := exists_barrier hA.symm hbad
  set B := far A m v with hB
  set N := Nb A m {v} with hN
  have hmB : ∀ x, x ∈ B ↔ x ∈ A ∧ x ≠ v ∧ m v x = 0 := fun x => by simp [hB, far]
  have hmN : ∀ x, x ∈ N ↔ x ∈ A ∧ 0 < m v x := fun x => by simp [hN, mem_nb]
  have hN4 : N.card = 4 := card_nbrs hA hs hv
  have hvv := hA.loopless v
  have hBN : Disjoint B N := Finset.disjoint_left.mpr fun x h1 h2 => by
    rw [hmB] at h1; rw [hmN] at h2; omega
  have hvBN : v ∉ B ∪ N := fun h => by
    rcases Finset.mem_union.mp h with h | h
    · exact ((hmB v).mp h).2.1 rfl
    · have := ((hmN v).mp h).2; omega
  have hAe : A = insert v (B ∪ N) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, hmB, hmN]
    constructor
    · intro hx
      by_cases h1 : x = v
      · exact Or.inl h1
      · by_cases h2 : m v x = 0
        · exact Or.inr (Or.inl ⟨hx, h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hx, by omega⟩)
    · rintro (rfl | h | h)
      · exact hv
      · exact h.1
      · exact h.1
  have hBc : B.card + 5 = A.card := by
    rw [hAe, Finset.card_insert_of_notMem hvBN, Finset.card_union_of_disjoint hBN, hN4]
  have hBe : Even B.card := by
    rw [← hBc] at hodd
    rcases Nat.even_or_odd B.card with h | h
    · exact h
    · exact absurd (h.add_odd (by decide : Odd 5)) (Nat.not_even_iff_odd.mpr hodd)
  have hCU : U.card + 2 ≤ C.card := by
    have := hpar hBe
    by_contra hlt
    have h1 : C.card = U.card + 1 := by omega
    rw [h1, Nat.even_add_one] at this
    tauto
  -- the barrier `Y` and all odd pieces `D` of `A \ Y`
  let Y := U ∪ N
  have hUA : U ⊆ A := fun x hx => ((hmB x).mp (hUB hx)).1
  have hYA : Y ⊆ A := Finset.union_subset hUA fun x hx => ((hmN x).mp hx).1
  have hUN : Disjoint U N := hBN.mono_left hUB
  have hYc : Y.card = U.card + 4 := by rw [Finset.card_union_of_disjoint hUN, hN4]
  have hvY : v ∉ Y := fun h => hvBN (Finset.union_subset_union_left hUB h)
  have hvA : v ∈ A \ Y := Finset.mem_sdiff.mpr ⟨hv, hvY⟩
  have hAY : ∀ x ∈ A \ Y, x = v ∨ x ∈ B \ U := by
    intro x hx
    obtain ⟨hxA, hxY⟩ := Finset.mem_sdiff.mp hx
    rw [hAe] at hxA
    simp only [Y, Finset.mem_union, not_or] at hxY
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff] at hxA ⊢
    tauto
  have hvC : ∀ K ∈ C, v ∉ K := fun K hK h =>
    ((hmB v).mp (Finset.mem_sdiff.mp ((hC K hK).1 h)).1).2.1 rfl
  have hvC' : ({v} : Finset V) ∉ C := fun h => hvC _ h (Finset.mem_singleton_self v)
  let D := insert {v} C
  have hDc : D.card = C.card + 1 := Finset.card_insert_of_notMem hvC'
  have hD : ∀ K ∈ D, K ⊆ A \ Y ∧ Odd K.card ∧ ∀ x ∈ K, ∀ y ∈ A \ Y, y ∉ K → m x y = 0 := by
    intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hK
    · refine ⟨Finset.singleton_subset_iff.mpr hvA, by simp, ?_⟩
      intro x hx y hy _
      rw [Finset.mem_singleton.mp hx]
      by_contra hne
      obtain ⟨hyA, hyY⟩ := Finset.mem_sdiff.mp hy
      exact hyY (Finset.mem_union_right _ ((hmN y).mpr ⟨hyA, by omega⟩))
    · obtain ⟨h1, h2, h3⟩ := hC K hK
      refine ⟨fun x hx => ?_, h2, fun x hx y hy hyK => ?_⟩
      · obtain ⟨hxB, hxU⟩ := Finset.mem_sdiff.mp (h1 hx)
        refine Finset.mem_sdiff.mpr ⟨((hmB x).mp hxB).1, fun h => ?_⟩
        rcases Finset.mem_union.mp h with h | h
        · exact hxU h
        · exact Finset.disjoint_left.mp hBN hxB h
      · rcases hAY y hy with rfl | hy
        · rw [hA.symm]; exact ((hmB x).mp (Finset.mem_sdiff.mp (h1 hx)).1).2.2
        · exact h3 x hx y hy hyK
  have hDd : ∀ K ∈ D, ∀ L ∈ D, K ≠ L → Disjoint K L := by
    intro K hK L hL hne
    rcases Finset.mem_insert.mp hK with rfl | hK <;> rcases Finset.mem_insert.mp hL with rfl | hL
    · exact absurd rfl hne
    · exact Finset.disjoint_singleton_left.mpr (hvC L hL)
    · exact Finset.disjoint_singleton_right.mpr (hvC K hK)
    · exact hdis K hK L hL hne
  have hcut : ∀ K ∈ D, wt m K (A \ K) ≤ wt m K Y := by
    intro K hK
    have := cut_piece (m := m) (A := A) hYA (hD K hK).2.2
    rw [Finset.sdiff_self] at this
    simpa [wt] using this
  have hsum : ∑ K ∈ D, wt m K Y ≤ wt m (A \ Y) Y := sum_wt_le Y (fun K hK => (hD K hK).1) hDd
  have hYdeg : wt m (A \ Y) Y + wt m Y Y = 4 * Y.card := by
    rw [← wt_deg hA hYA, wt_split Y hYA, wt_comm hA.symm (A \ Y) Y]; ring
  have hlow : ∀ K ∈ D, (if K.card = 1 then 4 else 6) ≤ wt m K (A \ K) := by
    intro K hK
    obtain ⟨h1, h2, -⟩ := hD K hK
    have hKA : K ⊆ A := h1.trans Finset.sdiff_subset
    have h3 : K.card + Y.card ≤ A.card := by
      rw [← Finset.card_sdiff_add_card_eq_card hYA]; have := Finset.card_le_card h1; omega
    split_ifs with hK1
    · exact hc K hKA (Finset.card_pos.mp (by omega)) (fun h => by rw [h] at h3; omega)
    · refine h6 K hKA ?_ (by omega)
      obtain ⟨r, hr⟩ := h2; omega
  set D3 := D.filter fun K => K.card ≠ 1 with hD3
  have hsum2 : 4 * D.card + 2 * D3.card ≤ ∑ K ∈ D, wt m K (A \ K) := by
    have h1 : ∑ K ∈ D, (if K.card = 1 then 4 else 6) = 4 * D.card + 2 * D3.card := by
      rw [hD3, Finset.card_filter, Finset.mul_sum, Finset.card_eq_sum_ones, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K _ => ?_
      by_cases h : K.card = 1 <;> simp [h]
    rw [← h1]; exact Finset.sum_le_sum hlow
  have hsum3 := Finset.sum_le_sum hcut
  by_cases hD31 : D3.card ≤ 1
  · -- at most one large piece: the single pieces form a tight set
    left
    set D1 := D.filter fun K => K.card = 1 with hD1
    have hD13 : D1.card + D3.card = D.card := by
      rw [hD1, hD3]; exact Finset.card_filter_add_card_filter_not _
    have hXc : (D1.biUnion id).card = D1.card := by
      rw [Finset.card_biUnion (t := id) fun K hK L hL h =>
        hDd K (Finset.mem_filter.mp hK).1 L (Finset.mem_filter.mp hL).1 h]
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).2
    have hXA : D1.biUnion id ⊆ A \ Y := Finset.biUnion_subset.mpr fun K hK =>
      (hD K (Finset.mem_filter.mp hK).1).1
    have hXm : ∀ x ∈ D1.biUnion id, {x} ∈ D := by
      intro x hx
      obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hK1, hK2⟩ := Finset.mem_filter.mp hK
      obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hK2
      rw [id, Finset.mem_singleton] at hxK
      rw [hxK]; exact hK1
    have hX0 : ∀ x ∈ D1.biUnion id, ∀ y ∈ A \ Y, m x y = 0 := by
      intro x hx y hy
      by_cases hxy : y = x
      · rw [hxy]; exact hA.loopless x
      · exact (hD _ (hXm x hx)).2.2 x (Finset.mem_singleton_self x) y hy (by simpa using hxy)
    refine ⟨D1.biUnion id, hXA.trans Finset.sdiff_subset, ⟨v, ?_⟩,
      fun x hx y hy => hX0 x hx y (hXA hy), ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,
        Finset.card_singleton v⟩, Finset.mem_singleton_self v⟩
    · have h1 : Nb A m (D1.biUnion id) ⊆ Y := by
        intro y hy
        obtain ⟨hyA, x, hx, hxy⟩ := mem_nb.mp hy
        by_contra hyY
        have := hX0 x hx y (Finset.mem_sdiff.mpr ⟨hyA, hyY⟩)
        omega
      have := Finset.card_le_card h1
      omega
  · -- two large pieces
    right
    have hD32 : D3.card = 2 := by omega
    obtain ⟨K, L, hKL, hDKL⟩ := Finset.card_eq_two.mp hD32
    have hK3 : K ∈ D3 := by rw [hDKL]; simp
    have hL3 : L ∈ D3 := by rw [hDKL]; simp
    obtain ⟨hKD, hK1⟩ := Finset.mem_filter.mp hK3
    obtain ⟨hLD, hL1⟩ := Finset.mem_filter.mp hL3
    have hYY : wt m Y Y = 0 := by omega
    have hall : ∑ K ∈ D, wt m K Y = 4 * Y.card := by omega
    have hcutD : ∀ K ∈ D, wt m K (A \ K) = if K.card = 1 then 4 else 6 := by
      have h1 : ∑ K ∈ D, (if K.card = 1 then 4 else 6) = ∑ K ∈ D, wt m K (A \ K) := by
        have h2 : ∑ K ∈ D, (if K.card = 1 then 4 else 6) = 4 * D.card + 2 * D3.card := by
          rw [hD3, Finset.card_filter, Finset.mul_sum, Finset.card_eq_sum_ones, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun K _ => ?_
          by_cases h : K.card = 1 <;> simp [h]
        omega
      intro K hK
      exact ((Finset.sum_eq_sum_iff_of_le hlow).mp h1 K hK).symm
    -- nothing else is left
    have hcov : A \ Y ⊆ D.biUnion id := by
      by_contra hcon
      set R := (A \ Y) \ D.biUnion id with hR
      have hRn : R.Nonempty := Finset.sdiff_nonempty.mpr hcon
      have hRA : R ⊆ A := Finset.sdiff_subset.trans Finset.sdiff_subset
      have hRv : R ≠ A := fun h => by
        have : v ∈ R := h ▸ hv
        exact (Finset.mem_sdiff.mp this).2 (Finset.mem_biUnion.mpr
          ⟨{v}, Finset.mem_insert_self _ _, Finset.mem_singleton_self v⟩)
      have h1 := hc R hRA hRn hRv
      have h2 : wt m R (A \ R) ≤ wt m R Y := by
        have := cut_piece (m := m) (A := A) (B := A) (U := Y) (K := R) hYA (fun x hx y hy hyR => by
          have hyD : y ∈ D.biUnion id := by
            by_contra h; exact hyR (Finset.mem_sdiff.mpr ⟨hy, h⟩)
          obtain ⟨M, hM, hyM⟩ := Finset.mem_biUnion.mp hyD
          rw [hA.symm]
          obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
          exact (hD M hM).2.2 y hyM x hx1 fun h => hx2 (Finset.mem_biUnion.mpr ⟨M, hM, h⟩))
        rw [Finset.sdiff_self] at this
        simpa [wt] using this
      have h3 : ∑ K ∈ D, wt m K Y = wt m (D.biUnion id) Y := by
        unfold wt
        rw [Finset.sum_biUnion (t := id) fun K hK L hL h => hDd K hK L hL h]; rfl
      have h4 : wt m (D.biUnion id) Y + wt m R Y = wt m (A \ Y) Y := by
        rw [← wt_union_left Finset.disjoint_sdiff, Finset.union_sdiff_of_subset]
        exact Finset.biUnion_subset.mpr fun K hK => (hD K hK).1
      omega
    have hthree : ∀ K ∈ D, K.card ≠ 1 → 3 ≤ K.card := by
      intro K hK h1
      obtain ⟨r, hr⟩ := (hD K hK).2.1; omega
    refine ⟨Y, hYA, ?_, hvY, ?_, K, (hD K hKD).1, L, (hD L hLD).1, hKL, hDd K hKD L hLD hKL,
      (hD K hKD).2.1, (hD L hLD).2.1, hthree K hKD hK1, hthree L hLD hL1, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      unfold wt at hYY
      exact Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hYY x hx) y hy
    · intro y hy h; exact Finset.mem_union_right _ ((hmN y).mpr ⟨hy, h⟩)
    · rw [hcutD K hKD]; simp [hK1]
    · rw [hcutD L hLD]; simp [hL1]
    · intro h
      have : K ≠ {v} := fun h' => hK1 (by rw [h']; simp)
      exact Finset.disjoint_left.mp (hDd K hKD {v} (Finset.mem_insert_self _ _) this) h
        (Finset.mem_singleton_self v)
    · intro h
      have : L ≠ {v} := fun h' => hL1 (by rw [h']; simp)
      exact Finset.disjoint_left.mp (hDd L hLD {v} (Finset.mem_insert_self _ _) this) h
        (Finset.mem_singleton_self v)
    · intro x hx y hy hxy
      obtain ⟨M, hM, hxM⟩ := Finset.mem_biUnion.mp (hcov hx)
      have hyM : y ∈ M := by
        by_contra h
        have := (hD M hM).2.2 x hxM y hy h; omega
      have hM1 : M.card ≠ 1 := by
        intro h
        obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp h
        rw [id, Finset.mem_singleton] at hxM
        rw [Finset.mem_singleton] at hyM
        rw [hxM, hyM, hA.loopless] at hxy; omega
      have hM3 : M ∈ D3 := Finset.mem_filter.mpr ⟨hM, hM1⟩
      rw [hDKL] at hM3
      rcases Finset.mem_insert.mp hM3 with rfl | h
      · exact Or.inl ⟨hxM, hyM⟩
      · rw [Finset.mem_singleton.mp h] at hxM hyM; exact Or.inr ⟨hxM, hyM⟩

end tight

section existsTight

variable [DecidableEq V] {m : V → V → ℕ} {A K L P Q : Finset V}

/-- The smaller side of a bipartite odd set with cut `6`. -/
private lemma small_side (hA : IsFour A m) (hd : Disjoint P Q) (hPQ : P ∪ Q ⊆ A) (hP : Ind m P)
    (hQ : Ind m Q) (h3 : 3 ≤ (P ∪ Q).card) (hcut : wt m (P ∪ Q) (A \ (P ∪ Q)) = 6)
    (hlt : P.card < Q.card) : P.Nonempty ∧ (Nb A m P).card ≤ P.card + 2 := by
  have hPA : P ⊆ A := Finset.subset_union_left.trans hPQ
  have hQA : Q ⊆ A := Finset.subset_union_right.trans hPQ
  have e1 := wt_deg hA hPA
  have e2 := wt_deg hA hQA
  have z1 : wt m P P = 0 := Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero (hP x hx)
  have z2 : wt m Q Q = 0 := Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero (hQ x hx)
  rw [wt_split P hPQ, wt_union_right P hd, z1] at e1
  rw [wt_split Q hPQ, wt_union_right Q hd, z2, wt_comm hA.symm Q P] at e2
  rw [wt_union_left hd] at hcut
  have h3' : 3 ≤ P.card + Q.card := h3.trans_eq (Finset.card_union_of_disjoint hd)
  have e3 : wt m P (A \ Q) = wt m P (A \ (P ∪ Q)) := by
    have : A \ Q = P ∪ (A \ (P ∪ Q)) := by
      ext x; have := @hPA x
      have : x ∈ P → x ∉ Q := fun h => Finset.disjoint_left.mp hd h
      simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    rw [this, wt_union_right P (Finset.disjoint_sdiff.mono_left Finset.subset_union_left), z1,
      zero_add]
  have e4 := card_nb_le (m := m) (A := A) P Q
  rw [e3] at e4
  exact ⟨Finset.card_pos.mp (by omega), by omega⟩

/-- A smallest odd set with cut `6` meets each large piece in at most one element. -/
private lemma inter_le_one (hA : IsFour A m) (hodd : Odd A.card)
    (h6 : ∀ S ⊆ A, 2 ≤ S.card → S.card + 2 ≤ A.card → 6 ≤ wt m S (A \ S))
    (hKA : K ⊆ A) (hKo : Odd K.card) (hK6 : wt m K (A \ K) = 6)
    (hmin : ∀ K' ⊆ A, Odd K'.card → 3 ≤ K'.card → K'.card + 2 ≤ A.card →
      wt m K' (A \ K') = 6 → K.card ≤ K'.card) {u : V} (huK : u ∈ K) (hPA : P ⊆ A) (hQA : Q ⊆ A)
    (hPQ : Disjoint P Q) (hPo : Odd P.card) (hQo : Odd Q.card) (hP3 : 3 ≤ P.card)
    (hQ3 : 3 ≤ Q.card) (hP6 : wt m P (A \ P) = 6) (hQ6 : wt m Q (A \ Q) = 6) (huP : u ∉ P)
    (huQ : u ∉ Q) (hu0 : ∀ y ∈ P, m u y = 0) : (K ∩ P).card ≤ 1 := by
  by_contra hlt
  have hcPQ : P.card + Q.card ≤ A.card := by
    rw [← Finset.card_union_of_disjoint hPQ]
    exact Finset.card_le_card (Finset.union_subset hPA hQA)
  have hcK : (K ∩ P).card + (K \ P).card = K.card := Finset.card_inter_add_card_sdiff K P
  have hcP : (P ∩ K).card + (P \ K).card = P.card := Finset.card_inter_add_card_sdiff P K
  rw [Finset.inter_comm] at hcP
  have hu1 : 1 ≤ (K \ P).card := Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr ⟨huK, huP⟩⟩
  have hIA : K ∩ P ⊆ A := Finset.inter_subset_left.trans hKA
  have hKleP : K.card ≤ P.card := hmin P hPA hPo hP3 (by omega) hP6
  have hKleQ : K.card ≤ Q.card := hmin Q hQA hQo hQ3 (by omega) hQ6
  -- a smaller odd set has cut at least `8`
  have h8 : ∀ S ⊆ A, Odd S.card → 2 ≤ S.card → S.card < K.card → 8 ≤ wt m S (A \ S) := by
    intro S hS ho h2 hlt'
    have h1 := h6 S hS h2 (by omega)
    obtain ⟨r, hr⟩ := even_cut hA hS
    by_contra hcon
    have := hmin S hS ho (by obtain ⟨t, ht⟩ := ho; omega) (by omega) (by omega)
    omega
  rcases Nat.even_or_odd (K ∩ P).card with he | ho
  · -- even intersection
    have ho1 : Odd (K \ P).card := by
      rw [← hcK] at hKo; exact (Nat.odd_add'.mp hKo).mpr he
    have ho2 : Odd (P \ K).card := by
      rw [← hcP] at hPo; exact (Nat.odd_add'.mp hPo).mpr he
    have hsub := cut_sdiff hA hKA hPA
    by_cases h1 : (K \ P).card = 1
    · -- `K \ P = {u}`
      have hKP : K \ P = {u} := by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
        have : u ∈ K \ P := Finset.mem_sdiff.mpr ⟨huK, huP⟩
        rw [hz, Finset.mem_singleton] at this
        rw [hz, this]
      have hKe : K = {u} ∪ (K ∩ P) := by
        rw [← hKP, Finset.sdiff_union_inter]
      have hdu : Disjoint {u} (K ∩ P) :=
        Finset.disjoint_singleton_left.mpr fun h => huP (Finset.mem_inter.mp h).2
      have z1 : wt m {u} (K ∩ P) = 0 := by
        unfold wt
        rw [Finset.sum_singleton]
        exact Finset.sum_eq_zero fun y hy => hu0 y (Finset.mem_inter.mp hy).2
      have z2 : wt m {u} {u} = 0 := by simp [wt, hA.loopless]
      have e1 := wt_deg hA hKA
      rw [wt_split K hKA, hK6] at e1
      have e2 : wt m K K = wt m (K ∩ P) (K ∩ P) := by
        conv_lhs => rw [hKe]
        rw [wt_union_left hdu, wt_union_right _ hdu, wt_union_right _ hdu, z1, z2,
          wt_comm hA.symm (K ∩ P) {u}, z1]
        omega
      have e3 := wt_deg hA hIA
      rw [wt_split _ hIA] at e3
      have e4 := h6 _ hIA (by omega) (by omega)
      omega
    · have h3 : 3 ≤ (K \ P).card := by obtain ⟨t, ht⟩ := ho1; omega
      have e1 := h8 (K \ P) (Finset.sdiff_subset.trans hKA) ho1 (by omega) (by omega)
      have e2 : (P \ K).card = 1 := by
        by_contra hne
        have := h6 (P \ K) (Finset.sdiff_subset.trans hPA) (by obtain ⟨t, ht⟩ := ho2; omega)
          (by omega)
        omega
      omega
  · -- odd intersection
    have e1 := h8 (K ∩ P) hIA ho (by omega) (by omega)
    have e2 := cut_inter_union (m := m) hKA hPA
    have hUA : K ∪ P ⊆ A := Finset.union_subset hKA hPA
    have hcU : (K ∪ P).card + (K ∩ P).card = K.card + P.card := Finset.card_union_add_card_inter K P
    by_cases hall : K ∪ P = A
    · have hQK : Q ⊆ K := by
        intro x hx
        have : x ∈ K ∪ P := hall ▸ hQA hx
        exact (Finset.mem_union.mp this).resolve_right fun h => Finset.disjoint_left.mp hPQ h hx
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hQK, fun h => huQ (h ▸ huK)⟩)
      omega
    · have h1 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUA, hall⟩)
      have := h6 (K ∪ P) hUA (by omega) (by
        obtain ⟨a, ha⟩ := hodd; obtain ⟨b, hb⟩ := hKo; obtain ⟨c, hc⟩ := hPo; obtain ⟨d, hd⟩ := ho
        omega)
      omega

/-- If no `far A m v` can be paired up, then there is a tight set. -/
private lemma exists_tight (hA : IsFour A m) (hc : Conn A m) (hodd : Odd A.card)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1)
    (h6 : ∀ S ⊆ A, 2 ≤ S.card → S.card + 2 ≤ A.card → 6 ≤ wt m S (A \ S))
    (hbad : ∀ v ∈ A, ¬ ∃ f, Pairs (far A m v) m f) :
    ∃ X ⊆ A, X.Nonempty ∧ Ind m X ∧ (Nb A m X).card ≤ X.card + 2 := by
  classical
  by_contra hno
  have hcase := fun v (hv : v ∈ A) =>
    (far_cases hA hc hodd hs h6 hv (hbad v hv)).resolve_left hno
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hodd.pos
  obtain ⟨Y, hYA, hYi, hvY, hYv, K₀, hK₀, L₀, hL₀, -, hd₀, hK₀o, hL₀o, hK₀3, hL₀3, hK₀6, hL₀6,
    hvK₀, hvL₀, -⟩ := hcase v hv
  have hcKL : K₀.card + L₀.card ≤ A.card := by
    rw [← Finset.card_union_of_disjoint hd₀]
    exact Finset.card_le_card
      (Finset.union_subset (hK₀.trans Finset.sdiff_subset) (hL₀.trans Finset.sdiff_subset))
  obtain ⟨K, hK, hKmin⟩ := Finset.exists_min_image
    (A.powerset.filter fun K => Odd K.card ∧ 3 ≤ K.card ∧ K.card + 2 ≤ A.card ∧
      wt m K (A \ K) = 6) Finset.card
    ⟨K₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hK₀.trans Finset.sdiff_subset), hK₀o, hK₀3,
      by omega, hK₀6⟩⟩
  obtain ⟨hKA, hKo, hK3, hK2, hK6⟩ := Finset.mem_filter.mp hK
  rw [Finset.mem_powerset] at hKA
  have hmin : ∀ K' ⊆ A, Odd K'.card → 3 ≤ K'.card → K'.card + 2 ≤ A.card →
      wt m K' (A \ K') = 6 → K.card ≤ K'.card := fun K' h1 h2 h3 h4 h5 =>
    hKmin K' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2, h3, h4, h5⟩)
  obtain ⟨u, hu⟩ : K.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨Z, hZA, hZi, huZ, hZu, P, hP, Q, hQ, -, hPQ, hPo, hQo, hP3, hQ3, hP6, hQ6, huP, huQ,
    hcov⟩ :=
    hcase u (hKA hu)
  have hPA := hP.trans Finset.sdiff_subset
  have hQA := hQ.trans Finset.sdiff_subset
  have hu0 : ∀ y ∈ A \ Z, m u y = 0 := fun y hy => by
    by_contra h
    exact (Finset.mem_sdiff.mp hy).2 (hZu y (Finset.mem_sdiff.mp hy).1 (by omega))
  have h1 := inter_le_one hA hodd h6 hKA hKo hK6 hmin hu hPA hQA hPQ hPo hQo hP3 hQ3 hP6 hQ6 huP huQ
    fun y hy => hu0 y (hP hy)
  have h2 := inter_le_one hA hodd h6 hKA hKo hK6 hmin hu hQA hPA hPQ.symm hQo hPo hQ3 hP3 hQ6 hP6
    huQ huP fun y hy => hu0 y (hQ hy)
  -- `K` is bipartite
  have hi1 : Ind m (K \ Z) := by
    intro x hx y hy
    obtain ⟨hxK, hxZ⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyK, hyZ⟩ := Finset.mem_sdiff.mp hy
    by_contra hne
    have : x = y := by
      rcases hcov x (Finset.mem_sdiff.mpr ⟨hKA hxK, hxZ⟩) y (Finset.mem_sdiff.mpr ⟨hKA hyK, hyZ⟩)
        (by omega) with h | h
      · exact Finset.card_le_one.mp h1 x (Finset.mem_inter.mpr ⟨hxK, h.1⟩) y
          (Finset.mem_inter.mpr ⟨hyK, h.2⟩)
      · exact Finset.card_le_one.mp h2 x (Finset.mem_inter.mpr ⟨hxK, h.1⟩) y
          (Finset.mem_inter.mpr ⟨hyK, h.2⟩)
    rw [this] at hne
    exact hne (hA.loopless y)
  have hi2 : Ind m (K ∩ Z) := fun x hx y hy =>
    hZi x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2
  have hdPQ : Disjoint (K \ Z) (K ∩ Z) :=
    Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
  have hKe : (K \ Z) ∪ (K ∩ Z) = K := Finset.sdiff_union_inter K Z
  have hKe' : (K ∩ Z) ∪ (K \ Z) = K := by rw [Finset.union_comm, hKe]
  rcases lt_trichotomy (K \ Z).card (K ∩ Z).card with h | h | h
  · obtain ⟨n1, n2⟩ := small_side hA hdPQ (by rw [hKe]; exact hKA) hi1 hi2 (by rw [hKe]; exact hK3)
      (by rw [hKe]; exact hK6) h
    exact hno ⟨_, Finset.sdiff_subset.trans hKA, n1, hi1, n2⟩
  · have := Finset.card_union_of_disjoint hdPQ
    rw [hKe, h] at this
    obtain ⟨r, hr⟩ := hKo; omega
  · obtain ⟨n1, n2⟩ := small_side hA hdPQ.symm (by rw [hKe']; exact hKA) hi2 hi1
      (by rw [hKe']; exact hK3) (by rw [hKe']; exact hK6) h
    exact hno ⟨_, Finset.inter_subset_left.trans hKA, n1, hi2, n2⟩

end existsTight

section splitting

variable {α : Type*} [DecidableEq α]

/-- `σ` is a fixed-point-free involution of `D`. -/
private def Invol (D : Finset α) (σ : α → α) : Prop := ∀ x ∈ D, σ x ∈ D ∧ σ (σ x) = x ∧ σ x ≠ x

/-- An even set has a fixed-point-free involution that pairs two elements in each member of a family
of sets of at least two elements that is closed under nonempty intersections. -/
private lemma exists_invol : ∀ (n : ℕ) (D : Finset α) (C : Finset (Finset α)), D.card = n → Even n →
    (∀ S ∈ C, S ⊆ D ∧ 2 ≤ S.card) →
    (∀ S ∈ C, ∀ T ∈ C, (S ∩ T).Nonempty → S ∩ T ∈ C) →
    ∃ σ, Invol D σ ∧ ∀ S ∈ C, ∃ x ∈ S, σ x ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro D C hn he hC hcl
  -- pair off `x` and `y` and use induction
  have step : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ C' ⊆ C, (∀ S ∈ C', S ⊆ D \ {x, y}) →
      (∀ S ∈ C', ∀ T ∈ C', (S ∩ T).Nonempty → S ∩ T ∈ C') → (∀ S ∈ C, S ∉ C' → x ∈ S ∧ y ∈ S) →
      ∃ σ, Invol D σ ∧ ∀ S ∈ C, ∃ x ∈ S, σ x ∈ S := by
    intro x hx y hy hxy C' hC' hsub hcl' hrest
    have hxyD : ({x, y} : Finset α) ⊆ D := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · rw [Finset.mem_singleton.mp hz]; exact hy
    have hcard : (D \ {x, y}).card + 2 = n := by
      rw [← hn, ← Finset.card_sdiff_add_card_eq_card hxyD, Finset.card_pair hxy]
    obtain ⟨σ, hσ, hσC⟩ := IH (D \ {x, y}).card (by omega) (D \ {x, y}) C' rfl
      (by rw [← hcard] at he; exact (Nat.even_add.mp he).mpr even_two)
      (fun S hS => ⟨hsub S hS, (hC S (hC' hS)).2⟩) hcl'
    have hmem : ∀ z ∈ D, z ≠ x → z ≠ y → z ∈ D \ {x, y} := fun z hz h1 h2 =>
      Finset.mem_sdiff.mpr ⟨hz, by simp [h1, h2]⟩
    have hne : ∀ z ∈ D \ {x, y}, z ≠ x ∧ z ≠ y := fun z hz => by
      have := (Finset.mem_sdiff.mp hz).2; simpa using this
    refine ⟨fun z => if z = x then y else if z = y then x else σ z, ?_, ?_⟩
    · intro z hz
      by_cases h1 : z = x
      · subst h1; simp [hy, hxy.symm]
      · by_cases h2 : z = y
        · subst h2; simp [hx, hxy, hxy.symm]
        · obtain ⟨a, b, c⟩ := hσ z (hmem z hz h1 h2)
          have h3 := hne _ a
          simp only [h1, h2, h3.1, h3.2, ↓reduceIte]
          exact ⟨(Finset.mem_sdiff.mp a).1, b, c⟩
    · intro S hS
      by_cases hSC : S ∈ C'
      · obtain ⟨z, hz, hz'⟩ := hσC S hSC
        have h3 := hne z (hsub S hSC hz)
        exact ⟨z, hz, by simpa only [h3.1, h3.2, ↓reduceIte] using hz'⟩
      · obtain ⟨h1, h2⟩ := hrest S hS hSC
        exact ⟨x, h1, by simpa using h2⟩
  by_cases hCe : C.Nonempty
  · obtain ⟨S, hS, hSmin⟩ := Finset.exists_min_image C Finset.card hCe
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (hC S hS).2
    have hkey : ∀ T ∈ C, (S ∩ T).Nonempty → S ⊆ T := by
      intro T hT h
      have h1 := hSmin _ (hcl S hS T hT h)
      have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h1
      rw [← h2]; exact Finset.inter_subset_right
    refine step x ((hC S hS).1 hx) y ((hC S hS).1 hy) hxy (C.filter fun T => ¬ S ⊆ T)
      (Finset.filter_subset _ _) ?_ ?_ ?_
    · intro T hT z hz
      obtain ⟨hT1, hT2⟩ := Finset.mem_filter.mp hT
      refine Finset.mem_sdiff.mpr ⟨(hC T hT1).1 hz, fun h => hT2 (hkey T hT1 ⟨z, ?_⟩)⟩
      refine Finset.mem_inter.mpr ⟨?_, hz⟩
      rcases Finset.mem_insert.mp h with rfl | h
      · exact hx
      · rw [Finset.mem_singleton.mp h]; exact hy
    · intro T hT T' hT' h
      obtain ⟨hT1, hT2⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨hcl T hT1 T' (Finset.mem_filter.mp hT').1 h,
        fun h' => hT2 (h'.trans Finset.inter_subset_left)⟩
    · intro T hT hT'
      have : S ⊆ T := by
        by_contra h; exact hT' (Finset.mem_filter.mpr ⟨hT, h⟩)
      exact ⟨this hx, this hy⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hCe
    subst hCe
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · refine ⟨id, fun x hx => ?_, by simp⟩
      rw [h0, Finset.card_eq_zero] at hn
      simp [hn] at hx
    · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
        (show 1 < D.card by obtain ⟨r, hr⟩ := he; omega)
      exact step x hx y hy hxy ∅ (Finset.Subset.refl _) (by simp) (by simp) (by simp)

omit [DecidableEq α] in
/-- Two fixed-point-free involutions have a common transversal. -/
private lemma exists_transversal : ∀ (n : ℕ) (D : Finset α) (σ τ : α → α), D.card = n →
    Invol D σ → Invol D τ → ∃ P ⊆ D, ∀ x ∈ D, (σ x ∈ P ↔ x ∉ P) ∧ (τ x ∈ P ↔ x ∉ P) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro D σ τ hn hσ hτ
  rcases D.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨∅, by simp, by simp⟩
  obtain ⟨hy, hyx, hne⟩ := hσ x hx
  set y := σ x with hydef
  have hxyD : ({x, y} : Finset α) ⊆ D := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · rw [Finset.mem_singleton.mp hz]; exact hy
  have hcard : (D \ {x, y}).card + 2 = n := by
    rw [← hn, ← Finset.card_sdiff_add_card_eq_card hxyD, Finset.card_pair hne.symm]
  have hmem : ∀ z, z ∈ D \ {x, y} ↔ z ∈ D ∧ z ≠ x ∧ z ≠ y := fun z => by simp
  obtain ⟨a1, a2, a3⟩ := hτ x hx
  obtain ⟨b1, b2, b3⟩ := hτ y hy
  -- join `τ x` and `τ y`
  let τ' : α → α := fun z => if z = τ x then τ y else if z = τ y then τ x else τ z
  have hσ' : Invol (D \ {x, y}) σ := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := (hmem z).mp hz
    obtain ⟨c1, c2, c3⟩ := hσ z h1
    refine ⟨(hmem _).mpr ⟨c1, fun h => h3 ?_, fun h => h2 ?_⟩, c2, c3⟩
    · rw [← c2, h]
    · rw [← c2, h, hyx]
  have hτ' : Invol (D \ {x, y}) τ' := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := (hmem z).mp hz
    obtain ⟨c1, c2, c3⟩ := hτ z h1
    have hxy' : τ x ≠ τ y := fun h => hne (by rw [← b2, ← h, a2])
    by_cases e1 : z = τ x
    · have h4 : τ y ≠ x := fun h => h3 (by rw [e1, ← h, b2])
      have e2 : τ' z = τ y := by simp [τ', e1]
      have e3 : τ' (τ y) = τ x := by simp [τ', hxy'.symm]
      rw [e2, e3, e1]
      exact ⟨(hmem _).mpr ⟨b1, h4, b3⟩, rfl, hxy'.symm⟩
    · by_cases e2 : z = τ y
      · have h4 : τ x ≠ y := fun h => h2 (by rw [e2, ← h, a2])
        have e3 : τ' z = τ x := by simp [τ', e2, hxy'.symm]
        have e4 : τ' (τ x) = τ y := by simp [τ']
        rw [e3, e4, e2]
        exact ⟨(hmem _).mpr ⟨a1, a3, h4⟩, rfl, hxy'⟩
      · have e3 : τ' z = τ z := by simp [τ', e1, e2]
        have h5 : τ z ≠ x := fun h => e1 (by rw [← c2, h])
        have h6 : τ z ≠ y := fun h => e2 (by rw [← c2, h])
        have h7 : τ z ≠ τ x := fun h => h2 (by rw [← c2, h, a2])
        have h8 : τ z ≠ τ y := fun h => h3 (by rw [← c2, h, b2])
        have e4 : τ' (τ z) = z := by simp [τ', h7, h8, c2]
        rw [e3, e4]
        exact ⟨(hmem _).mpr ⟨c1, h5, h6⟩, rfl, c3⟩
  obtain ⟨P, hP, hPs⟩ := IH _ (by omega) (D \ {x, y}) σ τ' rfl hσ' hτ'
  have hxP : x ∉ P := fun h => ((hmem x).mp (hP h)).2.1 rfl
  have hyP : y ∉ P := fun h => ((hmem y).mp (hP h)).2.2 rfl
  have hPD : P ⊆ D := hP.trans Finset.sdiff_subset
  -- the new element: `x` if `τ x` is not in `P`, else `y`
  by_cases hq : τ x = y
  · have hq' : τ y = x := by rw [← hq, a2]
    refine ⟨insert x P, Finset.insert_subset hx hPD, fun z hz => ?_⟩
    by_cases h1 : z = x
    · subst h1
      simp [← hydef, hq, hne, hyP]
    · by_cases h2 : z = y
      · subst h2
        rw [hyx, hq']; simp [hne, hyP]
      · obtain ⟨c1, c2⟩ := hPs z ((hmem z).mpr ⟨hz, h1, h2⟩)
        have e1 : z ≠ τ x := fun h => h2 (h.trans hq)
        have e2 : z ≠ τ y := fun h => h1 (h.trans hq')
        have e3 : τ' z = τ z := by simp [τ', e1, e2]
        rw [e3] at c2
        have f1 := (hmem _).mp (hσ' z ((hmem z).mpr ⟨hz, h1, h2⟩)).1
        have f2 := (hmem _).mp (hτ' z ((hmem z).mpr ⟨hz, h1, h2⟩)).1
        rw [e3] at f2
        simp only [Finset.mem_insert, h1, f1.2.1, f2.2.1, false_or]
        exact ⟨c1, c2⟩
  · have hxy' : τ x ≠ τ y := fun h => hne (by rw [← b2, ← h, a2])
    have hq' : τ y ≠ x := fun h => hq (by rw [← h, b2])
    have m1 : τ x ∈ D \ {x, y} := (hmem _).mpr ⟨a1, a3, hq⟩
    have m2 : τ y ∈ D \ {x, y} := (hmem _).mpr ⟨b1, hq', b3⟩
    have e0 : τ' (τ x) = τ y := by simp [τ']
    have hopp := (hPs _ m1).2
    rw [e0] at hopp
    by_cases ht : τ x ∈ P
    · -- add `y`
      have ht' : τ y ∉ P := fun h => (hopp.mp h) ht
      refine ⟨insert y P, Finset.insert_subset hy hPD, fun z hz => ?_⟩
      by_cases h1 : z = x
      · subst h1
        simp [← hydef, ht, hne.symm, hxP]
      · by_cases h2 : z = y
        · subst h2
          rw [hyx]; simp [hne.symm, hxP, ht', b3]
        · obtain ⟨c1, c2⟩ := hPs z ((hmem z).mpr ⟨hz, h1, h2⟩)
          have f1 := (hmem _).mp (hσ' z ((hmem z).mpr ⟨hz, h1, h2⟩)).1
          simp only [Finset.mem_insert, h2, f1.2.2, false_or]
          refine ⟨c1, ?_⟩
          by_cases e1 : z = τ x
          · rw [e1, a2]; simp [ht, hne.symm, hxP]
          · by_cases e2 : z = τ y
            · rw [e2, b2]; simp [ht']
            · have e3 : τ' z = τ z := by simp [τ', e1, e2]
              rw [e3] at c2
              have h6 : τ z ≠ y := fun h => e2 (by rw [← (hτ z hz).2.1, h])
              simp only [h6, false_or]; exact c2
    · -- add `x`
      have ht' : τ y ∈ P := hopp.mpr ht
      refine ⟨insert x P, Finset.insert_subset hx hPD, fun z hz => ?_⟩
      by_cases h1 : z = x
      · subst h1
        simp [← hydef, ht, hne, hyP, a3]
      · by_cases h2 : z = y
        · subst h2
          rw [hyx]; simp [hne, hyP, ht']
        · obtain ⟨c1, c2⟩ := hPs z ((hmem z).mpr ⟨hz, h1, h2⟩)
          have f1 := (hmem _).mp (hσ' z ((hmem z).mpr ⟨hz, h1, h2⟩)).1
          simp only [Finset.mem_insert, h1, f1.2.1, false_or]
          refine ⟨c1, ?_⟩
          by_cases e1 : z = τ x
          · rw [e1, a2]; simp [ht]
          · by_cases e2 : z = τ y
            · rw [e2, b2]; simp [ht', hne, hyP]
            · have e3 : τ' z = τ z := by simp [τ', e1, e2]
              rw [e3] at c2
              have h6 : τ z ≠ x := fun h => e1 (by rw [← (hτ z hz).2.1, h])
              simp only [h6, false_or]; exact c2

end splitting

section block

variable [DecidableEq V] {m : V → V → ℕ} {A I Y X Z : Finset V} {U P : Finset (V × V)}

/-- A smallest nonempty set `I` without inner weight that has at most `|I| + 2` neighbours, and its
set `Y` of neighbours. -/
private structure Tight (A : Finset V) (m : V → V → ℕ) (I Y : Finset V) : Prop where
  sub : I ⊆ A
  ind : Ind m I
  nb : Y = Nb A m I
  card : Y.card = I.card + 2
  two : 2 ≤ I.card
  min : ∀ X ⊆ A, X.Nonempty → Ind m X → X.card < I.card → X.card + 3 ≤ (Nb A m X).card
  inner : ∀ y ∈ Y, 2 ≤ ∑ x ∈ I, m x y

omit [DecidableEq V] in
private lemma exists_tight_block (hA : IsFour A m) (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1)
    (h : ∃ X ⊆ A, X.Nonempty ∧ Ind m X ∧ (Nb A m X).card ≤ X.card + 2) : ∃ I Y, Tight A m I Y := by
  classical
  obtain ⟨X, hX1, hX2, hX3, hX4⟩ := h
  obtain ⟨I, hI, hmin⟩ := Finset.exists_min_image
    (A.powerset.filter fun X => X.Nonempty ∧ Ind m X ∧ (Nb A m X).card ≤ X.card + 2) Finset.card
    ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hX1, hX2, hX3, hX4⟩⟩
  obtain ⟨hIA, hIn, hIi, hIc⟩ := Finset.mem_filter.mp hI
  rw [Finset.mem_powerset] at hIA
  have hm : ∀ X ⊆ A, X.Nonempty → Ind m X → X.card < I.card → X.card + 3 ≤ (Nb A m X).card := by
    intro X h1 h2 h3 h4
    by_contra hcon
    have := hmin X (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2, h3, by omega⟩)
    omega
  have h2 : 2 ≤ I.card := by
    by_contra hlt
    have h1 : I.card = 1 := by have := Finset.card_pos.mpr hIn; omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    rw [card_nbrs hA hs (hIA (Finset.mem_singleton_self v)), h1] at hIc
    omega
  have hsub : ∀ X ⊆ I, Nb A m X ⊆ Nb A m I := fun X hX y hy => by
    obtain ⟨h1, x, hx, hxy⟩ := mem_nb.mp hy
    exact mem_nb.mpr ⟨h1, x, hX hx, hxy⟩
  have herase : ∀ x ∈ I, Nb A m (I.erase x) = Nb A m I ∧ (Nb A m I).card = I.card + 2 := by
    intro x hx
    have h3 := Finset.card_erase_of_mem hx
    have h4 := hm (I.erase x) ((Finset.erase_subset _ _).trans hIA)
      (Finset.card_pos.mp (by omega)) (fun a ha b hb => hIi a (Finset.mem_of_mem_erase ha) b
        (Finset.mem_of_mem_erase hb)) (by omega)
    have h5 := hsub (I.erase x) (Finset.erase_subset _ _)
    have h6 := Finset.card_le_card h5
    exact ⟨Finset.eq_of_subset_of_card_le h5 (by omega), by omega⟩
  obtain ⟨x₀, hx₀⟩ := hIn
  refine ⟨I, Nb A m I, hIA, hIi, rfl, (herase x₀ hx₀).2, h2, hm, fun y hy => ?_⟩
  obtain ⟨-, x, hx, hxy⟩ := mem_nb.mp hy
  rw [← (herase x hx).1] at hy
  obtain ⟨-, x', hx', hxy'⟩ := mem_nb.mp hy
  rw [← Finset.add_sum_erase I _ hx]
  have := Finset.single_le_sum (f := fun z => m z y) (fun _ _ => Nat.zero_le _) hx'
  omega

omit [DecidableEq V] in
private lemma Tight.sub' (h : Tight A m I Y) : Y ⊆ A := by
  rw [h.nb]; exact Finset.filter_subset _ _

omit [DecidableEq V] in
private lemma Tight.disj (h : Tight A m I Y) : Disjoint I Y := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rw [h.nb] at hy
  obtain ⟨-, z, hz, hzx⟩ := mem_nb.mp hy
  rw [h.ind z hz x hx] at hzx; omega

omit [DecidableEq V] in
private lemma Tight.nb_sub (h : Tight A m I Y) (hX : X ⊆ I) : Nb A m X = Nb Y m X := by
  ext y
  simp only [mem_nb]
  constructor
  · rintro ⟨h1, x, hx, hxy⟩
    exact ⟨by rw [h.nb]; exact mem_nb.mpr ⟨h1, x, hX hx, hxy⟩, x, hx, hxy⟩
  · rintro ⟨h1, h2⟩; exact ⟨h.sub' h1, h2⟩

omit [DecidableEq V] in
/-- Proper nonempty subsets of `I` have at least three extra neighbours. -/
private lemma Tight.three (h : Tight A m I Y) (hX : X ⊆ I) (hn : X.Nonempty) (hne : X ≠ I) :
    X.card + 3 ≤ (Nb Y m X).card := by
  rw [← h.nb_sub hX]
  exact h.min X (hX.trans h.sub) hn (fun a ha b hb => h.ind a (hX ha) b (hX hb))
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hX, hne⟩))

omit [DecidableEq V] in
private lemma Tight.sur (h : Tight A m I Y) (hX : X ⊆ I) (hn : X.Nonempty) :
    X.card + 2 ≤ (Nb Y m X).card := by
  classical
  by_cases hne : X = I
  · subst hne
    rw [← h.nb_sub hX, ← h.nb, h.card]
  · have := h.three hX hn hne; omega

/-- The number of pairs in `P` with first entry `y`. -/
private def src (P : Finset (V × V)) (y : V) : ℕ := (P.filter fun e => e.1 = y).card

/-- The number of pairs in `P` with second entry `z`. -/
private def tgt (P : Finset (V × V)) (z : V) : ℕ := (P.filter fun e => e.2 = z).card

/-- The joined pairs from `Y` to the elements outside `I`. -/
private def Out (A : Finset V) (m : V → V → ℕ) (I Y : Finset V) : Finset (V × V) :=
  (Y ×ˢ (A \ I)).filter fun e => 0 < m e.1 e.2

private lemma mem_out {e : V × V} :
    e ∈ Out A m I Y ↔ e.1 ∈ Y ∧ (e.2 ∈ A ∧ e.2 ∉ I) ∧ 0 < m e.1 e.2 := by
  simp [Out, and_assoc]

private lemma card_src (hP : P ⊆ Out A m I Y) : P.card = ∑ y ∈ Y, src P y :=
  Finset.card_eq_sum_card_fiberwise fun _ he => (mem_out.mp (hP he)).1

private lemma src_sdiff (hU : U ⊆ P) (y : V) : src U y + src (P \ U) y = src P y := by
  unfold src
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_union, Finset.union_sdiff_of_subset hU]
  exact Finset.disjoint_filter_filter Finset.disjoint_sdiff

private lemma tgt_sdiff (hU : U ⊆ P) (y : V) : tgt U y + tgt (P \ U) y = tgt P y := by
  unfold tgt
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_union, Finset.union_sdiff_of_subset hU]
  exact Finset.disjoint_filter_filter Finset.disjoint_sdiff

private lemma src_out (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1) (hY : Y ⊆ A) {y : V} (hy : y ∈ Y) :
    src (Out A m I Y) y = ∑ z ∈ A \ I, m y z := by
  have h1 : (Out A m I Y).filter (fun e => e.1 = y) =
      ((A \ I).filter fun z => 0 < m y z).image fun z => (y, z) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, mem_out, Finset.mem_image, Finset.mem_sdiff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, rfl⟩; exact ⟨b, ⟨h2, h3⟩, rfl, rfl⟩
    · rintro ⟨z, ⟨h2, h3⟩, rfl, rfl⟩; exact ⟨⟨hy, h2, h3⟩, rfl⟩
  rw [src, h1, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
    Finset.card_filter]
  refine Finset.sum_congr rfl fun z hz => ?_
  have := hs y (hY hy) z (Finset.mem_sdiff.mp hz).1
  split_ifs <;> omega

private lemma tgt_out (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1) (hY : Y ⊆ A) {z : V} (hz : z ∈ A \ I) :
    tgt (Out A m I Y) z = ∑ y ∈ Y, m y z := by
  have h1 : (Out A m I Y).filter (fun e => e.2 = z) =
      (Y.filter fun y => 0 < m y z).image fun y => (y, z) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, mem_out, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, rfl⟩; exact ⟨a, ⟨h1, h3⟩, rfl, rfl⟩
    · rintro ⟨y, ⟨h2, h3⟩, rfl, rfl⟩; exact ⟨⟨h2, Finset.mem_sdiff.mp hz, h3⟩, rfl⟩
  rw [tgt, h1, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
    Finset.card_filter]
  refine Finset.sum_congr rfl fun y hy => ?_
  have := hs y (hY hy) z (Finset.mem_sdiff.mp hz).1
  split_ifs <;> omega

private lemma Tight.src_add (h : Tight A m I Y) (hA : IsFour A m)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1) {y : V} (hy : y ∈ Y) :
    ∑ x ∈ I, m x y + src (Out A m I Y) y = 4 := by
  rw [src_out hs h.sub' hy, ← hA.deg y (h.sub' hy), ← Finset.sum_sdiff h.sub, add_comm,
    Finset.sum_congr rfl fun x _ => hA.symm x y]

private lemma Tight.card_out (h : Tight A m I Y) (hA : IsFour A m)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1) : (Out A m I Y).card = 8 := by
  have h1 : ∑ y ∈ Y, (∑ x ∈ I, m x y + src (Out A m I Y) y) = 4 * Y.card := by
    rw [Finset.sum_congr rfl fun y hy => h.src_add hA hs hy]; simp [mul_comm]
  rw [Finset.sum_add_distrib, ← card_src (Finset.Subset.refl _), Finset.sum_comm] at h1
  have h2 : ∑ x ∈ I, ∑ y ∈ Y, m x y = 4 * I.card := by
    rw [← wt_deg hA h.sub, wt_split I h.sub']
    have : wt m I (A \ Y) = 0 := Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by
      by_contra hne
      obtain ⟨h3, h4⟩ := Finset.mem_sdiff.mp hy
      apply h4; rw [h.nb]; exact mem_nb.mpr ⟨h3, x, hx, by omega⟩
    rw [this]; rfl
  have := h.card
  omega

private lemma Tight.src_le (h : Tight A m I Y) (hA : IsFour A m)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1) {y : V} (hy : y ∈ Y) : src (Out A m I Y) y ≤ 2 := by
  have := h.src_add hA hs hy
  have := h.inner y hy
  omega

omit [DecidableEq V] in
/-- The number of elements sent to `y` by an injective map. -/
private lemma sum_match [DecidableEq V] {g : V → V} (hX : X ⊆ I)
    (hg : ∀ x ∈ X, ∀ y ∈ X, g x = g y → x = y) (y : V) :
    ∑ x ∈ I, (if x ∈ X ∧ y = g x then 1 else 0) = if ∃ x ∈ X, g x = y then 1 else 0 := by
  rw [← Finset.card_filter]
  split_ifs with h
  · obtain ⟨x, hx, rfl⟩ := h
    rw [Finset.card_eq_one]
    refine ⟨x, ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h1, h2⟩; exact (hg x hx z h1 h2).symm
    · rintro rfl; exact ⟨hX hx, hx, rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨h1, h2⟩
    exact h ⟨x, h1, h2.symm⟩

/-- Completing a choice of outer pairs inside the block. The weight `c` marks what is left out:
every element of the block loses `1` or `4`, where `y ∈ Y` also loses `t y` outer pairs. -/
private def Fill (m : V → V → ℕ) (I Y : Finset V) (t : V → ℕ) : Prop :=
  ∃ c : V → V → ℕ, (∀ x ∈ I, ∀ y ∈ Y, c x y ≤ m x y) ∧
    (∀ x ∈ I, ∑ y ∈ Y, c x y = 1 ∨ ∑ y ∈ Y, c x y = 4) ∧
    ∀ y ∈ Y, ∑ x ∈ I, c x y + t y = 1 ∨ ∑ x ∈ I, c x y + t y = 4

omit [DecidableEq V] in
/-- Completion by a matching. -/
private lemma fill_match {t : V → ℕ} (ht : ∀ y ∈ Y, t y ≤ 1)
    (hc : I.card = (Y.filter fun y => t y = 0).card)
    (hH : ∀ S ⊆ I, S.Nonempty → S.card ≤ (Nb (Y.filter fun y => t y = 0) m S).card) :
    Fill m I Y t := by
  classical
  obtain ⟨g, hg, hinj, hsur⟩ := hall hc hH
  refine ⟨fun x y => if x ∈ I ∧ y = g x then 1 else 0, ?_, ?_, ?_⟩
  · intro x hx y _
    dsimp only
    split_ifs with h
    · rw [h.2]; exact (hg x hx).2
    · exact Nat.zero_le _
  · intro x hx
    left
    have := (Finset.mem_filter.mp (hg x hx).1).1
    simp [hx, this]
  · intro y hy
    left
    rw [sum_match (Finset.Subset.refl I) hinj]
    have h1 := ht y hy
    by_cases h0 : t y = 0
    · obtain ⟨x, hx, hxy⟩ := hsur y (Finset.mem_filter.mpr ⟨hy, h0⟩)
      simp only [h0, add_zero, ite_eq_left_iff]
      exact fun h => absurd ⟨x, hx, hxy⟩ h
    · have : ¬ ∃ x ∈ I, g x = y := by
        rintro ⟨x, hx, rfl⟩
        exact h0 (Finset.mem_filter.mp (hg x hx).1).2
      simp only [this, ↓reduceIte]; omega

/-- Completion that leaves out `r` and uses a matching for the rest. -/
private lemma fill_vertex {t : V → ℕ} (hs : ∀ x ∈ I, ∀ y ∈ Y, m x y ≤ 1) {r : V} (hr : r ∈ Y)
    (htr : ∑ x ∈ I, m x r + t r = 4) (ht : ∀ y ∈ Y, y ≠ r → t y ≤ 1)
    (hc : (I.filter fun x => m x r = 0).card = (Y.filter fun y => y ≠ r ∧ t y = 0).card)
    (hH : ∀ S ⊆ I.filter fun x => m x r = 0, S.Nonempty →
      S.card ≤ (Nb (Y.filter fun y => y ≠ r ∧ t y = 0) m S).card) : Fill m I Y t := by
  obtain ⟨g, hg, hinj, hsur⟩ := hall hc hH
  set X := I.filter fun x => m x r = 0 with hX
  have hXm : ∀ x, x ∈ X ↔ x ∈ I ∧ m x r = 0 := fun x => by simp [hX]
  have hXI : X ⊆ I := Finset.filter_subset _ _
  refine ⟨fun x y => if y = r then m x r else if x ∈ X ∧ y = g x then 1 else 0, ?_, ?_, ?_⟩
  · intro x hx y _
    dsimp only
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2.2]; exact (hg x h2.1).2
    · exact Nat.zero_le _
  · intro x hx
    left
    rw [← Finset.add_sum_erase Y _ hr]
    simp only [↓reduceIte]
    by_cases h0 : m x r = 0
    · have hxX : x ∈ X := (hXm x).mpr ⟨hx, h0⟩
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp (hg x hxX).1
      rw [h0, Finset.sum_eq_single_of_mem (g x) (Finset.mem_erase.mpr ⟨h2, h1⟩)]
      · simp [h2, hxX]
      · intro y hy hne
        simp [Finset.ne_of_mem_erase hy, hne]
    · have hxX : x ∉ X := fun h => h0 ((hXm x).mp h).2
      have h1 := hs x hx r hr
      rw [Finset.sum_eq_zero fun y hy => by simp [Finset.ne_of_mem_erase hy, hxX]]
      omega
  · intro y hy
    by_cases hyr : y = r
    · right; subst hyr; simpa using htr
    · left
      simp only [hyr, ↓reduceIte]
      rw [sum_match hXI hinj]
      have h1 := ht y hy hyr
      by_cases h0 : t y = 0
      · obtain ⟨x, hx, hxy⟩ := hsur y (Finset.mem_filter.mpr ⟨hy, hyr, h0⟩)
        simp only [h0, add_zero, ite_eq_left_iff]
        exact fun h => absurd ⟨x, hx, hxy⟩ h
      · have : ¬ ∃ x ∈ X, g x = y := by
          rintro ⟨x, hx, rfl⟩
          exact h0 (Finset.mem_filter.mp (hg x hx).1).2.2
        simp only [this, ↓reduceIte]; omega

omit [DecidableEq V] in
/-- Completion that leaves out `r ∈ Y` and one of its neighbours `i ∈ I`. -/
private lemma fill_edge {t : V → ℕ} (hs : ∀ x ∈ I, ∀ y ∈ Y, m x y ≤ 1) {r i : V} (hr : r ∈ Y)
    (hi : i ∈ I) (hir : m i r = 1) (hi4 : ∑ y ∈ Y, m i y = 4)
    (htr : ∑ x ∈ I, m x r + t r = 4) (ht : ∀ y ∈ Y, y ≠ r → t y = 0)
    (hc : (I.filter fun x => m x r = 0).card = (Y.filter fun y => m i y = 0).card)
    (hH : ∀ S ⊆ I.filter fun x => m x r = 0, S.Nonempty →
      S.card ≤ (Nb (Y.filter fun y => m i y = 0) m S).card) : Fill m I Y t := by
  classical
  obtain ⟨g, hg, hinj, hsur⟩ := hall hc hH
  set X := I.filter fun x => m x r = 0 with hX
  have hXm : ∀ x, x ∈ X ↔ x ∈ I ∧ m x r = 0 := fun x => by simp [hX]
  have hXI : X ⊆ I := Finset.filter_subset _ _
  have hiX : i ∉ X := fun h => by have := ((hXm i).mp h).2; omega
  refine ⟨fun x y => if x = i then m i y else if y = r then m x r else
    if x ∈ X ∧ y = g x then 1 else 0, ?_, ?_, ?_⟩
  · intro x hx y _
    dsimp only
    split_ifs with h0 h1 h2
    · rw [h0]
    · rw [h1]
    · rw [h2.2]; exact (hg x h2.1).2
    · exact Nat.zero_le _
  · intro x hx
    by_cases hxi : x = i
    · right; subst hxi; simpa using hi4
    left
    rw [← Finset.add_sum_erase Y _ hr]
    simp only [hxi, ↓reduceIte]
    by_cases h0 : m x r = 0
    · have hxX : x ∈ X := (hXm x).mpr ⟨hx, h0⟩
      obtain ⟨h1, h3⟩ := Finset.mem_filter.mp (hg x hxX).1
      have h2 : g x ≠ r := fun h => by rw [h] at h3; omega
      rw [h0, Finset.sum_eq_single_of_mem (g x) (Finset.mem_erase.mpr ⟨h2, h1⟩)]
      · simp [h2, hxX]
      · intro y hy hne
        simp [Finset.ne_of_mem_erase hy, hne]
    · have hxX : x ∉ X := fun h => h0 ((hXm x).mp h).2
      have h1 := hs x hx r hr
      rw [Finset.sum_eq_zero fun y hy => by simp [Finset.ne_of_mem_erase hy, hxX]]
      omega
  · intro y hy
    by_cases hyr : y = r
    · right; subst hyr
      rw [← htr]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxi : x = i <;> simp [hxi]
    · left
      rw [ht y hy hyr, add_zero]
      have h1 : ∀ x ∈ I, (if x = i then m i y else if y = r then m x r else
          if x ∈ X ∧ y = g x then 1 else 0) =
          (if x = i then m i y else 0) + if x ∈ X ∧ y = g x then 1 else 0 := by
        intro x _
        by_cases hxi : x = i
        · subst hxi; simp [hiX]
        · simp [hxi, hyr]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq' I i,
        sum_match hXI hinj]
      simp only [hi, ↓reduceIte]
      have h2 := hs i hi y hy
      by_cases h0 : m i y = 0
      · obtain ⟨x, hx, hxy⟩ := hsur y (Finset.mem_filter.mpr ⟨hy, h0⟩)
        rw [h0, zero_add, ite_eq_left_iff]
        exact fun h => absurd ⟨x, hx, hxy⟩ h
      · have : ¬ ∃ x ∈ X, g x = y := by
          rintro ⟨x, hx, rfl⟩
          exact h0 (Finset.mem_filter.mp (hg x hx).1).2
        simp only [this, ↓reduceIte]; omega

end block

section complete

variable [DecidableEq V] {m : V → V → ℕ} {A I Y S W : Finset V} {U : Finset (V × V)}

omit [DecidableEq V] in
private lemma card_zero_add {t : V → ℕ} (ht : ∀ y ∈ Y, t y ≤ 1) :
    (Y.filter fun y => t y = 0).card + ∑ y ∈ Y, t y = Y.card := by
  rw [Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun y hy => ?_
  have := ht y hy
  split_ifs <;> omega

omit [DecidableEq V] in
/-- Neighbours outside `E` satisfy `p`. -/
private lemma nb_le_filter (p : V → Prop) [DecidablePred p] (E : Finset V)
    (h : ∀ y ∈ Nb Y m S, y ∉ E → p y) :
    (Nb Y m S).card ≤ (Nb (Y.filter p) m S).card + E.card := by
  classical
  refine (Finset.card_le_card (t := Nb (Y.filter p) m S ∪ E) fun y hy => ?_).trans
    (Finset.card_union_le _ _)
  by_cases hE : y ∈ E
  · exact Finset.mem_union_right _ hE
  · obtain ⟨h1, h2⟩ := mem_nb.mp hy
    exact Finset.mem_union_left _ (mem_nb.mpr ⟨Finset.mem_filter.mpr ⟨h1, h y hy hE⟩, h2⟩)

omit [DecidableEq V] in
/-- The elements of `I` that are not joined to `r`. -/
private lemma card_unjoined {r : V} (hs : ∀ x ∈ I, m x r ≤ 1) :
    (I.filter fun x => m x r = 0).card + ∑ x ∈ I, m x r = I.card :=
  card_zero_add (Y := I) (t := fun x => m x r) hs

/-- Completion when two outer pairs are left out. -/
private lemma Tight.fill_two (h : Tight A m I Y) (hA : IsFour A m)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1) (hU : U ⊆ Out A m I Y) (hc : U.card = 6) :
    Fill m I Y (src (Out A m I Y \ U)) := by
  set M := Out A m I Y \ U with hM
  have hMO : M ⊆ Out A m I Y := Finset.sdiff_subset
  have hMc : M.card = 2 := by
    rw [hM, Finset.card_sdiff_of_subset hU, h.card_out hA hs, hc]
  have hsum : ∑ y ∈ Y, src M y = 2 := by rw [← card_src hMO, hMc]
  have hsIY : ∀ x ∈ I, ∀ y ∈ Y, m x y ≤ 1 := fun x hx y hy => hs x (h.sub hx) y (h.sub' hy)
  have hcY := h.card
  by_cases h1 : ∀ y ∈ Y, src M y ≤ 1
  · have hz := card_zero_add h1
    refine fill_match h1 (by omega) fun S hS hSn => ?_
    have h2 := h.sur hS hSn
    have h3 := nb_le_filter (m := m) (Y := Y) (S := S) (fun y => src M y = 0)
      (Y.filter fun y => ¬ src M y = 0) (fun y hy hyE => by
        by_contra hne; exact hyE (Finset.mem_filter.mpr ⟨(mem_nb.mp hy).1, hne⟩))
    have h4 := Finset.card_filter_add_card_filter_not (s := Y) fun y => src M y = 0
    omega
  · push Not at h1
    obtain ⟨r, hr, hr2⟩ := h1
    have h2 := h.src_le hA hs hr
    have h3 : src M r ≤ src (Out A m I Y) r := by
      have := src_sdiff (hMO) r; omega
    have h4 := h.src_add hA hs hr
    have hrest : ∀ y ∈ Y, y ≠ r → src M y = 0 := by
      intro y hy hne
      have h5 : ∑ y ∈ Y.erase r, src M y = 0 := by
        have := Finset.add_sum_erase Y (src M) hr; omega
      exact Finset.sum_eq_zero_iff.mp h5 y (Finset.mem_erase.mpr ⟨hne, hy⟩)
    have hsr : ∀ x ∈ I, m x r ≤ 1 := fun x hx => hsIY x hx r hr
    have hun := card_unjoined hsr
    obtain ⟨i, hi, hir⟩ : ∃ i ∈ I, m i r ≠ 0 := by
      by_contra hno
      push Not at hno
      rw [Finset.sum_eq_zero hno] at h4; omega
    have hir1 : m i r = 1 := by have := hsr i hi; omega
    obtain ⟨j, hj, hji, hjr⟩ : ∃ j ∈ I, j ≠ i ∧ m j r ≠ 0 := by
      by_contra hno
      push Not at hno
      have h6 := Finset.add_sum_erase I (fun x => m x r) hi
      rw [Finset.sum_eq_zero fun x hx => hno x (Finset.mem_of_mem_erase hx)
        (Finset.ne_of_mem_erase hx)] at h6
      omega
    have hi4 : ∑ y ∈ Y, m i y = 4 := by
      rw [← hA.deg i (h.sub hi)]
      refine Finset.sum_subset h.sub' fun y hyA hyY => ?_
      by_contra hne
      apply hyY; rw [h.nb]; exact mem_nb.mpr ⟨hyA, i, hi, by omega⟩
    have hiz : (Y.filter fun y => m i y = 0).card + ∑ y ∈ Y, m i y = Y.card :=
      card_zero_add (t := fun y => m i y) (fun y hy => hsIY i hi y hy)
    refine fill_edge hsIY hr hi hir1 hi4 (by omega) hrest (by omega) fun S hS hSn => ?_
    have hSI : S ⊆ I := hS.trans (Finset.filter_subset _ _)
    have hiS : i ∉ S := fun hh => hir (Finset.mem_filter.mp (hS hh)).2
    have hjS : j ∉ S := fun hh => hjr (Finset.mem_filter.mp (hS hh)).2
    have h5 := h.three (X := insert i S) (Finset.insert_subset hi hSI)
      ⟨i, Finset.mem_insert_self _ _⟩ (fun hh => by
        have : j ∈ insert i S := hh ▸ hj
        rcases Finset.mem_insert.mp this with h' | h'
        · exact hji h'
        · exact hjS h')
    rw [Finset.card_insert_of_notMem hiS] at h5
    have h6 : (Nb Y m (insert i S)).card ≤ (Nb (Y.filter fun y => m i y = 0) m S).card +
        (Y.filter fun y => ¬ m i y = 0).card := by
      refine (Finset.card_le_card fun y hy => ?_).trans (Finset.card_union_le _ _)
      obtain ⟨hyY, x, hx, hxy⟩ := mem_nb.mp hy
      by_cases h0 : m i y = 0
      · refine Finset.mem_union_left _ (mem_nb.mpr ⟨Finset.mem_filter.mpr ⟨hyY, h0⟩, x, ?_, hxy⟩)
        rcases Finset.mem_insert.mp hx with rfl | hx
        · omega
        · exact hx
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyY, h0⟩)
    have h7 := Finset.card_filter_add_card_filter_not (s := Y) fun y => m i y = 0
    omega

/-- The outer pairs that start outside the neighbours of `W`. -/
private def crit (A : Finset V) (m : V → V → ℕ) (I Y W : Finset V) : Finset (V × V) :=
  (Out A m I Y).filter fun e => e.1 ∉ Nb Y m W

/-- By minimality, at least two outer pairs start outside the neighbours of `W`. -/
private lemma Tight.two_crit (h : Tight A m I Y) (hA : IsFour A m)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1) (hW : W ⊆ I) (hWn : W.Nonempty)
    (hWc : (Nb Y m W).card = W.card + 3) (hn : (crit A m I Y W).Nonempty) :
    2 ≤ (crit A m I Y W).card := by
  by_contra hlt
  have h1 : (crit A m I Y W).card = 1 := by have := Finset.card_pos.mpr hn; omega
  set Z := Y \ Nb Y m W with hZ
  have hNY : Nb Y m W ⊆ Y := Finset.filter_subset _ _
  have hZA : Z ⊆ A := Finset.sdiff_subset.trans h.sub'
  have hZc : Z.card + (Nb Y m W).card = Y.card := Finset.card_sdiff_add_card_eq_card hNY
  have hcY := h.card
  have hWp := Finset.card_pos.mpr hWn
  obtain ⟨e, he⟩ := hn
  obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
  have hZn : Z.Nonempty := ⟨e.1, Finset.mem_sdiff.mpr ⟨(mem_out.mp he1).1, he2⟩⟩
  have hZI : ∀ z ∈ Z, z ∉ I := fun z hz hzI =>
    Finset.disjoint_left.mp h.disj hzI (Finset.mem_sdiff.mp hz).1
  have hmem : ∀ a ∈ Z, ∀ b ∈ A, b ∉ I → 0 < m a b → (a, b) ∈ crit A m I Y W := by
    intro a ha b hb hbI hab
    obtain ⟨h2, h3⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_filter.mpr ⟨mem_out.mpr ⟨h2, ⟨hb, hbI⟩, hab⟩, h3⟩
  have hZi : Ind m Z := by
    intro a ha b hb
    by_contra hne
    have h2 := hmem a ha b (hZA hb) (hZI b hb) (by omega)
    have h3 := hmem b hb a (hZA ha) (hZI a ha) (by rw [hA.symm]; omega)
    have h4 := Finset.card_le_one.mp h1.le _ h2 _ h3
    have h5 : a = b := (Prod.mk.inj h4).1
    rw [h5] at hne; exact hne (hA.loopless b)
  have h2 := h.min Z hZA hZn hZi (by omega)
  have h3 := card_nb_le (m := m) (A := A) Z (I \ W)
  have h4 : (I \ W).card + W.card = I.card := Finset.card_sdiff_add_card_eq_card hW
  have h5 : wt m Z (A \ (I \ W)) = (crit A m I Y W).card := by
    have e1 : A \ (I \ W) = W ∪ (A \ I) := by
      ext x; have := @hW x; have := @h.sub x
      simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    have e2 : wt m Z W = 0 := Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun w hw => by
      by_contra hne
      obtain ⟨h5, h6⟩ := Finset.mem_sdiff.mp hz
      exact h6 (mem_nb.mpr ⟨h5, w, hw, by rw [hA.symm]; omega⟩)
    rw [e1, wt_union_right Z (Finset.disjoint_sdiff.mono_left hW), e2, zero_add]
    have e3 : crit A m I Y W = (Z ×ˢ (A \ I)).filter fun e => 0 < m e.1 e.2 := by
      ext ⟨a, b⟩
      simp only [crit, Finset.mem_filter, mem_out, Finset.mem_product, hZ, Finset.mem_sdiff]
      tauto
    rw [e3, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have := hs a (hZA ha) b (Finset.mem_sdiff.mp hb).1
    dsimp only
    split_ifs <;> omega
  omega

/-- Completion when five outer pairs are left out. -/
private lemma Tight.fill_five (h : Tight A m I Y) (hA : IsFour A m)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1) (hU : U ⊆ Out A m I Y) (hc : U.card = 3)
    (h1 : ∀ r ∈ Y, src (Out A m I Y \ U) r = 2 → ∀ y ∈ Y, y ≠ r → src (Out A m I Y \ U) y ≤ 1)
    (h3 : ∀ y ∈ Y, src U y ≤ 1)
    (h2 : ∀ W ⊆ I, W.Nonempty → (Nb Y m W).card = W.card + 3 → crit A m I Y W ⊆ U →
      (crit A m I Y W).Nonempty → (∀ e ∈ crit A m I Y W, src (Out A m I Y) e.1 = 1) →
      ¬ (crit A m I Y W).card + (Y.filter fun y => src (Out A m I Y) y = 2).card ≤ 3) :
    Fill m I Y (src (Out A m I Y \ U)) := by
  classical
  set O := Out A m I Y with hO
  set M := O \ U with hM
  set t := src M with ht
  have hMO : M ⊆ O := Finset.sdiff_subset
  have hMc : M.card = 5 := by
    rw [hM, Finset.card_sdiff_of_subset hU, h.card_out hA hs, hc]
  have hsum : ∑ y ∈ Y, t y = 5 := by rw [ht, ← card_src hMO, hMc]
  have hsIY : ∀ x ∈ I, ∀ y ∈ Y, m x y ≤ 1 := fun x hx y hy => hs x (h.sub hx) y (h.sub' hy)
  have hcY := h.card
  have hadd : ∀ y, src U y + t y = src O y := fun y => src_sdiff hU y
  have hdeg : ∀ y ∈ Y, ∑ x ∈ I, m x y + src O y = 4 := fun y hy => h.src_add hA hs hy
  have hle2 : ∀ y ∈ Y, src O y ≤ 2 := fun y hy => h.src_le hA hs hy
  have hnr : ∀ r ∈ Y, ∀ S ⊆ I.filter fun x => m x r = 0, S.Nonempty →
      S.card + 3 ≤ (Nb Y m S).card ∧ r ∉ Nb Y m S := by
    intro r hr S hS hSn
    constructor
    · refine h.three (hS.trans (Finset.filter_subset _ _)) hSn fun hh => ?_
      have h4 := hdeg r hr
      have h5 := hle2 r hr
      rw [Finset.sum_eq_zero fun x hx => (Finset.mem_filter.mp (hS (hh ▸ hx))).2] at h4
      omega
    · intro hh
      obtain ⟨-, x, hx, hxr⟩ := mem_nb.mp hh
      have := (Finset.mem_filter.mp (hS hx)).2; omega
  by_cases hA1 : ∃ r ∈ Y, t r = 2
  · -- both outer pairs of `r` are left out
    obtain ⟨r, hr, hr2⟩ := hA1
    have h4 := hdeg r hr
    have h5 := hle2 r hr
    have h6 := hadd r
    have ht1 := h1 r hr hr2
    have hun := card_unjoined (m := m) (r := r) fun x hx => hsIY x hx r hr
    have hz := card_zero_add (Y := Y.erase r) (t := t) fun y hy =>
      ht1 y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
    have h7 := Finset.add_sum_erase Y t hr
    have h8 := Finset.card_erase_of_mem hr
    have h9 : (Y.erase r).filter (fun y => t y = 0) = Y.filter fun y => y ≠ r ∧ t y = 0 := by
      ext y; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [h9] at hz
    have h2I := h.two
    refine fill_vertex hsIY hr (by omega) ht1 (by omega) fun S hS hSn => ?_
    obtain ⟨g1, g2⟩ := hnr r hr S hS hSn
    have g3 := nb_le_filter (m := m) (Y := Y) (S := S) (fun y => y ≠ r ∧ t y = 0)
      ((Y.erase r).filter fun y => ¬ t y = 0) (fun y hy hyE => by
        have hyr : y ≠ r := fun hh => g2 (hh ▸ hy)
        refine ⟨hyr, ?_⟩
        by_contra hne
        exact hyE (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyr, (mem_nb.mp hy).1⟩, hne⟩))
    have g4 := Finset.card_filter_add_card_filter_not (s := Y.erase r) fun y => t y = 0
    rw [h9] at g4
    omega
  · have ht1 : ∀ y ∈ Y, t y ≤ 1 := by
      intro y hy
      have h4 := hle2 y hy
      have h5 := hadd y
      by_contra hne
      exact hA1 ⟨y, hy, by omega⟩
    have hz := card_zero_add ht1
    set D := Y.filter fun y => ¬ t y = 0 with hD
    have hDc : D.card = 5 := by
      have : (Y.filter fun y => t y = 0).card + D.card = Y.card := by
        rw [hD, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
          Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun y _ => by split_ifs <;> omega
      omega
    have hDm : ∀ y, y ∈ D ↔ y ∈ Y ∧ t y ≠ 0 := fun y => by simp [hD]
    by_contra hno
    -- a set showing that `r` cannot be left out
    have hfail : ∀ r ∈ Y, t r = 1 → src O r = 1 → ∃ W ⊆ I, W.Nonempty ∧
        (Nb Y m W).card = W.card + 3 ∧ r ∉ Nb Y m W ∧ ∀ y ∈ D, y ≠ r → y ∈ Nb Y m W := by
      intro r hr hr1 hr2
      by_contra hcon
      apply hno
      have h4 := hdeg r hr
      have hun := card_unjoined (m := m) (r := r) fun x hx => hsIY x hx r hr
      have h9 : Y.filter (fun y => t y = 0) = Y.filter fun y => y ≠ r ∧ t y = 0 := by
        ext y; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨a, b⟩; exact ⟨a, fun hh => by rw [hh] at b; omega, b⟩
        · rintro ⟨a, -, b⟩; exact ⟨a, b⟩
      have hrD : r ∈ D := (hDm r).mpr ⟨hr, by omega⟩
      refine fill_vertex hsIY hr (by omega) (fun y hy _ => ht1 y hy) (by rw [← h9]; omega)
        fun S hS hSn => ?_
      obtain ⟨g1, g2⟩ := hnr r hr S hS hSn
      by_contra hlt
      apply hcon
      have g3 : ∀ E : Finset V, (∀ y ∈ Nb Y m S, y ∉ E → y ∉ D) → S.card + 3 < S.card + E.card := by
        intro E hE
        have := nb_le_filter (m := m) (Y := Y) (S := S) (fun y => y ≠ r ∧ t y = 0) E
          (fun y hy hyE => ⟨fun hh => g2 (hh ▸ hy), by
            by_contra hne; exact hE y hy hyE ((hDm y).mpr ⟨(mem_nb.mp hy).1, hne⟩)⟩)
        omega
      have g4 := Finset.card_erase_of_mem hrD
      refine ⟨S, hS.trans (Finset.filter_subset _ _), hSn, ?_, g2, ?_⟩
      · have := nb_le_filter (m := m) (Y := Y) (S := S) (fun y => y ≠ r ∧ t y = 0) (D.erase r)
          (fun y hy hyE => ⟨fun hh => g2 (hh ▸ hy), by
            by_contra hne
            exact hyE (Finset.mem_erase.mpr ⟨fun hh => g2 (hh ▸ hy),
              (hDm y).mpr ⟨(mem_nb.mp hy).1, hne⟩⟩)⟩)
        omega
      · intro y hy hyr
        by_contra hyN
        have := g3 ((D.erase r).erase y) (fun z hz hzE hzD => hzE (Finset.mem_erase.mpr
          ⟨fun hh => hyN (hh ▸ hz), Finset.mem_erase.mpr ⟨fun hh => g2 (hh ▸ hz), hzD⟩⟩))
        have g5 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyr, hy⟩)
        omega
    choose! F hFI hFn hFc hFr hFD using hfail
    -- count
    set T := Y.filter fun y => t y = 1 ∧ src O y = 1 with hT
    set U1 := Y.filter fun y => t y = 0 ∧ src O y = 1 with hU1
    set Y2 := Y.filter fun y => src O y = 2 with hY2
    have hTm : ∀ y, y ∈ T ↔ y ∈ Y ∧ t y = 1 ∧ src O y = 1 := fun y => by simp [hT]
    have hU1m : ∀ y, y ∈ U1 ↔ y ∈ Y ∧ t y = 0 ∧ src O y = 1 := fun y => by simp [hU1]
    have hc1 : T.card + Y2.card = 5 := by
      rw [← hsum, hT, hY2, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      have a1 := ht1 y hy; have a2 := hadd y; have a3 := h3 y hy; have a4 := hle2 y hy
      split_ifs <;> omega
    have hc2 : U1.card + Y2.card = 3 := by
      rw [← hc, card_src hU, hU1, hY2, Finset.card_filter, Finset.card_filter,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      have a1 := ht1 y hy; have a2 := hadd y; have a3 := h3 y hy; have a4 := hle2 y hy
      split_ifs <;> omega
    have hsrcpos : ∀ e ∈ O, e.1 ∈ Y ∧ 1 ≤ src O e.1 := fun e he =>
      ⟨(mem_out.mp he).1, Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩⟩
    have hex : ∀ r ∈ T, ∃ y ∈ U1, y ∉ Nb Y m (F r) := by
      intro r hr
      obtain ⟨b1, b2, b3⟩ := (hTm r).mp hr
      obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (O.filter fun e => e.1 = r).card by
        have : (O.filter fun e => e.1 = r).card = 1 := b3
        omega)
      obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
      have b4 := h.two_crit hA hs (hFI r b1 b2 b3) (hFn r b1 b2 b3) (hFc r b1 b2 b3)
        ⟨e, Finset.mem_filter.mpr ⟨he1, by rw [he2]; exact hFr r b1 b2 b3⟩⟩
      obtain ⟨e', he', hne⟩ := Finset.exists_mem_ne (show 1 < (crit A m I Y (F r)).card by omega) e
      obtain ⟨c1, c2⟩ := Finset.mem_filter.mp he'
      obtain ⟨c3, c4⟩ := hsrcpos e' c1
      have c5 : e'.1 ≠ r := fun hh =>
        hne (Finset.card_le_one.mp (le_of_eq b3) e' (Finset.mem_filter.mpr ⟨c1, hh⟩) e he)
      have c6 : t e'.1 = 0 := by
        by_contra hh
        exact c2 (hFD r b1 b2 b3 _ ((hDm _).mpr ⟨c3, hh⟩) c5)
      have c7 := hadd e'.1; have c8 := h3 e'.1 c3
      exact ⟨e'.1, (hU1m _).mpr ⟨c3, c6, by omega⟩, c2⟩
    choose! G hG hGN using hex
    obtain ⟨r, hr, r', hr', hne, hGG⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (show U1.card < T.card by omega) hG
    obtain ⟨b1, b2, b3⟩ := (hTm r).mp hr
    obtain ⟨b1', b2', b3'⟩ := (hTm r').mp hr'
    have hy1 := hGN r hr
    have hy2 := hGN r' hr'
    rw [← hGG] at hy2
    obtain ⟨d1, d2, d3⟩ := (hU1m _).mp (hG r hr)
    set y := G r
    have hWI : F r ∪ F r' ⊆ I := Finset.union_subset (hFI r b1 b2 b3) (hFI r' b1' b2' b3')
    have hNW : Nb Y m (F r ∪ F r') = Nb Y m (F r) ∪ Nb Y m (F r') := by
      ext z
      simp only [mem_nb, Finset.mem_union]
      constructor
      · rintro ⟨a, x, hx | hx, hxz⟩
        · exact Or.inl ⟨a, x, hx, hxz⟩
        · exact Or.inr ⟨a, x, hx, hxz⟩
      · rintro (⟨a, x, hx, hxz⟩ | ⟨a, x, hx, hxz⟩)
        · exact ⟨a, x, Or.inl hx, hxz⟩
        · exact ⟨a, x, Or.inr hx, hxz⟩
    have hyN : y ∉ Nb Y m (F r ∪ F r') := by
      rw [hNW, Finset.mem_union, not_or]; exact ⟨hy1, hy2⟩
    have hproper : ∀ W ⊆ I, y ∉ Nb Y m W → W ≠ I := by
      rintro W - hyW rfl
      have h4 := hdeg y d1
      have h5 := hle2 y d1
      apply hyW
      by_contra hh
      rw [Finset.sum_eq_zero fun x hx => by
        by_contra h0; exact hh (mem_nb.mpr ⟨d1, x, hx, by omega⟩)] at h4
      omega
    have hWn : (F r ∪ F r').Nonempty := (hFn r b1 b2 b3).mono Finset.subset_union_left
    have hlow := h.three hWI hWn (hproper _ hWI hyN)
    have hc3 := hFc r b1 b2 b3
    have hc4 := hFc r' b1' b2' b3'
    have hc5 := Finset.card_union_add_card_inter (F r) (F r')
    have hc6 := Finset.card_union_add_card_inter (Nb Y m (F r)) (Nb Y m (F r'))
    have hc7 : (F r ∩ F r').card + 3 ≤ (Nb Y m (F r) ∩ Nb Y m (F r')).card := by
      by_cases hin : (F r ∩ F r').Nonempty
      · have hII : F r ∩ F r' ⊆ I := Finset.inter_subset_left.trans (hFI r b1 b2 b3)
        have hsubN : Nb Y m (F r ∩ F r') ⊆ Nb Y m (F r) ∩ Nb Y m (F r') := by
          intro z hz
          obtain ⟨a, x, hx, hxz⟩ := mem_nb.mp hz
          obtain ⟨x1, x2⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_inter.mpr ⟨mem_nb.mpr ⟨a, x, x1, hxz⟩, mem_nb.mpr ⟨a, x, x2, hxz⟩⟩
        refine (h.three hII hin (hproper _ hII fun hh => hy1 ?_)).trans (Finset.card_le_card hsubN)
        exact (Finset.mem_inter.mp (hsubN hh)).1
      · rw [Finset.not_nonempty_iff_eq_empty] at hin
        rw [hin, Finset.card_empty, zero_add]
        have hrD : r ∈ D := (hDm r).mpr ⟨b1, by omega⟩
        have hrD' : r' ∈ D := (hDm r').mpr ⟨b1', by omega⟩
        have e1 := Finset.card_erase_of_mem hrD
        have e2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hrD'⟩)
        have e3 : (D.erase r).erase r' ⊆ Nb Y m (F r) ∩ Nb Y m (F r') := by
          intro z hz
          obtain ⟨z1, z2⟩ := Finset.mem_erase.mp hz
          obtain ⟨z3, z4⟩ := Finset.mem_erase.mp z2
          exact Finset.mem_inter.mpr ⟨hFD r b1 b2 b3 z z4 z3, hFD r' b1' b2' b3' z z4 z1⟩
        have := Finset.card_le_card e3
        omega
    rw [← hNW] at hc6
    -- the pairs outside the neighbours of the union
    have hcm : ∀ e ∈ crit A m I Y (F r ∪ F r'), e ∈ O ∧ e.1 ∈ U1 := by
      intro e he
      obtain ⟨c1, c2⟩ := Finset.mem_filter.mp he
      rw [hNW, Finset.mem_union, not_or] at c2
      obtain ⟨c3, c4⟩ := hsrcpos e c1
      have c6 : t e.1 = 0 := by
        by_contra hh
        have hD1 : e.1 ∈ D := (hDm _).mpr ⟨c3, hh⟩
        by_cases c5 : e.1 = r
        · exact c2.2 (hFD r' b1' b2' b3' _ hD1 (by rw [c5]; exact hne))
        · exact c2.1 (hFD r b1 b2 b3 _ hD1 c5)
      have c7 := hadd e.1; have c8 := h3 e.1 c3
      exact ⟨c1, (hU1m _).mpr ⟨c3, c6, by omega⟩⟩
    refine h2 _ hWI hWn (by omega) ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨c1, c2⟩ := hcm e he
      by_contra hh
      have : e ∈ M := Finset.mem_sdiff.mpr ⟨c1, hh⟩
      have h0 : 0 < t e.1 := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨this, rfl⟩⟩
      have := ((hU1m _).mp c2).2.1
      omega
    · obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (O.filter fun e => e.1 = y).card by
        have : (O.filter fun e => e.1 = y).card = 1 := d3
        omega)
      obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
      exact ⟨e, Finset.mem_filter.mpr ⟨he1, by rw [he2]; exact hyN⟩⟩
    · intro e he
      exact ((hU1m _).mp (hcm e he).2).2.2
    · have e1 : (crit A m I Y (F r ∪ F r')).card ≤ U1.card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun e he => (hcm e he).2) ?_
        intro e he e' he' hh
        obtain ⟨c1, c2⟩ := hcm e he
        obtain ⟨c1', -⟩ := hcm e' he'
        exact Finset.card_le_one.mp (le_of_eq ((hU1m _).mp c2).2.2) e
          (Finset.mem_filter.mpr ⟨c1, rfl⟩) e' (Finset.mem_filter.mpr ⟨c1', hh.symm⟩)
      omega

end complete

section split

variable [DecidableEq V] {m : V → V → ℕ} {A I Y S T W : Finset V} {P P' : Finset (V × V)}

/-- The weight leaving a set `T` outside the block. -/
private lemma Tight.cut_out (h : Tight A m I Y) (hA : IsFour A m)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1) (hT : T ⊆ A \ (I ∪ Y)) :
    wt m T (A \ T) = wt m T ((A \ (I ∪ Y)) \ T) + ∑ z ∈ T, tgt (Out A m I Y) z := by
  have hTm : ∀ z ∈ T, z ∈ A ∧ z ∉ I ∧ z ∉ Y := fun z hz => by
    have := hT hz
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at this; exact this
  have e1 : A \ T = ((A \ (I ∪ Y)) \ T) ∪ (I ∪ Y) := by
    ext x; have := hTm x; have := @h.sub x
    have : x ∈ Y → x ∈ A := fun hh => h.sub' hh
    simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have e2 : wt m T I = 0 := Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun x hx => by
    by_contra hne
    obtain ⟨h1, -, h3⟩ := hTm z hz
    apply h3; rw [h.nb]; exact mem_nb.mpr ⟨h1, x, hx, by rw [hA.symm]; omega⟩
  rw [e1, wt_union_right T (Finset.sdiff_disjoint.mono_left Finset.sdiff_subset),
    wt_union_right T h.disj, e2, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨h1, h2, -⟩ := hTm z hz
  rw [tgt_out hs h.sub' (Finset.mem_sdiff.mpr ⟨h1, h2⟩)]
  exact Finset.sum_congr rfl fun y _ => hA.symm z y

private lemma sum_tgt (P : Finset (V × V)) (T : Finset V) :
    ∑ z ∈ T, tgt P z = (P.filter fun e => e.2 ∈ T).card := by
  rw [Finset.card_eq_sum_card_fiberwise (s := P.filter fun e => e.2 ∈ T) (f := Prod.snd) (t := T)
    fun e he => (Finset.mem_filter.mp he).2]
  refine Finset.sum_congr rfl fun z hz => ?_
  unfold tgt
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, hz⟩, rfl⟩
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩

/-- The outer pairs in `P` end in `S`, the others do not, and only weight `2` joins `S` to the other
elements outside the block. -/
private def Exc (A : Finset V) (m : V → V → ℕ) (I Y : Finset V) (P : Finset (V × V))
    (S : Finset V) : Prop :=
  S ⊆ A \ (I ∪ Y) ∧ wt m S ((A \ (I ∪ Y)) \ S) = 2 ∧ (∀ e ∈ P, e.2 ∈ S) ∧
    ∀ e ∈ Out A m I Y \ P, e.2 ∉ S

private lemma Tight.not_exc (h : Tight A m I Y) (hA : IsFour A m)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1)
    (h6 : ∀ S ⊆ A, 2 ≤ S.card → S.card + 2 ≤ A.card → 6 ≤ wt m S (A \ S))
    (h1 : ∀ z ∈ A \ (I ∪ Y), tgt (Out A m I Y) z ≤ 1)
    (h0 : ∀ e ∈ Out A m I Y, e.2 ∈ A \ (I ∪ Y))
    (hP : P ⊆ Out A m I Y) (hP' : P' ⊆ Out A m I Y) (hc : (P ∩ P').card = 3)
    (hc' : (P ∪ P').card = 5) (hS : Exc A m I Y P S) (hT : Exc A m I Y P' T) : False := by
  set O := Out A m I Y with hO
  set B := A \ (I ∪ Y) with hB
  obtain ⟨s1, s2, s3, s4⟩ := hS
  obtain ⟨t1, t2, t3, t4⟩ := hT
  rw [← hB] at s1 s2 t1 t2
  have hBA : B ⊆ A := Finset.sdiff_subset
  have hO8 := h.card_out hA hs
  rw [← hO] at hO8
  -- pairs ending in the intersection, and outside the union
  have e1 : (O.filter fun e => e.2 ∈ S ∩ T) = P ∩ P' := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨a, b, c⟩
      constructor
      · by_contra hh; exact s4 e (Finset.mem_sdiff.mpr ⟨a, hh⟩) b
      · by_contra hh; exact t4 e (Finset.mem_sdiff.mpr ⟨a, hh⟩) c
    · rintro ⟨a, b⟩; exact ⟨hP a, s3 e a, t3 e b⟩
  have e2 : (O.filter fun e => e.2 ∈ B \ (S ∪ T)) = O \ (P ∪ P') := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨a, -, b, c⟩; exact ⟨a, fun hh => b (s3 e hh), fun hh => c (t3 e hh)⟩
    · rintro ⟨a, b, c⟩
      exact ⟨a, h0 e a, s4 e (Finset.mem_sdiff.mpr ⟨a, b⟩), t4 e (Finset.mem_sdiff.mpr ⟨a, c⟩)⟩
  have e3 : (O \ (P ∪ P')).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hP hP')]; omega
  have hI := h.two
  -- a set receiving three pairs is large
  have hbig : ∀ N ⊆ B, (O.filter fun e => e.2 ∈ N).card = 3 → 6 ≤ wt m N (B \ N) + 3 := by
    intro N hN h3
    have h4 := sum_tgt O N
    have h5 : ∑ z ∈ N, tgt O z ≤ N.card := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun z hz => h1 z (hN hz)
    have h7 : N.card + I.card ≤ A.card := by
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_card (Finset.union_subset (hN.trans hBA) h.sub)
      · rw [Finset.disjoint_left]; intro x hx hxI
        exact (Finset.mem_sdiff.mp (hN hx)).2 (Finset.mem_union_left _ hxI)
    have h8 := h6 N (hN.trans hBA) (by omega) (by omega)
    rw [h.cut_out hA hs hN, ← hB, ← hO] at h8
    omega
  have f1 := hbig (S ∩ T) (Finset.inter_subset_left.trans s1) (by rw [e1]; exact hc)
  have f2 := hbig (B \ (S ∪ T)) Finset.sdiff_subset (by rw [e2]; exact e3)
  have f3 := cut_inter_union (m := m) s1 t1
  have hST : S ∪ T ⊆ B := Finset.union_subset s1 t1
  rw [Finset.sdiff_sdiff_eq_self hST, wt_comm hA.symm] at f2
  omega

private lemma nb_union : Nb Y m (S ∪ T) = Nb Y m S ∪ Nb Y m T := by
  ext z
  simp only [mem_nb, Finset.mem_union]
  constructor
  · rintro ⟨a, x, hx | hx, hxz⟩
    · exact Or.inl ⟨a, x, hx, hxz⟩
    · exact Or.inr ⟨a, x, hx, hxz⟩
  · rintro (⟨a, x, hx, hxz⟩ | ⟨a, x, hx, hxz⟩)
    · exact ⟨a, x, Or.inl hx, hxz⟩
    · exact ⟨a, x, Or.inr hx, hxz⟩

/-- The sets `W` whose outer pairs must not all go to the same new element. -/
private def Crit (A : Finset V) (m : V → V → ℕ) (I Y W : Finset V) : Prop :=
  W ⊆ I ∧ W.Nonempty ∧ (Nb Y m W).card = W.card + 3 ∧ (crit A m I Y W).Nonempty ∧
    (∀ e ∈ crit A m I Y W, src (Out A m I Y) e.1 = 1) ∧
    (crit A m I Y W).card + (Y.filter fun y => src (Out A m I Y) y = 2).card ≤ 3

private lemma Tight.crit_union (h : Tight A m I Y) (hA : IsFour A m)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1) (hS : Crit A m I Y S) (hT : Crit A m I Y T)
    (hn : (crit A m I Y S ∩ crit A m I Y T).Nonempty) :
    Crit A m I Y (S ∪ T) ∧ crit A m I Y (S ∪ T) = crit A m I Y S ∩ crit A m I Y T := by
  classical
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hS
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hT
  have he : crit A m I Y (S ∪ T) = crit A m I Y S ∩ crit A m I Y T := by
    ext e
    simp only [crit, nb_union, Finset.mem_filter, Finset.mem_inter, Finset.mem_union]
    tauto
  refine ⟨⟨Finset.union_subset s1 t1, s2.mono Finset.subset_union_left, ?_, by rw [he]; exact hn,
    fun e hh => s5 e (Finset.mem_inter.mp (he ▸ hh)).1, ?_⟩, he⟩
  · -- the number of neighbours
    obtain ⟨e, hee⟩ := hn
    have heU : e ∈ crit A m I Y (S ∪ T) := by rw [he]; exact hee
    obtain ⟨e1, e2⟩ := Finset.mem_filter.mp heU
    have heY := (mem_out.mp e1).1
    have hproper : ∀ W ⊆ I, e.1 ∉ Nb Y m W → W ≠ I := by
      rintro W - hyW rfl
      have h4 := h.inner e.1 heY
      apply hyW
      by_contra hh
      rw [Finset.sum_eq_zero fun x hx => by
        by_contra h0; exact hh (mem_nb.mpr ⟨heY, x, hx, by omega⟩)] at h4
      omega
    have hSTI : S ∪ T ⊆ I := Finset.union_subset s1 t1
    have hlow := h.three hSTI (s2.mono Finset.subset_union_left) (hproper _ hSTI e2)
    have c1 := Finset.card_union_add_card_inter S T
    have c2 := Finset.card_union_add_card_inter (Nb Y m S) (Nb Y m T)
    rw [← nb_union] at c2
    have c3 : (S ∩ T).card + 3 ≤ (Nb Y m S ∩ Nb Y m T).card := by
      by_cases hin : (S ∩ T).Nonempty
      · have hII : S ∩ T ⊆ I := Finset.inter_subset_left.trans s1
        have hsubN : Nb Y m (S ∩ T) ⊆ Nb Y m S ∩ Nb Y m T := by
          intro z hz
          obtain ⟨a, x, hx, hxz⟩ := mem_nb.mp hz
          obtain ⟨x1, x2⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_inter.mpr ⟨mem_nb.mpr ⟨a, x, x1, hxz⟩, mem_nb.mpr ⟨a, x, x2, hxz⟩⟩
        refine (h.three hII hin (hproper _ hII fun hh => e2 ?_)).trans (Finset.card_le_card hsubN)
        rw [nb_union]
        exact Finset.mem_union_left _ (Finset.mem_inter.mp (hsubN hh)).1
      · rw [Finset.not_nonempty_iff_eq_empty] at hin
        rw [hin, Finset.card_empty, zero_add]
        set Y1 := Y.filter fun y => src (Out A m I Y) y = 1 with hY1
        set Y2 := Y.filter fun y => src (Out A m I Y) y = 2 with hY2
        have d1 : Y1.card + 2 * Y2.card = 8 := by
          rw [← h.card_out hA hs, card_src (Finset.Subset.refl _), hY1, hY2, Finset.card_filter,
            Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y hy => ?_
          have := h.src_le hA hs hy
          split_ifs <;> omega
        have d2 : Y1 ⊆ (Nb Y m S ∩ Nb Y m T) ∪
            (crit A m I Y S ∪ crit A m I Y T).image Prod.fst := by
          intro y hy
          obtain ⟨y1, y2⟩ := Finset.mem_filter.mp hy
          obtain ⟨f, hf⟩ := Finset.card_pos.mp
            (show 0 < ((Out A m I Y).filter fun e => e.1 = y).card by
              have : ((Out A m I Y).filter fun e => e.1 = y).card = 1 := y2
              omega)
          obtain ⟨f1, f2⟩ := Finset.mem_filter.mp hf
          by_cases g1 : y ∈ Nb Y m S
          · by_cases g2 : y ∈ Nb Y m T
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨g1, g2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨f1, by rw [f2]; exact g2⟩), f2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨f1, by rw [f2]; exact g1⟩), f2⟩)
        have d3 := (Finset.card_le_card d2).trans (Finset.card_union_le _ _)
        have d4 := Finset.card_image_le (s := crit A m I Y S ∪ crit A m I Y T) (f := Prod.fst)
        have d5 := Finset.card_union_add_card_inter (crit A m I Y S) (crit A m I Y T)
        have d6 := Finset.card_pos.mpr (⟨e, hee⟩ : (crit A m I Y S ∩ crit A m I Y T).Nonempty)
        omega
    omega
  · rw [he]
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := crit A m I Y S)
      (s₂ := crit A m I Y T))
    omega

/-- A balanced choice `P` of outer pairs. -/
private structure Split (A : Finset V) (m : V → V → ℕ) (I Y : Finset V) (P : Finset (V × V)) :
    Prop where
  sub : P ⊆ Out A m I Y
  card : P.card = 4
  src : ∀ y ∈ Y, src P y ≤ 1 ∧ src (Out A m I Y \ P) y ≤ 1
  tgt : ∀ z ∈ A \ (I ∪ Y), 2 ≤ tgt (Out A m I Y) z → 1 ≤ tgt P z ∧ 1 ≤ tgt (Out A m I Y \ P) z
  inner : ∀ a ∈ Y, ∀ b ∈ Y, 0 < m a b → ((b, a) ∈ P ↔ (a, b) ∉ P)
  crit : ∀ W, Crit A m I Y W → ¬ crit A m I Y W ⊆ P ∧ ¬ crit A m I Y W ⊆ Out A m I Y \ P
  exc : wt m Y Y = 0 → ∀ S, ¬ Exc A m I Y P S

private lemma Tight.exists_split (h : Tight A m I Y) (hA : IsFour A m)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1)
    (h6 : ∀ S ⊆ A, 2 ≤ S.card → S.card + 2 ≤ A.card → 6 ≤ wt m S (A \ S)) :
    ∃ P, Split A m I Y P := by
  classical
  set O := Out A m I Y with hO
  have hO8 : O.card = 8 := h.card_out hA hs
  let C₁ : Finset (Finset (V × V)) :=
    (Y.filter fun y => src O y = 2).image (fun y => O.filter fun e => e.1 = y) ∪
      (I.powerset.filter fun W => Crit A m I Y W).image (crit A m I Y)
  let C₂ : Finset (Finset (V × V)) :=
    ((A \ (I ∪ Y)).filter fun z => 2 ≤ tgt O z).image (fun z => O.filter fun e => e.2 = z) ∪
      (O.filter fun e => e.2 ∈ Y).image fun e => {e, (e.2, e.1)}
  have hC₁ : ∀ S, S ∈ C₁ ↔ (∃ y ∈ Y, src O y = 2 ∧ (O.filter fun e => e.1 = y) = S) ∨
      ∃ W, Crit A m I Y W ∧ crit A m I Y W = S := by
    intro S
    simp only [C₁, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro (⟨y, ⟨a, b⟩, c⟩ | ⟨W, ⟨-, b⟩, c⟩)
      · exact Or.inl ⟨y, a, b, c⟩
      · exact Or.inr ⟨W, b, c⟩
    · rintro (⟨y, a, b, c⟩ | ⟨W, b, c⟩)
      · exact Or.inl ⟨y, ⟨a, b⟩, c⟩
      · exact Or.inr ⟨W, ⟨b.1, b⟩, c⟩
  have hC₂ : ∀ S, S ∈ C₂ ↔
      (∃ z ∈ A \ (I ∪ Y), 2 ≤ tgt O z ∧ (O.filter fun e => e.2 = z) = S) ∨
      ∃ e ∈ O, e.2 ∈ Y ∧ {e, (e.2, e.1)} = S := by
    intro S
    simp only [C₂, Finset.mem_union, Finset.mem_image, Finset.mem_filter, and_assoc]
  have hrev : ∀ e ∈ O, e.2 ∈ Y → (e.2, e.1) ∈ O ∧ (e.2, e.1) ≠ e := by
    intro e he heY
    obtain ⟨a, -, c⟩ := mem_out.mp he
    refine ⟨mem_out.mpr ⟨heY, ⟨h.sub' a, fun hh => Finset.disjoint_left.mp h.disj hh a⟩, ?_⟩, ?_⟩
    · rw [hA.symm]; exact c
    · intro hh
      have h1 : e.2 = e.1 := congrArg Prod.fst hh
      rw [h1, hA.loopless] at c; omega
  obtain ⟨σ, hσ, hσC⟩ := exists_invol 8 O C₁ hO8 (by decide) (by
    intro S hS
    rcases (hC₁ S).mp hS with ⟨y, -, b, rfl⟩ | ⟨W, b, rfl⟩
    · exact ⟨Finset.filter_subset _ _, le_of_eq b.symm⟩
    · exact ⟨Finset.filter_subset _ _, h.two_crit hA hs b.1 b.2.1 b.2.2.1 b.2.2.2.1⟩) (by
    intro S hS T hT hn
    rcases (hC₁ S).mp hS with ⟨y, y1, y2, rfl⟩ | ⟨W, hW, rfl⟩ <;>
      rcases (hC₁ T).mp hT with ⟨y', y1', y2', rfl⟩ | ⟨W', hW', rfl⟩
    · obtain ⟨e, he⟩ := hn
      obtain ⟨e1, e2⟩ := Finset.mem_inter.mp he
      have : y = y' := by rw [← (Finset.mem_filter.mp e1).2, (Finset.mem_filter.mp e2).2]
      subst this
      rw [Finset.inter_self]; exact hS
    · exfalso
      obtain ⟨e, he⟩ := hn
      obtain ⟨e1, e2⟩ := Finset.mem_inter.mp he
      have h1 := hW'.2.2.2.2.1 e e2
      rw [(Finset.mem_filter.mp e1).2, ← hO] at h1; omega
    · exfalso
      obtain ⟨e, he⟩ := hn
      obtain ⟨e1, e2⟩ := Finset.mem_inter.mp he
      have h1 := hW.2.2.2.2.1 e e1
      rw [(Finset.mem_filter.mp e2).2, ← hO] at h1; omega
    · obtain ⟨a, b⟩ := h.crit_union hA hs hW hW' hn
      exact (hC₁ _).mpr (Or.inr ⟨_, a, b⟩))
  obtain ⟨τ, hτ, hτC⟩ := exists_invol 8 O C₂ hO8 (by decide) (by
    intro S hS
    rcases (hC₂ S).mp hS with ⟨z, -, b, rfl⟩ | ⟨e, e1, e2, rfl⟩
    · exact ⟨Finset.filter_subset _ _, b⟩
    · obtain ⟨a, b⟩ := hrev e e1 e2
      refine ⟨fun f hf => ?_, le_of_eq (Finset.card_pair b.symm).symm⟩
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact e1
      · rw [Finset.mem_singleton.mp hf]; exact a) (by
    intro S hS T hT hn
    rcases (hC₂ S).mp hS with ⟨z, z1, z2, rfl⟩ | ⟨e, e1, e2, rfl⟩ <;>
      rcases (hC₂ T).mp hT with ⟨z', z1', z2', rfl⟩ | ⟨e', e1', e2', rfl⟩
    · obtain ⟨f, hf⟩ := hn
      obtain ⟨f1, f2⟩ := Finset.mem_inter.mp hf
      have : z = z' := by rw [← (Finset.mem_filter.mp f1).2, (Finset.mem_filter.mp f2).2]
      subst this
      rw [Finset.inter_self]; exact hS
    · exfalso
      obtain ⟨f, hf⟩ := hn
      obtain ⟨f1, f2⟩ := Finset.mem_inter.mp hf
      have g1 := (Finset.mem_filter.mp f1).2
      have g2 : f.2 ∈ Y := by
        rcases Finset.mem_insert.mp f2 with rfl | f2
        · exact e2'
        · rw [Finset.mem_singleton.mp f2]; exact (mem_out.mp e1').1
      rw [g1] at g2
      exact (Finset.mem_sdiff.mp z1).2 (Finset.mem_union_right _ g2)
    · exfalso
      obtain ⟨f, hf⟩ := hn
      obtain ⟨f2, f1⟩ := Finset.mem_inter.mp hf
      have g1 := (Finset.mem_filter.mp f1).2
      have g2 : f.2 ∈ Y := by
        rcases Finset.mem_insert.mp f2 with rfl | f2
        · exact e2
        · rw [Finset.mem_singleton.mp f2]; exact (mem_out.mp e1).1
      rw [g1] at g2
      exact (Finset.mem_sdiff.mp z1').2 (Finset.mem_union_right _ g2)
    · obtain ⟨f, hf⟩ := hn
      obtain ⟨f1, f2⟩ := Finset.mem_inter.mp hf
      have g : ∀ e : V × V, f ∈ ({e, (e.2, e.1)} : Finset (V × V)) →
          ({e, (e.2, e.1)} : Finset (V × V)) = {f, (f.2, f.1)} := by
        intro e hfe
        rcases Finset.mem_insert.mp hfe with rfl | hfe
        · rfl
        · rw [Finset.mem_singleton.mp hfe]; exact Finset.pair_comm _ _
      rw [g e f1, g e' f2, Finset.inter_self, ← g e f1]; exact hS)
  -- what a transversal of `σ` gives
  have key : ∀ P ⊆ O, (∀ x ∈ O, σ x ∈ P ↔ x ∉ P) → P.card = 4 ∧
      (∀ y ∈ Y, src P y ≤ 1 ∧ src (O \ P) y ≤ 1) ∧
      ∀ W, Crit A m I Y W → ¬ crit A m I Y W ⊆ P ∧ ¬ crit A m I Y W ⊆ O \ P := by
    intro P hP hPσ
    have htwo : ∀ S ∈ C₁, S ⊆ O → (∃ u ∈ S, u ∈ P) ∧ ∃ v ∈ S, v ∉ P := by
      intro S hS hSO
      obtain ⟨x, hx, hx'⟩ := hσC S hS
      have := hPσ x (hSO hx)
      by_cases hxP : x ∈ P
      · exact ⟨⟨x, hx, hxP⟩, σ x, hx', fun hh => this.mp hh hxP⟩
      · exact ⟨⟨σ x, hx', this.mpr hxP⟩, x, hx, hxP⟩
    refine ⟨?_, ?_, ?_⟩
    · have h1 : P.card = (O \ P).card := by
        refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
        · intro x hx
          have hxO := hP hx
          exact Finset.mem_sdiff.mpr ⟨(hσ x hxO).1, fun hh => (hPσ x hxO).mp hh hx⟩
        · intro x hx y hy hxy
          rw [← (hσ x (hP hx)).2.1, hxy, (hσ y (hP hy)).2.1]
        · intro y hy
          obtain ⟨y1, y2⟩ := Finset.mem_sdiff.mp hy
          exact ⟨σ y, (hPσ y y1).mpr y2, (hσ y y1).2.1⟩
      rw [Finset.card_sdiff_of_subset hP] at h1
      have := Finset.card_le_card hP
      omega
    · intro y hy
      have h1 := h.src_le hA hs hy
      have h2 := src_sdiff hP y
      rw [← hO] at h1
      by_cases h3 : src O y = 2
      · obtain ⟨⟨u, u1, u2⟩, v, v1, v2⟩ := htwo _ ((hC₁ _).mpr (Or.inl ⟨y, hy, h3, rfl⟩))
          (Finset.filter_subset _ _)
        obtain ⟨u3, u4⟩ := Finset.mem_filter.mp u1
        obtain ⟨v3, v4⟩ := Finset.mem_filter.mp v1
        have h4 : 1 ≤ src P y := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨u2, u4⟩⟩
        have h5 : 1 ≤ src (O \ P) y := Finset.card_pos.mpr
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨v3, v2⟩, v4⟩⟩
        omega
      · omega
    · intro W hW
      obtain ⟨⟨u, u1, u2⟩, v, v1, v2⟩ := htwo _ ((hC₁ _).mpr (Or.inr ⟨W, hW, rfl⟩))
        (Finset.filter_subset _ _)
      exact ⟨fun hh => v2 (hh v1), fun hh => (Finset.mem_sdiff.mp (hh u1)).2 u2⟩
  obtain ⟨P, hP, hPs⟩ := exists_transversal 8 O σ τ hO8 hσ hτ
  have hPσ : ∀ x ∈ O, σ x ∈ P ↔ x ∉ P := fun x hx => (hPs x hx).1
  obtain ⟨k1, k2, k3⟩ := key P hP hPσ
  have htwo : ∀ S ∈ C₂, S ⊆ O → (∃ u ∈ S, u ∈ P) ∧ ∃ v ∈ S, v ∉ P := by
    intro S hS hSO
    obtain ⟨x, hx, hx'⟩ := hτC S hS
    have := (hPs x (hSO hx)).2
    by_cases hxP : x ∈ P
    · exact ⟨⟨x, hx, hxP⟩, τ x, hx', fun hh => this.mp hh hxP⟩
    · exact ⟨⟨τ x, hx', this.mpr hxP⟩, x, hx, hxP⟩
  have k4 : ∀ z ∈ A \ (I ∪ Y), 2 ≤ tgt O z → 1 ≤ tgt P z ∧ 1 ≤ tgt (O \ P) z := by
    intro z hz hz2
    obtain ⟨⟨u, u1, u2⟩, v, v1, v2⟩ := htwo _ ((hC₂ _).mpr (Or.inl ⟨z, hz, hz2, rfl⟩))
      (Finset.filter_subset _ _)
    obtain ⟨u3, u4⟩ := Finset.mem_filter.mp u1
    obtain ⟨v3, v4⟩ := Finset.mem_filter.mp v1
    exact ⟨Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨u2, u4⟩⟩, Finset.card_pos.mpr
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨v3, v2⟩, v4⟩⟩⟩
  have hYO : ∀ a ∈ Y, ∀ b ∈ Y, 0 < m a b → (a, b) ∈ O := fun a ha b hb hab =>
    mem_out.mpr ⟨ha, ⟨h.sub' hb, fun hh => Finset.disjoint_left.mp h.disj hh hb⟩, hab⟩
  have k5 : ∀ a ∈ Y, ∀ b ∈ Y, 0 < m a b → ((b, a) ∈ P ↔ (a, b) ∉ P) := by
    intro a ha b hb hab
    have h1 := hYO a ha b hb hab
    obtain ⟨⟨u, u1, u2⟩, v, v1, v2⟩ := htwo {(a, b), (b, a)}
      ((hC₂ _).mpr (Or.inr ⟨(a, b), h1, hb, rfl⟩)) (fun f hf => by
        rcases Finset.mem_insert.mp hf with rfl | hf
        · exact h1
        · rw [Finset.mem_singleton.mp hf]; exact (hrev _ h1 hb).1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at u1 v1
    rcases u1 with rfl | rfl <;> rcases v1 with rfl | rfl <;> tauto
  by_cases hex : wt m Y Y = 0 ∧ ∃ S, Exc A m I Y P S
  · -- exchange one pair
    obtain ⟨hYY, S, hS⟩ := hex
    have hYY' : ∀ a ∈ Y, ∀ b ∈ Y, m a b = 0 := fun a ha b hb =>
      Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hYY a ha) b hb
    have hin : ∀ e ∈ O, e.2 ∈ A \ (I ∪ Y) := by
      intro e he
      obtain ⟨a, ⟨b, c⟩, d⟩ := mem_out.mp he
      refine Finset.mem_sdiff.mpr ⟨b, fun hh => ?_⟩
      rcases Finset.mem_union.mp hh with hh | hh
      · exact c hh
      · rw [hYY' _ a _ hh] at d; omega
    have htgt : ∀ z ∈ A \ (I ∪ Y), tgt O z ≤ 1 := by
      intro z hz
      by_contra hlt
      obtain ⟨a, b⟩ := k4 z hz (by omega)
      obtain ⟨u, hu⟩ := Finset.card_pos.mp a
      obtain ⟨v, hv⟩ := Finset.card_pos.mp b
      obtain ⟨u1, u2⟩ := Finset.mem_filter.mp hu
      obtain ⟨v1, v2⟩ := Finset.mem_filter.mp hv
      have h1 := hS.2.2.1 u u1
      have h2 := hS.2.2.2 v v1
      rw [u2] at h1; rw [v2] at h2; exact h2 h1
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
    obtain ⟨x1, x2, x3⟩ := hσ x (hP hx)
    have hσx : σ x ∉ P := fun hh => (hPσ x (hP hx)).mp hh hx
    set P' := insert (σ x) (P.erase x) with hP'def
    have hP'm : ∀ w, w ∈ P' ↔ w = σ x ∨ (w ≠ x ∧ w ∈ P) := fun w => by simp [hP'def]
    have hP' : P' ⊆ O := by
      intro w hw
      rcases (hP'm w).mp hw with rfl | ⟨-, hw⟩
      · exact x1
      · exact hP hw
    have hP'σ : ∀ w ∈ O, σ w ∈ P' ↔ w ∉ P' := by
      intro w hw
      obtain ⟨w1, w2, w3⟩ := hσ w hw
      rw [hP'm, hP'm]
      by_cases c1 : w = x
      · subst c1; simp [x3.symm]
      · by_cases c2 : w = σ x
        · subst c2; rw [x2]; simp [x3.symm]
        · have c3 : σ w ≠ σ x := fun hh => c1 (by rw [← w2, hh, x2])
          have c4 : σ w ≠ x := fun hh => c2 (by rw [← w2, hh])
          have := hPσ w hw
          simp only [c1, c2, c3, c4, ne_eq, not_false_eq_true, true_and, false_or]
          exact this
    obtain ⟨j1, j2, j3⟩ := key P' hP' hP'σ
    refine ⟨P', hP', j1, j2, fun z hz hz2 => ?_, fun a ha b hb hab => ?_, j3, fun _ T hT => ?_⟩
    · rw [← hO] at hz2; have := htgt z hz; omega
    · rw [hYY' a ha b hb] at hab; omega
    · refine h.not_exc hA hs h6 htgt hin hP hP' ?_ ?_ hS hT
      · have : P ∩ P' = P.erase x := by
          ext w; rw [Finset.mem_inter, hP'm, Finset.mem_erase]
          constructor
          · rintro ⟨a, rfl | b⟩
            · exact absurd a hσx
            · exact b
          · rintro ⟨a, b⟩; exact ⟨b, Or.inr ⟨a, b⟩⟩
        rw [this, Finset.card_erase_of_mem hx]; omega
      · have : P ∪ P' = insert (σ x) P := by
          ext w; rw [Finset.mem_union, hP'm, Finset.mem_insert]; tauto
        rw [this, Finset.card_insert_of_notMem hσx]; omega
  · refine ⟨P, hP, k1, k2, k4, k5, k3, fun hYY S hS => hex ⟨hYY, S, hS⟩⟩

end split

section oneDouble

/-- At most one pair of elements of `A` has weight at least `2`. -/
private def OneDouble (A : Finset V) (m : V → V → ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ x' ∈ A, ∀ y' ∈ A, 2 ≤ m x y → 2 ≤ m x' y' → s(x, y) = s(x', y')

end oneDouble

section reduce

variable [DecidableEq V] {m : V → V → ℕ} {A I Y S T : Finset V} {P Q U : Finset (V × V)} {p q : V}

/-- The weight in which the block is replaced by two elements `p` and `q`, joined by weight `k`,
that receive the outer pairs in `P` and in `Q`. -/
private def red (p q : V) (P Q : Finset (V × V)) (k : ℕ) (m : V → V → ℕ) (x y : V) : ℕ :=
  if x = p then (if y = p then 0 else if y = q then k else tgt P y)
  else if x = q then (if y = p then k else if y = q then 0 else tgt Q y)
  else if y = p then tgt P x else if y = q then tgt Q x else m x y

/-- The number of pairs in `P` that end in `Y`. -/
private def inn (Y : Finset V) (P : Finset (V × V)) : ℕ := (P.filter fun e => e.2 ∈ Y).card

private lemma red_symm (hm : ∀ x y, m x y = m y x) (hpq : p ≠ q) (k : ℕ) (x y : V) :
    red p q P Q k m x y = red p q P Q k m y x := by
  unfold red
  by_cases h1 : x = p <;> by_cases h2 : y = p <;> by_cases h3 : x = q <;> by_cases h4 : y = q <;>
    simp_all [hpq.symm]

/-- The facts about the block and the choice of outer pairs that are used below. -/
private structure Setup (A : Finset V) (m : V → V → ℕ) (I Y : Finset V) (P : Finset (V × V))
    (p q : V) : Prop where
  four : IsFour A m
  simple : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1
  tight : Tight A m I Y
  split : Split A m I Y P
  hp : p ∈ I
  hq : q ∈ I
  hpq : p ≠ q
  inner : wt m Y Y ≤ 2
  outer : ∀ z ∈ A \ (I ∪ Y), wt m Y Y + 2 * tgt (Out A m I Y) z ≤ 6
  uniq : ∀ z ∈ A \ (I ∪ Y), ∀ z' ∈ A \ (I ∪ Y), 3 ≤ tgt (Out A m I Y) z →
    3 ≤ tgt (Out A m I Y) z' → z = z'

/-- The elements outside the block together with `p` and `q`. -/
private def small (A I Y : Finset V) (p q : V) : Finset V := insert p (insert q (A \ (I ∪ Y)))

private lemma Setup.out_facts (h : Setup A m I Y P p q) {z : V} (hz : z ∈ A \ (I ∪ Y)) :
    z ∈ A ∧ z ∉ I ∧ z ∉ Y ∧ z ≠ p ∧ z ≠ q := by
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hz
  exact ⟨hz.1, hz.2.1, hz.2.2, fun hh => hz.2.1 (hh ▸ h.hp), fun hh => hz.2.1 (hh ▸ h.hq)⟩

private lemma Setup.sum_small (h : Setup A m I Y P p q) (f : V → ℕ) :
    ∑ z ∈ small A I Y p q, f z = f p + (f q + ∑ z ∈ A \ (I ∪ Y), f z) := by
  unfold small
  rw [Finset.sum_insert, Finset.sum_insert]
  · exact fun hh => (h.out_facts hh).2.2.2.2 rfl
  · intro hh
    rcases Finset.mem_insert.mp hh with hh | hh
    · exact h.hpq hh
    · exact (h.out_facts hh).2.2.2.1 rfl

private lemma Tight.card_rest (h : Tight A m I Y) :
    (A \ (I ∪ Y)).card + 2 * I.card + 2 = A.card := by
  rw [← Finset.card_sdiff_add_card_eq_card (Finset.union_subset h.sub h.sub'),
    Finset.card_union_of_disjoint h.disj, h.card]
  ring

private lemma Setup.card_small (h : Setup A m I Y P p q) :
    (small A I Y p q).card = (A \ (I ∪ Y)).card + 2 := by
  have := h.sum_small fun _ => 1
  simp only [← Finset.card_eq_sum_ones] at this
  omega

/-- Outer pairs end in `Y` or outside the block. -/
private lemma out_split (hU : U ⊆ Out A m I Y) :
    inn Y U + ∑ z ∈ A \ (I ∪ Y), tgt U z = U.card := by
  rw [sum_tgt, inn, ← Finset.card_union_of_disjoint, ← Finset.filter_or]
  · congr 1
    refine Finset.filter_true_of_mem fun e he => ?_
    obtain ⟨-, ⟨h1, h2⟩, -⟩ := mem_out.mp (hU he)
    by_cases h3 : e.2 ∈ Y
    · exact Or.inl h3
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨h1, by simp [h2, h3]⟩)
  · refine Finset.disjoint_filter.mpr fun e _ h1 h2 => ?_
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ h1)

/-- The inner weight of `Y`. -/
private lemma Tight.wt_inner (h : Tight A m I Y)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1) : wt m Y Y = inn Y (Out A m I Y) := by
  have : (Out A m I Y).filter (fun e => e.2 ∈ Y) = (Y ×ˢ Y).filter fun e => 0 < m e.1 e.2 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, mem_out]
    constructor
    · rintro ⟨⟨a1, -, a2⟩, a3⟩; exact ⟨⟨a1, a3⟩, a2⟩
    · rintro ⟨⟨a1, a3⟩, a2⟩
      exact ⟨⟨a1, ⟨h.sub' a3, fun hh => Finset.disjoint_left.mp h.disj hh a3⟩, a2⟩, a3⟩
  rw [inn, this, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have := hs a (h.sub' ha) b (h.sub' hb)
  dsimp only
  split_ifs <;> omega

/-- Every inner weight of `Y` gives one pair in `P` and one in the rest. -/
private lemma Setup.inn_eq (h : Setup A m I Y P p q) :
    inn Y (Out A m I Y \ P) = inn Y P ∧ wt m Y Y = 2 * inn Y P := by
  have hO : ∀ a ∈ Y, ∀ b ∈ Y, 0 < m a b → (a, b) ∈ Out A m I Y := fun a ha b hb hab =>
    mem_out.mpr ⟨ha, ⟨h.tight.sub' hb,
      fun hh => Finset.disjoint_left.mp h.tight.disj hh hb⟩, hab⟩
  have h1 : inn Y (Out A m I Y \ P) = inn Y P := by
    unfold inn
    refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
    · intro e he
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
      obtain ⟨h3, h4⟩ := Finset.mem_sdiff.mp h1
      obtain ⟨h5, -, h6⟩ := mem_out.mp h3
      exact Finset.mem_filter.mpr ⟨(h.split.inner _ h5 _ h2 h6).mpr h4, h5⟩
    · intro e _ f _ hef
      exact Prod.ext (congrArg Prod.snd hef) (congrArg Prod.fst hef)
    · intro e he
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
      obtain ⟨h5, -, h6⟩ :=
        mem_out.mp (h.split.sub h1)
      have h7 : 0 < m e.2 e.1 := by rw [h.four.symm]; exact h6
      refine ⟨(e.2, e.1), Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hO _ h2 _ h5 h7, ?_⟩, h5⟩, rfl⟩
      exact (h.split.inner _ h2 _ h5 h7).mp h1
  refine ⟨h1, ?_⟩
  have h2 := h.tight.wt_inner h.simple
  have h3 : inn Y P + inn Y (Out A m I Y \ P) = inn Y (Out A m I Y) := by
    unfold inn
    rw [← Finset.card_union_of_disjoint, ← Finset.filter_union,
      Finset.union_sdiff_of_subset h.split.sub]
    exact Finset.disjoint_filter_filter Finset.disjoint_sdiff
  omega

private lemma Setup.card_rest (h : Setup A m I Y P p q) : (Out A m I Y \ P).card = 4 := by
  rw [Finset.card_sdiff_of_subset h.split.sub, h.tight.card_out h.four h.simple, h.split.card]

private lemma Setup.deg_out (h : Setup A m I Y P p q) {z : V} (hz : z ∈ A \ (I ∪ Y)) :
    tgt P z + tgt (Out A m I Y \ P) z + ∑ y ∈ A \ (I ∪ Y), m z y = 4 := by
  obtain ⟨h1, h2, h3, -, -⟩ := h.out_facts hz
  rw [tgt_sdiff h.split.sub, tgt_out h.simple h.tight.sub' (Finset.mem_sdiff.mpr ⟨h1, h2⟩),
    ← h.four.deg z h1, ← Finset.sum_sdiff (Finset.union_subset h.tight.sub h.tight.sub'),
    Finset.sum_union h.tight.disj]
  have h4 : ∑ x ∈ I, m z x = 0 := Finset.sum_eq_zero fun x hx => by
    by_contra hne
    apply h3; rw [h.tight.nb]; exact mem_nb.mpr ⟨h1, x, hx, by rw [h.four.symm]; omega⟩
  have h5 : ∑ x ∈ Y, m z x = ∑ y ∈ Y, m y z := Finset.sum_congr rfl fun y _ => h.four.symm z y
  omega

/-- The reduced weight. -/
private abbrev Setup.red' (_ : Setup A m I Y P p q) : V → V → ℕ :=
  red p q P (Out A m I Y \ P) (inn Y P) m

private lemma Setup.isFour (h : Setup A m I Y P p q) : IsFour (small A I Y p q) h.red' := by
  have hpq := h.hpq
  refine ⟨red_symm h.four.symm hpq _, fun x => ?_, fun x hx => ?_⟩
  · unfold Setup.red' red
    split_ifs <;> first | rfl | exact h.four.loopless x
  · rw [h.sum_small]
    unfold small at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · have h1 : ∑ z ∈ A \ (I ∪ Y), h.red' x z = ∑ z ∈ A \ (I ∪ Y), tgt P z :=
        Finset.sum_congr rfl fun z hz => by
          obtain ⟨-, -, -, h4, h5⟩ := h.out_facts hz
          simp [Setup.red', red, h4, h5]
      have h2 := out_split h.split.sub
      rw [h.split.card] at h2
      rw [h1]
      simp only [Setup.red', red, ↓reduceIte, hpq.symm]
      omega
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · have h1 : ∑ z ∈ A \ (I ∪ Y), h.red' x z = ∑ z ∈ A \ (I ∪ Y), tgt (Out A m I Y \ P) z :=
          Finset.sum_congr rfl fun z hz => by
            obtain ⟨-, -, -, h4, h5⟩ := h.out_facts hz
            simp [Setup.red', red, h4, h5, hpq.symm]
        have h2 := out_split (U := Out A m I Y \ P) Finset.sdiff_subset
        rw [h.card_rest, h.inn_eq.1] at h2
        rw [h1]
        simp only [Setup.red', red, ↓reduceIte, hpq.symm]
        omega
      · obtain ⟨-, -, -, h4, h5⟩ := h.out_facts hx
        have h1 : ∑ z ∈ A \ (I ∪ Y), h.red' x z = ∑ z ∈ A \ (I ∪ Y), m x z :=
          Finset.sum_congr rfl fun z hz => by
            obtain ⟨-, -, -, h6, h7⟩ := h.out_facts hz
            simp [Setup.red', red, h4, h5, h6, h7]
        have h2 := h.deg_out hx
        rw [h1]
        simp only [Setup.red', red, ↓reduceIte, h4, h5, hpq.symm]
        omega

private lemma Setup.oneDouble (h : Setup A m I Y P p q) :
    OneDouble (small A I Y p q) h.red' := by
  have hpq := h.hpq
  have h1 := h.inn_eq.2
  have h2 := h.inner
  -- double pairs come from an element with three outer pairs
  have key : ∀ x ∈ small A I Y p q, ∀ y ∈ small A I Y p q, 2 ≤ h.red' x y →
      ∃ z ∈ A \ (I ∪ Y), (s(x, y) = s(p, z) ∧ 2 ≤ tgt P z) ∨
        (s(x, y) = s(q, z) ∧ 2 ≤ tgt (Out A m I Y \ P) z) := by
    intro x hx y hy hxy
    unfold small at hx hy
    simp only [Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
    · simp [Setup.red', red] at hxy
    · simp only [Setup.red', red, ↓reduceIte, hpq.symm] at hxy; omega
    · obtain ⟨-, -, -, h6, h7⟩ := h.out_facts hy
      simp only [Setup.red', red, ↓reduceIte, h6, h7] at hxy
      exact ⟨y, hy, Or.inl ⟨rfl, hxy⟩⟩
    · simp only [Setup.red', red, ↓reduceIte, hpq.symm] at hxy; omega
    · simp [Setup.red', red, hpq.symm] at hxy
    · obtain ⟨-, -, -, h6, h7⟩ := h.out_facts hy
      simp only [Setup.red', red, ↓reduceIte, h6, h7, hpq.symm] at hxy
      exact ⟨y, hy, Or.inr ⟨rfl, hxy⟩⟩
    · obtain ⟨-, -, -, h6, h7⟩ := h.out_facts hx
      simp only [Setup.red', red, ↓reduceIte, h6, h7] at hxy
      exact ⟨x, hx, Or.inl ⟨Sym2.eq_swap, hxy⟩⟩
    · obtain ⟨-, -, -, h6, h7⟩ := h.out_facts hx
      simp only [Setup.red', red, ↓reduceIte, h6, h7, hpq.symm] at hxy
      exact ⟨x, hx, Or.inr ⟨Sym2.eq_swap, hxy⟩⟩
    · obtain ⟨g1, -, -, h4, h5⟩ := h.out_facts hx
      obtain ⟨g2, -, -, h6, h7⟩ := h.out_facts hy
      simp only [Setup.red', red, ↓reduceIte, h4, h5, h6, h7] at hxy
      have := h.simple x g1 y g2
      omega
  have h3 : ∀ z ∈ A \ (I ∪ Y), 2 ≤ tgt P z ∨ 2 ≤ tgt (Out A m I Y \ P) z →
      tgt P z + tgt (Out A m I Y \ P) z = 3 ∧ 3 ≤ tgt (Out A m I Y) z := by
    intro z hz hor
    have g1 := tgt_sdiff h.split.sub z
    have g2 := h.split.tgt z hz (by omega)
    have g3 := h.outer z hz
    omega
  intro x hx y hy x' hx' y' hy' hxy hxy'
  obtain ⟨z, hz, hzz⟩ := key x hx y hy hxy
  obtain ⟨z', hz', hzz'⟩ := key x' hx' y' hy' hxy'
  have g1 := h3 z hz (by tauto)
  have g2 := h3 z' hz' (by tauto)
  have g3 := h.uniq z hz z' hz' g1.2 g2.2
  subst g3
  rcases hzz with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hzz' with ⟨a', b'⟩ | ⟨a', b'⟩
  · rw [a, a']
  · omega
  · omega
  · rw [a, a']

/-- The weight leaving `p` and a set `S` of elements outside the block. -/
private lemma Setup.cut_p (h : Setup A m I Y P p q) (hS : S ⊆ A \ (I ∪ Y)) :
    wt h.red' (insert p S) (small A I Y p q \ insert p S) = inn Y P +
      ∑ z ∈ (A \ (I ∪ Y)) \ S, tgt P z + (∑ z ∈ S, tgt (Out A m I Y \ P) z +
        wt m S ((A \ (I ∪ Y)) \ S)) := by
  have hpq := h.hpq
  have hpB : p ∉ A \ (I ∪ Y) := fun hh => (h.out_facts hh).2.2.2.1 rfl
  have hqB : q ∉ A \ (I ∪ Y) := fun hh => (h.out_facts hh).2.2.2.2 rfl
  have e1 : small A I Y p q \ insert p S = insert q ((A \ (I ∪ Y)) \ S) := by
    ext x
    have h1 : x = q → x ∉ insert p S := by
      rintro rfl hh
      rcases Finset.mem_insert.mp hh with hh | hh
      · exact hpq hh.symm
      · exact hqB (hS hh)
    have h2 : x ∈ A \ (I ∪ Y) → x ≠ p := fun hh => (h.out_facts hh).2.2.2.1
    unfold small
    rw [Finset.mem_sdiff, Finset.mem_insert (a := x) (b := p), Finset.mem_insert (b := q),
      Finset.mem_insert (b := q), Finset.mem_sdiff (s := A \ (I ∪ Y))]
    rw [Finset.mem_insert] at h1 ⊢
    tauto
  have hq' : q ∉ (A \ (I ∪ Y)) \ S := fun hh => hqB (Finset.mem_sdiff.mp hh).1
  rw [e1]
  unfold wt
  rw [Finset.sum_insert (fun hh => hpB (hS hh)), Finset.sum_insert hq',
    Finset.sum_congr rfl fun x (_ : x ∈ S) => Finset.sum_insert hq', Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simp [Setup.red', red, hpq.symm]
    · refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨-, -, -, h4, h5⟩ := h.out_facts (Finset.mem_sdiff.mp hz).1
      simp [Setup.red', red, h4, h5]
  · congr 1
    · refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨-, -, -, h4, h5⟩ := h.out_facts (hS hz)
      simp [Setup.red', red, h4, h5, hpq.symm]
    · refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun w hw => ?_
      obtain ⟨-, -, -, h4, h5⟩ := h.out_facts (hS hz)
      obtain ⟨-, -, -, h6, h7⟩ := h.out_facts (Finset.mem_sdiff.mp hw).1
      simp [Setup.red', red, h4, h5, h6, h7]

/-- The weight leaving a set of elements outside the block does not change. -/
private lemma Setup.cut_same (h : Setup A m I Y P p q) (hS : S ⊆ A \ (I ∪ Y)) :
    wt h.red' S (small A I Y p q \ S) = wt m S (A \ S) := by
  have hpq := h.hpq
  have hpB : p ∉ A \ (I ∪ Y) := fun hh => (h.out_facts hh).2.2.2.1 rfl
  have hqB : q ∉ A \ (I ∪ Y) := fun hh => (h.out_facts hh).2.2.2.2 rfl
  have e1 : small A I Y p q \ S = insert p (insert q ((A \ (I ∪ Y)) \ S)) := by
    unfold small
    rw [Finset.insert_sdiff_of_notMem _ fun hh => hpB (hS hh),
      Finset.insert_sdiff_of_notMem _ fun hh => hqB (hS hh)]
  have hq' : q ∉ (A \ (I ∪ Y)) \ S := fun hh => hqB (Finset.mem_sdiff.mp hh).1
  have hp' : p ∉ insert q ((A \ (I ∪ Y)) \ S) := fun hh => by
    rcases Finset.mem_insert.mp hh with hh | hh
    · exact hpq hh
    · exact hpB (Finset.mem_sdiff.mp hh).1
  rw [e1, h.tight.cut_out h.four h.simple hS]
  unfold wt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨-, -, -, h4, h5⟩ := h.out_facts (hS hz)
  rw [Finset.sum_insert hp', Finset.sum_insert hq', ← tgt_sdiff h.split.sub z]
  have h1 : ∑ w ∈ (A \ (I ∪ Y)) \ S, h.red' z w = ∑ w ∈ (A \ (I ∪ Y)) \ S, m z w :=
    Finset.sum_congr rfl fun w hw => by
      obtain ⟨-, -, -, h6, h7⟩ := h.out_facts (Finset.mem_sdiff.mp hw).1
      simp [Setup.red', red, h4, h5, h6, h7]
  rw [h1]
  simp only [Setup.red', red, ↓reduceIte, h4, h5, hpq.symm]
  omega

private lemma Setup.conn (h : Setup A m I Y P p q) (hc : Conn A m)
    (h6 : ∀ S ⊆ A, 2 ≤ S.card → S.card + 2 ≤ A.card → 6 ≤ wt m S (A \ S)) :
    Conn (small A I Y p q) h.red' := by
  classical
  have hpq := h.hpq
  set B := A \ (I ∪ Y) with hB
  have hBA : B ⊆ A := Finset.sdiff_subset
  have hpB : p ∉ B := fun hh => (h.out_facts hh).2.2.2.1 rfl
  have hqB : q ∉ B := fun hh => (h.out_facts hh).2.2.2.2 rfl
  have hcB := h.tight.card_rest
  rw [← hB] at hcB
  have hI := h.tight.two
  have hF := h.isFour
  have hqA : q ∈ small A I Y p q := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  -- sets outside the block
  have main0 : ∀ S ⊆ B, S.Nonempty → 4 ≤ wt h.red' S (small A I Y p q \ S) := by
    intro S hS hSn
    rw [h.cut_same hS]
    refine hc S (hS.trans hBA) hSn fun hh => ?_
    have := Finset.card_le_card hS
    rw [hh] at this; omega
  -- sets containing only `p` from the block
  have main1 : ∀ S ⊆ B, 4 ≤ wt h.red' (insert p S) (small A I Y p q \ insert p S) := by
    intro S hS
    have hpS : insert p S ⊆ small A I Y p q := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hS hx))
    obtain ⟨r, hr⟩ := even_cut hF hpS
    have e0 := h.cut_p hS
    rw [← hB] at e0
    set T := B \ S with hT
    have hTB : T ⊆ B := Finset.sdiff_subset
    have hBT : B \ T = S := Finset.sdiff_sdiff_eq_self hS
    have e1 := out_split h.split.sub
    have e2 := out_split (U := Out A m I Y \ P) Finset.sdiff_subset
    rw [h.split.card, ← hB, ← Finset.sum_sdiff hS] at e1
    rw [h.card_rest, h.inn_eq.1, ← hB, ← Finset.sum_sdiff hS] at e2
    rw [← hT] at e1 e2
    have e3 := h.tight.cut_out h.four h.simple hS
    have e4 := h.tight.cut_out h.four h.simple hTB
    rw [← hB, ← hT] at e3
    rw [← hB, hBT, wt_comm h.four.symm T S] at e4
    have e5 : ∀ N : Finset V, ∑ z ∈ N, tgt (Out A m I Y) z =
        ∑ z ∈ N, tgt P z + ∑ z ∈ N, tgt (Out A m I Y \ P) z := fun N => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => (tgt_sdiff h.split.sub z).symm
    rw [e5] at e3 e4
    have hST : T.card + S.card = B.card := Finset.card_sdiff_add_card_eq_card hS
    have hle2 : ∀ z ∈ B, tgt P z ≤ 2 ∧ tgt (Out A m I Y \ P) z ≤ 2 := by
      intro z hz
      have g1 := tgt_sdiff h.split.sub z
      have g3 := h.outer z hz
      by_cases g4 : 2 ≤ tgt (Out A m I Y) z
      · have := h.split.tgt z hz g4; omega
      · omega
    -- small sets
    have small1 : ∀ N ⊆ B, N.card ≤ 1 → N = ∅ ∨ ∃ z ∈ B, N = {z} := by
      intro N hN h1
      rcases N.eq_empty_or_nonempty with h0 | h0
      · exact Or.inl h0
      · have := Finset.card_pos.mpr h0
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (show N.card = 1 by omega)
        exact Or.inr ⟨z, hN (hz ▸ Finset.mem_singleton_self z), hz⟩
    by_cases c1 : S.card ≤ 1
    · rcases small1 S hS c1 with h0 | ⟨z, hz, h0⟩
      · have g1 : ∑ z ∈ S, tgt P z = 0 := by rw [h0, Finset.sum_empty]
        omega
      · have g1 := hc S (hS.trans hBA) ⟨z, by rw [h0]; simp⟩ (fun hh => by
          have := congrArg Finset.card hh; omega)
        have g2 := hle2 z hz
        have g3 : ∑ z ∈ S, tgt P z = tgt P z := by rw [h0, Finset.sum_singleton]
        omega
    · by_cases c2 : T.card ≤ 1
      · rcases small1 T hTB c2 with h0 | ⟨z, hz, h0⟩
        · have g1 : ∑ z ∈ T, tgt P z = 0 := by rw [h0, Finset.sum_empty]
          have g2 : ∑ z ∈ T, tgt (Out A m I Y \ P) z = 0 := by rw [h0, Finset.sum_empty]
          omega
        · have g1 := hc T (hTB.trans hBA) ⟨z, by rw [h0]; simp⟩ (fun hh => by
            have := congrArg Finset.card hh; omega)
          have g2 := hle2 z hz
          have g3 : ∑ z ∈ T, tgt (Out A m I Y \ P) z = tgt (Out A m I Y \ P) z := by
            rw [h0, Finset.sum_singleton]
          omega
      · have g1 := h6 S (hS.trans hBA) (by omega) (by omega)
        have g2 := h6 T (hTB.trans hBA) (by omega) (by omega)
        by_contra hlt
        have k0 : wt m S T = 2 := by omega
        have k1 : ∑ z ∈ T, tgt P z = 0 := by omega
        have k2 : ∑ z ∈ S, tgt (Out A m I Y \ P) z = 0 := by omega
        have k3 : inn Y P = 0 := by omega
        have k4 : wt m Y Y = 0 := by rw [h.inn_eq.2, k3]
        have k5 : inn Y (Out A m I Y \ P) = 0 := by rw [h.inn_eq.1, k3]
        have hend : ∀ R ⊆ Out A m I Y, inn Y R = 0 → ∀ e ∈ R, e.2 ∈ B := by
          intro R hR hR0 e he
          obtain ⟨-, ⟨f1, f2⟩, -⟩ :=
            mem_out.mp (hR he)
          refine Finset.mem_sdiff.mpr ⟨f1, fun hh => ?_⟩
          rcases Finset.mem_union.mp hh with hh | hh
          · exact f2 hh
          · have : 0 < inn Y R := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hh⟩⟩
            omega
        refine h.split.exc k4 S ⟨hS, k0, fun e he => ?_, fun e he hh => ?_⟩
        · by_contra hh
          have f1 : e.2 ∈ T := Finset.mem_sdiff.mpr ⟨hend P h.split.sub k3 e he, hh⟩
          have f2 := Finset.sum_eq_zero_iff.mp k1 _ f1
          have : 0 < tgt P e.2 := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
          omega
        · have f2 := Finset.sum_eq_zero_iff.mp k2 _ hh
          have : 0 < tgt (Out A m I Y \ P) e.2 :=
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
          omega
  intro S hS hSn hSne
  have hsub : ∀ R ⊆ small A I Y p q, p ∉ R → q ∉ R → R ⊆ B := by
    intro R hR hp hq x hx
    rcases Finset.mem_insert.mp (hR hx) with rfl | h1
    · exact absurd hx hp
    · rcases Finset.mem_insert.mp h1 with rfl | h1
      · exact absurd hx hq
      · exact h1
  have hcomp : (small A I Y p q \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]; exact fun hh => hSne (Finset.Subset.antisymm hS hh)
  have hins : ∀ R ⊆ small A I Y p q, p ∈ R → q ∉ R →
      4 ≤ wt h.red' R (small A I Y p q \ R) := by
    intro R hR hp hq
    have := main1 (R.erase p) (hsub _ ((Finset.erase_subset _ _).trans hR)
      (Finset.notMem_erase _ _) fun hh => hq (Finset.mem_of_mem_erase hh))
    rwa [Finset.insert_erase hp] at this
  by_cases hp : p ∈ S
  · by_cases hq : q ∈ S
    · rw [← cut_compl hF hS]
      refine main0 _ (hsub _ Finset.sdiff_subset ?_ ?_) hcomp
      · exact fun hh => (Finset.mem_sdiff.mp hh).2 hp
      · exact fun hh => (Finset.mem_sdiff.mp hh).2 hq
    · exact hins S hS hp hq
  · by_cases hq : q ∈ S
    · rw [← cut_compl hF hS]
      exact hins _ Finset.sdiff_subset (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hp⟩)
        fun hh => (Finset.mem_sdiff.mp hh).2 hq
    · exact main0 S (hsub S hS hp hq) hSn

end reduce

section lift

variable [DecidableEq V] {m : V → V → ℕ} {A I Y : Finset V} {P U : Finset (V × V)} {p q : V}

/-- Completion when three outer pairs, all in `P`, are used. -/
private lemma Tight.fill_sub (h : Tight A m I Y) (hA : IsFour A m)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1) (hP : P ⊆ Out A m I Y) (hP4 : P.card = 4)
    (hsrc : ∀ y ∈ Y, src P y ≤ 1 ∧ src (Out A m I Y \ P) y ≤ 1)
    (hcrit : ∀ W, Crit A m I Y W → ¬ crit A m I Y W ⊆ P) (hU : U ⊆ P) (hU3 : U.card = 3) :
    Fill m I Y (src (Out A m I Y \ U)) := by
  set O := Out A m I Y with hO
  have h1 : (P \ U).card = 1 := by rw [Finset.card_sdiff_of_subset hU]; omega
  have h2 : ∀ y, src (O \ U) y = src (O \ P) y + src (P \ U) y := by
    intro y
    have e1 := src_sdiff hU y
    have e2 := src_sdiff hP y
    have e3 := src_sdiff (hU.trans hP) y
    omega
  have h3 : ∀ y, src U y ≤ src P y := fun y => by have := src_sdiff hU y; omega
  refine h.fill_five hA hs (hU.trans hP) hU3 ?_ (fun y hy => (h3 y).trans (hsrc y hy).1) ?_
  · intro r hr hr2 y hy hyr
    rw [← hO, h2] at hr2 ⊢
    have g1 := (hsrc r hr).2
    have g2 := (hsrc y hy).2
    have g3 : 0 < src (P \ U) r := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp g3
    obtain ⟨e1, e2⟩ := Finset.mem_filter.mp he
    have g4 : src (P \ U) y = 0 := by
      rw [src, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f hf hfy
      rw [Finset.card_le_one.mp (le_of_eq h1) f hf e e1, e2] at hfy
      exact hyr hfy.symm
    omega
  · intro W a b c d e f g
    exact hcrit W ⟨a, b, c, e, f, g⟩ (d.trans hU)

private lemma Setup.lift (h : Setup A m I Y P p q) (hc : HasCubic (small A I Y p q) h.red') :
    HasCubic A m := by
  classical
  obtain ⟨g, gs, gle, gdeg, x₀, hx₀, gx₀⟩ := hc
  have hpq := h.hpq
  have hA := h.four
  have hF := h.isFour
  set O := Out A m I Y with hO
  set Q := O \ P with hQ
  set B := A \ (I ∪ Y) with hB
  have hPO : P ⊆ O := h.split.sub
  have hQO : Q ⊆ O := Finset.sdiff_subset
  have hYA := h.tight.sub'
  have hIA := h.tight.sub
  have hBA : B ⊆ A := Finset.sdiff_subset
  have hBm : ∀ z ∈ B, z ∈ A ∧ z ∉ I ∧ z ∉ Y ∧ z ≠ p ∧ z ≠ q := fun z hz => h.out_facts hz
  have hIY : ∀ x ∈ I, x ∉ Y := fun x hx hy => Finset.disjoint_left.mp h.tight.disj hx hy
  have hpS : p ∈ small A I Y p q := Finset.mem_insert_self _ _
  have hqS : q ∈ small A I Y p q := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hBS : ∀ z ∈ B, z ∈ small A I Y p q := fun z hz =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
  have gpp : g p p = 0 := Nat.le_zero.mp ((gle p p).trans (le_of_eq (hF.loopless p)))
  have gqq : g q q = 0 := Nat.le_zero.mp ((gle q q).trans (le_of_eq (hF.loopless q)))
  have gpz : ∀ z ∈ B, g p z ≤ tgt P z := fun z hz => (gle p z).trans (le_of_eq (by
    obtain ⟨-, -, -, h4, h5⟩ := hBm z hz
    simp [Setup.red', red, h4, h5]))
  have gqz : ∀ z ∈ B, g q z ≤ tgt Q z := fun z hz => (gle q z).trans (le_of_eq (by
    obtain ⟨-, -, -, h4, h5⟩ := hBm z hz
    simp [Setup.red', red, h4, h5, hpq.symm, hQ, hO]))
  have hinn := h.inn_eq
  rw [← hO, ← hQ] at hinn
  have hin2 := h.inner
  have gpq : g p q ≤ inn Y P := (gle p q).trans (le_of_eq (by simp [Setup.red', red, hpq.symm]))
  -- the used outer pairs
  have hSP : ∀ z ∈ B, ∃ S ⊆ P.filter (fun e => e.2 = z), S.card = g p z := fun z hz =>
    Finset.exists_subset_card_eq (gpz z hz)
  have hSQ : ∀ z ∈ B, ∃ S ⊆ Q.filter (fun e => e.2 = z), S.card = g q z := fun z hz =>
    Finset.exists_subset_card_eq (gqz z hz)
  choose! SP hSP1 hSP2 using hSP
  choose! SQ hSQ1 hSQ2 using hSQ
  let U : Finset (V × V) := O.filter fun e => (e.2 ∈ Y ∧ g p q ≠ 0) ∨
    (e.2 ∈ B ∧ (e ∈ SP e.2 ∨ e ∈ SQ e.2))
  have hUm : ∀ e, e ∈ U ↔ e ∈ O ∧ ((e.2 ∈ Y ∧ g p q ≠ 0) ∨
    (e.2 ∈ B ∧ (e ∈ SP e.2 ∨ e ∈ SQ e.2))) := fun e => by simp [U]
  have hUO : U ⊆ O := Finset.filter_subset _ _
  have hPQ : ∀ e, e ∈ P → e ∉ Q := fun e he hh => (Finset.mem_sdiff.mp hh).2 he
  have hYB : ∀ z ∈ Y, z ∉ B := fun z hz hh => (hBm z hh).2.2.1 hz
  have hSPm : ∀ z ∈ B, ∀ e ∈ SP z, e ∈ P ∧ e.2 = z := fun z hz e he =>
    Finset.mem_filter.mp (hSP1 z hz he)
  have hSQm : ∀ z ∈ B, ∀ e ∈ SQ z, e ∈ Q ∧ e.2 = z := fun z hz e he =>
    Finset.mem_filter.mp (hSQ1 z hz he)
  have tP : ∀ z ∈ B, tgt (U ∩ P) z = g p z := by
    intro z hz
    rw [← hSP2 z hz, tgt]
    congr 1
    ext e
    rw [Finset.mem_filter, Finset.mem_inter, hUm]
    constructor
    · rintro ⟨⟨⟨-, ⟨a, -⟩ | ⟨a, b | b⟩⟩, c⟩, rfl⟩
      · exact absurd hz (hYB _ a)
      · exact b
      · exact absurd (hSQm _ hz e b).1 (hPQ e c)
    · intro he
      obtain ⟨a, b⟩ := hSPm z hz e he
      exact ⟨⟨⟨hPO a, Or.inr ⟨by rw [b]; exact hz, Or.inl (by rw [b]; exact he)⟩⟩, a⟩, b⟩
  have tQ : ∀ z ∈ B, tgt (U ∩ Q) z = g q z := by
    intro z hz
    rw [← hSQ2 z hz, tgt]
    congr 1
    ext e
    rw [Finset.mem_filter, Finset.mem_inter, hUm]
    constructor
    · rintro ⟨⟨⟨-, ⟨a, -⟩ | ⟨a, b | b⟩⟩, c⟩, rfl⟩
      · exact absurd hz (hYB _ a)
      · exact absurd c (hPQ e (hSPm _ hz e b).1)
      · exact b
    · intro he
      obtain ⟨a, b⟩ := hSQm z hz e he
      exact ⟨⟨⟨hQO a, Or.inr ⟨by rw [b]; exact hz, Or.inr (by rw [b]; exact he)⟩⟩, a⟩, b⟩
  have iR : ∀ R ⊆ O, inn Y R = inn Y P → inn Y (U ∩ R) = g p q := by
    intro R hR hRP
    by_cases h0 : g p q = 0
    · rw [h0, inn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he heY
      rcases ((hUm e).mp (Finset.mem_inter.mp he).1).2 with ⟨-, a⟩ | ⟨a, -⟩
      · exact a h0
      · exact hYB _ heY a
    · have h1 : inn Y (U ∩ R) = inn Y R := by
        unfold inn
        congr 1
        ext e
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_inter, hUm]
        constructor
        · rintro ⟨⟨-, a⟩, b⟩; exact ⟨a, b⟩
        · rintro ⟨a, b⟩; exact ⟨⟨⟨hR a, Or.inl ⟨b, h0⟩⟩, a⟩, b⟩
      omega
  have cP : (U ∩ P).card = ∑ z ∈ small A I Y p q, g p z := by
    rw [← out_split (Finset.inter_subset_right.trans hPO), iR P hPO rfl, h.sum_small, gpp,
      zero_add, ← hB]
    congr 1
    exact Finset.sum_congr rfl tP
  have cQ : (U ∩ Q).card = ∑ z ∈ small A I Y p q, g q z := by
    rw [← out_split (Finset.inter_subset_right.trans hQO), iR Q hQO hinn.1, h.sum_small, gqq,
      zero_add, ← hB, gs q p]
    congr 1
    exact Finset.sum_congr rfl tQ
  have cU : (U ∩ P).card + (U ∩ Q).card = U.card := by
    rw [hQ, ← Finset.inter_sdiff_assoc, Finset.inter_eq_left.mpr hUO]
    exact Finset.card_inter_add_card_sdiff U P
  -- the block can be completed
  have hfill : Fill m I Y (src (O \ U)) := by
    rcases gdeg p hpS with d1 | d1 <;> rcases gdeg q hqS with d2 | d2
    · have h0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [h0, Finset.sdiff_empty]
      refine ⟨m, fun _ _ _ _ => le_rfl, fun x hx => Or.inr ?_, fun y hy => Or.inr
        (h.tight.src_add hA h.simple hy)⟩
      rw [← hA.deg x (hIA hx)]
      refine Finset.sum_subset hYA fun y hyA hyY => ?_
      by_contra hne
      apply hyY; rw [h.tight.nb]; exact mem_nb.mpr ⟨hyA, x, hx, by omega⟩
    · have h0 : U ∩ P = ∅ := Finset.card_eq_zero.mp (by omega)
      have h1 : U ⊆ Q := fun e he => Finset.mem_sdiff.mpr ⟨hUO he, fun hh => by
        have : e ∈ U ∩ P := Finset.mem_inter.mpr ⟨he, hh⟩
        rw [h0] at this; simp at this⟩
      have h2 : O \ Q = P := Finset.sdiff_sdiff_eq_self hPO
      refine h.tight.fill_sub hA h.simple hQO (by rw [hQ, hO]; exact h.card_rest) (fun y hy => ?_)
        (fun W hW => (h.split.crit W hW).2) h1 (by omega)
      rw [← hO, h2]; exact (h.split.src y hy).symm
    · have h0 : U ∩ Q = ∅ := Finset.card_eq_zero.mp (by omega)
      have h1 : U ⊆ P := fun e he => by
        by_contra hh
        have : e ∈ U ∩ Q := Finset.mem_inter.mpr ⟨he, Finset.mem_sdiff.mpr ⟨hUO he, hh⟩⟩
        rw [h0] at this; simp at this
      exact h.tight.fill_sub hA h.simple hPO h.split.card h.split.src
        (fun W hW => (h.split.crit W hW).1) h1 (by omega)
    · exact h.tight.fill_two hA h.simple hUO (by omega)
  obtain ⟨c, c1, c2, c3⟩ := hfill
  -- used inner pairs are used in both directions
  have hUs : ∀ a ∈ Y, ∀ b ∈ Y, (a, b) ∈ U → (b, a) ∈ U := by
    intro a ha b hb hab
    obtain ⟨d1, d2⟩ := (hUm _).mp hab
    have d3 := (mem_out.mp d1).2.2
    refine (hUm _).mpr ⟨mem_out.mpr ⟨hb, ⟨hYA ha, fun hh => hIY a hh ha⟩, ?_⟩, Or.inl ⟨ha, ?_⟩⟩
    · rw [hA.symm]; exact d3
    · rcases d2 with ⟨-, d2⟩ | ⟨d2, -⟩
      · exact d2
      · exact absurd d2 (hYB b hb)
  have tU : ∀ z ∈ B, tgt U z = g p z + g q z := by
    intro z hz
    rw [← tP z hz, ← tQ z hz, tgt, tgt, tgt, ← Finset.card_union_of_disjoint, ← Finset.filter_union]
    · congr 2
      rw [← Finset.inter_union_distrib_left, hQ, Finset.union_sdiff_of_subset hPO,
        Finset.inter_eq_left.mpr hUO]
    · refine Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun e a b => ?_)
      exact hPQ e (Finset.mem_inter.mp a).2 (Finset.mem_inter.mp b).2
  let w : V → V → ℕ := fun x y =>
    if x ∈ I then (if y ∈ Y then m x y - c x y else 0)
    else if y ∈ I then (if x ∈ Y then m x y - c y x else 0)
    else if x ∈ Y then (if (x, y) ∈ U then 1 else 0)
    else if y ∈ Y then (if (y, x) ∈ U then 1 else 0)
    else g x y
  have hsplit : ∀ f : V → ℕ, ∑ y ∈ A, f y = ∑ y ∈ I, f y + (∑ y ∈ Y, f y + ∑ y ∈ B, f y) := by
    intro f
    rw [← Finset.sum_sdiff (Finset.union_subset hIA hYA), Finset.sum_union h.tight.disj, ← hB]
    omega
  have hAcase : ∀ x ∈ A, x ∈ I ∨ x ∈ Y ∨ x ∈ B := by
    intro x hx
    by_cases d1 : x ∈ I
    · exact Or.inl d1
    · by_cases d2 : x ∈ Y
      · exact Or.inr (Or.inl d2)
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hx, by simp [d1, d2]⟩))
  have sumI : ∀ x ∈ I, ∑ y ∈ A, w x y = 0 ∨ ∑ y ∈ A, w x y = 3 := by
    intro x hx
    have d1 : ∑ y ∈ A, w x y = ∑ y ∈ Y, (m x y - c x y) := by
      rw [← Finset.sum_subset hYA fun y _ hyY => by simp [w, hx, hyY]]
      exact Finset.sum_congr rfl fun y hy => by simp [w, hx, hy]
    have d2 : ∑ y ∈ Y, (m x y - c x y) + ∑ y ∈ Y, c x y = 4 := by
      rw [← Finset.sum_add_distrib, ← hA.deg x (hIA hx), Finset.sum_congr rfl fun y hy =>
        Nat.sub_add_cancel (c1 x hx y hy)]
      refine Finset.sum_subset hYA fun y hyA hyY => ?_
      by_contra hne
      apply hyY; rw [h.tight.nb]; exact mem_nb.mpr ⟨hyA, x, hx, by omega⟩
    rcases c2 x hx with d3 | d3 <;> omega
  have hsrcU : ∀ y ∈ Y, ∑ z ∈ A \ I, (if (y, z) ∈ U then 1 else 0) = src U y := by
    intro y hy
    rw [← Finset.card_filter, src]
    refine Finset.card_bij (fun z _ => (y, z)) ?_ ?_ ?_
    · intro z hz; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2, rfl⟩
    · intro a _ b _ hab; exact congrArg Prod.snd hab
    · intro e he
      obtain ⟨e1, e2⟩ := Finset.mem_filter.mp he
      have e3 := (mem_out.mp (hUO e1)).2.1
      refine ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr e3, ?_⟩, ?_⟩
      · rw [← e2]; exact e1
      · rw [← e2]
  have sumY : ∀ y ∈ Y, ∑ z ∈ A, w y z + (∑ x ∈ I, c x y + src (O \ U) y) = 4 ∧
      src U y ≤ ∑ z ∈ A, w y z := by
    intro y hy
    have hyI : y ∉ I := fun hh => hIY y hh hy
    have d1 : ∑ z ∈ A, w y z = ∑ x ∈ I, (m x y - c x y) + src U y := by
      rw [← hsrcU y hy, ← Finset.sum_sdiff hIA, add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun x hx => by simp [w, hyI, hx, hy, hA.symm y x]
      · exact Finset.sum_congr rfl fun z hz => by
          simp [w, hyI, (Finset.mem_sdiff.mp hz).2, hy]
    have d2 : ∑ x ∈ I, (m x y - c x y) + ∑ x ∈ I, c x y = ∑ x ∈ I, m x y := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (c1 x hx y hy)
    have d3 := h.tight.src_add hA h.simple hy
    have d4 := src_sdiff hUO y
    rw [← hO] at d3
    omega
  have sumB : ∀ z ∈ B, ∑ y ∈ A, w z y = ∑ y ∈ small A I Y p q, g z y := by
    intro z hz
    obtain ⟨z1, z2, z3, -, -⟩ := hBm z hz
    rw [hsplit, h.sum_small, gs z p, gs z q, ← hB, ← add_assoc (g p z), ← tU z hz]
    have d1 : ∑ y ∈ I, w z y = 0 := Finset.sum_eq_zero fun y hy => by simp [w, z2, z3, hy]
    have d2 : ∑ y ∈ Y, w z y = tgt U z := by
      have : ∀ y ∈ Y, w z y = if (y, z) ∈ U then 1 else 0 := fun y hy => by
        have : y ∉ I := fun hh => hIY y hh hy
        simp [w, z2, z3, hy, this]
      rw [Finset.sum_congr rfl this, ← Finset.card_filter, tgt]
      refine Finset.card_bij (fun y _ => (y, z)) ?_ ?_ ?_
      · intro y hy; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩
      · intro a _ b _ hab; exact congrArg Prod.fst hab
      · intro e he
        obtain ⟨e1, e2⟩ := Finset.mem_filter.mp he
        have e3 := (mem_out.mp (hUO e1)).1
        refine ⟨e.1, Finset.mem_filter.mpr ⟨e3, ?_⟩, ?_⟩
        · rw [← e2]; exact e1
        · rw [← e2]
    have d3 : ∑ y ∈ B, w z y = ∑ y ∈ B, g z y := Finset.sum_congr rfl fun y hy => by
      obtain ⟨-, y2, y3, -, -⟩ := hBm y hy
      simp [w, z2, z3, y2, y3]
    rw [d1, d2, d3, zero_add]
  have sumY' : ∀ y ∈ Y, ∑ z ∈ A, w y z = 0 ∨ ∑ z ∈ A, w y z = 3 := by
    intro y hy
    have := (sumY y hy).1
    rcases c3 y hy with d | d <;> omega
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases d1 : x ∈ I <;> by_cases d2 : y ∈ I
    · simp [w, d1, d2, hIY x d1, hIY y d2]
    · by_cases d3 : y ∈ Y <;> simp [w, d1, d2, d3, hA.symm x y]
    · by_cases d3 : x ∈ Y <;> simp [w, d1, d2, d3, hA.symm x y]
    · by_cases d3 : x ∈ Y <;> by_cases d4 : y ∈ Y
      · have : (x, y) ∈ U ↔ (y, x) ∈ U := ⟨hUs x d3 y d4, hUs y d4 x d3⟩
        simp [w, d1, d2, d3, d4, this]
      · simp [w, d1, d2, d3, d4]
      · simp [w, d1, d2, d3, d4]
      · simp [w, d1, d2, d3, d4, gs x y]
  · intro x y
    have hUm1 : ∀ a b, (a, b) ∈ U → 1 ≤ m a b := fun a b hab => (mem_out.mp (hUO hab)).2.2
    dsimp only [w]
    split_ifs with d1 d2 d3 d4 d5 d6 d7 d8
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _
    · exact hUm1 x y d6
    · exact Nat.zero_le _
    · rw [hA.symm]; exact hUm1 y x d8
    · exact Nat.zero_le _
    · refine (gle x y).trans (le_of_eq ?_)
      have e1 : x ≠ p := fun hh => d1 (hh ▸ h.hp)
      have e2 : x ≠ q := fun hh => d1 (hh ▸ h.hq)
      have e3 : y ≠ p := fun hh => d3 (hh ▸ h.hp)
      have e4 : y ≠ q := fun hh => d3 (hh ▸ h.hq)
      simp [Setup.red', red, e1, e2, e3, e4]
  · intro x hx
    rcases hAcase x hx with d | d | d
    · exact sumI x d
    · exact sumY' x d
    · rw [sumB x d]; exact gdeg x (hBS x d)
  · -- something is used
    have hused : U.Nonempty → ∃ x ∈ A, ∑ y ∈ A, w x y = 3 := by
      rintro ⟨e, he⟩
      have e1 := (mem_out.mp (hUO he)).1
      have e2 : 0 < src U e.1 := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
      refine ⟨e.1, hYA e1, (sumY' e.1 e1).resolve_left fun hh => ?_⟩
      have := (sumY e.1 e1).2
      omega
    rcases Finset.mem_insert.mp hx₀ with rfl | hx₁
    · exact hused (Finset.card_pos.mp (by omega))
    · rcases Finset.mem_insert.mp hx₁ with rfl | hx₁
      · exact hused (Finset.card_pos.mp (by omega))
      · exact ⟨x₀, hBA hx₁, by rw [sumB x₀ hx₁]; exact gx₀⟩

end lift

section prime

variable [DecidableEq V] {m : V → V → ℕ} {A I Y S : Finset V}

/-- Two pairings of disjoint sets. -/
private lemma Pairs.union {B C : Finset V} {f g : V → V} (hf : Pairs B m f) (hg : Pairs C m g)
    (hd : Disjoint B C) : ∃ k, Pairs (B ∪ C) m k := by
  refine ⟨fun x => if x ∈ B then f x else g x, fun x hx => ?_⟩
  by_cases h1 : x ∈ B
  · obtain ⟨a, b, c, d⟩ := hf x h1
    simp only [h1, a, ↓reduceIte]
    exact ⟨Finset.mem_union_left _ a, b, c, d⟩
  · obtain ⟨a, b, c, d⟩ := hg x ((Finset.mem_union.mp hx).resolve_left h1)
    have h2 : g x ∉ B := fun hh => Finset.disjoint_left.mp hd hh a
    simp only [h1, h2, ↓reduceIte]
    exact ⟨Finset.mem_union_right _ a, b, c, d⟩

private lemma Tight.sum_rest (h : Tight A m I Y) (hA : IsFour A m)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1) :
    wt m Y Y + ∑ z ∈ A \ (I ∪ Y), tgt (Out A m I Y) z = 8 := by
  rw [h.wt_inner hs, out_split (Finset.Subset.refl _), h.card_out hA hs]

/-- If `A` splits into a set `J` without inner weight and a set `Y` with `|J| + 1` elements and
inner weight `4`, then some `far A m y` can be paired up. -/
private lemma far_of_bipartite {J : Finset V} (hA : IsFour A m)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1) (hJi : Ind m J) (hJY : Disjoint J Y) (hJYA : J ∪ Y = A)
    (hYc : Y.card = J.card + 1) (hYY : wt m Y Y = 4) (hd2 : ∀ y ∈ Y, ∑ b ∈ Y, m y b ≤ 2)
    (hmin : ∀ S ⊆ J, S.Nonempty → S.card + 1 < J.card → S.card + 3 ≤ (Nb A m S).card) :
    ∃ y ∈ Y, ∃ f, Pairs (far A m y) m f := by
  classical
  have hJA : J ⊆ A := hJYA ▸ Finset.subset_union_left
  have hYA : Y ⊆ A := hJYA ▸ Finset.subset_union_right
  have hdeg : ∀ y ∈ Y, ∑ x ∈ J, m x y + ∑ b ∈ Y, m y b = 4 := by
    intro y hy
    rw [← hA.deg y (hYA hy), ← hJYA, Finset.sum_union hJY]
    congr 1
    exact Finset.sum_congr rfl fun x _ => hA.symm x y
  have hsJ : ∀ y ∈ Y, (J.filter fun x => m x y = 0).card + ∑ x ∈ J, m x y = J.card := fun y hy =>
    card_unjoined fun x hx => hs x (hJA hx) y (hYA hy)
  have hsY : ∀ y ∈ Y, (Y.filter fun b => m y b = 0).card + ∑ b ∈ Y, m y b = Y.card := fun y hy =>
    card_zero_add (t := fun b => m y b) fun b hb => hs y (hYA hy) b (hYA hb)
  -- the elements that are not joined to `y`
  have hfar : ∀ y ∈ Y, far A m y =
      (J.filter fun x => m x y = 0) ∪ ((Y.filter fun b => m y b = 0).erase y) := by
    intro y hy
    ext x
    have hyJ : y ∉ J := fun hh => Finset.disjoint_left.mp hJY hh hy
    have e1 : x ∈ A ↔ x ∈ J ∨ x ∈ Y := by rw [← hJYA, Finset.mem_union]
    have e2 : x ∈ J → x ≠ y := fun hh h' => hyJ (h' ▸ hh)
    simp only [far, Finset.mem_filter, Finset.mem_union, Finset.mem_erase, e1, hA.symm x y]
    tauto
  -- small subsets of `J` have many neighbours in `Y`
  have hnb : ∀ y ∈ Y, ∀ S ⊆ J.filter (fun x => m x y = 0), S.Nonempty → S.card + 1 < J.card →
      S.card + 3 ≤ (Nb Y m S).card ∧ y ∉ Nb Y m S := by
    intro y _ S hS hSn hSc
    have hSJ : S ⊆ J := hS.trans (Finset.filter_subset _ _)
    have e1 := hmin S hSJ hSn hSc
    have e2 : Nb A m S ⊆ Nb Y m S := by
      intro z hz
      obtain ⟨z1, x, hx, hxz⟩ := mem_nb.mp hz
      refine mem_nb.mpr ⟨?_, x, hx, hxz⟩
      rw [← hJYA] at z1
      refine (Finset.mem_union.mp z1).resolve_left fun hh => ?_
      rw [hJi x (hSJ hx) z hh] at hxz; omega
    refine ⟨e1.trans (Finset.card_le_card e2), fun hh => ?_⟩
    obtain ⟨-, x, hx, hxy⟩ := mem_nb.mp hh
    rw [(Finset.mem_filter.mp (hS hx)).2] at hxy; omega
  -- pair up a part of `J` with a part of `Y`
  have hmatch : ∀ y ∈ Y, ∀ E ⊆ Y, y ∉ E → E.card ≤ 3 → 1 ≤ ∑ b ∈ Y, m y b →
      ∑ b ∈ Y, m y b ≤ 2 → ∑ x ∈ J, m x y = E.card →
      ∃ f, Pairs ((J.filter fun x => m x y = 0) ∪ (Y \ insert y E)) m f := by
    intro y hy E hE hyE hE3 hd1 hd2 hdE
    have e1 := hsJ y hy
    have e2 : (Y \ insert y E).card + (E.card + 1) = Y.card := by
      rw [← Finset.card_insert_of_notMem hyE]
      exact Finset.card_sdiff_add_card_eq_card (Finset.insert_subset hy hE)
    have e3 := hdeg y hy
    refine pairs_of_hall hA.symm (hJY.mono (Finset.filter_subset _ _) Finset.sdiff_subset)
      (by omega) fun S hS hSn => ?_
    have e4 := Finset.card_le_card hS
    obtain ⟨e5, e6⟩ := hnb y hy S hS hSn (by omega)
    have e7 : (Nb Y m S).card ≤ (Nb (Y \ insert y E) m S).card + E.card := by
      refine (Finset.card_le_card (t := Nb (Y \ insert y E) m S ∪ E) fun z hz => ?_).trans
        (Finset.card_union_le _ _)
      by_cases hzE : z ∈ E
      · exact Finset.mem_union_right _ hzE
      · obtain ⟨z1, z2⟩ := mem_nb.mp hz
        refine Finset.mem_union_left _ (mem_nb.mpr ⟨Finset.mem_sdiff.mpr ⟨z1, fun hh => ?_⟩, z2⟩)
        rcases Finset.mem_insert.mp hh with rfl | hh
        · exact e6 hz
        · exact hzE hh
    omega
  -- an element of `Y` with weight `1` to `b` has no weight to the others
  have hone : ∀ y ∈ Y, ∀ b ∈ Y, ∀ b' ∈ Y, b ≠ b' → 0 < m y b → 0 < m y b' →
      2 ≤ ∑ b ∈ Y, m y b := by
    intro y _ b hb b' hb' hne h1 h2
    have e1 : m y b + ∑ x ∈ Y.erase b, m y x = ∑ x ∈ Y, m y x := Finset.add_sum_erase Y _ hb
    have e2 : m y b' ≤ ∑ x ∈ Y.erase b, m y x := Finset.single_le_sum (f := fun x => m y x)
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne.symm, hb'⟩)
    omega
  have hYYs : ∑ y ∈ Y, ∑ b ∈ Y, m y b = 4 := hYY
  by_cases hA2 : ∃ y ∈ Y, ∑ b ∈ Y, m y b = 2
  · obtain ⟨y, hy, hy2⟩ := hA2
    set E := Y.filter fun b => ¬ m y b = 0 with hE
    have hEY : E ⊆ Y := Finset.filter_subset _ _
    have hyE : y ∉ E := fun hh => (Finset.mem_filter.mp hh).2 (hA.loopless y)
    have hEc : E.card = 2 := by
      have e1 := hsY y hy
      have e2 : (Y.filter fun b => m y b = 0).card + E.card = Y.card := by
        rw [hE, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
          Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun b _ => by split_ifs <;> omega
      omega
    have e3 := hdeg y hy
    refine ⟨y, hy, ?_⟩
    have e4 : far A m y = (J.filter fun x => m x y = 0) ∪ (Y \ insert y E) := by
      rw [hfar y hy]
      congr 1
      ext b
      simp only [hE, Finset.mem_erase, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert]
      tauto
    rw [e4]
    exact hmatch y hy E hEY hyE (by omega) (by omega) (by omega) (by omega)
  · have hd1 : ∀ y ∈ Y, ∑ b ∈ Y, m y b ≤ 1 := fun y hy => by
      have := hd2 y hy
      by_contra hh
      exact hA2 ⟨y, hy, by omega⟩
    -- two disjoint inner pairs
    have hpos : ∀ y ∈ Y, 0 < ∑ b ∈ Y, m y b → ∃ b ∈ Y, 0 < m y b := by
      intro y _ h0
      by_contra hh
      push Not at hh
      rw [Finset.sum_eq_zero fun b hb => Nat.le_zero.mp (hh b hb)] at h0
      omega
    obtain ⟨y, hy, hy0⟩ : ∃ y ∈ Y, 0 < ∑ b ∈ Y, m y b := by
      by_contra hh
      push Not at hh
      rw [Finset.sum_eq_zero fun b hb => Nat.le_zero.mp (hh b hb)] at hYYs
      omega
    obtain ⟨y', hy', hyy'⟩ := hpos y hy hy0
    have hne : y' ≠ y := fun hh => by rw [hh, hA.loopless] at hyy'; omega
    obtain ⟨u, hu, hu0⟩ : ∃ u ∈ (Y.erase y).erase y', 0 < ∑ b ∈ Y, m u b := by
      by_contra hh
      push Not at hh
      rw [← Finset.add_sum_erase Y _ hy, ← Finset.add_sum_erase (Y.erase y) _
        (Finset.mem_erase.mpr ⟨hne, hy'⟩), Finset.sum_eq_zero fun b hb => Nat.le_zero.mp (hh b hb)]
        at hYYs
      have e1 := hd1 y hy
      have e2 := hd1 y' hy'
      omega
    obtain ⟨u1, u2⟩ := Finset.mem_erase.mp hu
    obtain ⟨u3, u4⟩ := Finset.mem_erase.mp u2
    obtain ⟨v, hv, huv⟩ := hpos u u4 hu0
    have huv' : u ≠ v := fun hh => by rw [hh, hA.loopless] at huv; omega
    have hvy : v ≠ y := fun hh => by
      have e1 := hone y hy y' hy' u u4 u1.symm hyy' (by rw [hA.symm, ← hh]; exact huv)
      have e2 := hd1 y hy
      omega
    have hvy' : v ≠ y' := fun hh => by
      have e1 := hone y' hy' y hy u u4 u3.symm (by rw [hA.symm]; exact hyy')
        (by rw [hA.symm, ← hh]; exact huv)
      have e2 := hd1 y' hy'
      omega
    set E : Finset V := {y', u, v} with hE
    have hEc : E.card = 3 := Finset.card_eq_three.mpr ⟨y', u, v, u1.symm, hvy'.symm, huv', rfl⟩
    have hEm : ∀ x, x ∈ E ↔ x = y' ∨ x = u ∨ x = v := fun x => by simp [hE]
    have hEY : E ⊆ Y := by
      intro x hx
      rcases (hEm x).mp hx with rfl | rfl | rfl <;> assumption
    have hyE : y ∉ E := fun hh => by
      rcases (hEm y).mp hh with a | a | a
      · exact hne a.symm
      · exact u3 a.symm
      · exact hvy a.symm
    have e3 := hdeg y hy
    have e4 := hd1 y hy
    obtain ⟨f, hf⟩ := hmatch y hy E hEY hyE (by omega) (by omega) (by omega) (by omega)
    have hg : Pairs {u, v} m (fun x => if x = u then v else u) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [huv'.symm, huv]
      · rw [Finset.mem_singleton.mp hx]
        simp only [huv'.symm, ↓reduceIte]
        exact ⟨by simp, trivial, huv', by rw [hA.symm]; exact huv⟩
    have hdis : Disjoint ((J.filter fun x => m x y = 0) ∪ (Y \ insert y E)) {u, v} := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      have hxE : x ∈ E ∧ x ∈ Y := by
        rcases Finset.mem_insert.mp hx' with rfl | hx'
        · exact ⟨(hEm _).mpr (Or.inr (Or.inl rfl)), u4⟩
        · rw [Finset.mem_singleton.mp hx']; exact ⟨(hEm _).mpr (Or.inr (Or.inr rfl)), hv⟩
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.disjoint_left.mp hJY (Finset.mem_filter.mp hx).1 hxE.2
      · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem hxE.1)
    obtain ⟨k, hk⟩ := hf.union hg hdis
    refine ⟨y, hy, k, ?_⟩
    have e5 : far A m y = ((J.filter fun x => m x y = 0) ∪ (Y \ insert y E)) ∪ {u, v} := by
      rw [hfar y hy, Finset.union_assoc]
      congr 1
      ext b
      have e6 : b ∈ Y → b ≠ y' → m y b = 0 := fun hb hby => by
        by_contra hh
        have := hone y hy b hb y' hy' hby (by omega) hyy'
        omega
      have e7 : b = y' → ¬ m y b = 0 := fun hh => by rw [hh]; omega
      have e8 : b = u → b ∈ Y ∧ b ≠ y ∧ b ≠ y' := fun hh => by rw [hh]; exact ⟨u4, u3, u1⟩
      have e9 : b = v → b ∈ Y ∧ b ≠ y ∧ b ≠ y' := fun hh => by rw [hh]; exact ⟨hv, hvy, hvy'⟩
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_union, Finset.mem_singleton, hEm]
      tauto
    rw [e5]; exact hk

/-- If the weight inside `Y` is at least `4`, then some `far A m v` can be paired up. -/
private lemma Tight.inner_le (h : Tight A m I Y) (hA : IsFour A m) (hc : Conn A m)
    (hodd : Odd A.card) (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1)
    (h6 : ∀ S ⊆ A, 2 ≤ S.card → S.card + 2 ≤ A.card → 6 ≤ wt m S (A \ S))
    (hbad : ∀ v ∈ A, ¬ ∃ f, Pairs (far A m v) m f) : wt m Y Y ≤ 2 := by
  classical
  by_contra hlt
  set B := A \ (I ∪ Y) with hB
  have hBA : B ⊆ A := Finset.sdiff_subset
  have h1 := h.card_rest
  have h2 := h.sum_rest hA hs
  rw [← hB] at h1 h2
  have hI2 := h.two
  have hYA := h.sub'
  have hBo : Odd B.card := by
    obtain ⟨r, hr⟩ := hodd; exact ⟨r - I.card - 1, by omega⟩
  have h3 := h.cut_out hA hs (T := B) (Finset.Subset.refl _)
  rw [← hB, Finset.sdiff_self] at h3
  have h4 : wt m B ∅ = 0 := by simp [wt]
  have h5 := hc B hBA (Finset.card_pos.mp hBo.pos) (fun hh => by rw [hh] at h1; omega)
  obtain ⟨r, hr⟩ := even_wt_self hA.symm hA.loopless Y
  have hB1 : B.card = 1 := by
    by_contra hne
    have := h6 B hBA (by obtain ⟨t, ht⟩ := hBo; omega) (by omega)
    omega
  have hYY : wt m Y Y = 4 := by omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hB1
  have hwB : w ∈ B := by rw [hw]; exact Finset.mem_singleton_self w
  obtain ⟨hwA, hwIY⟩ := Finset.mem_sdiff.mp hwB
  rw [Finset.mem_union, not_or] at hwIY
  have hw0 : ∀ x ∈ I, m w x = 0 := fun x hx => by
    by_contra hne
    apply hwIY.2; rw [h.nb]; exact mem_nb.mpr ⟨hwA, x, hx, by rw [hA.symm]; omega⟩
  -- the independent side `J`
  set J := insert w I with hJ
  have hJA : J ⊆ A := Finset.insert_subset hwA h.sub
  have hJc : J.card = I.card + 1 := Finset.card_insert_of_notMem hwIY.1
  have hJi : Ind m J := by
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with h7 | h7 <;> rcases Finset.mem_insert.mp hy with h8 | h8
    · rw [h7, h8]; exact hA.loopless _
    · rw [h7]; exact hw0 y h8
    · rw [h8, hA.symm]; exact hw0 x h7
    · exact h.ind x h7 y h8
  have hJY : Disjoint J Y := by
    rw [Finset.disjoint_left]
    intro x hx hxY
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hwIY.2 hxY
    · exact Finset.disjoint_left.mp h.disj hx hxY
  have hJYA : J ∪ Y = A := by
    ext x
    simp only [hJ, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ((rfl | hx) | hx)
      · exact hwA
      · exact h.sub hx
      · exact hYA hx
    · intro hx
      by_cases a : x ∈ I ∪ Y
      · rcases Finset.mem_union.mp a with a | a
        · exact Or.inl (Or.inr a)
        · exact Or.inr a
      · have : x ∈ B := Finset.mem_sdiff.mpr ⟨hx, a⟩
        rw [hw, Finset.mem_singleton] at this
        exact Or.inl (Or.inl this)
  have hd2 : ∀ y ∈ Y, ∑ b ∈ Y, m y b ≤ 2 := by
    intro y hy
    have e1 : ∑ x ∈ J, m x y + ∑ b ∈ Y, m y b = 4 := by
      rw [← hA.deg y (hYA hy), ← hJYA, Finset.sum_union hJY]
      congr 1
      exact Finset.sum_congr rfl fun x _ => hA.symm x y
    have e2 := h.inner y hy
    rw [hJ, Finset.sum_insert hwIY.1] at e1
    omega
  have hYc := h.card
  obtain ⟨y, hy, hf⟩ := far_of_bipartite hA hs hJi hJY hJYA (by omega) hYY hd2
    fun S hS hSn hSc => h.min S (hS.trans hJA) hSn
      (fun a ha b hb => hJi a (hS ha) b (hS hb)) (by omega)
  exact hbad y (hYA hy) hf

/-- Elements outside the block receive few outer pairs. -/
private lemma Tight.outer_le (h : Tight A m I Y) (hA : IsFour A m)
    (hodd : Odd A.card) (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1)
    (h6 : ∀ S ⊆ A, 2 ≤ S.card → S.card + 2 ≤ A.card → 6 ≤ wt m S (A \ S))
    (h2 : wt m Y Y ≤ 2) {z : V} (hz : z ∈ A \ (I ∪ Y)) :
    wt m Y Y + 2 * tgt (Out A m I Y) z ≤ 6 := by
  classical
  set B := A \ (I ∪ Y) with hB
  have hBA : B ⊆ A := Finset.sdiff_subset
  have h1 := h.card_rest
  have h3 := h.sum_rest hA hs
  rw [← hB] at h1 h3
  have hI2 := h.two
  have hBo : Odd B.card := by
    obtain ⟨r, hr⟩ := hodd; exact ⟨r - I.card - 1, by omega⟩
  obtain ⟨z1, z2⟩ := Finset.mem_sdiff.mp hz
  rw [Finset.mem_union, not_or] at z2
  have hdegz : tgt (Out A m I Y) z + ∑ y ∈ B, m z y = 4 := by
    have := h.cut_out hA hs (T := {z}) (Finset.singleton_subset_iff.mpr hz)
    rw [Finset.sum_singleton] at this
    have e1 := wt_deg hA (Finset.singleton_subset_iff.mpr z1)
    rw [wt_split {z} (Finset.singleton_subset_iff.mpr z1)] at e1
    have e2 : wt m {z} {z} = 0 := by simp [wt, hA.loopless]
    have e3 : wt m {z} (B \ {z}) = ∑ y ∈ B, m z y := by
      unfold wt
      rw [Finset.sum_singleton, Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase B _ hz,
        hA.loopless, zero_add]
    rw [← hB, e3] at this
    rw [Finset.card_singleton] at e1
    omega
  have hE : B.erase z = B \ {z} := (Finset.sdiff_singleton_eq_erase z B).symm
  have hEc := Finset.card_erase_of_mem hz
  have hEB : B.erase z ⊆ B := Finset.erase_subset _ _
  have e1 := h.cut_out hA hs hEB
  have e2 : B \ B.erase z = {z} := by
    rw [hE, Finset.sdiff_sdiff_eq_self (Finset.singleton_subset_iff.mpr hz)]
  rw [← hB, e2] at e1
  have e3 : wt m (B.erase z) {z} = ∑ y ∈ B, m z y := by
    unfold wt
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_singleton _ _, ← Finset.add_sum_erase B _ hz,
      hA.loopless, zero_add]
    exact Finset.sum_congr rfl fun x _ => hA.symm x z
  have e4 := Finset.add_sum_erase B (tgt (Out A m I Y)) hz
  rcases Nat.eq_zero_or_pos (B.erase z).card with h0 | h0
  · rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.sum_empty] at e4
    omega
  · have := h6 (B.erase z) (hEB.trans hBA) (by obtain ⟨r, hr⟩ := hBo; omega) (by omega)
    omega

/-- If only three elements lie outside the block and `c` is joined to the other two, then
`far A m c` can be paired up. -/
private lemma Tight.far_of_three (h : Tight A m I Y) (hA : IsFour A m)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1) {z z' c : V} (hcB : c ∈ A \ (I ∪ Y))
    (hB : ∀ x ∈ A \ (I ∪ Y), x = z ∨ x = z' ∨ x = c) (hzc : m c z ≠ 0) (hzc' : m c z' ≠ 0)
    (hc2 : ∑ y ∈ Y, m c y = 2) : ∃ f, Pairs (far A m c) m f := by
  classical
  have hYA := h.sub'
  obtain ⟨c1, c2⟩ := Finset.mem_sdiff.mp hcB
  rw [Finset.mem_union, not_or] at c2
  have hcY : (Y.filter fun y => m c y = 0).card + ∑ y ∈ Y, m c y = Y.card :=
    card_zero_add (t := fun y => m c y) fun y hy => hs c c1 y (hYA hy)
  have hYc := h.card
  have hYc2 : (Y.filter fun y => m c y = 0).card + (Y.filter fun y => ¬ m c y = 0).card =
      Y.card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> omega
  have hcI : ∀ x ∈ I, m c x = 0 := fun x hx => by
    by_contra hh
    apply c2.2; rw [h.nb]; exact mem_nb.mpr ⟨c1, x, hx, by rw [hA.symm]; omega⟩
  have hfar : far A m c = I ∪ Y.filter fun y => m c y = 0 := by
    ext x
    have f1 : x ∈ I → x ∈ A ∧ x ≠ c ∧ m c x = 0 := fun hh =>
      ⟨h.sub hh, fun h' => c2.1 (h' ▸ hh), hcI x hh⟩
    have f2 : x ∈ Y → x ∈ A ∧ x ≠ c := fun hh => ⟨hYA hh, fun h' => c2.2 (h' ▸ hh)⟩
    have f3 : x ∈ A → x ∈ I ∨ x ∈ Y ∨ x = z ∨ x = z' ∨ x = c := by
      intro hx
      by_cases a : x ∈ I ∪ Y
      · rcases Finset.mem_union.mp a with a | a
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (hB x (Finset.mem_sdiff.mpr ⟨hx, a⟩)))
    have f4 : x = z → ¬ m c x = 0 := fun hh => hh ▸ hzc
    have f5 : x = z' → ¬ m c x = 0 := fun hh => hh ▸ hzc'
    simp only [far, Finset.mem_filter, Finset.mem_union]
    tauto
  rw [hfar]
  refine pairs_of_hall hA.symm (h.disj.mono_right (Finset.filter_subset _ _)) (by omega)
    fun S hS hSn => ?_
  have k1 := h.sur hS hSn
  have k2 := nb_le_filter (m := m) (Y := Y) (S := S) (fun y => m c y = 0)
    (Y.filter fun y => ¬ m c y = 0) fun y hy hyE => by
      by_contra hh; exact hyE (Finset.mem_filter.mpr ⟨(mem_nb.mp hy).1, hh⟩)
  omega

/-- At most one element outside the block receives three outer pairs. -/
private lemma Tight.outer_uniq (h : Tight A m I Y) (hA : IsFour A m) (hc : Conn A m)
    (hodd : Odd A.card) (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1)
    (h6 : ∀ S ⊆ A, 2 ≤ S.card → S.card + 2 ≤ A.card → 6 ≤ wt m S (A \ S))
    (hbad : ∀ v ∈ A, ¬ ∃ f, Pairs (far A m v) m f)
    (hout : ∀ z ∈ A \ (I ∪ Y), wt m Y Y + 2 * tgt (Out A m I Y) z ≤ 6) {z z' : V}
    (hz : z ∈ A \ (I ∪ Y)) (hz' : z' ∈ A \ (I ∪ Y)) (h3 : 3 ≤ tgt (Out A m I Y) z)
    (h3' : 3 ≤ tgt (Out A m I Y) z') : z = z' := by
  classical
  by_contra hne
  have g1 := hout z hz
  have g2 := hout z' hz'
  set B := A \ (I ∪ Y) with hB
  have hBA : B ⊆ A := Finset.sdiff_subset
  have h1 := h.card_rest
  have h2 := h.sum_rest hA hs
  rw [← hB] at h1 h2
  have hI2 := h.two
  have hYA := h.sub'
  have hBo : Odd B.card := by
    obtain ⟨r, hr⟩ := hodd; exact ⟨r - I.card - 1, by omega⟩
  -- degrees inside `B`
  have hdeg : ∀ w ∈ B, tgt (Out A m I Y) w + ∑ y ∈ B, m w y = 4 := by
    intro w hw
    have := h.cut_out hA hs (T := {w}) (Finset.singleton_subset_iff.mpr hw)
    rw [Finset.sum_singleton] at this
    have e1 := wt_deg hA (Finset.singleton_subset_iff.mpr (hBA hw))
    rw [wt_split {w} (Finset.singleton_subset_iff.mpr (hBA hw))] at e1
    have e2 : wt m {w} {w} = 0 := by simp [wt, hA.loopless]
    have e3 : wt m {w} (B \ {w}) = ∑ y ∈ B, m w y := by
      unfold wt
      rw [Finset.sum_singleton, Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase B _ hw,
        hA.loopless, zero_add]
    rw [← hB, e3] at this
    rw [Finset.card_singleton] at e1
    omega
  have hz'e : z' ∈ B.erase z := Finset.mem_erase.mpr ⟨fun hh => hne hh.symm, hz'⟩
  have hze' : z ∈ B.erase z' := Finset.mem_erase.mpr ⟨hne, hz⟩
  set T := (B.erase z).erase z' with hT
  have hTB : T ⊆ B := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hTc : T.card + 2 = B.card := by
    have e1 := Finset.card_erase_of_mem hz
    have e2 := Finset.card_erase_of_mem hz'e
    rw [← hT] at e2
    have e3 := Finset.card_pos.mpr ⟨z', hz'e⟩
    have e4 := Finset.card_pos.mpr ⟨z, hz⟩
    omega
  have hsplit : ∀ f : V → ℕ, ∑ y ∈ B, f y = f z + (f z' + ∑ y ∈ T, f y) := fun f => by
    rw [← Finset.add_sum_erase B f hz, ← Finset.add_sum_erase (B.erase z) f hz'e]
  have hBT : B \ T = {z, z'} := by
    ext x
    simp only [hT, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, b⟩; tauto
    · rintro (rfl | rfl)
      · exact ⟨hz, by tauto⟩
      · exact ⟨hz', by tauto⟩
  have e1 := h.cut_out hA hs hTB
  rw [← hB, hBT] at e1
  have e2 : wt m T {z, z'} = ∑ y ∈ T, m z y + ∑ y ∈ T, m z' y := by
    unfold wt
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_pair hne, Finset.sum_add_distrib]
    exact congrArg₂ _ (Finset.sum_congr rfl fun x _ => hA.symm x z)
      (Finset.sum_congr rfl fun x _ => hA.symm x z')
  have e3 := hsplit (tgt (Out A m I Y))
  have e4 := hdeg z hz
  have e5 := hdeg z' hz'
  rw [hsplit, hA.loopless] at e4
  rw [hsplit, hA.loopless, hA.symm z' z] at e5
  have hTo : Odd T.card := by obtain ⟨r, hr⟩ := hBo; exact ⟨r - 1, by omega⟩
  have e6 := hc T (hTB.trans hBA) (Finset.card_pos.mp hTo.pos) (fun hh => by rw [hh] at hTc; omega)
  have hT1 : T.card = 1 := by
    by_contra hh
    have := h6 T (hTB.trans hBA) (by obtain ⟨t, ht⟩ := hTo; omega) (by omega)
    omega
  obtain ⟨c, hcT⟩ := Finset.card_eq_one.mp hT1
  have hcTm : c ∈ T := by rw [hcT]; exact Finset.mem_singleton_self c
  have hcB := hTB hcTm
  have hsT : ∀ f : V → ℕ, ∑ y ∈ T, f y = f c := fun f => by rw [hcT, Finset.sum_singleton]
  rw [hsT] at e1 e3 e4 e5
  rw [hsT, hsT] at e2
  obtain ⟨c1, c2⟩ := Finset.mem_sdiff.mp hcB
  rw [Finset.mem_union, not_or] at c2
  refine hbad c c1 (h.far_of_three hA hs (z := z) (z' := z') hcB (fun x hx => ?_) ?_ ?_ ?_)
  · by_cases a2 : x ∈ T
    · rw [hcT, Finset.mem_singleton] at a2; exact Or.inr (Or.inr a2)
    · have : x ∈ B \ T := Finset.mem_sdiff.mpr ⟨hx, a2⟩
      rw [hBT, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with a | a
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
  · rw [hA.symm]; omega
  · rw [hA.symm]; omega
  · rw [Finset.sum_congr rfl fun y _ => hA.symm c y, ← tgt_out hs hYA
      (Finset.mem_sdiff.mpr ⟨c1, c2.1⟩)]
    omega

/-- The prime step. -/
private lemma cubic_of_prime (hA : IsFour A m) (hc : Conn A m) (hodd : Odd A.card)
    (hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1)
    (h6 : ∀ S ⊆ A, 2 ≤ S.card → S.card + 2 ≤ A.card → 6 ≤ wt m S (A \ S))
    (ih : ∀ (A' : Finset V) (m' : V → V → ℕ), A'.card < A.card → IsFour A' m' → Conn A' m' →
      Odd A'.card → 3 ≤ A'.card → OneDouble A' m' → HasCubic A' m') : HasCubic A m := by
  by_cases hgood : ∃ v ∈ A, ∃ f, Pairs (far A m v) m f
  · obtain ⟨v, hv, f, hf⟩ := hgood
    exact cubic_of_far hA hs hv hf
  · have hbad : ∀ v ∈ A, ¬ ∃ f, Pairs (far A m v) m f := fun v hv hh => hgood ⟨v, hv, hh⟩
    obtain ⟨I, Y, hT⟩ := exists_tight_block hA hs (exists_tight hA hc hodd hs h6 hbad)
    have h2 := hT.inner_le hA hc hodd hs h6 hbad
    have hout := fun z (hz : z ∈ A \ (I ∪ Y)) => hT.outer_le hA hodd hs h6 h2 hz
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hT.two
    obtain ⟨P, hP⟩ := hT.exists_split hA hs h6
    have hS : Setup A m I Y P p q := ⟨hA, hs, hT, hP, hp, hq, hpq, h2, hout,
      fun z hz z' hz' h3 h3' => hT.outer_uniq hA hc hodd hs h6 hbad hout hz hz' h3 h3'⟩
    have hc1 := hT.card_rest
    have hc2 := hS.card_small
    have hc3 := hT.two
    have hBo : Odd (A \ (I ∪ Y)).card := by
      obtain ⟨r, hr⟩ := hodd; exact ⟨r - I.card - 1, by omega⟩
    have hBp := hBo.pos
    exact hS.lift (ih _ _ (by omega) hS.isFour (hS.conn hc h6)
      (by rw [hc2]; exact hBo.add_even even_two) (by omega) hS.oneDouble)

end prime

section induction

variable [DecidableEq V] {m : V → V → ℕ} {A K : Finset V}

/-- An odd set of at least three and at most `|A| - 2` elements with cut `4`. -/
private structure OddCut (A : Finset V) (m : V → V → ℕ) (K : Finset V) : Prop where
  sub : K ⊆ A
  odd : Odd K.card
  three : 3 ≤ K.card
  add_two : K.card + 2 ≤ A.card
  cut : wt m K (A \ K) = 4

private lemma cut_pair (hA : IsFour A m) {u v : V} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) :
    wt m {u, v} (A \ {u, v}) + 2 * m u v = 8 := by
  have h1 : ({u, v} : Finset V) ⊆ A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hu
    · rw [Finset.mem_singleton.mp hx]; exact hv
  have h2 := wt_deg hA h1
  rw [wt_split {u, v} h1, Finset.card_pair huv] at h2
  have h3 : wt m {u, v} {u, v} = 2 * m u v := by
    unfold wt
    rw [Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv, hA.loopless, hA.loopless,
      hA.symm v u]
    ring
  omega

private lemma oneDouble_contr (hA : IsFour A m) (hc : Conn A m) (hodd : Odd A.card) {k : V}
    (hK : OddCut A m K) (hk : k ∈ K)
    (hmax : ∀ K', OddCut A m K' → K ⊆ K' → K'.card ≤ K.card)
    (hs : ∀ x ∈ A \ K, ∀ y ∈ A \ K, m x y ≤ 1) :
    OneDouble (insert k (A \ K)) (contr K k m) := by
  have hk' : k ∉ A \ K := fun h => (Finset.mem_sdiff.mp h).2 hk
  have hA' := contr_isFour hA hK.sub hk hK.cut
  have hck : ∀ y ∈ A \ K, contr K k m k y = ∑ z ∈ K, m z y := fun y hy => by
    have : y ≠ k := fun h => hk' (h ▸ hy)
    simp [contr, this]
  -- two different double pairs at `k` are impossible
  have main : ∀ y₁ ∈ A \ K, ∀ y₂ ∈ A \ K, 2 ≤ contr K k m k y₁ → 2 ≤ contr K k m k y₂ →
      y₁ = y₂ := by
    intro y₁ h1 y₂ h2 d1 d2
    by_contra hne
    rw [hck y₁ h1] at d1
    rw [hck y₂ h2] at d2
    obtain ⟨h1A, h1K⟩ := Finset.mem_sdiff.mp h1
    obtain ⟨h2A, h2K⟩ := Finset.mem_sdiff.mp h2
    have hsub : ({y₁, y₂} : Finset V) ⊆ A \ K := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h1
      · rw [Finset.mem_singleton.mp hx]; exact h2
    have hdis : Disjoint K {y₁, y₂} := Finset.disjoint_sdiff.mono_right hsub
    have hK'A : K ∪ {y₁, y₂} ⊆ A := Finset.union_subset hK.sub (hsub.trans Finset.sdiff_subset)
    have hR : A \ (K ∪ {y₁, y₂}) = (A \ K) \ {y₁, y₂} := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    have e1 : wt m K (A \ K) = wt m K ((A \ K) \ {y₁, y₂}) + wt m K {y₁, y₂} := by
      rw [← wt_union_right K Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
    have e2 : wt m K {y₁, y₂} = ∑ z ∈ K, m z y₁ + ∑ z ∈ K, m z y₂ := by
      unfold wt
      rw [Finset.sum_congr rfl fun z _ => Finset.sum_pair hne, Finset.sum_add_distrib]
    have e3 := cut_pair hA h1A h2A hne
    have e4 : wt m {y₁, y₂} (A \ {y₁, y₂}) =
        wt m {y₁, y₂} K + wt m {y₁, y₂} ((A \ K) \ {y₁, y₂}) := by
      rw [← wt_union_right _ (Finset.disjoint_sdiff.mono_right Finset.sdiff_subset)]
      congr 1
      ext x
      have h3 : x ∈ K → x ∈ A := fun h => hK.sub h
      have h4 : x ∈ K → x ∉ ({y₁, y₂} : Finset V) := fun h => Finset.disjoint_left.mp hdis h
      simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    have e5 : wt m {y₁, y₂} K = wt m K {y₁, y₂} := wt_comm hA.symm _ _
    have e6 : wt m (K ∪ {y₁, y₂}) (A \ (K ∪ {y₁, y₂})) =
        wt m K ((A \ K) \ {y₁, y₂}) + wt m {y₁, y₂} ((A \ K) \ {y₁, y₂}) := by
      rw [hR, wt_union_left hdis]
    have e7 := hK.cut
    have e8 := hs y₁ h1 y₂ h2
    have hcard : (K ∪ {y₁, y₂}).card = K.card + 2 := by
      rw [Finset.card_union_of_disjoint hdis, Finset.card_pair hne]
    by_cases hall : K ∪ {y₁, y₂} = A
    · have : (A \ K) \ {y₁, y₂} = ∅ := by rw [← hR, hall, Finset.sdiff_self]
      have h0 : wt m {y₁, y₂} ((A \ K) \ {y₁, y₂}) = 0 := by rw [this]; simp [wt]
      omega
    · have h5 := hc _ hK'A ⟨k, Finset.mem_union_left _ hk⟩ hall
      have h6 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hK'A, hall⟩)
      have hK' : OddCut A m (K ∪ {y₁, y₂}) := by
        refine ⟨hK'A, ?_, ?_, ?_, ?_⟩
        · rw [hcard]; exact hK.odd.add_even even_two
        · have := hK.three; omega
        · obtain ⟨r, hr⟩ := hodd
          obtain ⟨t, ht⟩ := hK.odd
          omega
        · omega
      have h7 := hmax _ hK' Finset.subset_union_left
      omega
  have hnk : ∀ x ∈ insert k (A \ K), ∀ y ∈ insert k (A \ K), 2 ≤ contr K k m x y →
      ∃ z ∈ A \ K, 2 ≤ contr K k m k z ∧ s(x, y) = s(k, z) := by
    intro x hx y hy h2
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · rw [hA'.loopless] at h2; omega
      · exact ⟨y, hy', h2, rfl⟩
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact ⟨x, hx', by rw [hA'.symm]; exact h2, Sym2.eq_swap⟩
      · have h3 : x ≠ k := fun h => hk' (h ▸ hx')
        have h4 : y ≠ k := fun h => hk' (h ▸ hy')
        have h5 := hs x hx' y hy'
        simp only [contr, h3, h4, ↓reduceIte] at h2
        omega
  intro x hx y hy x' hx' y' hy' h1 h2
  obtain ⟨z, hz, hz2, e1⟩ := hnk x hx y hy h1
  obtain ⟨z', hz', hz2', e2⟩ := hnk x' hx' y' hy' h2
  rw [e1, e2, main z hz z' hz' hz2 hz2']

/-- The outer neighbours of one end of a double pair. -/
private lemma exists_outer (hA : IsFour A m) {u v : V} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    (h2 : m u v = 2) (h1 : ∀ y ∈ A, y ≠ v → m u y ≤ 1) :
    ∃ a ∈ A \ {u, v}, ∃ b ∈ A \ {u, v}, a ≠ b ∧ m u a = 1 ∧ m u b = 1 ∧
      ∀ y ∈ A, m u y = (if y = v then 2 else 0) +
        ((if y = a then 1 else 0) + (if y = b then 1 else 0)) := by
  let N := (A \ {u, v}).filter (fun y => m u y = 1)
  have hsub : ({u, v} : Finset V) ⊆ A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hu
    · rw [Finset.mem_singleton.mp hx]; exact hv
  have hval : ∀ y ∈ A \ {u, v}, m u y = if m u y = 1 then 1 else 0 := by
    intro y hy
    obtain ⟨hyA, hy2⟩ := Finset.mem_sdiff.mp hy
    have := h1 y hyA (fun h => hy2 (by simp [h]))
    split_ifs with h <;> omega
  have hN : N.card = 2 := by
    have h3 := hA.deg u hu
    have h4 : N.card = ∑ y ∈ A \ {u, v}, m u y := by
      rw [Finset.sum_congr rfl hval, Finset.card_filter]
    rw [← Finset.sum_sdiff hsub, Finset.sum_pair huv, hA.loopless, h2, ← h4] at h3
    omega
  obtain ⟨a, b, hab, hNab⟩ := Finset.card_eq_two.mp hN
  have ha : a ∈ N := by rw [hNab]; simp
  have hb : b ∈ N := by rw [hNab]; simp
  obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
  have hav : a ≠ v := fun h => (Finset.mem_sdiff.mp ha1).2 (by simp [h])
  have hbv : b ≠ v := fun h => (Finset.mem_sdiff.mp hb1).2 (by simp [h])
  have hau : a ≠ u := fun h => (Finset.mem_sdiff.mp ha1).2 (by simp [h])
  have hbu : b ≠ u := fun h => (Finset.mem_sdiff.mp hb1).2 (by simp [h])
  refine ⟨a, ha1, b, hb1, hab, ha2, hb2, fun y hy => ?_⟩
  by_cases hyv : y = v
  · simp [hyv, h2, hav.symm, hbv.symm]
  · by_cases hyu : y = u
    · simp [hyu, hA.loopless, huv, hau.symm, hbu.symm]
    · have hy' : y ∈ A \ {u, v} := Finset.mem_sdiff.mpr ⟨hy, by simp [hyu, hyv]⟩
      by_cases hya : y = a
      · simp [hya, ha2, hav, hab]
      · by_cases hyb : y = b
        · simp [hyb, hb2, hbv, hab.symm]
        · have : y ∉ N := by rw [hNab]; simp [hya, hyb]
          have h3 : m u y ≠ 1 := fun h => this (Finset.mem_filter.mpr ⟨hy', h⟩)
          have h4 := h1 y hy hyv
          simp only [hyv, hya, hyb, ↓reduceIte]
          omega

/-- A maximal odd set with cut `4` can be contracted. -/
private lemma cubic_of_oddCut (hA : IsFour A m) (hc : Conn A m) (hodd : Odd A.card)
    (P : Finset V → Prop) (hP : ∀ K K', P K → K ⊆ K' → P K')
    (hs : ∀ K, OddCut A m K → P K → ∀ x ∈ A \ K, ∀ y ∈ A \ K, m x y ≤ 1)
    (hex : ∃ K, OddCut A m K ∧ P K)
    (ih : ∀ (A' : Finset V) (m' : V → V → ℕ), A'.card < A.card → IsFour A' m' → Conn A' m' →
      Odd A'.card → 3 ≤ A'.card → OneDouble A' m' → HasCubic A' m') : HasCubic A m := by
  classical
  obtain ⟨K₀, hK₀, hP₀⟩ := hex
  obtain ⟨K, hK, hKmax⟩ := Finset.exists_max_image
    (A.powerset.filter fun K => OddCut A m K ∧ P K) Finset.card
    ⟨K₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hK₀.sub, hK₀, hP₀⟩⟩
  obtain ⟨-, hKo, hKP⟩ := Finset.mem_filter.mp hK
  obtain ⟨k, hk⟩ : K.Nonempty := Finset.card_pos.mp (by have := hKo.three; omega)
  have hk' : k ∉ A \ K := fun h => (Finset.mem_sdiff.mp h).2 hk
  have hcard : (insert k (A \ K)).card + K.card = A.card + 1 := by
    rw [Finset.card_insert_of_notMem hk', ← Finset.card_sdiff_add_card_eq_card hKo.sub]; ring
  have h3 := hKo.three
  have h2 := hKo.add_two
  refine cubic_of_contr hA hc hKo.sub hk hKo.odd hKo.cut (ih _ _ (by omega)
    (contr_isFour hA hKo.sub hk hKo.cut) (contr_conn hA hc hKo.sub hk hKo.cut) ?_ (by omega)
    (oneDouble_contr hA hc hodd hKo hk ?_ (hs K hKo hKP)))
  · obtain ⟨r, hr⟩ := hodd
    obtain ⟨t, ht⟩ := hKo.odd
    exact ⟨r - t, by omega⟩
  · intro K' hK' hKK'
    exact hKmax K' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hK'.sub, hK', hP K K' hKP hKK'⟩)

private lemma oneDouble_reduced {u v a b c d : V} (h : DoublePair A m u v a b c d)
    (hs : ∀ x ∈ A \ {u, v}, ∀ y ∈ A \ {u, v}, m x y ≤ 1) (hm : ∀ x y, m x y = m y x)
    (h0 : m a c = 0 ∨ m b d = 0) :
    OneDouble (A \ {u, v}) (addE a c (addE b d m)) := by
  have key : ∀ x ∈ A \ {u, v}, ∀ y ∈ A \ {u, v}, 2 ≤ addE a c (addE b d m) x y →
      (s(x, y) = s(a, c) ∧ m a c ≠ 0) ∨ (s(x, y) = s(b, d) ∧ m b d ≠ 0) := by
    intro x hx y hy h2
    have h1 := hs x hx y hy
    simp only [addE] at h2
    by_cases e1 : (x = a ∧ y = c) ∨ (x = c ∧ y = a)
    · by_cases e2 : (x = b ∧ y = d) ∨ (x = d ∧ y = b)
      · exfalso
        have hab := h.hab; have hcd := h.hcd; have had := h.had; have hbc := h.hbc
        rcases e2 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rcases e1 with ⟨r3, r4⟩ | ⟨r3, r4⟩
        · exact hab (r3.symm.trans r1)
        · exact hbc (r1.symm.trans r3)
        · exact had (r3.symm.trans r1)
        · exact hcd (r3.symm.trans r1)
      · left
        simp only [e1, e2, ↓reduceIte] at h2
        rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, by omega⟩
        · exact ⟨Sym2.eq_swap, by rw [hm]; omega⟩
    · by_cases e2 : (x = b ∧ y = d) ∨ (x = d ∧ y = b)
      · right
        simp only [e1, e2, ↓reduceIte] at h2
        rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, by omega⟩
        · exact ⟨Sym2.eq_swap, by rw [hm]; omega⟩
      · simp only [e1, e2, ↓reduceIte] at h2
        omega
  intro x hx y hy x' hx' y' hy' h1 h2
  rcases key x hx y hy h1 with ⟨e1, n1⟩ | ⟨e1, n1⟩ <;>
    rcases key x' hx' y' hy' h2 with ⟨e2, n2⟩ | ⟨e2, n2⟩
  · rw [e1, e2]
  · rcases h0 with h0 | h0 <;> contradiction
  · rcases h0 with h0 | h0 <;> contradiction
  · rw [e1, e2]

/-- **Main induction.** A `4`-connected weight with all degrees `4` on an odd set of at least
three elements, with at most one double pair, has a cubic subweight. -/
private theorem cubic_of_odd : ∀ (n : ℕ) (A : Finset V) (m : V → V → ℕ), A.card = n → IsFour A m →
    Conn A m → Odd A.card → 3 ≤ A.card → OneDouble A m → HasCubic A m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro A m hn hA hc hodd h3 hone
  have ih : ∀ (A' : Finset V) (m' : V → V → ℕ), A'.card < A.card → IsFour A' m' → Conn A' m' →
      Odd A'.card → 3 ≤ A'.card → OneDouble A' m' → HasCubic A' m' := fun A' m' h =>
    IH A'.card (hn ▸ h) A' m' rfl
  have h5 : 5 ≤ A.card := by
    by_contra hlt
    have h3' : A.card = 3 := by obtain ⟨r, hr⟩ := hodd; omega
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3'
    have hx : x ∈ ({x, y, z} : Finset V) := by simp
    have hy : y ∈ ({x, y, z} : Finset V) := by simp
    have hz : z ∈ ({x, y, z} : Finset V) := by simp
    have sum3 : ∀ f : V → ℕ, ∑ w ∈ ({x, y, z} : Finset V), f w = f x + (f y + f z) := fun f => by
      rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
    have d1 := hA.deg x hx
    have d2 := hA.deg y hy
    have d3 := hA.deg z hz
    rw [sum3, hA.loopless] at d1
    rw [sum3, hA.loopless, hA.symm y x] at d2
    rw [sum3, hA.loopless, hA.symm z x, hA.symm z y] at d3
    have := hone x hx y hy x hx z hz (by omega) (by omega)
    simp only [Sym2.eq_iff, true_and] at this
    rcases this with h | ⟨h, -⟩
    · exact hyz h
    · exact hxz h
  by_cases hD : ∃ u ∈ A, ∃ v ∈ A, 2 ≤ m u v
  · obtain ⟨u, hu, v, hv, huv2⟩ := hD
    have huv : u ≠ v := by rintro rfl; rw [hA.loopless] at huv2; omega
    have hsimple : ∀ x ∈ A, ∀ y ∈ A, s(x, y) ≠ s(u, v) → m x y ≤ 1 := by
      intro x hx y hy hne
      by_contra hlt
      exact hne (hone x hx y hy u hu v hv (by omega) huv2)
    by_cases hK : ∃ K, OddCut A m K ∧ (u ∈ K ∧ v ∈ K)
    · refine cubic_of_oddCut hA hc hodd (fun K => u ∈ K ∧ v ∈ K)
        (fun K K' h hKK' => ⟨hKK' h.1, hKK' h.2⟩) (fun K _ hP x hx y hy => ?_) hK ih
      refine hsimple x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 fun h => ?_
      rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact (Finset.mem_sdiff.mp hx).2 hP.1
      · exact (Finset.mem_sdiff.mp hx).2 hP.2
    · have hno : ∀ K ⊆ A, u ∈ K → v ∈ K → Odd K.card → K.card + 2 ≤ A.card →
          wt m K (A \ K) ≠ 4 := by
        intro K hKA huK hvK hKo hKc h4
        refine hK ⟨K, ⟨hKA, hKo, ?_, hKc, h4⟩, huK, hvK⟩
        have h1 : 1 < K.card := Finset.one_lt_card.mpr ⟨u, huK, v, hvK, huv⟩
        obtain ⟨r, hr⟩ := hKo; omega
      have hsub : ({u, v} : Finset V) ⊆ A := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hu
        · rw [Finset.mem_singleton.mp hx]; exact hv
      have hm2 : m u v = 2 := by
        have h1 := cut_pair hA hu hv huv
        have h2 := hc {u, v} hsub ⟨u, by simp⟩ (fun h => by
          rw [← h, Finset.card_pair huv] at h5; omega)
        omega
      obtain ⟨a, ha, b, hb, hab, ma, mb, hmu⟩ := exists_outer hA hu hv huv hm2 (fun y hy hyv =>
        hsimple u hu y hy (fun h => by
          rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
          · exact hyv h
          · exact huv h))
      obtain ⟨c, hc', d, hd, hcd, mc, md, hmv⟩ := exists_outer hA hv hu huv.symm
        (by rw [hA.symm]; exact hm2) (fun y hy hyu =>
        hsimple v hv y hy (fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨-, h⟩
          · exact huv h.symm
          · exact hyu h))
      rw [Finset.pair_comm] at hc' hd
      have hdisj : ∀ y ∈ A \ {u, v}, ∀ y' ∈ A \ {u, v}, m u y = 1 → m v y' = 1 → y ≠ y' := by
        rintro y hy y' - h1 h2 rfl
        obtain ⟨hyA, hyuv⟩ := Finset.mem_sdiff.mp hy
        have hyu : y ≠ u := fun h => hyuv (by simp [h])
        have hyv : y ≠ v := fun h => hyuv (by simp [h])
        have hsub3 : ({y, u, v} : Finset V) ⊆ A := Finset.insert_subset hyA hsub
        have hcard3 : ({y, u, v} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem hyuv, Finset.card_pair huv]
        refine hno {y, u, v} hsub3 (by simp) (by simp) (by rw [hcard3]; decide) (by omega) ?_
        have h3 := wt_deg hA hsub3
        rw [wt_split _ hsub3, hcard3] at h3
        have sum3 : ∀ f : V → ℕ, ∑ w ∈ ({y, u, v} : Finset V), f w = f y + (f u + f v) := by
          intro f
          rw [Finset.sum_insert hyuv, Finset.sum_pair huv]
        have h4 : wt m {y, u, v} {y, u, v} = 8 := by
          unfold wt
          rw [sum3, sum3, sum3, sum3, hA.loopless, hA.loopless, hA.loopless, hA.symm y u,
            hA.symm y v, hA.symm v u, h1, h2, hm2]
        omega
      have hDP : DoublePair A m u v a b c d :=
        ⟨hu, hv, ha, hb, hc', hd, huv, hab, hcd, hdisj a ha c hc' ma mc, hdisj a ha d hd ma md,
          hdisj b hb c hc' mb mc, hdisj b hb d hd mb md, hmu, hmv⟩
      have hs' : ∀ x ∈ A \ {u, v}, ∀ y ∈ A \ {u, v}, m x y ≤ 1 := by
        intro x hx y hy
        refine hsimple x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 fun h => ?_
        rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact (Finset.mem_sdiff.mp hx).2 (by simp)
        · exact (Finset.mem_sdiff.mp hx).2 (by simp)
      have hcardA : (A \ {u, v}).card + 2 = A.card := by
        rw [← Finset.card_sdiff_add_card_eq_card hsub, Finset.card_pair huv]
      have hodd' : Odd (A \ {u, v}).card := by
        obtain ⟨r, hr⟩ := hodd; exact ⟨r - 1, by omega⟩
      by_cases h1 : m a c = 0 ∨ m b d = 0
      · exact hDP.lift hA (ih _ _ (by omega) (hDP.isFour hA) (hDP.conn hA hc hodd hno) hodd'
          (by omega) (oneDouble_reduced hDP hs' hA.symm h1))
      · by_cases h2 : m a d = 0 ∨ m b c = 0
        · exact hDP.swap.lift hA (ih _ _ (by omega) (hDP.swap.isFour hA)
            (hDP.swap.conn hA hc hodd hno) hodd' (by omega)
            (oneDouble_reduced hDP.swap hs' hA.symm h2))
        · rw [not_or] at h1 h2
          exact hDP.k33 hA (Nat.pos_of_ne_zero h1.1) (Nat.pos_of_ne_zero h2.1)
            (Nat.pos_of_ne_zero h2.2) (Nat.pos_of_ne_zero h1.2)
  · have hs : ∀ x ∈ A, ∀ y ∈ A, m x y ≤ 1 := by
      intro x hx y hy
      by_contra hlt
      exact hD ⟨x, hx, y, hy, by omega⟩
    by_cases hK : ∃ K, OddCut A m K
    · exact cubic_of_oddCut hA hc hodd (fun _ => True) (fun _ _ _ _ => trivial)
        (fun K _ _ x hx y hy => hs x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1)
        (hK.imp fun K h => ⟨h, trivial⟩) ih
    · refine cubic_of_prime hA hc hodd hs ?_ ih
      intro S hS h2 h2'
      have hSne : S ≠ A := fun h => by rw [h] at h2'; omega
      have h4 := hc S hS (Finset.card_pos.mp (by omega)) hSne
      obtain ⟨r, hr⟩ := even_cut hA hS
      by_contra hlt
      have h4' : wt m S (A \ S) = 4 := by omega
      have hcS : (A \ S).card + S.card = A.card := Finset.card_sdiff_add_card_eq_card hS
      rcases Nat.even_or_odd S.card with he | ho
      · refine hK ⟨A \ S, Finset.sdiff_subset, ?_, ?_, ?_, ?_⟩
        · rw [← hcS] at hodd; exact (Nat.odd_add.mp hodd).mpr he
        · obtain ⟨t, ht⟩ := hodd; obtain ⟨w, hw⟩ := he; omega
        · omega
        · rw [cut_compl hA hS]; exact h4'
      · exact hK ⟨S, hS, ho, by obtain ⟨t, ht⟩ := ho; omega, h2', h4'⟩

end induction

section chevalleyWarning

variable [DecidableEq V]

private lemma sq_zmod_three : ∀ z : ZMod 3, z ^ 2 = if z = 0 then 0 else 1 := by decide

/-- **The mod `3` count.** If a finite set `E` of pairs has more than `2 |W|` elements, some
nonempty subset of `E` meets every element of `W` in a number of pairs divisible by `3`. -/
private lemma exists_mod_three (E : Finset (Sym2 V)) (W : Finset V) (h : 2 * W.card < E.card) :
    ∃ S ⊆ E, S.Nonempty ∧ ∀ w ∈ W, 3 ∣ (S.filter (fun e => w ∈ e)).card := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let f : V → MvPolynomial {e // e ∈ E} (ZMod 3) := fun w =>
    ∑ e ∈ (Finset.univ : Finset {e // e ∈ E}).filter (fun e => w ∈ e.val),
      (MvPolynomial.X e ^ 2 : MvPolynomial {e // e ∈ E} (ZMod 3))
  have hdeg : ∀ w, (f w).totalDegree ≤ 2 := fun w => by
    refine MvPolynomial.totalDegree_finsetSum_le fun e _ => ?_
    exact (MvPolynomial.totalDegree_X_pow e 2).le
  have hsum : ∑ w ∈ W, (f w).totalDegree < Fintype.card {e // e ∈ E} := by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun w _ => hdeg w) ?_
    simpa [mul_comm] using h
  have hdvd := char_dvd_card_solutions_of_sum_lt 3 hsum
  have hzero : ∀ w ∈ W, MvPolynomial.eval (0 : {e // e ∈ E} → ZMod 3) (f w) = 0 := fun w _ => by
    simp [f, map_sum]
  have hcard : 1 < Fintype.card
      {x : {e // e ∈ E} → ZMod 3 // ∀ w ∈ W, MvPolynomial.eval x (f w) = 0} := by
    have h1 : 0 < Fintype.card
        {x : {e // e ∈ E} → ZMod 3 // ∀ w ∈ W, MvPolynomial.eval x (f w) = 0} :=
      Fintype.card_pos_iff.mpr ⟨⟨0, hzero⟩⟩
    exact lt_of_lt_of_le (by decide) (Nat.le_of_dvd h1 hdvd)
  obtain ⟨⟨x, hx⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card hcard ⟨0, hzero⟩
  have hx0 : x ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨e₀, he₀⟩ := Function.ne_iff.mp hx0
  let T : Finset {e // e ∈ E} := Finset.univ.filter (fun e => x e ≠ 0)
  refine ⟨T.map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨e', -, rfl⟩ := Finset.mem_map.mp he
    exact e'.property
  · exact ⟨e₀, Finset.mem_map.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩, rfl⟩⟩
  · intro w hw
    have h1 := hx w hw
    simp only [f, map_sum, map_pow, MvPolynomial.eval_X, sq_zmod_three] at h1
    have h2 : ∀ g : {e // e ∈ E} → ZMod 3,
        (∑ e with w ∈ e.val, if g e = 0 then (0 : ZMod 3) else 1) =
          ((Finset.univ.filter fun e : {e // e ∈ E} => w ∈ e.val ∧ g e ≠ 0).card : ZMod 3) := by
      intro g
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h3 : w ∈ e.val <;> by_cases h4 : g e = 0 <;> simp [h3, h4]
    rw [h2, ZMod.natCast_eq_zero_iff] at h1
    rw [Finset.filter_map, Finset.card_map]
    convert h1 using 2
    ext e
    simp [T, and_comm]

end chevalleyWarning

section assembly

variable [DecidableEq V] {m : V → V → ℕ} {A B U : Finset V}

omit [DecidableEq V] in
private lemma HasCubic.mono (hU : U ⊆ A) (h : HasCubic U m) : HasCubic A m := by
  classical
  obtain ⟨g, gs, gle, gdeg, x1, hx1, gx1⟩ := h
  let k : V → V → ℕ := fun x y => if x ∈ U ∧ y ∈ U then g x y else 0
  have hk : ∀ x ∈ U, ∑ y ∈ A, k x y = ∑ y ∈ U, g x y := fun x hx => by
    simp only [k, hx, true_and]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU]
  refine ⟨k, ?_, ?_, ?_, x1, hU hx1, by rw [hk x1 hx1]; exact gx1⟩
  · intro x y; simp only [k, gs x y, and_comm]
  · intro x y
    simp only [k]
    split_ifs
    · exact gle x y
    · exact Nat.zero_le _
  · intro x _
    by_cases hx : x ∈ U
    · rw [hk x hx]; exact gdeg x hx
    · exact Or.inl (Finset.sum_eq_zero fun y _ => by simp [k, hx])

/-- Removing the edges of a pairing of `B` lowers the degrees on `B` to `3`. -/
private lemma exists_sub_pairs (hA : IsFour A m) (hB : B ⊆ A) {f : V → V} (hf : Pairs B m f) :
    ∃ h : V → V → ℕ, (∀ x y, h x y = h y x) ∧ (∀ x y, h x y ≤ m x y) ∧
      (∀ x ∈ B, ∑ y ∈ A, h x y = 3) ∧ (∀ x ∈ A \ B, ∑ y ∈ A, h x y = 4) ∧
      (∀ x ∈ B, h x (f x) + 1 = m x (f x)) ∧ ∀ x ∉ B, ∀ y, h x y = m x y := by
  let h : V → V → ℕ := fun x y => m x y - if x ∈ B ∧ y = f x then 1 else 0
  have h1 : ∀ x ∉ B, ∀ y, h x y = m x y := fun x hx y => by simp [h, hx]
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, h1⟩
  · intro x y
    have : (x ∈ B ∧ y = f x) ↔ (y ∈ B ∧ x = f y) := by
      constructor
      · rintro ⟨hx, rfl⟩; exact ⟨(hf x hx).1, (hf x hx).2.1.symm⟩
      · rintro ⟨hy, rfl⟩; exact ⟨(hf y hy).1, (hf y hy).2.1.symm⟩
    simp only [h, hA.symm x y, this]
  · intro x y; exact Nat.sub_le _ _
  · intro x hx
    obtain ⟨f1, -, -, f4⟩ := hf x hx
    have h2 := sum_sub_single (hB f1) (fun y => m x y) f4
    have h3 := hA.deg x (hB hx)
    simp only [h, hx, true_and]
    omega
  · intro x hx
    rw [Finset.sum_congr rfl fun y _ => h1 x (Finset.mem_sdiff.mp hx).2 y]
    exact hA.deg x (Finset.mem_sdiff.mp hx).1
  · intro x hx
    obtain ⟨-, -, -, f4⟩ := hf x hx
    simp only [h, hx, true_and, ↓reduceIte]
    omega

/-- An even `4`-connected weight has a cubic subweight. -/
private lemma cubic_of_even (hA : IsFour A m) (hc : Conn A m) (he : Even A.card)
    (hne : A.Nonempty) : HasCubic A m := by
  obtain ⟨f, hf⟩ := exists_pairs hA hc subset_rfl he (by simp [wt])
  obtain ⟨h, hs, hle, h3, -⟩ := exists_sub_pairs hA subset_rfl hf
  obtain ⟨x, hx⟩ := hne
  exact ⟨h, hs, hle, fun y hy => Or.inr (h3 y hy), x, hx, h3 x hx⟩

/-- The degree pattern of a weight on `U` which is completed by `α` edges at `a` and `β` at `b`. -/
private def Ext (U : Finset V) (m : V → V → ℕ) (a b : V) (α β : ℕ) : Prop :=
  ∃ h : V → V → ℕ, (∀ x y, h x y = h y x) ∧ (∀ x y, h x y ≤ m x y) ∧
    ∀ x ∈ U, ∑ y ∈ U, h x y + ((if x = a then α else 0) + (if x = b then β else 0)) = 0 ∨
      ∑ y ∈ U, h x y + ((if x = a then α else 0) + (if x = b then β else 0)) = 3

/-- Dropping the closing edge `ab` from a weight below `addE a b m`. -/
private lemma exists_drop {a b : V} (hab : a ≠ b) (hm : ∀ x y, m x y = m y x) (ha : a ∈ U)
    (hb : b ∈ U) {h : V → V → ℕ} (hs : ∀ x y, h x y = h y x)
    (hle : ∀ x y, h x y ≤ addE a b m x y) (h1 : m a b < h a b) :
    ∃ h' : V → V → ℕ, (∀ x y, h' x y = h' y x) ∧ (∀ x y, h' x y ≤ m x y) ∧
      ∀ x, ∑ y ∈ U, h' x y + ((if x = a then 1 else 0) + (if x = b then 1 else 0)) =
        ∑ y ∈ U, h x y := by
  have hpt : ∀ x y, h x y = min (h x y) (m x y) +
      if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 else 0 := by
    intro x y
    have h2 := hle x y
    simp only [addE] at h2
    by_cases e : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    · simp only [e, ↓reduceIte] at h2 ⊢
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · rw [hs, hm]; rw [hs, hm] at h2; omega
    · simp only [e, ↓reduceIte, add_zero] at h2 ⊢
      omega
  refine ⟨fun x y => min (h x y) (m x y), fun x y => ?_, fun x y => min_le_right _ _,
    fun x => ?_⟩
  · simp only [hs x y, hm x y]
  have h4 := addE_sum (m := fun _ _ => 0) hab x U
  simp only [addE, zero_add, Finset.sum_const_zero, ha, hb, and_true] at h4
  rw [Finset.sum_congr rfl fun y _ => hpt x y, Finset.sum_add_distrib, h4]

/-- With all but `b` paired up, `U` completes one edge at `a`. -/
private lemma ext_one_zero {a b : V} (hab : a ≠ b) (hm : ∀ x y, m x y = m y x) (ha : a ∈ U)
    (hb : b ∈ U) (hU : IsFour U (addE a b m)) (hc : Conn U (addE a b m)) (hodd : Odd U.card) :
    Ext U m a b 1 0 := by
  have hBU : U.erase b ⊆ U := Finset.erase_subset _ _
  have hcb : wt (addE a b m) (U.erase b) (U \ U.erase b) ≤ 7 := by
    have h1 : wt (addE a b m) {b} (U \ {b}) = 4 := by
      have h2 := wt_deg hU (Finset.singleton_subset_iff.mpr hb)
      rw [wt_split {b} (Finset.singleton_subset_iff.mpr hb), Finset.card_singleton] at h2
      have h3 : wt (addE a b m) {b} {b} = 0 := by simp [wt, hU.loopless]
      omega
    have h2 := cut_compl hU (Finset.singleton_subset_iff.mpr hb)
    rw [h1, Finset.sdiff_singleton_eq_erase] at h2
    omega
  obtain ⟨f, hf⟩ := exists_pairs hU hc hBU
    (by rw [Finset.card_erase_of_mem hb]; exact Nat.Odd.sub_odd hodd odd_one) hcb
  obtain ⟨h, hs, hle, h3, h4, -, h5⟩ := exists_sub_pairs hU hBU hf
  have hbB : b ∉ U.erase b := Finset.notMem_erase _ _
  have hlt : m a b < h a b := by
    rw [hs, h5 b hbB, hm a b]
    simp [addE, hab.symm]
  obtain ⟨h', hs', hle', hsum⟩ := exists_drop hab hm ha hb hs hle hlt
  refine ⟨h', hs', hle', fun x hx => Or.inr ?_⟩
  have h6 := hsum x
  by_cases hxb : x = b
  · rw [h4 x (Finset.mem_sdiff.mpr ⟨hx, by simp [hxb]⟩)] at h6
    simp only [hxb, hab.symm, ↓reduceIte] at h6 ⊢
    omega
  · rw [h3 x (Finset.mem_erase.mpr ⟨hxb, hx⟩)] at h6
    simp only [hxb, ↓reduceIte] at h6 ⊢
    omega

private lemma addE_comm (a b : V) : addE a b m = addE b a m := by
  funext x y
  unfold addE
  congr 1
  have : ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ↔ ((x = b ∧ y = a) ∨ (x = a ∧ y = b)) := or_comm
  simp only [this]

omit [DecidableEq V] in
private lemma exists_of_sum_eq_one {s : Finset V} {g : V → ℕ} (h : ∑ y ∈ s, g y = 1) :
    ∃ y₀ ∈ s, g y₀ = 1 ∧ ∀ y ∈ s, y ≠ y₀ → g y = 0 := by
  classical
  obtain ⟨y0, hy0, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h]; exact one_ne_zero)
  rw [← Finset.add_sum_erase _ _ hy0] at h
  refine ⟨y0, hy0, by omega, fun y hy hyy => ?_⟩
  have h1 : ∑ y ∈ s.erase y0, g y = 0 := by omega
  exact Finset.sum_eq_zero_iff.mp h1 y (Finset.mem_erase.mpr ⟨hyy, hy⟩)

/-- The even case with two outgoing edges. -/
private lemma cubic_of_even_two {a b : V} (hab : a ≠ b) (hm : ∀ x y, m x y = m y x) (ha : a ∈ U)
    (hb : b ∈ U) (hU : IsFour U (addE a b m)) (hc : Conn U (addE a b m)) (he : Even U.card) :
    HasCubic U m := by
  have hsub : ({a, b} : Finset V) ⊆ U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · rw [Finset.mem_singleton.mp hx]; exact hb
  have hmab : addE a b m a b = m a b + 1 := by simp [addE]
  have h1 := cut_pair hU ha hb hab
  obtain ⟨f, hf⟩ := exists_pairs hU hc (Finset.sdiff_subset : U \ {a, b} ⊆ U)
    (by
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair hab] at this
      obtain ⟨r, hr⟩ := he
      exact ⟨r - 1, by omega⟩)
    (by rw [cut_compl hU hsub]; omega)
  let f' : V → V := fun x => if x = a then b else if x = b then a else f x
  have hf' : Pairs U (addE a b m) f' := by
    intro x hx
    by_cases h2 : x = a
    · subst h2
      simp [f', hab.symm, hb, hmab]
    · by_cases h3 : x = b
      · subst h3
        refine ⟨by simp [f', h2, ha], by simp [f', h2], by simp [f', h2, Ne.symm h2], ?_⟩
        simp only [f', h2, ↓reduceIte]
        rw [hU.symm, hmab]; omega
      · obtain ⟨f1, f2, f3, f4⟩ := hf x (Finset.mem_sdiff.mpr ⟨hx, by simp [h2, h3]⟩)
        obtain ⟨f5, f6⟩ := Finset.mem_sdiff.mp f1
        have f7 : f x ≠ a := fun h => f6 (by simp [h])
        have f8 : f x ≠ b := fun h => f6 (by simp [h])
        simp only [f', h2, h3, ↓reduceIte, f7, f8]
        exact ⟨f5, f2, f3, f4⟩
  obtain ⟨h, hs, hle, h3, -, h5, -⟩ := exists_sub_pairs hU subset_rfl hf'
  have h6 := h5 a ha
  have h7 : f' a = b := by simp [f']
  rw [h7, hmab] at h6
  refine ⟨h, hs, ?_, fun y hy => Or.inr (h3 y hy), a, ha, h3 a ha⟩
  intro x y
  by_cases e : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · rw [hs, hm]; omega
  · have := hle x y
    simp only [addE, e, ↓reduceIte, add_zero] at this
    exact this

/-- A set with exactly two outgoing edges, all of whose completions exist, can be dropped. -/
private lemma cubic_of_ext (hA : IsFour A m) (hs : ∀ x y, m x y ≤ 1) (hU : U ⊆ A) {a b : V}
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b)
    (hout : ∀ x ∈ U, ∑ y ∈ A \ U, m x y = (if x = a then 1 else 0) + (if x = b then 1 else 0))
    (h10 : Ext U m a b 1 0) (h01 : Ext U m a b 0 1) (h11 : Ext U m a b 1 1) : HasCubic A m := by
  classical
  let W := A \ U
  let E : Finset (Sym2 V) := ((W ×ˢ A).filter fun p => m p.1 p.2 = 1).image fun p => s(p.1, p.2)
  have hE : ∀ x y, s(x, y) ∈ E → m x y = 1 ∧ (x ∈ W ∨ y ∈ W) ∧ x ∈ A ∧ y ∈ A := by
    intro x y h
    obtain ⟨⟨p, q⟩, hp, he⟩ := Finset.mem_image.mp h
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp3, hp4⟩ := Finset.mem_product.mp hp1
    have hpA := (Finset.mem_sdiff.mp hp3).1
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hp2, Or.inl hp3, hpA, hp4⟩
    · exact ⟨by rw [hA.symm]; exact hp2, Or.inr hp3, hp4, hpA⟩
  have hE' : ∀ x ∈ A, ∀ y ∈ A, m x y = 1 → (x ∈ W ∨ y ∈ W) → s(x, y) ∈ E := by
    intro x hx y hy h1 h2
    rcases h2 with h2 | h2
    · exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h2, hy⟩, h1⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(y, x), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h2, hx⟩, by rw [hA.symm]; exact h1⟩, Sym2.eq_swap⟩
  -- degrees in a subset of `E`
  have hdeg : ∀ S ⊆ E, ∀ x, (S.filter fun e => x ∈ e).card =
      ∑ y ∈ A, if s(x, y) ∈ S then 1 else 0 := by
    intro S hS x
    rw [← Finset.card_filter]
    symm
    refine Finset.card_bij (fun y _ => s(x, y)) ?_ ?_ ?_
    · intro y hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, Sym2.mem_mk_left _ _⟩
    · intro y _ y' _ h
      exact Sym2.congr_right.mp h
    · intro e he
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp h2
      exact ⟨y, Finset.mem_filter.mpr ⟨(hE x y (hS h1)).2.2.2, h1⟩, rfl⟩
  have hWdeg : ∀ x ∈ W, (E.filter fun e => x ∈ e).card = 4 := by
    intro x hx
    have hxA := (Finset.mem_sdiff.mp hx).1
    rw [hdeg E subset_rfl, ← hA.deg x hxA]
    refine Finset.sum_congr rfl fun y hy => ?_
    have h1 := hs x y
    by_cases h2 : m x y = 1
    · rw [ite_eq_left (hE' x hxA y hy h2 (Or.inl hx)), h2]
    · rw [ite_eq_right fun h => h2 (hE x y h).1]; omega
  have hUle : ∀ S ⊆ E, ∀ x ∈ U, (∑ y ∈ A, if s(x, y) ∈ S then 1 else 0) ≤ ∑ y ∈ A \ U, m x y := by
    intro S hS x hx
    rw [← Finset.sum_sdiff hU]
    have h1 : ∑ y ∈ U, (if s(x, y) ∈ S then 1 else 0) = 0 := Finset.sum_eq_zero fun y hy => by
      rw [ite_eq_right]
      intro h
      rcases (hE x y (hS h)).2.1 with h2 | h2
      · exact (Finset.mem_sdiff.mp h2).2 hx
      · exact (Finset.mem_sdiff.mp h2).2 hy
    rw [h1, add_zero]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs with h
    · rw [(hE x y (hS h)).1]
    · exact Nat.zero_le _
  have hUdeg : ∀ x ∈ U, (E.filter fun e => x ∈ e).card = ∑ y ∈ A \ U, m x y := by
    intro x hx
    rw [hdeg E subset_rfl]
    refine le_antisymm (hUle E subset_rfl x hx) ?_
    rw [← Finset.sum_sdiff hU]
    refine le_add_right (Finset.sum_le_sum fun y hy => ?_)
    have h1 := hs x y
    by_cases h2 : m x y = 1
    · rw [ite_eq_left (hE' x (hU hx) y (Finset.mem_sdiff.mp hy).1 h2 (Or.inr hy)), h2]
    · omega
  have hcount : 2 * E.card = 4 * W.card + 2 := by
    have h1 : ∑ x ∈ A, (E.filter fun e => x ∈ e).card = 2 * E.card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | _ x y =>
      obtain ⟨h2, -, h3, h4⟩ := hE x y he
      have hxy : x ≠ y := by rintro rfl; rw [hA.loopless] at h2; omega
      rw [← Finset.card_filter]
      have : A.filter (fun z => z ∈ s(x, y)) = {x, y} := by
        ext z
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨h3, Or.inl rfl⟩
          · exact ⟨h4, Or.inr rfl⟩
      rw [this, Finset.card_pair hxy]
    have h2 : ∑ x ∈ U, (E.filter fun e => x ∈ e).card = 2 := by
      rw [Finset.sum_congr rfl fun x hx => (hUdeg x hx).trans (hout x hx), Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp [ha, hb]
    rw [← h1, ← Finset.sum_sdiff hU, h2, Finset.sum_congr rfl hWdeg]
    simp [W, mul_comm]
  obtain ⟨S, hS, ⟨e₀, he₀⟩, hS3⟩ := exists_mod_three E W (by omega)
  let r : V → ℕ := fun x => ∑ y ∈ A, if s(x, y) ∈ S then 1 else 0
  have hrW : ∀ w ∈ W, r w = 0 ∨ r w = 3 := by
    intro w hw
    have h1 := hS3 w hw
    have h2 : (S.filter fun e => w ∈ e).card ≤ 4 := by
      rw [← hWdeg w hw]
      exact Finset.card_le_card (Finset.filter_subset_filter _ hS)
    rw [hdeg S hS] at h1 h2
    obtain ⟨t, ht⟩ := h1
    have h3 : r w = 3 * t := ht
    have h4 : r w ≤ 4 := h2
    omega
  have hrU : ∀ x ∈ U, r x = (if x = a then r a else 0) + (if x = b then r b else 0) := by
    intro x hx
    have h1 : r x ≤ _ := (hUle S hS x hx).trans (le_of_eq (hout x hx))
    by_cases h2 : x = a
    · simp [h2, hab]
    · by_cases h3 : x = b
      · simp [h3, hab.symm]
      · simp only [h2, h3, ↓reduceIte] at h1 ⊢
        omega
  have hext : Ext U m a b (r a) (r b) := by
    have h1 : r a ≤ _ := (hUle S hS a ha).trans (le_of_eq (hout a ha))
    have h2 : r b ≤ _ := (hUle S hS b hb).trans (le_of_eq (hout b hb))
    simp only [↓reduceIte, hab, hab.symm] at h1 h2
    rcases (by omega : r a = 0 ∨ r a = 1) with h3 | h3 <;>
      rcases (by omega : r b = 0 ∨ r b = 1) with h4 | h4 <;> rw [h3, h4]
    · exact ⟨fun _ _ => 0, fun _ _ => rfl, fun _ _ => Nat.zero_le _, fun x _ => by simp⟩
    · exact h01
    · exact h10
    · exact h11
  obtain ⟨g, gs, gle, gdeg⟩ := hext
  let k : V → V → ℕ := fun x y =>
    if x ∈ U ∧ y ∈ U then g x y else if s(x, y) ∈ S then 1 else 0
  have hkW : ∀ x ∈ W, ∑ y ∈ A, k x y = r x := by
    intro x hx
    have hxU := (Finset.mem_sdiff.mp hx).2
    exact Finset.sum_congr rfl fun y _ => by simp [k, hxU]
  have hkU : ∀ x ∈ U, ∑ y ∈ A, k x y = ∑ y ∈ U, g x y + r x := by
    intro x hx
    have h1 : ∀ y ∈ U, s(x, y) ∉ S := fun y hy h => by
      rcases (hE x y (hS h)).2.1 with h2 | h2
      · exact (Finset.mem_sdiff.mp h2).2 hx
      · exact (Finset.mem_sdiff.mp h2).2 hy
    have h2 : ∑ y ∈ U, k x y = ∑ y ∈ U, g x y :=
      Finset.sum_congr rfl fun y hy => by simp [k, hx, hy]
    have h3 : ∑ y ∈ A \ U, k x y = ∑ y ∈ A \ U, if s(x, y) ∈ S then 1 else 0 :=
      Finset.sum_congr rfl fun y hy => by simp [k, (Finset.mem_sdiff.mp hy).2]
    have h4 : ∑ y ∈ U, (if s(x, y) ∈ S then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun y hy => by rw [ite_eq_right (h1 y hy)]
    have h5 : r x = ∑ y ∈ A \ U, if s(x, y) ∈ S then 1 else 0 := by
      simp only [r]; rw [← Finset.sum_sdiff hU, h4, add_zero]
    rw [← Finset.sum_sdiff hU, h2, h3, h5, add_comm]
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [k, gs x y, and_comm, Sym2.eq_swap (a := x) (b := y)]
  · intro x y
    simp only [k]
    split_ifs with h1 h2
    · exact gle x y
    · rw [(hE x y (hS h2)).1]
    · exact Nat.zero_le _
  · intro x hx
    by_cases hxU : x ∈ U
    · rw [hkU x hxU, hrU x hxU]; exact gdeg x hxU
    · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨hx, hxU⟩
      rw [hkW x hxW]; exact hrW x hxW
  · have key : ∀ x ∈ W, ∀ y, s(x, y) ∈ S → ∃ x ∈ A, ∑ y ∈ A, k x y = 3 := by
      intro x hx y hxy
      refine ⟨x, (Finset.mem_sdiff.mp hx).1, ?_⟩
      rw [hkW x hx]
      have h1 : 1 ≤ r x := by
        have h2 := Finset.single_le_sum (f := fun y => if s(x, y) ∈ S then 1 else 0)
          (fun _ _ => Nat.zero_le _) (hE x y (hS hxy)).2.2.2
        simpa only [hxy, ↓reduceIte] using h2
      rcases hrW x hx with h2 | h2 <;> omega
    induction e₀ using Sym2.ind with
    | _ x y =>
    rcases (hE x y (hS he₀)).2.1 with h1 | h1
    · exact key x h1 y he₀
    · exact key y h1 x (by rw [Sym2.eq_swap]; exact he₀)

omit [DecidableEq V] in
/-- A simple weight with all degrees `4` has a cubic subweight. -/
private theorem cubic_of_simple (hA : IsFour A m) (hs : ∀ x y, m x y ≤ 1) (hne : A.Nonempty) :
    HasCubic A m := by
  classical
  obtain ⟨U, hU, hUmin⟩ := Finset.exists_min_image
    (A.powerset.filter fun U => U.Nonempty ∧ wt m U (A \ U) ≤ 2) Finset.card
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subset_rfl, hne, by simp [wt]⟩⟩
  obtain ⟨hUA, hUn, hU2⟩ := Finset.mem_filter.mp hU
  rw [Finset.mem_powerset] at hUA
  have hAU : ∀ f : V → ℕ, ∑ y ∈ A, f y = ∑ y ∈ U, f y + ∑ y ∈ A \ U, f y := fun f => by
    rw [← Finset.sum_sdiff hUA, add_comm]
  have hmin : ∀ S ⊆ U, S.Nonempty → S ≠ U → 4 ≤ wt m S (A \ S) := by
    intro S hS hSn hSU
    have h1 : S.card < U.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS, hSU⟩)
    have h2 : ¬ wt m S (A \ S) ≤ 2 := fun h => by
      have := hUmin S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hS.trans hUA), hSn, h⟩)
      omega
    obtain ⟨t, ht⟩ := even_cut hA (hS.trans hUA)
    omega
  have hsplit : ∀ S ⊆ U, wt m S (A \ S) = wt m S (U \ S) + wt m S (A \ U) := by
    intro S hS
    rw [← wt_union_right S (Finset.disjoint_sdiff.mono_left Finset.sdiff_subset)]
    congr 1
    ext x
    have h1 : x ∈ U → x ∈ A := fun h => hUA h
    have h2 : x ∈ S → x ∈ U := fun h => hS h
    simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  obtain ⟨t, ht⟩ := even_cut hA hUA
  rcases (by omega : wt m U (A \ U) = 0 ∨ wt m U (A \ U) = 2) with h0 | h2
  · -- no edge leaves `U`
    have hout : ∀ x ∈ U, ∑ y ∈ A \ U, m x y = 0 := by
      unfold wt at h0
      exact fun x hx => Finset.sum_eq_zero_iff.mp h0 x hx
    have hU4 : IsFour U m := ⟨hA.symm, hA.loopless, fun x hx => by
      have := hA.deg x (hUA hx)
      rwa [hAU, hout x hx, add_zero] at this⟩
    have hUc : Conn U m := by
      intro S hS hSn hSU
      have h1 := hmin S hS hSn hSU
      have h2 : wt m S (A \ U) ≤ wt m U (A \ U) := wt_mono hS subset_rfl
      rw [hsplit S hS] at h1
      omega
    rcases Nat.even_or_odd U.card with he | ho
    · exact (cubic_of_even hU4 hUc he hUn).mono hUA
    · refine (cubic_of_odd _ U m rfl hU4 hUc ho ?_ ?_).mono hUA
      · obtain ⟨x, hx⟩ := hUn
        have h1 := hU4.deg x hx
        have h3 : ∑ y ∈ U, m x y ≤ U.card := by
          simpa using Finset.sum_le_card_nsmul U (fun y => m x y) 1 (fun y _ => hs x y)
        omega
      · intro x _ y _ x' _ y' _ h1
        have := hs x y; omega
  · -- two edges leave `U`
    have hsum : ∑ x ∈ U, ∑ y ∈ A \ U, m x y = 2 := h2
    obtain ⟨a, ha, hane⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact two_ne_zero)
    have hsum' := hsum
    rw [← Finset.add_sum_erase _ _ ha] at hsum'
    have hdega := hA.deg a (hUA ha)
    rw [hAU, ← Finset.add_sum_erase U (fun y => m a y) ha, hA.loopless, zero_add] at hdega
    have ha1 : ∑ y ∈ A \ U, m a y = 1 := by
      by_contra hne1
      have h3 : ∑ y ∈ A \ U, m a y = 2 := by omega
      have h4 : (U.erase a).Nonempty := by
        by_contra h5
        rw [Finset.not_nonempty_iff_eq_empty] at h5
        rw [h5, Finset.sum_empty] at hdega
        omega
      have h5 := hmin _ (Finset.erase_subset a U) h4 (fun h => by
        have := Finset.notMem_erase a U; rw [h] at this; exact this ha)
      rw [hsplit _ (Finset.erase_subset a U), Finset.sdiff_erase_self ha] at h5
      have h6 : wt m (U.erase a) {a} = ∑ y ∈ U.erase a, m a y := by
        unfold wt
        exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_singleton, hA.symm]
      have h7 : wt m (U.erase a) (A \ U) = 0 := by unfold wt; omega
      omega
    obtain ⟨b, hb', hb1, hb2⟩ := exists_of_sum_eq_one
      (s := U.erase a) (g := fun x => ∑ y ∈ A \ U, m x y) (by omega)
    obtain ⟨hba, hb⟩ := Finset.mem_erase.mp hb'
    have hab : a ≠ b := hba.symm
    have hout : ∀ x ∈ U, ∑ y ∈ A \ U, m x y =
        (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
      intro x hx
      by_cases h3 : x = a
      · simp [h3, ha1, hab]
      · by_cases h4 : x = b
        · simp only [h4, hb1, hba, ↓reduceIte]
        · simp only [h3, h4, ↓reduceIte, add_zero]
          exact hb2 x (Finset.mem_erase.mpr ⟨h3, hx⟩) h4
    have hU4 : IsFour U (addE a b m) := by
      refine ⟨addE_symm hA.symm, addE_loopless hab hA.loopless, fun x hx => ?_⟩
      have h3 := hA.deg x (hUA hx)
      rw [hAU, hout x hx] at h3
      rw [addE_sum hab]
      simpa only [ha, hb, and_true] using h3
    have hUc : Conn U (addE a b m) := by
      -- for sets avoiding at least one of `a`, `b`
      have main : ∀ S ⊆ U, S.Nonempty → S ≠ U → ¬ (a ∈ S ∧ b ∈ S) →
          4 ≤ wt (addE a b m) S (U \ S) := by
        intro S hS hSn hSU hnot
        have h3 := hmin S hS hSn hSU
        have h4 : wt m S (A \ U) = (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) := by
          unfold wt
          rw [Finset.sum_congr rfl fun x hx => hout x (hS hx), Finset.sum_add_distrib,
            Finset.sum_ite_eq', Finset.sum_ite_eq']
        rw [hsplit S hS, h4] at h3
        rw [wt_addE hab]
        simp only [Finset.mem_sdiff, ha, hb, true_and]
        by_cases h5 : a ∈ S <;> by_cases h6 : b ∈ S <;> simp [h5, h6] at hnot h3 ⊢ <;> omega
      intro S hS hSn hSU
      by_cases h3 : a ∈ S ∧ b ∈ S
      · have h4 := main (U \ S) Finset.sdiff_subset
          (Finset.sdiff_nonempty.mpr fun h => hSU (Finset.Subset.antisymm hS h))
          (fun h => by have := h ▸ ha; exact (Finset.mem_sdiff.mp this).2 h3.1)
          (fun h => (Finset.mem_sdiff.mp h.1).2 h3.1)
        rwa [cut_compl hU4 hS] at h4
      · exact main S hS hSn hSU h3
    rcases Nat.even_or_odd U.card with he | ho
    · exact (cubic_of_even_two hab hA.symm ha hb hU4 hUc he).mono hUA
    · have hcub : HasCubic U (addE a b m) := by
        refine cubic_of_odd _ U _ rfl hU4 hUc ho ?_ ?_
        · have h3 : 1 < U.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
          obtain ⟨r, hr⟩ := ho; omega
        · have key : ∀ x y, 2 ≤ addE a b m x y → s(x, y) = s(a, b) := by
            intro x y h3
            have h4 := hs x y
            simp only [addE] at h3
            by_cases e : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
            · rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
            · simp only [e, ↓reduceIte] at h3; omega
          intro x _ y _ x' _ y' _ h3 h4
          rw [key x y h3, key x' y' h4]
      obtain ⟨g, gs, gle, gdeg, x1, hx1, gx1⟩ := hcub
      by_cases hlt : m a b < g a b
      · obtain ⟨g', gs', gle', gsum⟩ := exists_drop hab hA.symm ha hb gs gle hlt
        have h11 : Ext U m a b 1 1 := ⟨g', gs', gle', fun x hx => by rw [gsum]; exact gdeg x hx⟩
        have h10 := ext_one_zero hab hA.symm ha hb hU4 hUc ho
        have h01 : Ext U m a b 0 1 := by
          rw [addE_comm] at hU4 hUc
          obtain ⟨h, h3, h4, h5⟩ := ext_one_zero hba hA.symm hb ha hU4 hUc ho
          exact ⟨h, h3, h4, fun x hx => by
            rw [add_comm (if x = a then 0 else 0)]; exact h5 x hx⟩
        exact cubic_of_ext hA hs hUA ha hb hab hout h10 h01 h11
      · refine HasCubic.mono hUA ⟨g, gs, fun x y => ?_, gdeg, x1, hx1, gx1⟩
        by_cases e : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
        · rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · rw [gs, hA.symm]; omega
        · have := gle x y
          simp only [addE, e, ↓reduceIte, add_zero] at this
          exact this

end assembly

/-- Every finite nonempty simple graph in which every vertex has exactly four neighbours has a
nonempty subgraph all of whose vertices have exactly three neighbours. -/
private theorem exists_cubic_subgraph [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hG : ∀ v, (G.neighborSet v).ncard = 4) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧ ∀ v ∈ H.verts, (H.neighborSet v).ncard = 3 := by
  classical
  have := Fintype.ofFinite V
  let m : V → V → ℕ := fun x y => if G.Adj x y then 1 else 0
  have hsum : ∀ (R : V → V → Prop) (x : V), (∑ y, if R x y then 1 else 0) = {y | R x y}.ncard := by
    intro R x
    rw [← Finset.card_filter, Set.ncard_eq_toFinset_card']
    congr 1; ext y; simp
  have hm4 : IsFour Finset.univ m :=
    ⟨fun x y => by simp only [m, G.adj_comm], fun x => by simp [m],
      fun x _ => (hsum G.Adj x).trans (hG x)⟩
  obtain ⟨h, hs, hle, hdeg, x1, -, hx1⟩ := cubic_of_simple hm4
    (fun x y => by simp only [m]; split_ifs <;> omega) Finset.univ_nonempty
  have h01 : ∀ x y, h x y = if h x y ≠ 0 then 1 else 0 := fun x y => by
    have h1 := hle x y
    have h2 : m x y ≤ 1 := by simp only [m]; split_ifs <;> omega
    split_ifs with h3 <;> omega
  have hadj : ∀ x y, h x y ≠ 0 → G.Adj x y := fun x y h1 => by
    by_contra h2
    have h3 := hle x y
    simp only [m, h2, ↓reduceIte] at h3
    omega
  have hvert : ∀ x y, h x y ≠ 0 → ∑ y, h x y = 3 := fun x y h1 => by
    have h2 := Finset.single_le_sum (f := fun y => h x y) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ y)
    rcases hdeg x (Finset.mem_univ x) with h3 | h3
    · omega
    · exact h3
  refine ⟨{ verts := {x | ∑ y, h x y = 3}
            Adj := fun x y => h x y ≠ 0
            adj_sub := fun {x y} h1 => hadj x y h1
            edge_vert := fun {x y} h1 => hvert x y h1
            symm := ⟨fun x y h1 => by rw [hs]; exact h1⟩ }, ⟨x1, hx1⟩, fun v hv => ?_⟩
  have h1 : ∑ y, h v y = 3 := hv
  rw [Finset.sum_congr rfl fun y _ => h01 v y] at h1
  refine (hsum (fun x y => h x y ≠ 0) v).symm.trans ?_
  convert h1

end MathlibExt.GraphTheory.FourRegularCubicSubgraph

namespace MathlibExt.GraphTheory.RegularSubgraphCubicErdosProblem715Wanted

/-- Erdős Problem 715, first question: every (finite, nonempty) `4`-regular graph contains a
`3`-regular subgraph, i.e. a subgraph with a nonempty vertex set in which every vertex has exactly
`3` neighbours. -/
def fourRegularContainsCubicSubgraph : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V), (∀ v, (G.neighborSet v).ncard = 4) →
    ∃ H : G.Subgraph, H.verts.Nonempty ∧ ∀ v ∈ H.verts, (H.neighborSet v).ncard = 3

/--
Resolved true: Tashkinov proved that every `4`-regular graph contains a `3`-regular subgraph;
erdosproblems.com/715 lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem
#715, https://www.erdosproblems.com/715 (status PROVED); resolution: V. A. Tashkinov, Regular
subgraphs of regular graphs, Soviet Math. Dokl. 26 (1982), 37-38; N. Alon, S. Friedland and G.
Kalai, Every 4-regular graph plus an edge contains a 3-regular subgraph, J. Combin. Theory Ser. B 37
(1984), 92-93; for `r ≥ 5`: N. Alon, S. Friedland and G. Kalai, Regular subgraphs of almost
regular graphs, J. Combin. Theory Ser. B 37 (1984), 79-91, Theorem 4.3; erdosproblems.com/715:
'The answer is yes, proved by Tashkinov'; Alon, Friedland and Kalai showed that every r-regular
graph with r ≥ 5 contains a 3-regular subgraph, https://www.erdosproblems.com/715.
-/
theorem fourRegularContainsCubicSubgraph_holds : fourRegularContainsCubicSubgraph :=
  fun _ _ _ G hG => FourRegularCubicSubgraph.exists_cubic_subgraph G hG

end MathlibExt.GraphTheory.RegularSubgraphCubicErdosProblem715Wanted
