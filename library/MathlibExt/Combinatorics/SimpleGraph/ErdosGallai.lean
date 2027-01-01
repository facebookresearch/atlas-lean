/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic.Ring

@[expose] public section

section
namespace MathlibExt.Combinatorics.SimpleGraph.ErdosGallaiWanted

/-!
# Erdős–Gallai theorem

Graphical degree-sequence characterization via subset inequalities.
-/

section
open _root_.SimpleGraph

variable {V : Type*} [fin : Finite V] [dec : DecidableEq V] {H : SimpleGraph V}
  {x u v w l : V}

-- Count the two endpoints separately so that successive edge changes cancel pointwise.
private lemma ncard_add_edge (huv : u ≠ v) (h : ¬ H.Adj u v) (p : V) :
    ((H ⊔ edge u v).neighborSet p).ncard = (H.neighborSet p).ncard +
      (if p = u then 1 else 0) + (if p = v then 1 else 0) := by
  have endpoint {a b : V} (hab : a ≠ b) (hn : ¬ H.Adj a b) :
      ((H ⊔ edge a b).neighborSet a).ncard = (H.neighborSet a).ncard + 1 := by
    have heq : (H ⊔ edge a b).neighborSet a = insert b (H.neighborSet a) := by
      ext t
      simp only [mem_neighborSet, sup_adj, edge_adj, Set.mem_insert_iff]
      grind
    rw [heq, Set.ncard_insert_of_notMem (show b ∉ H.neighborSet a from hn)]
  by_cases hpu : p = u
  · subst p
    rw [endpoint huv h]
    simp [huv]
  by_cases hpv : p = v
  · subst p
    rw [edge_comm, endpoint huv.symm (fun ha => h ha.symm)]
    simp [huv.symm]
  have heq : (H ⊔ edge u v).neighborSet p = H.neighborSet p := by
    ext t
    simp [edge_adj, hpu, hpv]
  simp [heq, hpu, hpv]

private lemma ncard_remove_edge (h : H.Adj u v) (p : V) :
    ((H \ edge u v).neighborSet p).ncard + (if p = u then 1 else 0) +
      (if p = v then 1 else 0) = (H.neighborSet p).ncard := by
  have hn : ¬ (H \ edge u v).Adj u v := by simp [edge_adj, h.ne]
  rw [← ncard_add_edge h.ne hn, sdiff_sup_self, sup_edge_of_adj _ h]

/-- In a graph `H` on a finite vertex type with decidable equality, replacing an edge `vu` by `xu`
and `wv`, where `x ≠ u`, `w ≠ v` and neither `xu` nor `wv` is an edge of `H`, raises the degrees of
`x` and `w` by one each (by two if `w = x`) and keeps all other degrees. -/
private lemma ncard_replace_edge (hvu : H.Adj v u) (hxu : x ≠ u) (hnxu : ¬ H.Adj x u)
    (hwv : w ≠ v) (hnwv : ¬ H.Adj w v) (p : V) :
    (((H \ edge v u) ⊔ edge x u ⊔ edge w v).neighborSet p).ncard =
      (H.neighborSet p).ncard + (if p = x then 1 else 0) + (if p = w then 1 else 0) := by
  have hwu : w ≠ u := fun e => hnwv (e.symm ▸ hvu.symm)
  have hn₁ : ¬ (H \ edge v u).Adj x u := fun h => hnxu h.1
  have hn₂ : ¬ ((H \ edge v u) ⊔ edge x u).Adj w v := by
    rw [sup_adj]
    exact not_or.mpr ⟨fun h => hnwv h.1, by simp [edge_adj, hwu, hvu.ne]⟩
  rw [ncard_add_edge hwv hn₂, ncard_add_edge hxu hn₁]
  have h := ncard_remove_edge hvu p
  omega

/-- Replace `vu` and `wl` by `xu` and `wv`. The two removed edges may share `u = l`. -/
private def switchEdges (H : SimpleGraph V) (x u v w l : V) : SimpleGraph V :=
  ((H \ edge v u) \ edge w l) ⊔ edge x u ⊔ edge w v

/-- The switch transfers one unit of degree from `l` to `x`, with no net change if `l = x`. -/
private lemma ncard_switchEdges (hvu : H.Adj v u) (hwl : H.Adj w l)
    (hxu : x ≠ u) (hnxu : ¬ H.Adj x u) (hwv : w ≠ v) (hnwv : ¬ H.Adj w v) (p : V) :
    ((switchEdges H x u v w l).neighborSet p).ncard + (if p = l then 1 else 0) =
      (H.neighborSet p).ncard + (if p = x then 1 else 0) := by
  have hwu : w ≠ u := fun e => hnwv (e.symm ▸ hvu.symm)
  have hvu' : (H \ edge w l).Adj v u := ⟨hvu, by simp [edge_adj, hwv.symm, hwu.symm]⟩
  have h₁ := ncard_replace_edge hvu' hxu (fun h => hnxu h.1) hwv (fun h => hnwv h.1) p
  have h₂ := ncard_remove_edge hwl p
  rw [switchEdges, sdiff_right_comm]
  omega

/-- Switching `vu` and `v'w` to `xu` and `vv'`, then adding `xw`, raises the degree of `x`
by two while preserving its old neighbors and all other degrees. -/
private lemma exists_double_augmentation {v' : V} (hvu : H.Adj v u) (hv'w : H.Adj v' w)
    (hvv' : v ≠ v') (hnvv' : ¬ H.Adj v v') (hxu : x ≠ u) (hnxu : ¬ H.Adj x u)
    (hxw : x ≠ w) (hnxw : ¬ H.Adj x w) (hwu : w ≠ u) :
    ∃ G : SimpleGraph V, H.neighborSet x ⊆ G.neighborSet x ∧
      ∀ p, (G.neighborSet p).ncard = (H.neighborSet p).ncard + (if p = x then 2 else 0) := by
  let K := switchEdges H x u v v' w
  have hxv : x ≠ v := fun e => hnxu (e.symm ▸ hvu)
  have hxv' : x ≠ v' := fun e => hnxw (e.symm ▸ hv'w)
  have hx : K.neighborSet x = insert u (H.neighborSet x) := by
    ext t
    simp only [K, switchEdges, mem_neighborSet, sup_adj, sdiff_adj, edge_adj, Set.mem_insert_iff]
    grind
  have hn : ¬ K.Adj x w := by
    rw [← mem_neighborSet, hx, Set.mem_insert_iff]
    exact not_or.mpr ⟨hwu, hnxw⟩
  refine ⟨K ⊔ edge x w, ?_, ?_⟩
  · rw [neighborSet_sup, hx]
    exact (Set.subset_insert _ _).trans Set.subset_union_left
  · intro p
    rw [ncard_add_edge hxw hn]
    have hd := ncard_switchEdges hvu hv'w hxu hnxu hvv'.symm (fun ha => hnvv' ha.symm) p
    change (K.neighborSet p).ncard + _ = _ at hd
    rw [Nat.add_right_comm, hd]
    split <;> rfl

end

/-- For a graph `G` on a finite vertex type with decidable equality and a finite set `S` of
vertices, the degrees of the vertices in `S` add up to the numbers of neighbors in `S`, summed over
the vertices in `S` and then over those outside `S`. -/
private lemma sum_ncard_neighborSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) :
    ∑ v ∈ S, (G.neighborSet v).ncard = ∑ v ∈ S, (G.neighborSet v ∩ S).ncard +
      ∑ w ∈ Finset.univ \ S, (G.neighborSet w ∩ S).ncard := by
  classical
  have hcross : ∑ v ∈ S, (G.neighborSet v \ S).ncard =
      ∑ w ∈ Finset.univ \ S, (G.neighborSet w ∩ S).ncard := by
    simp_rw [Set.ncard_eq_toFinset_card', Finset.card_eq_sum_ones]
    exact Finset.sum_comm' (by simp [G.adj_comm, and_comm, and_left_comm])
  rw [← hcross, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => (Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _).symm

/--
**Erdős–Gallai theorem.** Let $V$ be a finite set and $d \colon V \to \mathbb{N}$. There is a
simple graph on $V$ in which every vertex $v$ has degree $d(v)$ if and only if the sum
$\sum_{v \in V} d(v)$ is even and, for every subset $S \subseteq V$,
$$\sum_{v \in S} d(v) \le |S|(|S| - 1) + \sum_{v \in V \setminus S} \min(d(v), |S|).$$

Source: P. Erdős and T. Gallai, Graphs with prescribed degrees of vertices,
Matematikai Lapok 11 (1960), 264-274.

Proves `Wanted` entry `erdos_gallai`.
-/
theorem erdos_gallai {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) :
    (∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, ∀ v, G.degree v = d v) ↔
      Even (∑ v : V, d v) ∧
        ∀ S : Finset V,
          ∑ v ∈ S, d v ≤ S.card * (S.card - 1) +
            ∑ v ∈ Finset.univ \ S, min (d v) S.card := by
  classical
  constructor
  · -- Necessity: a realizing graph implies evenness and the subset inequalities.
    rintro ⟨G, hdec, hG⟩
    have hsum : ∑ v : V, d v = 2 * G.edgeFinset.card := by
      have hA : ∑ v : V, d v = ∑ v : V, G.degree v :=
        Finset.sum_congr rfl (fun v _ => (hG v).symm)
      have hB : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
        @SimpleGraph.sum_degrees_eq_twice_card_edges V G _ hdec
      exact hA.trans hB
    refine ⟨⟨G.edgeFinset.card, by omega⟩, ?_⟩
    intro S
    have hdeg : ∀ v : V, (G.neighborSet v).ncard = d v := fun v =>
      (SimpleGraph.ncard_neighborSet G v).trans (hG v)
    have hinside : ∀ v ∈ S, (G.neighborSet v ∩ S).ncard ≤ S.card - 1 := by
      intro v hv
      rw [← Finset.card_erase_of_mem hv, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard fun w hw => Finset.mem_erase.mpr ⟨hw.1.ne.symm, hw.2⟩
    have hmin : ∀ w ∈ Finset.univ \ S, (G.neighborSet w ∩ S).ncard ≤ min (d w) S.card := by
      intro w _
      refine le_min ?_ ?_
      · exact (Set.ncard_le_ncard Set.inter_subset_left).trans_eq (hdeg w)
      · exact (Set.ncard_le_ncard Set.inter_subset_right).trans_eq (Set.ncard_coe_finset S)
    calc ∑ v ∈ S, d v
        = ∑ v ∈ S, (G.neighborSet v).ncard :=
          Finset.sum_congr rfl (fun v _ => (hdeg v).symm)
      _ = ∑ v ∈ S, (G.neighborSet v ∩ S).ncard
          + ∑ w ∈ Finset.univ \ S, (G.neighborSet w ∩ S).ncard :=
          sum_ncard_neighborSet G S
      _ ≤ S.card * (S.card - 1)
          + ∑ w ∈ Finset.univ \ S, min (d w) S.card :=
          Nat.add_le_add (Finset.sum_le_card_nsmul _ _ _ hinside) (Finset.sum_le_sum hmin)
  · -- Sufficiency: evenness plus the subset inequalities imply realizability.
    rintro ⟨heven, hineq⟩
    by_cases hempty : IsEmpty V
    · refine ⟨⊥, Classical.decRel _, ?_⟩
      intro v
      exact (hempty.false v).elim
    · rw [not_isEmpty_iff] at hempty
      -- Tie-breaking key (hint (a)).
      set key : V → ℕ := fun v => d v * Fintype.card V + (Fintype.equivFin V v).val
        with hkey
      have hk : ∀ v : V, key v
          = d v * Fintype.card V + (Fintype.equivFin V v).val := fun v => rfl
      have e_inj : Function.Injective (Fintype.equivFin V) :=
        (Fintype.equivFin V).injective
      have e_lt : ∀ v : V, (Fintype.equivFin V v).val < Fintype.card V :=
        fun v => Fin.is_lt _
      have key_lt_of_d_lt : ∀ {v w : V}, d v < d w → key v < key w := by
        intro v w h
        have e1 : (Fintype.equivFin V v).val < Fintype.card V := e_lt v
        have h1 : d v * Fintype.card V + (Fintype.equivFin V v).val
            < d v * Fintype.card V + Fintype.card V := by
          omega
        have h2 : d v * Fintype.card V + Fintype.card V
            ≤ d w * Fintype.card V := by
          have hle : d v + 1 ≤ d w := h
          calc d v * Fintype.card V + Fintype.card V
              = (d v + 1) * Fintype.card V := by ring
            _ ≤ d w * Fintype.card V := Nat.mul_le_mul hle (le_refl _)
        have h3 : d w * Fintype.card V
            ≤ d w * Fintype.card V + (Fintype.equivFin V w).val :=
          Nat.le_add_right _ _
        have hv : key v
            = d v * Fintype.card V + (Fintype.equivFin V v).val := hk v
        have hw : key w
            = d w * Fintype.card V + (Fintype.equivFin V w).val := hk w
        omega
      have key_ge_of_lt : ∀ {v w : V}, key v < key w → d v ≤ d w := by
        intro v w hlt
        by_contra hle
        have hle' : d w < d v := lt_of_not_ge hle
        exact absurd (key_lt_of_d_lt hle') (not_lt_of_gt hlt)
      have key_inj : Function.Injective key := by
        intro v w h
        by_contra hne
        rcases lt_trichotomy (d v) (d w) with hlt | heq | hgt
        · have hlt' := key_lt_of_d_lt hlt
          omega
        · have hv : key v
              = d v * Fintype.card V + (Fintype.equivFin V v).val := hk v
          have hw : key w
              = d w * Fintype.card V + (Fintype.equivFin V w).val := hk w
          rw [← heq] at hw
          have hev : (Fintype.equivFin V v).val
              = (Fintype.equivFin V w).val := by omega
          exact hne (e_inj (Fin.val_injective hev))
        · have hgt' := key_lt_of_d_lt hgt
          omega
      -- Subrealizations and the maximal one (hint (b)).
      -- Degrees are tracked via `Set.ncard` of neighbor sets, which needs no
      -- `DecidableRel` instance (this avoids an instance mismatch between the
      -- classical `H.degree` used for a variable graph and the computable
      -- `Bot.adjDecidable`-based `degree` of `⊥`).
      set Smax : Finset (SimpleGraph V) :=
        Finset.univ.filter (fun H => ∀ v, (H.neighborSet v).ncard ≤ d v) with hSmax
      have hbot_mem : (⊥ : SimpleGraph V) ∈ Smax := by
        rw [hSmax, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro v
        have h1 : (⊥ : SimpleGraph V).neighborSet v = ∅ :=
          SimpleGraph.neighborSet_bot
        rw [h1]
        simp
      obtain ⟨H, hHmem, hHmax⟩ := Finset.exists_max_image Smax
        (fun H => ∑ v, 2 ^ key v * (H.neighborSet v).ncard) ⟨⊥, hbot_mem⟩
      have hHle : ∀ v, (H.neighborSet v).ncard ≤ d v :=
        (Finset.mem_filter.mp hHmem).2
      -- It remains to show H saturates every vertex (hints (L), (P), C0-C3).
      have hsat_nc : ∀ v, (H.neighborSet v).ncard = d v := by
        by_contra hcon
        rw [not_forall] at hcon
        obtain ⟨v0, hv0⟩ := hcon
        -- D is the set of deficient vertices; it is nonempty.
        set D : Finset V := Finset.univ.filter
          (fun v => (H.neighborSet v).ncard < d v) with hD
        have hDmem : v0 ∈ D := by
          rw [hD, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hle : (H.neighborSet v0).ncard ≤ d v0 := hHle v0
          omega
        -- x is the element of D with the largest key.
        obtain ⟨x, hxD, hxmax⟩ := Finset.exists_max_image D key ⟨v0, hDmem⟩
        have hxmem : x ∈ Finset.univ.filter
            (fun u => (H.neighborSet u).ncard < d u) := by
          rw [← hD]
          exact hxD
        have hxlt : (H.neighborSet x).ncard < d x :=
          (Finset.mem_filter.mp hxmem).2
        -- (L) Neighbor lemma: a saturated vertex v ≠ x with d x ≤ d v
        -- has a neighbor u with u ≠ x and ¬ Adj x u.
        have hL : ∀ v : V, v ≠ x → (H.neighborSet v).ncard = d v →
            d x ≤ d v → ∃ u, H.Adj v u ∧ u ≠ x ∧ ¬ H.Adj x u := by
          intro v hne hsatv hdx
          by_contra hcon
          have hcon2 : ∀ w, H.Adj v w → w ≠ x → H.Adj x w := by
            intro w hw hne2
            by_contra hadj
            exact hcon ⟨w, hw, hne2, hadj⟩
          have hxnot : x ∉ H.neighborSet x :=
            fun h => (H.ne_of_adj h) rfl
          have hne_v : v ∉ H.neighborSet v :=
            fun h => (H.ne_of_adj h) rfl
          by_cases hadj : H.Adj v x
          · have hsub : H.neighborSet v
                ⊆ insert x (H.neighborSet x \ {v}) := by
              intro w hw
              simp only [Set.mem_insert_iff, Set.mem_sdiff,
                Set.mem_singleton_iff]
              by_cases heq : w = x
              · exact Or.inl heq
              · refine Or.inr ⟨hcon2 w hw heq, ?_⟩
                intro hvv
                rw [hvv] at hw
                exact hne_v hw
            have hle1 : (H.neighborSet v).ncard
                ≤ (insert x (H.neighborSet x \ {v})).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
            have hnotmem : x ∉ H.neighborSet x \ {v} := by
              simp only [Set.mem_sdiff, Set.mem_singleton_iff]
              exact fun h => hxnot h.1
            have hcard : (insert x (H.neighborSet x \ {v})).ncard
                = (H.neighborSet x \ {v}).ncard + 1 :=
              Set.ncard_insert_of_notMem hnotmem
            have hmem_v : v ∈ H.neighborSet x := H.adj_symm hadj
            have hcard2 : (H.neighborSet x \ {v}).ncard + 1
                = (H.neighborSet x).ncard := by
              have hfinx : (H.neighborSet x).Finite := Set.toFinite _
              have h := Set.ncard_sdiff_singleton_add_one hmem_v hfinx
              omega
            have hle : (H.neighborSet v).ncard
                ≤ (H.neighborSet x).ncard := by omega
            omega
          · have hsub : H.neighborSet v ⊆ H.neighborSet x := by
              intro w hw
              by_cases heq : w = x
              · subst heq
                exact absurd hw hadj
              · exact hcon2 w hw heq
            have hle : (H.neighborSet v).ncard
                ≤ (H.neighborSet x).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
            omega
        -- Below, eps is the deficit d x - deg x at x, which is positive.
        -- If x is the only deficient vertex of U, the degrees in U miss their target by eps.
        have hdeficit : ∀ U : Finset V, x ∈ U →
            (∀ v ∈ U, v ≠ x → (H.neighborSet v).ncard = d v) →
            ∑ v ∈ U, d v =
              ∑ v ∈ U, (H.neighborSet v).ncard + (d x - (H.neighborSet x).ncard) := by
          intro U hxU hU
          have hgap : ∑ v ∈ U, (d v - (H.neighborSet v).ncard) = d x - (H.neighborSet x).ncard :=
            Finset.sum_eq_single_of_mem x hxU fun v hv hvx => by rw [hU v hv hvx, Nat.sub_self]
          rw [← hgap, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => (Nat.add_sub_of_le (hHle v)).symm
        -- (P) Parity lemma: if eps = 1, another deficient vertex lies below x.
        have hP : d x - (H.neighborSet x).ncard = 1 →
            ∃ y, y ≠ x ∧ (H.neighborSet y).ncard < d y ∧ key y < key x := by
          intro heps1
          by_contra hcon
          have hsat_rest : ∀ y, y ≠ x → (H.neighborSet y).ncard = d y := by
            intro y hne
            by_contra hne_eq
            have hlt : (H.neighborSet y).ncard < d y :=
              lt_of_le_of_ne (hHle y) hne_eq
            have hyD : y ∈ D := by
              rw [hD, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hlt⟩
            have hle : key y ≤ key x := hxmax y hyD
            have hne_key : key y ≠ key x := fun h => hne (key_inj h)
            have hlt_key : key y < key x := lt_of_le_of_ne hle hne_key
            exact hcon ⟨y, hne, hlt, hlt_key⟩
          have hdeg_sum :=
            @SimpleGraph.sum_degrees_eq_twice_card_edges V H _ inferInstance
          have hsum_nc : ∑ v, (H.neighborSet v).ncard
              = 2 * H.edgeFinset.card := by
            rw [← hdeg_sum]
            apply Finset.sum_congr rfl
            intro v _
            exact SimpleGraph.ncard_neighborSet H v
          have htotal : ∑ v : V, d v = 2 * H.edgeFinset.card + 1 := by
            rw [hdeficit Finset.univ (Finset.mem_univ x) (fun v _ => hsat_rest v), hsum_nc, heps1]
          obtain ⟨k, hk⟩ := heven
          omega
        -- T is the set of vertices with key >= key x; r = |T|.
        set T : Finset V := Finset.univ.filter
          (fun v => key x ≤ key v) with hT
        set r : ℕ := T.card with hr
        have hxT : x ∈ T := by
          rw [hT, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, le_refl _⟩
        have hTmem : ∀ v : V, v ∈ T ↔ key x ≤ key v := by
          intro v
          constructor
          · intro hv
            rw [hT, Finset.mem_filter] at hv
            exact hv.2
          · intro hle
            rw [hT, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hle⟩
        have hTout : ∀ w : V, w ∉ T → key w < key x := by
          intro w hw
          have h : ¬ key x ≤ key w :=
            fun hle => hw ((hTmem w).mpr hle)
          exact not_le.mp h
        have hTdx : ∀ v : V, v ∈ T → d x ≤ d v := by
          intro v hv
          have hle : key x ≤ key v := (hTmem v).mp hv
          by_contra hcon
          have hlt : d v < d x := not_le.mp hcon
          have hkey : key v < key x := key_lt_of_d_lt hlt
          omega
        have hTsat : ∀ v : V, v ∈ T → v ≠ x →
            (H.neighborSet v).ncard = d v := by
          intro v hv hne
          have hle := hHle v
          by_contra hne_eq
          have hlt : (H.neighborSet v).ncard < d v :=
            lt_of_le_of_ne hle hne_eq
          have hvD : v ∈ D := by
            rw [hD, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hlt⟩
          have hle_key : key v ≤ key x := hxmax v hvD
          have hge_key : key x ≤ key v := (hTmem v).mp hv
          have heq : key v = key x :=
            le_antisymm hle_key hge_key
          exact hne (key_inj heq)
        -- A graph move cannot transfer a unit of degree from a lower-key vertex to x:
        -- this stays within the degree bounds and improves the maximal score (hint (c)).
        have no_transfer (G : SimpleGraph V) (z : V) (hz : key z < key x)
            (hdeg : ∀ p, (G.neighborSet p).ncard + (if p = z then 1 else 0) =
              (H.neighborSet p).ncard + (if p = x then 1 else 0)) : False := by
          have hxz : x ≠ z := fun h => (ne_of_gt hz) (congrArg key h)
          have hGle : ∀ p, (G.neighborSet p).ncard ≤ d p := by
            intro p
            have hd := hdeg p
            by_cases hp : p = x
            · subst p
              rw [ite_eq_right hxz, Nat.add_zero, ite_eq_left rfl] at hd
              exact hd.le.trans hxlt
            · rw [ite_eq_right hp, Nat.add_zero] at hd
              exact (Nat.le_add_right ..).trans (hd.le.trans (hHle p))
          have hGmem : G ∈ Smax := by
            rw [hSmax, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hGle⟩
          have hsum : ∑ p, 2 ^ key p * (G.neighborSet p).ncard + 2 ^ key z =
              ∑ p, 2 ^ key p * (H.neighborSet p).ncard + 2 ^ key x := by
            have h := Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) =>
              congrArg (2 ^ key p * ·) (hdeg p)
            simpa [mul_add, Finset.sum_add_distrib] using h
          have hmax := hHmax G hGmem
          have hpow := Nat.pow_lt_pow_right one_lt_two hz
          omega
        -- Nor can a graph move add one unit of degree at x and one at a vertex w (possibly x
        -- itself) with room for it: no degree drops, so the maximal score improves again.
        have no_gain (G : SimpleGraph V) (w : V)
            (hw : (H.neighborSet w).ncard + (if w = x then 1 else 0) < d w)
            (hdeg : ∀ p, (G.neighborSet p).ncard = (H.neighborSet p).ncard +
              (if p = x then 1 else 0) + (if p = w then 1 else 0)) : False := by
          have hGle : ∀ p, (G.neighborSet p).ncard ≤ d p := by
            intro p
            have hp := hHle p
            rw [hdeg]
            grind
          have hGmem : G ∈ Smax := by
            rw [hSmax, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hGle⟩
          apply not_lt_of_ge (hHmax G hGmem)
          refine Finset.sum_lt_sum (fun p _ => Nat.mul_le_mul_left _ ?_)
            ⟨x, Finset.mem_univ x, Nat.mul_lt_mul_of_pos_left ?_ (Nat.two_pow_pos _)⟩
          · rw [hdeg, Nat.add_assoc]
            exact Nat.le_add_right ..
          · rw [hdeg, ite_eq_left rfl]
            omega
        -- C0: x is adjacent to every other deficient vertex.
        have hC0 : ∀ y : V, y ≠ x →
            (H.neighborSet y).ncard < d y → H.Adj x y := by
          intro y hyne hylt
          by_contra hnad
          exact no_gain (H ⊔ SimpleGraph.edge x y) y (by simpa [hyne] using hylt)
            (ncard_add_edge hyne.symm hnad)
        -- C1: x is adjacent to every v in T other than x.
        have hC1 : ∀ v : V, v ∈ T → v ≠ x → H.Adj x v := by
          intro v hvT hvx
          by_contra hnad
          obtain ⟨u, huv, hux_ne, hnux⟩ := hL v hvx (hTsat v hvT hvx) (hTdx v hvT)
          by_cases heps : d x - (H.neighborSet x).ncard = 1
          · -- eps = 1: remove vu and xy, add xu and xv.
            obtain ⟨y, hyne, hylt, hkey_y⟩ := hP heps
            exact no_transfer (switchEdges H x u v x y) y hkey_y
              (ncard_switchEdges huv (hC0 y hyne hylt) hux_ne.symm hnux hvx.symm hnad)
          · -- eps >= 2: remove vu, add xu and xv.
            refine no_gain ((H \ SimpleGraph.edge v u) ⊔ SimpleGraph.edge x u ⊔
              SimpleGraph.edge x v) x ?_
              (ncard_replace_edge huv hux_ne.symm hnux hvx.symm hnad)
            rw [ite_eq_left rfl]
            omega
        -- After C1, every u from (L) lies outside T.
        have hL_out : ∀ v : V, v ∈ T → v ≠ x → ∀ u : V,
            H.Adj v u → u ≠ x → ¬ H.Adj x u → u ∉ T := by
          intro v hvT hvx u huv hux_ne hnux huT
          have hadj : H.Adj x u := hC1 u huT hux_ne
          exact hnux hadj
        -- C2: for w outside T, |N(w) ∩ T| >= min (d w) r.
        have hC2 : ∀ w : V, w ∉ T →
            min (d w) r ≤ (H.neighborSet w ∩ ↑T).ncard := by
          intro w hwT
          by_contra hcon
          have hlt : (H.neighborSet w ∩ ↑T).ncard < min (d w) r :=
            not_le.mp hcon
          have hw_ne_x : w ≠ x := fun h => hwT (h.symm ▸ hxT)
          -- Some v in T is not adjacent to w.
          have hcard_lt : ((H.neighborSet w ∩ ↑T).toFinset).card < T.card := by
            rw [← Set.ncard_eq_toFinset_card', ← hr]
            exact hlt.trans_le (min_le_right _ _)
          obtain ⟨v, hvT, hvs⟩ :=
            Finset.exists_mem_notMem_of_card_lt_card hcard_lt
          have hnadj : ¬ H.Adj w v := fun hadj =>
            hvs (Set.mem_toFinset.mpr ⟨hadj, Finset.mem_coe.mpr hvT⟩)
          have hwv : w ≠ v := fun h => hwT (h.symm ▸ hvT)
          by_cases hdeg : (H.neighborSet w).ncard < min (d w) r
          · -- Case (i): deg w < min, so w is deficient and adjacent to x.
            have hw_def : (H.neighborSet w).ncard < d w :=
              lt_of_lt_of_le hdeg (min_le_left _ _)
            have hvx : v ≠ x := fun h => hnadj (h.symm ▸ (hC0 w hw_ne_x hw_def).symm)
            obtain ⟨u, huv, hux_ne, hnux⟩ := hL v hvx (hTsat v hvT hvx) (hTdx v hvT)
            -- Move: remove vu, add xu and wv. x and w rise by 1.
            exact no_gain ((H \ SimpleGraph.edge v u) ⊔ SimpleGraph.edge x u ⊔
              SimpleGraph.edge w v) w (by simpa [hw_ne_x] using hw_def)
              (ncard_replace_edge huv hux_ne.symm hnux hwv hnadj)
          · -- Case (ii): deg w >= min > inter.
            have hge : min (d w) r ≤ (H.neighborSet w).ncard :=
              not_lt.mp hdeg
            have hlt_deg : (H.neighborSet w ∩ ↑T).ncard <
                (H.neighborSet w).ncard := by
              omega
            have hex_l : ∃ l, H.Adj w l ∧ l ∉ T := by
              by_contra hcon2
              have hsub : H.neighborSet w ⊆ ↑T := by
                intro l hl
                by_contra hlT
                have hlT' : l ∉ T :=
                  fun h => hlT (Finset.mem_coe.mpr h)
                exact hcon2 ⟨l, hl, hlT'⟩
              have heq : H.neighborSet w ∩ ↑T =
                  H.neighborSet w := by
                ext v
                simp only [Set.mem_inter_iff]
                constructor
                · intro h
                  exact h.1
                · intro h
                  exact ⟨h, hsub h⟩
              have hcard_eq : (H.neighborSet w ∩ ↑T).ncard =
                  (H.neighborSet w).ncard := by
                rw [heq]
              omega
            obtain ⟨l, hadj_wl, hlT⟩ := hex_l
            have hkey_l : key l < key x := hTout l hlT
            by_cases heq_vx : v = x
            · -- Move the edge wl to wx.
              subst v
              have hn : ¬ (H \ SimpleGraph.edge w l).Adj w x := fun h => hnadj h.1
              apply no_transfer ((H \ SimpleGraph.edge w l) ⊔ SimpleGraph.edge w x) l hkey_l
              intro p
              rw [ncard_add_edge hw_ne_x hn, Nat.add_right_comm _ _ (if p = l then 1 else 0),
                ncard_remove_edge hadj_wl]
            · -- Replace vu and wl by xu and wv, whether or not u = l.
              obtain ⟨u, huv, hux_ne, hnux⟩ :=
                hL v heq_vx (hTsat v hvT heq_vx) (hTdx v hvT)
              exact no_transfer (switchEdges H x u v w l) l hkey_l
                (ncard_switchEdges huv hadj_wl hux_ne.symm hnux hwv hnadj)
        -- C3: T is a clique.
        have hC3 : ∀ v : V, v ∈ T → ∀ v' : V, v' ∈ T →
            v ≠ v' → H.Adj v v' := by
          intro v hvT v' hvT' hne
          by_contra hnad
          have hvx_ne : v ≠ x := by
            intro hcon
            rw [hcon] at hne hnad
            have hv'x_ne : v' ≠ x := fun h => hne h.symm
            have hadj : H.Adj x v' := hC1 v' hvT' hv'x_ne
            exact hnad hadj
          have hv'x_ne : v' ≠ x := by
            intro hcon
            rw [hcon] at hne hnad
            have hadj : H.Adj x v := hC1 v hvT hne
            exact hnad (H.adj_symm hadj)
          have hsatv : (H.neighborSet v).ncard = d v :=
            hTsat v hvT hvx_ne
          have hdxv : d x ≤ d v := hTdx v hvT
          obtain ⟨u, huv, hux_ne, hnux⟩ := hL v hvx_ne hsatv hdxv
          by_cases hadj_uv' : H.Adj u v'
          · -- The same switch with w = v' and l = u transfers a unit from u to x.
            have huT : u ∉ T := hL_out v hvT hvx_ne u huv hux_ne hnux
            exact no_transfer (switchEdges H x u v v' u) u (hTout u huT)
              (ncard_switchEdges huv hadj_uv'.symm hux_ne.symm hnux hne.symm
                (fun h => hnad h.symm))
          · obtain ⟨w, hvw', hwx_ne, hnwx⟩ :=
              hL v' hv'x_ne (hTsat v' hvT' hv'x_ne) (hTdx v' hvT')
            have hwu : w ≠ u := fun h => hadj_uv' (h ▸ hvw'.symm)
            obtain ⟨G, hkeep, hdeg⟩ := exists_double_augmentation huv hvw' hne hnad
              hux_ne.symm hnux hwx_ne.symm hnwx hwu
            by_cases heps : d x - (H.neighborSet x).ncard = 1
            · -- Only one unit of room at x: remove an old edge xy to a lower-key vertex.
              obtain ⟨y, hyne, hylt, hkey_y⟩ := hP heps
              have hxy : G.Adj x y := hkeep (hC0 y hyne hylt)
              apply no_transfer (G \ SimpleGraph.edge y x) y hkey_y
              intro p
              have hd := ncard_remove_edge hxy.symm p
              rw [hdeg p] at hd
              split_ifs at hd ⊢ <;> omega
            · -- Otherwise x can take both units, with every other degree unchanged.
              refine no_gain G x ?_ (fun p => ?_)
              · rw [ite_eq_left rfl]
                omega
              · rw [hdeg]
                split <;> rfl
        -- Final contradiction: counting at S = T.
        have hsum_d := hdeficit T hxT hTsat
        have hEg := hineq T
        rw [← hr] at hEg
        have hinside : ∀ v ∈ T, (H.neighborSet v ∩ T).ncard = r - 1 := by
          intro v hvT
          have heq : H.neighborSet v ∩ T = ↑(T.erase v) := by
            ext w
            simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.mem_coe,
              Finset.mem_erase]
            exact ⟨fun h => ⟨h.1.ne.symm, h.2⟩,
              fun h => ⟨hC3 v hvT w h.2 h.1.symm, h.2⟩⟩
          rw [heq, Set.ncard_coe_finset, Finset.card_erase_of_mem hvT, ← hr]
        have hsum_inside : ∑ v ∈ T, (H.neighborSet v ∩ T).ncard = r * (r - 1) := by
          rw [Finset.sum_congr rfl hinside, Finset.sum_const, smul_eq_mul, ← hr]
        have hmin_le : ∑ w ∈ Finset.univ \ T, min (d w) r
            ≤ ∑ w ∈ Finset.univ \ T, (H.neighborSet w ∩ T).ncard :=
          Finset.sum_le_sum (fun w hw => hC2 w (Finset.mem_sdiff.mp hw).2)
        have hcount := sum_ncard_neighborSet H T
        omega
      -- Convert the ncard saturation back to `degree`.
      let : DecidableRel H.Adj := Classical.decRel _
      have hsat : ∀ v, H.degree v = d v := by
        intro v
        have h := SimpleGraph.ncard_neighborSet (G := H) (v := v)
        have hn := hsat_nc v
        omega
      exact ⟨H, inferInstance, hsat⟩

end MathlibExt.Combinatorics.SimpleGraph.ErdosGallaiWanted
end
