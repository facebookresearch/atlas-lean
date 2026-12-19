/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovChain.LazySwitchChain
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SimpleGraph.Operations
import MathlibExt.Combinatorics.SimpleGraph.ErdosGallai

/-!
# Star-constrained degree realizations

To prescribe the neighbors of one vertex, select the allowed vertices of highest degree.
Each discrepancy is removed by one valid two-edge switch, preserving any neighbors that
were fixed in advance. Deleting the selected star gives a residual degree sequence.
-/

namespace SimpleGraph

open Finset MathlibExt.Probability.LazySwitchChain

section Selection

variable {V : Type*} [DecidableEq V] (d : V → ℕ)

omit [DecidableEq V] in
private lemma exists_ranked_subset (s : Finset V) (k : ℕ) (hk : k ≤ s.card) :
    ∃ T ⊆ s, T.card = k ∧ ∀ a ∈ s, a ∉ T → ∀ b ∈ T, d a ≤ d b := by
  classical
  induction k generalizing s with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz, greatest⟩ := exists_max_image s d (card_pos.mp (by omega))
    obtain ⟨U, sub, hU, ord⟩ := ih (s.erase z) (by rw [card_erase_of_mem hz]; omega)
    have hzU : z ∉ U := fun h ↦ notMem_erase _ _ (sub h)
    refine ⟨insert z U, insert_subset hz (sub.trans (erase_subset ..)), by simp [hzU, hU], ?_⟩
    intro a has ha b hb
    have az : a ≠ z := fun e ↦ ha (mem_insert.mpr (.inl e))
    rcases mem_insert.mp hb with rfl | mem
    · exact greatest a has
    · exact ord a (mem_erase.mpr ⟨az, has⟩) (fun h ↦ ha (mem_insert_of_mem h)) b mem

/-- **A highest-degree completion of required neighbors.** Suppose the required set $F$
lies in the allowed set $A$ and does not contain the center $x$. If $|F|\le d(x)$ and at
least $d(x)$ vertices of $A$ differ from $x$, then $F$ extends to a set of $d(x)$ eligible
vertices. Every added vertex has degree at least that of each omitted eligible vertex.

Source: Kim, Toroczkai, Erdős, Miklós and Székely, *Degree-based graph construction*,
[§3, Definition 4, p. 7](https://arxiv.org/pdf/0905.4892v2#page=7), for the leftmost allowed
neighbors. The selection statement with required neighbors is derived here. -/
public theorem exists_highest_completion (x : V) (F A : Finset V) (hx : x ∉ F)
    (sub : F ⊆ A) (lo : F.card ≤ d x) (hi : d x ≤ (A.erase x).card) :
    ∃ T, x ∉ T ∧ T.card = d x ∧ F ⊆ T ∧ T ⊆ A ∧
      ∀ a ∈ A, a ≠ x → a ∉ T → ∀ b ∈ T, b ∉ F → d a ≤ d b := by
  let S := A.erase x
  have fs : F ⊆ S := fun z hz ↦ mem_erase.mpr ⟨fun h ↦ hx (h ▸ hz), sub hz⟩
  have room : d x - F.card ≤ (S \ F).card := by
    rw [card_sdiff_of_subset fs]; exact Nat.sub_le_sub_right hi _
  obtain ⟨U, hU, size, rank⟩ := exists_ranked_subset d (S \ F) _ room
  have us : U ⊆ S := hU.trans sdiff_subset
  have dis : Disjoint F U := Finset.disjoint_left.mpr fun z hz hu ↦ (mem_sdiff.mp (hU hu)).2 hz
  refine ⟨F ∪ U, fun h ↦ notMem_erase _ _ (union_subset fs us h), ?_, subset_union_left,
    (union_subset fs us).trans (erase_subset ..), ?_⟩
  · rw [card_union_of_disjoint dis, size]; omega
  · intro a ha ax out b hb nf
    have au := not_or.mp (fun h ↦ out (mem_union.mpr h))
    exact rank a (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ax, ha⟩, au.1⟩) au.2 b
      ((mem_union.mp hb).resolve_left nf)

end Selection

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma degree_congr_instances (G : SimpleGraph V) (v : V) {a b : Fintype (G.neighborSet v)} :
    @degree _ G v a = @degree _ G v b := by rw [Subsingleton.elim a b]

private abbrev twoEdges (a b c d : V) := edge a b ⊔ edge c d

open Classical in
private lemma two_degree {a b c d : V} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (v : V) :
    (twoEdges a b c d).degree v = if v ∈ ({a, b, c, d} : Finset V) then 1 else 0 := by
  classical
  split_ifs with hv
  · rw [degree_eq_one_iff_existsUnique_adj]
    simp only [twoEdges, sup_adj, edge_adj]; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨b, by grind, by grind⟩
    · exact ⟨a, by grind, by grind⟩
    · exact ⟨d, by grind, by grind⟩
    · exact ⟨c, by grind, by grind⟩
  · rw [degree_eq_zero]; intro w h; simp only [twoEdges, sup_adj, edge_adj] at h; grind

open Classical in
private lemma matching_on (s : Finset V) (D : SimpleGraph V)
    (deg : ∀ v, D.degree v = if v ∈ s then 1 else 0) : ∃ m : Matching s, m.graphOn = D :=
  let iso := Matching.equivGraphsOn s
  ⟨iso.symm ⟨D, deg⟩, congrArg Subtype.val (iso.apply_symm_apply ⟨D, deg⟩)⟩

open Classical in
private lemma exchange {G : SimpleGraph V} {x a b w : V} (xa : G.Adj x a) (bw : G.Adj b w)
    (xb : ¬G.Adj x b) (aw : ¬G.Adj a w) (xb' : x ≠ b) (aw' : a ≠ w) (ab : a ≠ b) (xw : x ≠ w) :
    ∃ p : Proposal V, p.Valid G ∧
      (p.apply G).neighborFinset x = insert b ((G.neighborFinset x).erase a) := by
  classical
  let s : FourSet V := ⟨{x, a, b, w}, by simp [xa.ne, xb', xw, ab, aw', bw.ne]⟩
  let D := twoEdges x a b w
  let I := twoEdges x b a w
  have degD (v) : D.degree v = if v ∈ s.val then 1 else 0 :=
    two_degree xa.ne xb' xw ab aw' bw.ne v
  have degI (v) : I.degree v = if v ∈ s.val then 1 else 0 := by
    rw [two_degree xb' xa.ne xw ab.symm bw.ne aw' v]; congr 1; ext; simp [s]; tauto
  obtain ⟨m, md⟩ := matching_on s.val D (fun v => by
    convert degD v using 1; apply degree_congr_instances)
  obtain ⟨n, ni⟩ := matching_on s.val I (fun v => by
    convert degI v using 1; apply degree_congr_instances)
  have ne : m ≠ n := by
    intro eq; have same := md.symm.trans ((congrArg Matching.graphOn eq).trans ni)
    have hit : D.Adj x a := Or.inl ((edge_adj ..).mpr ⟨.inl ⟨rfl, rfl⟩, xa.ne⟩)
    have miss : ¬I.Adj x a := by simp [I, twoEdges, edge_adj, ab, xa.ne, xw, xb', aw']
    exact miss (same ▸ hit)
  let p : Proposal V := ⟨s, ⟨(m, n), ne⟩⟩
  have pD : p.deleted = D := md
  have pI : p.inserted = I := ni
  have valid : p.Valid G := by
    refine ⟨?_, ?_⟩
    · rw [pD]; exact sup_le ((edge_le_iff G).mpr (.inr xa)) ((edge_le_iff G).mpr (.inr bw))
    · rw [pI]; change Disjoint (edge x b ⊔ edge a w) G; rw [disjoint_sup_left]
      exact ⟨((disjoint_edge G).mpr xb).symm, ((disjoint_edge G).mpr aw).symm⟩
  refine ⟨p, valid, ?_⟩; ext v
  rw [p.apply_of_valid valid, pD, pI]
  simp only [mem_neighborFinset, sup_adj, sdiff_adj, D, I, twoEdges, edge_adj, mem_insert,
    mem_erase]
  grind

open Classical in
private lemma replacement {G : SimpleGraph V} {x a b : V} (xa : G.Adj x a) (xb : ¬G.Adj x b)
    (xb' : x ≠ b) (rank : G.degree a ≤ G.degree b) :
    ∃ w, G.Adj b w ∧ ¬G.Adj a w ∧ w ≠ a ∧ w ≠ x := by
  classical
  -- Remove the possible mutual edge from both neighborhoods. The first set still contains x,
  -- the second does not, and the second set is at least as large.
  let A := (G.neighborFinset a).erase b
  let B := (G.neighborFinset b).erase a
  have card : A.card ≤ B.card := by
    by_cases h : G.Adj a b
    · simp [A, B, card_erase_of_mem, G.mem_neighborFinset, h, h.symm]
      omega
    · simp [A, B, Finset.erase_eq_of_notMem, G.mem_neighborFinset, h, G.adj_comm b a, rank]
  have hx : x ∈ A := mem_erase.mpr ⟨xb', (G.mem_neighborFinset ..).mpr xa.symm⟩
  have miss : x ∉ B := fun h => xb ((G.mem_neighborFinset ..).mp (mem_erase.mp h).2).symm
  have ex : ¬B ⊆ A := fun sub => miss ((eq_of_subset_of_card_le sub card) ▸ hx)
  obtain ⟨w, hb, ha⟩ := Finset.not_subset.mp ex
  have bw := (G.mem_neighborFinset ..).mp (mem_erase.mp hb).2
  exact ⟨w, bw, fun aw => ha (mem_erase.mpr ⟨bw.ne.symm, (G.mem_neighborFinset ..).mpr aw⟩),
    (mem_erase.mp hb).1, fun eq => miss (eq ▸ hb)⟩

private noncomputable abbrev run {d : V → ℕ} (R : Realization d) (ps : List (Proposal V)) :
    Realization d :=
  ps.foldl (fun Q p => p.step Q) R

open Classical in
private lemma normalize {d : V → ℕ} (x : V) (F A T : Finset V) (R : Realization d)
    (tx : x ∉ T) (size : T.card = d x) (fixed : F ⊆ T) (allowed : T ⊆ A)
    (rank : ∀ a ∈ A, a ≠ x → a ∉ T → ∀ b ∈ T, b ∉ F → d a ≤ d b)
    (lo : F ⊆ R.val.neighborFinset x) (hi : R.val.neighborFinset x ⊆ A) :
    ∃ ps : List (Proposal V), ps.length = (T \ R.val.neighborFinset x).card ∧
      (run R ps).val.neighborFinset x = T ∧ ∀ l p r, ps = l ++ p :: r →
        p.Valid (run R l).val ∧ F ⊆ (run R l).val.neighborFinset x ∧
        (run R l).val.neighborFinset x ⊆ A := by
  classical
  let N := R.val.neighborFinset x
  have sizeN : N.card = T.card :=
    (R.val.card_neighborFinset_eq_degree x).trans ((R.property x).trans size.symm)
  by_cases done : T ⊆ N
  · have eq := eq_of_subset_of_card_le done sizeN.le
    exact ⟨[], by simp [N, eq], eq.symm,
      fun l p r h => by simp at h⟩
  obtain ⟨b, bt, bn⟩ := not_subset.mp done
  have other : ¬N ⊆ T := fun h => done (eq_of_subset_of_card_le h sizeN.ge ▸ Subset.rfl)
  obtain ⟨a, an, at'⟩ := not_subset.mp other
  have ab : a ≠ b := fun eq => bn (eq ▸ an)
  have xa := (R.val.mem_neighborFinset ..).mp an
  have xb : ¬R.val.Adj x b := fun h => bn ((R.val.mem_neighborFinset ..).mpr h)
  have xb' : x ≠ b := fun eq => tx (eq ▸ bt)
  have ranked : R.val.degree a ≤ R.val.degree b := by
    rw [R.property, R.property]; exact rank a (hi an) xa.ne.symm at' b bt (fun bf => bn (lo bf))
  obtain ⟨w, bw, aw, wa, wx⟩ := replacement xa xb xb' ranked
  obtain ⟨p, valid, changed⟩ := exchange xa bw xb aw xb' wa.symm ab wx.symm
  let Q := p.step R
  have changeN : Q.val.neighborFinset x = insert b (N.erase a) := changed
  have nextLo : F ⊆ Q.val.neighborFinset x := by
    rw [changeN]; intro y hy
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq => at' (eq ▸ fixed hy), lo hy⟩)
  have nextHi : Q.val.neighborFinset x ⊆ A := by
    rw [changeN]; exact insert_subset (allowed bt) ((erase_subset ..).trans hi)
  have smaller : T \ Q.val.neighborFinset x = (T \ N).erase b := by
    rw [changeN]; ext y; simp only [mem_sdiff, mem_insert, mem_erase]; grind
  have dec : (T \ Q.val.neighborFinset x).card + 1 = (T \ N).card := by
    rw [smaller]; exact card_erase_add_one (mem_sdiff.mpr ⟨bt, bn⟩)
  obtain ⟨ps, len, endN, steps⟩ := normalize x F A T Q tx size fixed allowed rank nextLo nextHi
  refine ⟨p :: ps, by simpa [len] using dec, endN, ?_⟩
  intro l q r eq; cases l with
  | nil => cases eq; exact ⟨valid, lo, hi⟩
  | cons h t => cases List.cons.inj eq with | intro hh tail => subst h; exact steps t q r tail
termination_by (T \ R.val.neighborFinset x).card
decreasing_by change (T \ Q.val.neighborFinset x).card < (T \ N).card; omega

open Classical in
/-- **Switching to a prescribed highest-degree neighborhood.** In a labelled degree realization
let the neighbors of $x$ contain $F$ and lie in $A$. Take a target $T$ between $F$ and $A$,
excluding $x$, of size $d(x)$, whose optional members have degree at least that of every
eligible vertex outside $T$ other than $x$. A sequence of valid switches reaches $T$ in as
many steps as there are initially missing target neighbors, without violating the constraints.

Sources:
- H. Kim et al., *Degree-based graph construction*, [§3, Theorem 6, p. 7](https://arxiv.org/pdf/0905.4892v2#page=7),
  for the highest-degree allowed neighborhood.
- P. L. Erdős et al., *Constructing, sampling and counting graphical realizations of restricted
  degree sequences*, [§2, (2.1), p. 3](https://arxiv.org/pdf/1301.7523v3#page=3), for the two-edge
  switch, and [§3, Lemma 3.1, p. 8](https://arxiv.org/pdf/1301.7523v3#page=8), for the exchange
  of one neighbor by one switch. The fixed-neighbor and exact step-count statement is not
  stated there and is proved here. -/
public theorem switches_to_highest_neighbors {d : V → ℕ} (R : Realization d) (x : V)
    (F A T : Finset V) (tx : x ∉ T) (size : T.card = d x) (fixed : F ⊆ T) (allowed : T ⊆ A)
    (rank : ∀ a ∈ A, a ≠ x → a ∉ T → ∀ b ∈ T, b ∉ F → d a ≤ d b)
    (lo : F ⊆ R.val.neighborFinset x) (hi : R.val.neighborFinset x ⊆ A) :
    ∃ ps : List (Proposal V), ps.length = (T \ R.val.neighborFinset x).card ∧
      (ps.foldl (fun Q p => p.step Q) R).val.neighborFinset x = T ∧
      ∀ l p r, ps = l ++ p :: r → let Q := l.foldl (fun Q p => p.step Q) R
        p.Valid Q.val ∧ F ⊆ Q.val.neighborFinset x ∧ Q.val.neighborFinset x ⊆ A :=
  normalize x F A T R tx size fixed allowed rank lo hi

private def starAt (x : V) (T : Finset V) : SimpleGraph V :=
  fromRel fun a b => a = x ∧ b ∈ T

open Classical in
private lemma star_neighbors (x : V) (T : Finset V) (tx : x ∉ T) (v : V) :
    (starAt x T).neighborFinset v = if v = x then T else if v ∈ T then {x} else ∅ := by
  classical
  ext w; rw [mem_neighborFinset]; simp only [starAt, fromRel_adj]; split_ifs <;> simp_all; grind

open Classical in
private lemma remove_star {d : V → ℕ} {R : Realization d} {x : V} {T : Finset V}
    (eq : R.val.neighborFinset x = T) :
    (∀ v ∈ T, 0 < d v) ∧ Nonempty (Realization (fun v => if v = x then 0 else
      d v - if v ∈ T then 1 else 0)) := by
  classical
  have deg (v : V) : (R.val.deleteIncidenceSet x).degree v =
      if v = x then 0 else d v - if v ∈ T then 1 else 0 := by
    by_cases hv : v = x
    · subst v; simp only [ite_true]; apply (degree_eq_zero ..).mpr
      intro y h; exact (deleteIncidenceSet_adj.mp h).2.1 rfl
    · have hn : (R.val.deleteIncidenceSet x).neighborFinset v =
          (R.val.neighborFinset v).erase x := by
        ext w; simp [mem_neighborFinset, deleteIncidenceSet_adj, hv, and_comm]
      have mem : x ∈ R.val.neighborFinset v ↔ v ∈ T := by
        rw [← eq]; simp only [mem_neighborFinset]; exact R.val.adj_comm _ _
      rw [ite_eq_right hv, ← card_neighborFinset_eq_degree, hn]; by_cases hit : v ∈ T
      · rw [ite_eq_left hit, card_erase_of_mem (mem.mpr hit), card_neighborFinset_eq_degree,
          R.property]
      · rw [ite_eq_right hit, erase_eq_of_notMem (mem.not.mpr hit), card_neighborFinset_eq_degree,
          R.property, Nat.sub_zero]
  refine ⟨fun v hv => ?_, ⟨R.val.deleteIncidenceSet x, fun v =>
    (degree_congr_instances ..).trans (deg v)⟩⟩
  rw [← R.property]; exact ((R.val.mem_neighborFinset ..).mp (eq ▸ hv)).degree_pos_right

open Classical in
private lemma attach_star {d : V → ℕ} {x : V} {T : Finset V} (tx : x ∉ T) (sz : T.card = d x)
    (pos : ∀ v ∈ T, 0 < d v) (H : Realization (fun v => if v = x then 0 else
      d v - if v ∈ T then 1 else 0)) : ∃ R : Realization d, R.val.neighborFinset x = T := by
  classical
  have isolated : H.val.IsIsolated x := (H.val.degree_eq_zero x).mp (by simpa using H.property x)
  have dis : Disjoint H.val (starAt x T) := by
    rw [disjoint_iff_inf_le]; intro u v h; rcases h.2.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact (isolated _ h.1).elim
    · exact (isolated _ h.1.symm).elim
  have deg (v) : (H.val ⊔ starAt x T).degree v = d v := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_sup, card_union_of_disjoint
      (disjoint_neighborFinset_of_disjoint _ _ v dis), card_neighborFinset_eq_degree, H.property,
      star_neighbors x T tx]
    split_ifs with same hit
    · subst v; simpa using sz
    · have := pos v hit; simp [same, hit]; omega
    · simp [same, hit]
  refine ⟨⟨H.val ⊔ starAt x T, fun v => by convert deg v using 1; apply degree_congr_instances⟩, ?_⟩
  ext y; rw [mem_neighborFinset]; change H.val.Adj x y ∨ (starAt x T).Adj x y ↔ _
  rw [← (starAt x T).mem_neighborFinset, star_neighbors x T tx]; simp [isolated y]

open Classical in
/-- **Degree reduction with required and forbidden neighbors.** Let $F\subseteq T\subseteq A$,
where $T$ excludes $x$, has size $d(x)$, and every vertex of $T$ outside $F$ has degree at
least that of each vertex of $A$ outside $T$ other than $x$. A realization whose neighborhood lies
between $F$ and $A$ exists exactly when the degrees on $T$ are positive and the residual
sequence is graphical. The residual makes $x$ isolated and subtracts one at each vertex of $T$.

Source: H. Kim, Z. Toroczkai, P. L. Erdős, I. Miklós and L. A. Székely,
*Degree-based graph construction*, [§3, Theorem 6, p. 7](https://arxiv.org/pdf/0905.4892v2#page=7),
for a forbidden star, positive degrees, and the first eligible vertices in degree order.
Ties can be broken arbitrarily by reordering equal-degree labels. The formulation with
required neighbors and zero degrees is proved here. -/
public theorem prescribed_star_reduction {d : V → ℕ} (x : V) (F A T : Finset V)
    (tx : x ∉ T) (size : T.card = d x) (fixed : F ⊆ T) (allowed : T ⊆ A)
    (rank : ∀ a ∈ A, a ≠ x → a ∉ T → ∀ b ∈ T, b ∉ F → d a ≤ d b) :
    (∃ R : Realization d, F ⊆ R.val.neighborFinset x ∧ R.val.neighborFinset x ⊆ A) ↔
      (∀ v ∈ T, 0 < d v) ∧ Nonempty (Realization (fun v => if v = x then 0 else
        d v - if v ∈ T then 1 else 0)) := by
  constructor
  · rintro ⟨R, lo, hi⟩
    obtain ⟨ps, _, eq, _⟩ := normalize x F A T R tx size fixed allowed rank lo hi
    exact remove_star (R := run R ps) eq
  · rintro ⟨pos, H⟩; obtain ⟨R, eq⟩ := attach_star tx size pos H.some
    exact ⟨R, eq ▸ fixed, eq ▸ allowed⟩

open Classical in
/-- **Star-constrained Havel–Hakimi theorem.** For positive prescribed degrees, forbid an
arbitrary collection of edges incident to $x$. Select the $d(x)$ highest-degree permitted
vertices other than $x$, breaking ties arbitrarily, as $T$. A realization avoiding the
forbidden edges exists if and only if the sequence obtained by setting $d(x)$ to zero and
subtracting one from the degrees in $T$ is graphical.

Source: H. Kim, Z. Toroczkai, P. L. Erdős, I. Miklós and L. A. Székely,
*Degree-based graph construction*, [§3, Theorem 6 and Definition 4, p. 7](https://arxiv.org/pdf/0905.4892v2#page=7),
with the permitted set the complement of the forbidden neighbors among the other vertices.
Ties among equal degrees are arbitrary: reorder the tied labels to obtain the selected set. -/
public theorem star_constrained_havel_hakimi {d : V → ℕ} (pos : ∀ v, 0 < d v)
    (x : V) (A T : Finset V) (xa : x ∉ A) (allowed : T ⊆ A) (size : T.card = d x)
    (rank : ∀ a ∈ A, a ∉ T → ∀ b ∈ T, d a ≤ d b) :
    (∃ R : Realization d, R.val.neighborFinset x ⊆ A) ↔
      Nonempty (Realization (fun v => if v = x then 0 else d v - if v ∈ T then 1 else 0)) := by
  have h := prescribed_star_reduction x ∅ A T (fun hx => xa (allowed hx)) size
    (empty_subset _) allowed (fun a ha _ miss b hb _ => rank a ha miss b hb)
  simpa [pos] using h

open Classical in
/-- **A numerical test for star-constrained degree realizations.** Let $F\subseteq T\subseteq A$
with $x\notin T$ and $|T|=d(x)$, and suppose every vertex of $T\setminus F$ has degree at least
that of each vertex of $A\setminus T$ other than $x$. Let $r$ be $d$ with $r(x)=0$ and with each
degree in $T$ lowered by one. Then a realization of $d$ in which the neighbors of $x$ contain
$F$ and lie in $A$ exists exactly when every vertex of $T$ has positive degree, $\sum r$ is even,
and every vertex subset $S$ satisfies
$\sum_{v\in S}r(v)\le |S|(|S|-1)+\sum_{v\notin S}\min(r(v),|S|)$.

Source: H. Kim et al., *Degree-based graph construction*, [§2, Theorem 2, p. 4](https://arxiv.org/pdf/0905.4892v2#page=4)
and [§4, p. 8](https://arxiv.org/pdf/0905.4892v2#page=8),
for testing the star-reduced sequence by the Erdős–Gallai inequalities. The all-subsets form
with required neighbors and zero degrees is not stated there and is proved here. -/
public theorem prescribed_star_iff_inequalities {d : V → ℕ} (x : V) (F A T : Finset V)
    (tx : x ∉ T) (size : T.card = d x) (fixed : F ⊆ T) (allowed : T ⊆ A)
    (rank : ∀ a ∈ A, a ≠ x → a ∉ T → ∀ b ∈ T, b ∉ F → d a ≤ d b) :
    let r (v : V) := if v = x then 0 else d v - if v ∈ T then 1 else 0
    (∃ R : Realization d, F ⊆ R.val.neighborFinset x ∧ R.val.neighborFinset x ⊆ A) ↔
      (∀ v ∈ T, 0 < d v) ∧ Even (∑ v, r v) ∧ ∀ S : Finset V,
        ∑ v ∈ S, r v ≤ S.card * (S.card - 1) + ∑ v ∈ univ \ S, min (r v) S.card := by
  classical
  intro r; rw [prescribed_star_reduction x F A T tx size fixed allowed rank]
  apply and_congr_right; intro _
  rw [← MathlibExt.Combinatorics.SimpleGraph.ErdosGallaiWanted.erdos_gallai r]
  constructor
  · rintro ⟨R⟩; exact ⟨R.val, fun _ _ => Classical.propDecidable _, R.property⟩
  · rintro ⟨G, _, hg⟩; exact ⟨⟨G, fun v => (degree_congr_instances G v).trans (hg v)⟩⟩

open Classical in
private lemma one_step {d : V → ℕ} (x : V) (T : Finset V) (R : Realization d) (p : Proposal V) :
    (T \ R.val.neighborFinset x).card ≤ (T \ (p.step R).val.neighborFinset x).card + 1 := by
  classical
  by_cases h : p.Valid R.val
  · have new_le : (p.step R).val ≤ R.val ⊔ p.inserted := by
      change p.apply R.val ≤ _; rw [p.apply_of_valid h]; exact sup_le_sup_right sdiff_le _
    have sub : T \ R.val.neighborFinset x ⊆
        (T \ (p.step R).val.neighborFinset x) ∪ p.inserted.neighborFinset x := by
      intro y hy; obtain ⟨yt, old⟩ := mem_sdiff.mp hy
      by_cases next : (p.step R).val.Adj x y
      · obtain old' | new' := new_le next
        · exact (old ((R.val.mem_neighborFinset ..).mpr old')).elim
        · exact mem_union_right _ ((p.inserted.mem_neighborFinset ..).mpr new')
      · exact mem_union_left _ (mem_sdiff.mpr ⟨yt, fun mem =>
          next (((p.step R).val.mem_neighborFinset ..).mp mem)⟩)
    have cost : (p.inserted.neighborFinset x).card ≤ 1 := by
      rw [card_neighborFinset_eq_degree]; change p.2.val.2.graphOn.degree x ≤ _
      rw [Matching.graphOn_degree]; split <;> decide
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left cost _))
  · have eq : p.step R = R := Subtype.ext (p.apply_of_not_valid h)
    rw [eq]; omega

open Classical in
/-- **Switch-distance lower bound for a target neighborhood.** Any sequence of two-edge
switch proposals ending with neighborhood $T$ at $x$ needs at least one step for each
initially missing member of $T$.

Source: P. L. Erdős, S. Z. Kiss, I. Miklós and L. Soukup, *Constructing, sampling and
counting graphical realizations of restricted degree sequences*, [§2, (2.1), p. 3](https://arxiv.org/pdf/1301.7523v3#page=3),
for the switch operation. This distance bound is not stated there and is proved here. -/
public theorem missing_neighbors_le_switches {d : V → ℕ} (R : Realization d) (x : V)
    (T : Finset V) (ps : List (Proposal V))
    (goal : (ps.foldl (fun Q p => p.step Q) R).val.neighborFinset x = T) :
    (T \ R.val.neighborFinset x).card ≤ ps.length := by
  induction ps generalizing R with
  | nil => change R.val.neighborFinset x = T at goal; simp [goal]
  | cons p rest ih =>
    have h := ih (p.step R) goal
    exact (one_step x T R p).trans (Nat.succ_le_succ h)

end SimpleGraph
