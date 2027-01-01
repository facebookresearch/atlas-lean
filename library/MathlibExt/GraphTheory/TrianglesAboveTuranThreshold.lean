/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangles just above the Turán threshold

We use a maximum cut. A putative counterexample has few edges within the two sides:
compare the cut with the cuts at all vertex neighbourhoods. Count triangles with one
internal edge by first allowing all possible third vertices across the cut. We bound
the losses from missing crossing pairs, treating the two ends of one particularly
costly pair separately if necessary.

The statement counts three-element cliques by `Set.ncard`. The proof counts cliques
in finite sets and uses `SimpleGraph.sum_degrees_eq_twice_card_edges` to relate the
count of two-element cliques to the given edge count.

## Credits

The problem statement comes from the UnsolvedMath dataset, ulamai/UnsolvedMath v1.8.0,
record UM-30007124 (`EP-1010`), CC BY 4.0 (not read; unverified). The statement was
previously compared with Formal Conjectures, `ErdosProblems/1010.lean` (not read; unverified).
The proof below does not use either external formalisation.
-/

open Finset SimpleGraph

namespace MathlibExt.GraphTheory.TrianglesAboveTuranThresholdErdosProblem1010Wanted

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def inside (n : ℕ) (A : Finset V) := {s ∈ G.cliqueFinset n | s ⊆ A}

private abbrev edges (A : Finset V) := #(inside G 2 A)

private abbrev deg (A : Finset V) (x : V) := #(A.filter (G.Adj x))

-- Delete a distinguished vertex of a clique.
private lemma through (n : ℕ) (A : Finset V) (x : V) :
    #(inside G n (A.filter (G.Adj x))) =
      #{s ∈ G.cliqueFinset (n + 1) | x ∈ s ∧ s.erase x ⊆ A} := by
  unfold inside
  refine card_bij' (fun s _ => insert x s) (fun s _ => s.erase x) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hc, h⟩ := mem_filter.mp hs
    have adj (y) (hy : y ∈ s) := (mem_filter.mp (h hy)).2
    refine mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ((mem_cliqueFinset_iff.mp hc).insert adj),
      mem_insert_self .., ?_⟩
    exact (erase_insert_subset _ _).trans (h.trans (filter_subset ..))
  · intro s hs
    obtain ⟨hc, hx, h⟩ := mem_filter.mp hs
    have cl := mem_cliqueFinset_iff.mp hc
    refine mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr (cl.erase_of_mem hx), ?_⟩
    intro y hy
    obtain ⟨hne, hys⟩ := mem_erase.mp hy
    exact mem_filter.mpr ⟨h hy, cl.1 hx hys (Ne.symm hne)⟩
  · intro s hs
    exact erase_insert (fun hx => ((mem_filter.mp ((mem_filter.mp hs).2 hx)).2.ne rfl))
  · intro s hs
    exact insert_erase (mem_filter.mp hs).2.1

private lemma link (n : ℕ) (A : Finset V) (x : V) (hx : x ∈ A) :
    #(inside G n (A.filter (G.Adj x))) = #{s ∈ inside G (n + 1) A | x ∈ s} := by
  rw [through]
  congr 1
  ext s
  simp only [inside, mem_filter]
  exact ⟨fun ⟨hc, h, he⟩ => ⟨⟨hc, (insert_erase h) ▸
    (insert_subset_iff.mpr ⟨hx, he⟩ : insert x (s.erase x) ⊆ A)⟩, h⟩,
    fun ⟨⟨hc, he⟩, h⟩ => ⟨hc, h, (erase_subset ..).trans he⟩⟩

private lemma sum_links (n : ℕ) (A : Finset V) :
    ∑ x ∈ A, #(inside G n (A.filter (G.Adj x))) = (n + 1) * #(inside G (n + 1) A) := by
  rw [sum_congr rfl (link G n A)]
  simp_rw [card_filter (fun s => _ ∈ s) (inside G (n + 1) A)]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨hc, h⟩ := mem_filter.mp hs
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr h]
  exact (mem_cliqueFinset_iff.mp hc).2

private lemma inside_one (S : Finset V) : #(inside G 1 S) = #S := by
  symm
  refine card_bij (fun x _ => {x}) (by simp [inside]) (by simp) ?_
  simp [inside, isNClique_one]

private lemma sum_deg (A : Finset V) : ∑ x ∈ A, deg G A x = 2 * edges G A := by
  simpa only [inside_one] using sum_links G 1 A

private lemma sum_triangles :
    ∑ x, edges G (G.neighborFinset x) = 3 * #(G.cliqueFinset 3) := by
  have h : inside G 3 univ = G.cliqueFinset 3 := filter_true_of_mem fun _ _ => subset_univ _
  simpa only [← G.neighborFinset_eq_filter, h] using sum_links G 2 univ

private lemma edges_erase {A : Finset V} {x : V} (hx : x ∈ A) :
    edges G (A.erase x) + deg G A x = edges G A := by
  have e : inside G 2 (A.erase x) = {s ∈ inside G 2 A | x ∉ s} := by
    ext s
    simp [inside, subset_erase, and_assoc, and_comm, and_left_comm]
  have d := link G 1 A x hx
  rw [inside_one] at d
  rw [edges, e, deg, d, add_comm]
  exact card_filter_add_card_filter_not (fun s => x ∈ s)

private lemma deg_pair {A : Finset V} {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hne : y ≠ x) :
    deg G A x + deg G A y ≤ edges G A + 1 := by
  have h := edges_erase G (mem_erase.mpr ⟨hne, hy⟩)
  have i : deg G A y ≤ deg G (A.erase x) y + 1 := by
    unfold deg
    rw [filter_erase]
    by_cases hxy : x ∈ A.filter (G.Adj y)
    · rw [card_erase_of_mem hxy]; omega
    · rw [erase_eq_of_notMem hxy]; omega
  have := edges_erase G hx
  omega

private def cross (A B : Finset V) := ∑ x ∈ A, deg G B x

omit [Fintype V] [DecidableEq V] in
private lemma cross_comm (A B : Finset V) : cross G A B = cross G B A := by
  simp only [cross, deg, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [G.adj_comm x y]

private lemma cut_count (A : Finset V) :
    ∑ x ∈ A, G.degree x = 2 * edges G A + cross G A Aᶜ := by
  rw [← sum_deg, cross, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simp only [deg, card_filter, sum_add_sum_compl]

private lemma edge_count (A : Finset V) :
    edges G A + edges G Aᶜ + cross G A Aᶜ = #G.edgeFinset := by
  have h := sum_add_sum_compl A (fun x => G.degree x)
  rw [cut_count, cut_count, compl_compl, cross_comm G Aᶜ,
    G.sum_degrees_eq_twice_card_edges] at h
  omega

private lemma max_cut : ∃ A : Finset V, #A ≤ #Aᶜ ∧
    ∀ S : Finset V, cross G S Sᶜ ≤ cross G A Aᶜ := by
  obtain ⟨A, _, h⟩ := exists_max_image univ (fun S => cross G S Sᶜ) univ_nonempty
  rcases le_total #A #Aᶜ with ha | ha
  · exact ⟨A, ha, fun S => h S (mem_univ _)⟩
  · refine ⟨Aᶜ, by simpa using ha, fun S => ?_⟩
    rw [compl_compl, cross_comm G Aᶜ]
    exact h S (mem_univ _)

-- Moving a vertex across a maximum cut cannot increase its crossing degree.
private lemma degree_at_max_cut {A : Finset V}
    (hmax : ∀ S : Finset V, cross G S Sᶜ ≤ cross G A Aᶜ) {y : V} (hy : y ∈ Aᶜ) :
    deg G Aᶜ y ≤ deg G A y := by
  have h := edge_count G (insert y A)
  rw [compl_insert] at h
  have hm := hmax (insert y A)
  rw [compl_insert] at hm
  have hd := edges_erase G (mem_insert_self y A)
  simp only [erase_insert (mem_compl.mp hy), deg, filter_insert, G.loopless.irrefl y,
    ↓reduceIte] at hd
  have hc := edge_count G A
  have he := edges_erase G hy
  unfold deg at he ⊢
  omega

-- Each neighbourhood defines a cut. Its size is the sum of degrees there less twice
-- the number of triangles at the centre.
private lemma average_cut {A : Finset V}
    (hmax : ∀ S : Finset V, cross G S Sᶜ ≤ cross G A Aᶜ) (k : ℕ) :
    (2 * k + 1) * (2 * #G.edgeFinset) ≤ Fintype.card V * (cross G A Aᶜ + k * (k + 1)) +
      6 * #(G.cliqueFinset 3) := by
  have hsq (d : ℕ) : (2 * k + 1) * d ≤ d * d + k * (k + 1) := by
    rcases le_or_gt d k with h | h
    · nlinarith [Nat.mul_le_mul_right d h]
    · nlinarith [Nat.mul_le_mul_right k (show k + 1 ≤ d by omega)]
  have hd : ∑ x, ∑ y ∈ G.neighborFinset x, G.degree y = ∑ y, G.degree y * G.degree y := by
    simp_rw [G.neighborFinset_eq_filter, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp_rw [G.adj_comm _ y, ← sum_filter, ← G.neighborFinset_eq_filter, sum_const,
      G.card_neighborFinset_eq_degree, smul_eq_mul]
  have h₁ := sum_le_sum (s := univ) fun x _ => hsq (G.degree x)
  have h₂ := sum_le_sum (s := univ) fun x _ =>
    show ∑ y ∈ G.neighborFinset x, G.degree y ≤
        2 * edges G (G.neighborFinset x) + cross G A Aᶜ by
      rw [cut_count]; exact Nat.add_le_add_left (hmax _) _
  rw [hd, sum_add_distrib, ← mul_sum, sum_triangles, sum_const, card_univ, smul_eq_mul] at h₂
  rw [← mul_sum, G.sum_degrees_eq_twice_card_edges, sum_add_distrib, sum_const,
    card_univ, smul_eq_mul] at h₁
  rw [mul_add (Fintype.card V)]
  omega

-- A crossing triangle has exactly one vertex on one of the two sides.
private lemma crossing_triangles (A : Finset V) :
    (∑ x ∈ A, edges G (Aᶜ.filter (G.Adj x))) +
      (∑ y ∈ Aᶜ, edges G (A.filter (G.Adj y))) ≤ #(G.cliqueFinset 3) := by
  simp only [edges, through, card_filter]
  rw [sum_comm, sum_comm (s := Aᶜ), ← sum_add_distrib]
  refine (sum_le_card_nsmul _ _ 1 fun s hs => ?_).trans (by simp)
  rw [← card_filter, ← card_filter]
  have hc := (mem_cliqueFinset_iff.mp hs).2
  let S := {x ∈ A | x ∈ s ∧ s.erase x ⊆ Aᶜ}
  let T := {y ∈ Aᶜ | y ∈ s ∧ s.erase y ⊆ A}
  have hS : #S ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨_, _, h⟩ := mem_filter.mp hx
    obtain ⟨hy, hys, _⟩ := mem_filter.mp hy
    exact by_contra fun hn => mem_compl.mp (h (mem_erase.mpr ⟨Ne.symm hn, hys⟩)) hy
  have hT : #T ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨_, _, h⟩ := mem_filter.mp hx
    obtain ⟨hy, hys, _⟩ := mem_filter.mp hy
    exact by_contra fun hn => mem_compl.mp hy (h (mem_erase.mpr ⟨Ne.symm hn, hys⟩))
  change #S + #T ≤ 1
  by_contra! h
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #S by omega)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < #T by omega)
  have hsub : s ⊆ {x, y} := by
    intro z hz
    simp only [mem_insert, mem_singleton]
    by_contra! hne
    exact mem_compl.mp ((mem_filter.mp hx).2.2 (mem_erase.mpr ⟨hne.1, hz⟩))
      ((mem_filter.mp hy).2.2 (mem_erase.mpr ⟨hne.2, hz⟩))
  have := (card_le_card hsub).trans (card_insert_le ..)
  rw [card_singleton] at this
  omega

-- Loss at x: edges on the opposite side which do not complete a triangle with x.
private def loss (B : Finset V) (x : V) := edges G B - edges G (B.filter (G.Adj x))

private lemma lost_at_vertex (B : Finset V) (x : V) :
    loss G B x ≤ ∑ y ∈ B with ¬G.Adj x y, deg G B y := by
  let U := B.filter (fun y => ¬G.Adj x y)
  have eq (y) (hy : y ∈ U) : deg G B y = #{s ∈ inside G 2 B | y ∈ s} := by
    have h := link G 1 B y (mem_filter.mp hy).1
    rwa [inside_one] at h
  have sub : inside G 2 B ⊆ inside G 2 (B.filter (G.Adj x)) ∪
      U.biUnion (fun y => {s ∈ inside G 2 B | y ∈ s}) := by
    intro s hs
    obtain ⟨hc, h⟩ := mem_filter.mp hs
    rw [mem_union, mem_biUnion]
    by_cases hall : ∀ y ∈ s, G.Adj x y
    · exact Or.inl (mem_filter.mpr ⟨hc, fun y hy => mem_filter.mpr ⟨h hy, hall y hy⟩⟩)
    · push Not at hall
      obtain ⟨y, hy, hxy⟩ := hall
      exact Or.inr ⟨y, mem_filter.mpr ⟨h hy, hxy⟩, mem_filter.mpr ⟨hs, hy⟩⟩
  rw [loss, Nat.sub_le_iff_le_add, add_comm, sum_congr rfl eq]
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

private def missing (A B : Finset V) := {p ∈ A ×ˢ B | ¬G.Adj p.1 p.2}

omit [Fintype V] [DecidableEq V] in
private lemma card_missing (A B : Finset V) :
    #(missing G A B) + cross G A B = #A * #B := by
  have h := card_filter_add_card_filter_not (s := A ×ˢ B) (fun p => G.Adj p.1 p.2)
  rw [card_product, add_comm] at h
  unfold missing cross deg
  simpa only [card_filter, sum_product] using h

private lemma total_loss (A : Finset V) :
    #Aᶜ * edges G A + #A * edges G Aᶜ ≤ #(G.cliqueFinset 3) +
      ((∑ x ∈ A, loss G Aᶜ x) + ∑ y ∈ Aᶜ, loss G A y) := by
  have side (S T : Finset V) : #S * edges G T ≤
      (∑ x ∈ S, edges G (T.filter (G.Adj x))) + ∑ x ∈ S, loss G T x := by
    rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun x _ => by unfold loss; omega
  have := crossing_triangles G A
  have h₁ := side A Aᶜ
  have h₂ := side Aᶜ A
  omega

-- Charge the losses on selected vertices to their missing crossing pairs.
private lemma charge {A B X Y : Finset V} (hX : X ⊆ A) (hY : Y ⊆ B) :
    (∑ x ∈ X, loss G B x) + (∑ y ∈ Y, loss G A y) ≤
      ∑ p ∈ missing G A B, ((if p.1 ∈ X then deg G B p.2 else 0) +
        (if p.2 ∈ Y then deg G A p.1 else 0)) := by
  have side (S T U : Finset V) (h : U ⊆ S) :
      ∑ x ∈ U, loss G T x ≤ ∑ x ∈ S, ∑ y ∈ T,
        if ¬G.Adj x y then if x ∈ U then deg G T y else 0 else 0 := by
    apply le_trans _ (sum_le_sum_of_subset h)
    refine sum_le_sum fun x hx => ?_
    simpa only [sum_filter, ite_eq_left hx] using lost_at_vertex G T x
  rw [sum_add_distrib, missing, sum_filter, sum_product, sum_filter, sum_product]
  apply Nat.add_le_add (side A B X hX)
  rw [sum_comm (s := A)]
  simpa only [G.adj_comm _ _] using side B A Y hY

-- If one missing pair costs more than c, charge the two losses at its endpoints
-- directly. Every other pair then costs at most c - 1: for a disjoint pair use
-- the two degree sums, each counting at most one internal edge twice.
private lemma loss_bound {A : Finset V} {c : ℕ}
    (hmax : ∀ S : Finset V, cross G S Sᶜ ≤ cross G A Aᶜ) (hc : #A ≤ c)
    (hs : edges G A + edges G Aᶜ + 2 ≤ 2 * c) :
    let L := (∑ x ∈ A, loss G Aᶜ x) + ∑ y ∈ Aᶜ, loss G A y
    let M := #(missing G A Aᶜ)
    L ≤ M * c ∨ (0 < edges G A ∧ L + M + c ≤ M * c + edges G A + edges G Aᶜ + 1) := by
  intro L M
  have cap {u v : V} (h : (u, v) ∈ missing G A Aᶜ) : deg G A u < c ∧ deg G Aᶜ v < c := by
    obtain ⟨huv, hn⟩ := mem_filter.mp h
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    have lt (z) (hz : ¬G.Adj z u) : deg G A z < c := by
      apply lt_of_lt_of_le _ hc
      exact card_lt_card ⟨filter_subset .., fun hsub => hz (mem_filter.mp (hsub hu)).2⟩
    exact ⟨lt u (G.loopless.irrefl u),
      lt_of_le_of_lt (degree_at_max_cut G hmax hv) (lt v (fun h => hn h.symm))⟩
  by_cases hall : ∀ p ∈ missing G A Aᶜ, deg G A p.1 + deg G Aᶜ p.2 ≤ c
  · left
    apply le_trans (charge G (Subset.refl A) (Subset.refl Aᶜ))
    apply sum_le_card_nsmul _ _ c
    intro p hp
    have := hall p hp
    split_ifs <;> omega
  push Not at hall
  obtain ⟨⟨x, y⟩, hxy, hcost⟩ := hall
  change c < deg G A x + deg G Aᶜ y at hcost
  obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp hxy).1
  dsimp only at hx hy
  have hcap := cap hxy
  have he := edges_erase G hx
  right
  refine ⟨by omega, ?_⟩
  let f (p : V × V) := (if p.1 ∈ A.erase x then deg G Aᶜ p.2 else 0) +
    (if p.2 ∈ Aᶜ.erase y then deg G A p.1 else 0)
  have hf : ∑ p ∈ (missing G A Aᶜ).erase (x, y), f p ≤ (M - 1) * (c - 1) := by
    rw [show M - 1 = #((missing G A Aᶜ).erase (x, y)) from (card_erase_of_mem hxy).symm]
    apply sum_le_card_nsmul _ _ (c - 1)
    rintro ⟨u, v⟩ h
    obtain ⟨_, hp⟩ := mem_erase.mp h
    obtain ⟨hu, hv⟩ := mem_product.mp (mem_filter.mp hp).1
    dsimp only at hu hv
    have hd := cap hp
    by_cases hux : u = x
    · simp [f, hux]; split <;> subst u <;> omega
    by_cases hvy : v = y
    · simp [f, hvy]; split <;> subst v <;> omega
    have ha := deg_pair G hx hu hux
    have hb := deg_pair G hy hv hvy
    simp only [f, mem_erase, hux, hvy, hu, hv, and_self, ne_eq, not_false_eq_true, ↓reduceIte]
    omega
  have zero : f (x, y) = 0 := by simp [f]
  have hsum := sum_erase_add (missing G A Aᶜ) f hxy
  rw [zero, add_zero] at hsum
  rw [hsum] at hf
  have hrest : (∑ u ∈ A.erase x, loss G Aᶜ u) + (∑ v ∈ Aᶜ.erase y, loss G A v) ≤
      (M - 1) * (c - 1) := (charge G (erase_subset ..) (erase_subset ..)).trans hf
  have hm : 0 < M := card_pos.mpr ⟨_, hxy⟩
  have hprod : (M - 1) * (c - 1) + M + c = M * c + 1 := by
    have hM : M - 1 + 1 = M := by omega
    have hC : c - 1 + 1 = c := by omega
    nlinarith [congrArg₂ (· * ·) hM hC]
  unfold L
  rw [← sum_erase_add A _ hx, ← sum_erase_add Aᶜ _ hy]
  have lx : loss G Aᶜ x ≤ edges G Aᶜ := Nat.sub_le ..
  have ly : loss G A y ≤ edges G A := Nat.sub_le ..
  omega

-- The integer lower bound on the degree second moment saves the two units which
-- matter for an even order and a cut whose side sizes differ by two.
private lemma few_internal {k n m t r s T : ℕ} (hn : k = n / 2) (ht : t < k)
    (hm : m = n ^ 2 / 4 + t) (hs : s + r = m) (hT : T < t * k)
    (hav : (2 * k + 1) * (2 * m) ≤ n * (r + k * (k + 1)) + 6 * T) :
    s + 4 ≤ 2 * k := by
  have ht' : t + 1 ≤ k := ht
  have hT' : T + 1 ≤ t * k := hT
  have hm' : s + r = n ^ 2 / 4 + t := hs.trans hm
  rw [← hs] at hav
  by_contra! h
  have hlow : 2 * k ≤ s + 3 := by omega
  rcases show n = 2 * k ∨ n = 2 * k + 1 by omega with rfl | rfl
  · have hdiv : (2 * k) ^ 2 / 4 = k ^ 2 := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    rw [hdiv] at hm'
    nlinarith only [hav, hT', Nat.mul_le_mul_left (2 * k) hlow,
      congrArg (fun z => (2 * k + 2) * z) hm',
      Nat.mul_le_mul_left (4 * k) ht', ht']
  · have hdiv : (2 * k + 1) ^ 2 / 4 = k * (k + 1) :=
      Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    rw [hdiv] at hm'
    nlinarith only [hav, hT', Nat.mul_le_mul_left (2 * k + 1) hlow,
      congrArg (fun z => (2 * k + 1) * z) hm',
      Nat.mul_le_mul_left (4 * k) ht', ht']

-- Let a and b be the distances of the side sizes below and above k, respectively.
-- The missing pairs and the product a*b must be made up by internal edges.
private lemma surplus {n k a b u v m t p q r M : ℕ} (hn : k = n / 2)
    (hsize : u + v = n) (hu : u + a = k) (hv : k + b = v)
    (hm : m = n ^ 2 / 4 + t) (he : p + q + r = m) (hr : M + r = u * v) :
    p + q = t + M + a * b := by
  have hdiv : n ^ 2 / 4 = (u + a) * (v - a) := by
    have h : a ≤ v := by omega
    have hv' : v - a + a = v := by omega
    have e : n = (u + a) + (v - a) := by omega
    rcases show v - a = u + a ∨ v - a = u + a + 1 by omega with h' | h' <;>
      rw [e, h'] <;> exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
  rw [hdiv] at hm
  have hv' : v - a = u + b := by omega
  rw [hv'] at hm
  nlinarith [congrArg (fun z => u * z) (show v = u + a + b by omega)]

private theorem lower_bound {n t : ℕ} (hn : Fintype.card V = n) (ht : t < n / 2)
    (hm : #G.edgeFinset = n ^ 2 / 4 + t) : t * (n / 2) ≤ #(G.cliqueFinset 3) := by
  by_contra! hT
  obtain ⟨A, hA, hmax⟩ := max_cut G
  let k := n / 2
  have hav := average_cut G hmax k
  rw [hn] at hav
  have he := edge_count G A
  have hs := few_internal rfl ht hm he hT hav
  have hsize := (card_add_card_compl A).trans hn
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show #A ≤ k by unfold k; omega)
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show k ≤ #Aᶜ by unfold k; omega)
  have heq := surplus (k := k) rfl hsize ha.symm hb.symm hm he (card_missing G A Aᶜ)
  have hl := total_loss G A
  change edges G A + edges G Aᶜ + 4 ≤ 2 * k at hs
  change #(G.cliqueFinset 3) < t * k at hT
  change t < k at ht
  by_cases hex : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := hex
    -- Here use c = k - 1; two extra losses are paid for by an edge on the smaller side.
    have h := loss_bound G hmax (le_refl #A) (by omega)
    have hL : (∑ x ∈ A, loss G Aᶜ x) + (∑ y ∈ Aᶜ, loss G A y) ≤
        #(missing G A Aᶜ) * #A + 2 * edges G A := by
      rcases h with h | ⟨hp, h⟩ <;> omega
    rw [ha] at ht hT hb
    rw [hb] at hl
    nlinarith only [hL, hl, ht, hT, congrArg (fun z => #A * z) heq]
  · have hab : a = 0 ∨ 2 ≤ b := by unfold k at *; omega
    have h := loss_bound G hmax (show #A ≤ k by omega) (by omega)
    have hL : (∑ x ∈ A, loss G Aᶜ x) + (∑ y ∈ Aᶜ, loss G A y) ≤
        #(missing G A Aᶜ) * k + a * b := by
      rcases h with h | ⟨_, h⟩ <;> omega
    have hq : a * edges G Aᶜ + a * b ≤ k * (a * b) := by
      rcases hab with rfl | hb'
      · simp
      · have hq' : edges G Aᶜ + b ≤ k * b := by nlinarith
        simpa only [mul_add, mul_left_comm a k] using Nat.mul_le_mul_left a hq'
    rw [hb] at hl
    nlinarith only [hL, hl, hq, hT, congrArg (fun z => k * z) heq,
      congrArg (fun z => z * edges G Aᶜ) ha, Nat.zero_le (b * edges G A)]

@[expose] public section

/-- Erdős Problem 1010: for `t < ⌊n / 2⌋`, every graph on `n` vertices with `⌊n² / 4⌋ + t` edges has
at least `t ⌊n / 2⌋` triangles. -/
def trianglesAboveTuranThreshold : Prop :=
  ∀ n t : ℕ, t < n / 2 → ∀ G : SimpleGraph (Fin n),
    G.edgeSet.ncard = n ^ 2 / 4 + t → t * (n / 2) ≤ (G.cliqueSet 3).ncard

/-- **Resolution of Erdős Problem 1010.** For `t < ⌊n / 2⌋`, every graph on `n` vertices with
exactly `⌊n² / 4⌋ + t` edges has at least `t ⌊n / 2⌋` triangles.

Source: T. F. Bloom, *Erdős Problems*, [Problem #1010](https://www.erdosproblems.com/1010),
status PROVED (not read; unverified). The independent resolutions are credited to
[L. Lovász and M. Simonovits, *On the number of complete subgraphs of a graph*
(1976, pp. 431–441)][lovasz1976complete] (not read; unverified) and
[V. S. Nikiforov and N. G. Khadzhiivanov, *Solution of the problem of P. Erdős on the number of
triangles in graphs with n vertices and [n²/4] + l edges*
(1981, pp. 969–970)][nikiforov1981triangles] (not read; unverified).
The problem listing also credits a formal proof in plby/lean-proofs,
[`Erdos1010.lean`, line 612](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1010.lean#L612)
(not read; unverified). -/
theorem trianglesAboveTuranThreshold_holds : trianglesAboveTuranThreshold := by
  classical
  intro n t ht G hm
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at hm
  rw [← G.coe_cliqueFinset, Set.ncard_coe_finset]
  exact lower_bound G (Fintype.card_fin n) ht hm

end

end MathlibExt.GraphTheory.TrianglesAboveTuranThresholdErdosProblem1010Wanted
