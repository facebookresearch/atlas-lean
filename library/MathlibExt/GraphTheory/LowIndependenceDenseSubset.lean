/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense small sets in graphs with small independence number

We weight independent sets `I` by `q ^ I.card`. Fixing the part outside the neighborhood
of a vertex leaves a set of available neighbors. If there are few, the empty choice has
appreciable weight. Otherwise, switching one available neighbor at a time gives a lower
bound on the expected number chosen, with an error paid for by edges among the available
neighbors. We control these edges, and the total number of incidences with any independent
set, by breaking sets into blocks of at most half the allowed size.

The statement retains the strict boundary from the target: it assumes independence number
strictly less than `⌊√n⌋`. The proof here is derived directly by finite counting.

[UnsolvedMath record UM-30007040 (`EP-801`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0][unsolvedMath180] (not read; unverified).

## References

* [N. Alon, *Independence numbers of locally sparse graphs and a Ramsey type problem*
  (Theorem 1.2)][alon1996independence] (not read; unverified).
* [T. F. Bloom, *Erdős Problems* (Problem 801)][bloomErdos801] (not read; unverified).
-/

open Finset SimpleGraph

namespace MathlibExt.GraphTheory.LowIndependenceDenseSubsetErdosProblem801Wanted

section

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def arcs (s t : Finset V) : ℝ :=
  ∑ v ∈ s, ∑ u ∈ t, if G.Adj v u then (1 : ℝ) else 0

private lemma arcs_comm (s t : Finset V) : arcs G s t = arcs G t s := by
  unfold arcs
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp [G.adj_comm v u]

private lemma arcs_self (s : Finset V) :
    arcs G s s = 2 * (G.induce (s : Set V)).edgeSet.ncard := by
  let H := G.induce (s : Set V)
  have h : arcs G s s = ∑ v : s, (H.degree v : ℝ) := by
    unfold arcs
    rw [← sum_finset_coe]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_finset_coe, ← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter,
      ← sum_boole]
    exact sum_congr rfl fun u _ => by simp [H]
  rw [h, ← Nat.cast_sum]
  erw [H.sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card']
  push_cast
  rfl

private lemma arcs_mono {s t a b : Finset V} (hs : s ⊆ a) (ht : t ⊆ b) :
    arcs G s t ≤ arcs G a b := by
  unfold arcs
  apply le_trans (sum_le_sum fun v _ => sum_le_sum_of_subset_of_nonneg ht
    (f := fun u => if G.Adj v u then (1 : ℝ) else 0) (by intros; positivity))
  exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sum_nonneg fun _ _ => by positivity

/- Peel off blocks of size `k`; the last, possibly smaller, block costs at most `M`. -/
private lemma block_sum (f : V → ℝ) {k : ℕ} {M : ℝ} (hk : 0 < k) (hM : 0 ≤ M)
    (h : ∀ a : Finset V, a.card ≤ k → ∑ v ∈ a, f v ≤ M) (s : Finset V) :
    ∑ v ∈ s, f v ≤ (1 + s.card / (k : ℝ)) * M := by
  classical
  induction s using Finset.strongInduction with
  | _ s ih =>
    by_cases hs : s.card ≤ k
    · exact (h s hs).trans (le_mul_of_one_le_left hM (by rw [le_add_iff_nonneg_right]; positivity))
    obtain ⟨a, ha, hka⟩ := exists_subset_card_eq (le_of_not_ge hs)
    have hc : ((s \ a).card : ℝ) + k = s.card := by
      exact_mod_cast hka ▸ card_sdiff_add_card_eq_card ha
    have hlt : s \ a ⊂ s := by
      refine ssubset_iff_of_subset sdiff_subset |>.mpr ?_
      obtain ⟨v, hv⟩ := card_pos.mp (hka.symm ▸ hk : 0 < a.card)
      exact ⟨v, ha hv, fun hv' => (mem_sdiff.mp hv').2 hv⟩
    rw [← sum_sdiff ha]
    refine (add_le_add (ih _ hlt) (h a hka.le)).trans ?_
    rw [← hc]
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    apply le_of_eq
    field_simp
    ring

private lemma arcs_bound {k : ℕ} {M : ℝ} (hk : 0 < k) (hM : 0 ≤ M)
    (h : ∀ a : Finset V, a.card ≤ 2 * k → arcs G a a ≤ M) (s t : Finset V) :
    arcs G s t ≤ (1 + s.card / (k : ℝ)) * ((1 + t.card / (k : ℝ)) * M) := by
  classical
  apply block_sum _ hk (by positivity)
  intro a ha
  change arcs G a t ≤ _
  rw [arcs_comm]
  apply block_sum _ hk hM
  intro b hb
  exact (arcs_mono G (subset_union_left (s₁ := b) (s₂ := a)) subset_union_right).trans
    (h (b ∪ a) ((card_union_le _ _).trans (by omega)))

private noncomputable def mass (q : ℝ) (A : Finset (Finset V)) : ℝ :=
  ∑ I ∈ A, q ^ I.card

private noncomputable def hit [DecidableEq V] (q : ℝ) (A : Finset (Finset V)) (u : V) : ℝ :=
  mass q (A.filter (u ∈ ·))

private def clear [Fintype V] [DecidableEq V] (A : Finset (Finset V)) (u : V) : Finset (Finset V) :=
  A.filter fun I => Disjoint I (G.neighborFinset u)

variable {G} {q : ℝ} {A : Finset (Finset V)}

private lemma mass_nonneg (hq : 0 ≤ q) (A : Finset (Finset V)) : 0 ≤ mass q A :=
  sum_nonneg fun _ _ => by positivity

private lemma mass_mono (hq : 0 ≤ q) {A B : Finset (Finset V)} (h : A ⊆ B) :
    mass q A ≤ mass q B :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma avoids {I : Finset V} (h : G.IsIndepSet (I : Set V)) {u : V} (hu : u ∈ I) :
    Disjoint I (G.neighborFinset u) := by
  refine Finset.disjoint_left.mpr fun v hv hv' => ?_
  have ha := (G.mem_neighborFinset u v).mp hv'
  exact h hu hv ha.ne ha

/- Inserting `u` bijects the unblocked sets missing it with the sets containing it.
We will use this both in the whole family and after fixing the exterior. -/
private lemma switching (hq : 0 ≤ q) (hq' : q ≤ 1) (u : V)
    (hi : ∀ I ∈ A, G.IsIndepSet (I : Set V))
    (hd : ∀ I ∈ A, I.erase u ∈ A)
    (ha : ∀ I ∈ A, Disjoint I (G.neighborFinset u) → insert u I ∈ A) :
    q * mass q (clear G A u) ≤ 2 * hit q A u ∧ hit q A u ≤ q * mass q A := by
  let B := (clear G A u).filter (u ∉ ·)
  have eq : q * mass q B = hit q A u := by
    unfold hit mass
    rw [mul_sum]
    refine sum_bij' (fun I _ => insert u I) (fun I _ => I.erase u) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      obtain ⟨h, hdj⟩ := mem_filter.mp (mem_filter.mp hI).1
      exact mem_filter.mpr ⟨ha I h hdj, mem_insert_self _ _⟩
    · intro I hI
      obtain ⟨h, hu⟩ := mem_filter.mp hI
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hd I h,
        (avoids (hi I h) hu).mono_left (erase_subset _ _)⟩, notMem_erase _ _⟩
    · exact fun _ hI => erase_insert (mem_filter.mp hI).2
    · exact fun _ hI => insert_erase (mem_filter.mp hI).2
    · intro I hI
      rw [card_insert_of_notMem (mem_filter.mp hI).2, pow_succ']
  have hB : B ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
  refine ⟨?_, eq ▸ mul_le_mul_of_nonneg_left (mass_mono hq hB) hq⟩
  have part : mass q (clear G A u) ≤ hit q A u + mass q B := by
    unfold mass
    rw [← sum_filter_add_sum_filter_not (clear G A u) (u ∈ ·)]
    exact add_le_add_left (mass_mono hq (filter_subset_filter _ (filter_subset _ _))) _
  have hh : 0 ≤ hit q A u := mass_nonneg hq _
  nlinarith only [eq, mul_le_mul_of_nonneg_left part hq, mul_le_mul_of_nonneg_right hq' hh]

omit [Fintype V] in
private lemma sum_hit (q : ℝ) (A : Finset (Finset V)) (s : Finset V) :
    ∑ u ∈ s, hit q A u = ∑ I ∈ A, q ^ I.card * (I ∩ s).card := by
  simp only [hit, mass, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 3
  ext v
  simp [and_comm]

private lemma many_available (hq : 0 ≤ q) (hq' : q ≤ 1) (L : Finset V)
    (hi : ∀ I ∈ A, G.IsIndepSet (I : Set V))
    (hd : ∀ u ∈ L, ∀ I ∈ A, I.erase u ∈ A)
    (ha : ∀ u ∈ L, ∀ I ∈ A, Disjoint I (G.neighborFinset u) → insert u I ∈ A)
    (hb : ∀ u ∈ L, ∀ I ∈ A, ∀ v ∈ I, G.Adj u v → v ∈ L) :
    q * L.card * mass q A ≤ 2 * (∑ u ∈ L, hit q A u) + q ^ 2 * arcs G L L * mass q A := by
  have sw := fun u hu => switching hq hq' u hi (hd u hu) (ha u hu)
  have step (u : V) (hu : u ∈ L) :
      q * mass q A ≤ 2 * hit q A u + q ^ 2 *
        (∑ v ∈ L, if G.Adj u v then (1 : ℝ) else 0) * mass q A := by
    let N := L.filter (G.Adj u)
    have cover : mass q A ≤ mass q (clear G A u) + ∑ v ∈ N, hit q A v := by
      rw [sum_hit]
      unfold clear mass
      rw [sum_filter, ← sum_add_distrib]
      apply sum_le_sum
      intro I hI
      split_ifs with h
      · exact le_add_of_nonneg_right (by positivity)
      · obtain ⟨v, hv, hn⟩ := Finset.not_disjoint_iff.mp h
        have hadj := (G.mem_neighborFinset u v).mp hn
        have hc : 1 ≤ ((I ∩ N).card : ℝ) := by
          exact_mod_cast card_pos.mpr ⟨v, mem_inter.mpr ⟨hv,
            mem_filter.mpr ⟨hb u hu I hI v hv hadj, hadj⟩⟩⟩
        rw [zero_add]
        exact le_mul_of_one_le_right (by positivity) hc
    have hn : ∑ v ∈ N, hit q A v ≤ N.card * (q * mass q A) := by
      simpa only [sum_const, nsmul_eq_mul] using
        sum_le_sum (s := N) fun v hv => (sw v (mem_filter.mp hv).1).2
    rw [sum_boole]
    change _ ≤ 2 * hit q A u + q ^ 2 * N.card * mass q A
    nlinarith only [(sw u hu).1, mul_le_mul_of_nonneg_left (cover.trans
      (add_le_add_right hn _)) hq]
  have h := sum_le_sum step
  simp only [sum_const, nsmul_eq_mul, sum_add_distrib, ← sum_mul, ← mul_sum] at h
  unfold arcs
  linarith only [h]

/- The fiber over `B` consists of sets differing from `B` only inside `N`.
For small `L`, bound its mass by allowing all subsets of `L`. -/
omit [Fintype V] in
private lemma few_available (hq : 0 ≤ q) (N B L : Finset V)
    (hb : ∀ I ∈ A, I \ N = B) (hl : ∀ I ∈ A, I ∩ N ⊆ L) :
    mass q A ≤ Real.exp (q * L.card) * q ^ B.card := by
  let f := fun I : Finset V => I ∩ N
  have hf : Set.InjOn f (A : Set (Finset V)) := by
    intro I hI J hJ he
    change I ∩ N = J ∩ N at he
    calc
      I = I \ N ∪ I ∩ N := (sdiff_union_inter _ _).symm
      _ = J \ N ∪ J ∩ N := by rw [hb I hI, hb J hJ, he]
      _ = J := sdiff_union_inter _ _
  have sub : A.image f ⊆ L.powerset := by
    intro J hJ
    obtain ⟨I, hI, rfl⟩ := mem_image.mp hJ
    exact mem_powerset.mpr (hl I hI)
  calc
    mass q A = mass q (A.image f) * q ^ B.card := by
      unfold mass
      rw [sum_image hf, sum_mul]
      refine sum_congr rfl fun I hI => ?_
      rw [← pow_add, ← hb I hI, add_comm, card_sdiff_add_card_inter]
    _ ≤ mass q L.powerset * q ^ B.card := by gcongr; exact mass_mono hq sub
    _ = (1 + q) ^ L.card * q ^ B.card := by
      simp only [mass, ← prod_const, ← prod_one_add]
    _ ≤ Real.exp (q * L.card) * q ^ B.card := by
      rw [mul_comm q, Real.exp_nat_mul]
      gcongr
      simpa [add_comm] using Real.add_one_le_exp q

private lemma insert_indep {I : Finset V} (h : G.IsIndepSet (I : Set V)) {u : V}
    (hu : Disjoint I (G.neighborFinset u)) : G.IsIndepSet (↑(insert u I) : Set V) := by
  rw [coe_insert, G.isIndepSet_iff, Set.pairwise_insert]
  refine ⟨h, fun v hv _ => ?_⟩
  have hn : ¬G.Adj u v := fun ha =>
    Finset.disjoint_left.mp hu hv ((G.mem_neighborFinset u v).mpr ha)
  exact ⟨hn, fun ha => hn ha.symm⟩

private lemma local_bound (hq : 0 ≤ q) (hq' : q ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ I, I ∈ A ↔ G.IsIndepSet (I : Set V)) (v : V)
    (hs : q ^ 2 * arcs G (G.neighborFinset v) (G.neighborFinset v) ≤ t / 2) :
    t / 2 * mass q A ≤ 2 * (∑ u ∈ G.neighborFinset v, hit q A u) +
      t * Real.exp t * mass q (clear G A v) := by
  let N := G.neighborFinset v
  let F (B : Finset V) := A.filter (fun I => I \ N = B)
  have hmap : ∀ I ∈ A, I \ N ∈ clear G A v := by
    intro I hI
    refine mem_filter.mpr ⟨(hA _).mpr ?_, sdiff_disjoint⟩
    exact Set.Pairwise.mono (coe_subset.mpr sdiff_subset) ((hA I).mp hI)
  have step (B : Finset V) : t / 2 * mass q (F B) ≤
      2 * (∑ u ∈ N, hit q (F B) u) + t * Real.exp t * q ^ B.card := by
    let L := N.filter fun u => Disjoint B (G.neighborFinset u)
    have hi : ∀ I ∈ F B, G.IsIndepSet (I : Set V) :=
      fun I hI => (hA I).mp (mem_filter.mp hI).1
    have hb : ∀ I ∈ F B, I \ N = B := fun _ hI => (mem_filter.mp hI).2
    have hl : ∀ I ∈ F B, I ∩ N ⊆ L := by
      intro I hI u hu
      obtain ⟨huI, huN⟩ := mem_inter.mp hu
      exact mem_filter.mpr ⟨huN, (avoids (hi I hI) huI).mono_left
        (show B ⊆ I by rw [← hb I hI]; exact sdiff_subset)⟩
    by_cases hsmall : q * L.card ≤ t
    · have hm := (few_available hq N B L hb hl).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsmall) (by positivity))
      have hh : 0 ≤ ∑ u ∈ N, hit q (F B) u := sum_nonneg fun _ _ => mass_nonneg hq _
      nlinarith only [hh, mul_le_mul_of_nonneg_left hm ht, mul_nonneg ht (mass_nonneg hq (F B))]
    have hd (u : V) (hu : u ∈ L) (I : Finset V) (hI : I ∈ F B) : I.erase u ∈ F B := by
      refine mem_filter.mpr ⟨(hA _).mpr (Set.Pairwise.mono (coe_subset.mpr (erase_subset _ _))
        (hi I hI)), ?_⟩
      rw [← hb I hI]
      ext w
      simp only [mem_sdiff, mem_erase]
      have huN := (mem_filter.mp hu).1
      grind
    have ha (u : V) (hu : u ∈ L) (I : Finset V) (hI : I ∈ F B)
        (hdj : Disjoint I (G.neighborFinset u)) : insert u I ∈ F B := by
      refine mem_filter.mpr ⟨(hA _).mpr (insert_indep (hi I hI) hdj), ?_⟩
      rw [← hb I hI]
      ext w
      simp only [mem_sdiff, mem_insert]
      have huN := (mem_filter.mp hu).1
      grind
    have cover (u : V) (hu : u ∈ L) (I : Finset V) (hI : I ∈ F B) (w : V)
        (hw : w ∈ I) (hadj : G.Adj u w) : w ∈ L := by
      apply hl I hI
      refine mem_inter.mpr ⟨hw, ?_⟩
      by_contra hn
      have hwB : w ∈ B := hb I hI ▸ mem_sdiff.mpr ⟨hw, hn⟩
      exact disjoint_left.mp (mem_filter.mp hu).2 hwB ((G.mem_neighborFinset u w).mpr hadj)
    have hm := many_available hq hq' L hi hd ha cover
    have hlN : L ⊆ N := filter_subset _ _
    have he := (mul_le_mul_of_nonneg_left (arcs_mono G hlN hlN) (sq_nonneg q)).trans hs
    have hh := sum_le_sum_of_subset_of_nonneg (f := hit q (F B)) hlN
      (fun _ _ _ => mass_nonneg hq _)
    have hp := mass_nonneg hq (F B)
    have htq : 0 ≤ t * Real.exp t * q ^ B.card := by positivity
    linarith only [hm, mul_le_mul_of_nonneg_right he hp, hh, htq,
      mul_le_mul_of_nonneg_right (le_of_not_ge hsmall) hp]
  have h := sum_le_sum (s := clear G A v) fun B _ => step B
  simp only [sum_hit, mass, F, sum_add_distrib, ← mul_sum, sum_fiberwise_of_maps_to hmap] at h
  rw [sum_hit]
  exact h

private lemma arcs_univ (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    arcs G univ I = ∑ v, ((I ∩ G.neighborFinset v).card : ℝ) := by
  unfold arcs
  refine sum_congr rfl fun v _ => ?_
  rw [sum_boole]
  congr 2
  ext w
  simp

private lemma total_hits (hq : 0 ≤ q) {m : ℝ} (hs : ∀ I ∈ A, (I.card : ℝ) ≤ m) :
    ∑ v, hit q A v ≤ m * mass q A := by
  rw [sum_hit, mass, mul_sum]
  refine sum_le_sum fun I hI => ?_
  rw [inter_univ, mul_comm]
  exact mul_le_mul_of_nonneg_right (hs I hI) (by positivity)

private lemma total_neighbor_hits (hq : 0 ≤ q) {M : ℝ} (hs : ∀ I ∈ A, arcs G univ I ≤ M) :
    ∑ v, ∑ u ∈ G.neighborFinset v, hit q A u ≤ M * mass q A := by
  simp only [sum_hit]
  rw [sum_comm, mass, mul_sum]
  refine sum_le_sum fun I hI => ?_
  rw [← mul_sum, ← arcs_univ, mul_comm]
  exact mul_le_mul_of_nonneg_right (hs I hI) (by positivity)

/- Write `n = x ^ 16` and `t = log x`. For sets of size at most `a * x ^ 8` and
`b * x ^ 8`, there are at most `5a` and `5b` blocks respectively. -/
omit [Fintype V] [DecidableEq V] in
private lemma scaled_arcs {k : ℕ} {x t a b : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hk : x ^ 8 ≤ 4 * (k : ℝ))
    (hs : ∀ s : Finset V, s.card ≤ 2 * k → arcs G s s ≤ x ^ 8 * t / 1000)
    (ha : 1 ≤ a) (hb : 1 ≤ b) {s r : Finset V}
    (hsa : (s.card : ℝ) ≤ a * x ^ 8) (hrb : (r.card : ℝ) ≤ b * x ^ 8) :
    arcs G s r ≤ a * b * x ^ 8 * t / 40 := by
  have hkp : 0 < (k : ℝ) := by linarith [show 0 < x ^ 8 by positivity]
  have block (d : ℝ) (hd : 1 ≤ d) (m : ℕ) (hm : (m : ℝ) ≤ d * x ^ 8) :
      1 + m / (k : ℝ) ≤ 5 * d := by
    have hd' : 0 ≤ d := by linarith
    rw [← le_sub_iff_add_le', div_le_iff₀ hkp]
    nlinarith only [hm, mul_le_mul_of_nonneg_left hk hd', mul_le_mul_of_nonneg_right hd hkp.le]
  refine (arcs_bound (G := G) (by exact_mod_cast hkp) (by positivity) hs s r).trans ?_
  calc
    _ ≤ (5 * a) * (5 * b * (x ^ 8 * t / 1000)) := by
      have ha' : 0 ≤ a := by linarith
      gcongr
      · exact block a ha _ hsa
      · exact block b hb _ hrb
    _ = _ := by ring

/- Use the local bound at vertices of degree at most `x ^ 9`. The last term below
pays for the other vertices directly from the sum of the degrees. -/
private lemma vertex_estimate {x t : ℝ} (hx : 1 ≤ x) (ht : 0 ≤ t) (he : Real.exp t = x)
    (hq : q = 1 / x ^ 6) (hA : ∀ I, I ∈ A ↔ G.IsIndepSet (I : Set V)) (v : V)
    (hs : ((G.neighborFinset v).card : ℝ) ≤ x ^ 9 →
      arcs G (G.neighborFinset v) (G.neighborFinset v) ≤ x ^ 10 * t / 40) :
    t / 2 * mass q A ≤ 2 * (∑ u ∈ G.neighborFinset v, hit q A u) +
      2 * t * x ^ 7 * hit q A v + (G.neighborFinset v).card * (mass q A / x ^ 8) := by
  have hx0 : 0 < x := by linarith
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by rw [hq]; exact div_le_self (by norm_num) (one_le_pow₀ hx)
  have hm := mass_nonneg hq0 A
  by_cases hdeg : ((G.neighborFinset v).card : ℝ) ≤ x ^ 9
  · have he' : q ^ 2 * arcs G (G.neighborFinset v) (G.neighborFinset v) ≤ t / 2 := by
      refine (mul_le_mul_of_nonneg_left (hs hdeg) (sq_nonneg q)).trans ?_
      rw [hq]
      field_simp
      nlinarith only [ht, mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hx) ht]
    have sw := (switching hq0 hq1 v (fun I hI => (hA I).mp hI)
      (fun I hI => (hA _).mpr (Set.Pairwise.mono (coe_subset.mpr (erase_subset _ _))
        ((hA I).mp hI))) (fun I hI hd => (hA _).mpr (insert_indep ((hA I).mp hI) hd))).1
    refine (local_bound hq0 hq1 ht hA v he').trans ?_
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply add_le_add_right
    rw [he]
    have h := mul_le_mul_of_nonneg_left sw (show 0 ≤ t * x ^ 7 by positivity)
    have hmul : t * x ^ 7 * q = t * x := by rw [hq]; field_simp
    rw [← mul_assoc _ q, hmul] at h
    linarith only [h]
  · have hn : 0 ≤ ∑ u ∈ G.neighborFinset v, hit q A u :=
      sum_nonneg fun _ _ => mass_nonneg hq0 _
    have hv : 0 ≤ hit q A v := mass_nonneg hq0 _
    apply le_add_of_nonneg_of_le (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_of_not_ge hdeg) (by positivity))
    have htx := Real.add_one_le_exp t
    rw [he] at htx
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right (show t / 2 ≤ x by linarith) hm]

/- Summing over vertices, the left side is `n * t / 2` times the total mass. Divide
by that mass: the incidence and degree terms cost at most `n * t / 20` and `n * t / 40`,
respectively, and the term for hitting a vertex costs at most `2 * n * t / x`. -/
omit [DecidableEq V] in
private lemma impossible {k : ℕ} {x t : ℝ} (hx : 10 ≤ x) (ht : 0 < t) (he : Real.exp t = x)
    (hn : (Fintype.card V : ℝ) = x ^ 16) (hk : x ^ 8 ≤ 4 * (k : ℝ))
    (hs : ∀ s : Finset V, s.card ≤ 2 * k → arcs G s s ≤ x ^ 8 * t / 1000)
    (hi : ∀ I : Finset V, G.IsIndepSet (I : Set V) → (I.card : ℝ) ≤ x ^ 8) : False := by
  classical
  let A := (univ : Finset (Finset V)).filter fun I : Finset V => G.IsIndepSet (I : Set V)
  let q := 1 / x ^ 6
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hq : 0 ≤ q := by unfold q; positivity
  have hA : ∀ I, I ∈ A ↔ G.IsIndepSet (I : Set V) := by simp [A]
  have hm : 0 < mass q A := by
    apply sum_pos' (fun I _ => pow_nonneg hq I.card)
    exact ⟨∅, (hA _).mpr (by simp), by simp⟩
  have hu : ((univ : Finset V).card : ℝ) ≤ x ^ 8 * x ^ 8 := by
    rw [card_univ, hn]; exact le_of_eq (by ring)
  have hx8 : 1 ≤ x ^ 8 := one_le_pow₀ hx1
  have hdeg : (∑ v, ((G.neighborFinset v).card : ℝ)) ≤ x ^ 24 * t / 40 := by
    have h := scaled_arcs hx0 ht.le hk hs hx8 hx8 hu hu
    rw [arcs_univ] at h
    simpa only [univ_inter, show x ^ 8 * x ^ 8 * x ^ 8 = x ^ 24 by ring] using h
  have htot := total_hits hq (A := A) fun I hI => hi I ((hA I).mp hI)
  have hinc : ∑ v, ∑ u ∈ G.neighborFinset v, hit q A u ≤ x ^ 16 * t / 40 * mass q A := by
    apply total_neighbor_hits hq
    intro I hI
    have hI' : (I.card : ℝ) ≤ 1 * x ^ 8 := by simpa using hi I ((hA I).mp hI)
    refine (scaled_arcs hx0 ht.le hk hs hx8 le_rfl hu hI').trans ?_
    exact le_of_eq (by ring)
  have loc (v : V) := vertex_estimate hx1 ht.le he (q := q) rfl hA v (by
    intro hd
    have hd' : ((G.neighborFinset v).card : ℝ) ≤ x * x ^ 8 := hd.trans (le_of_eq (by ring))
    exact (scaled_arcs hx0 ht.le hk hs hx1 hx1 hd' hd').trans (le_of_eq (by ring)))
  have h := sum_le_sum (s := univ) fun v _ => loc v
  simp only [sum_const, nsmul_eq_mul, card_univ, hn, sum_add_distrib, ← mul_sum, ← sum_mul] at h
  have hd := mul_le_mul_of_nonneg_right hdeg (show 0 ≤ mass q A / x ^ 8 by positivity)
  rw [show x ^ 24 * t / 40 * (mass q A / x ^ 8) = x ^ 16 * t / 40 * mass q A by
    field_simp] at hd
  have hh := mul_le_mul_of_nonneg_left htot (show 0 ≤ 2 * t * x ^ 7 by positivity)
  have hlt : 0 < x ^ 15 * t * mass q A := by positivity
  linarith only [h, hd, hh, hinc, hlt, mul_le_mul_of_nonneg_right hx hlt.le]

end

open Filter

@[expose] public section

/-- Alon's theorem (Theorem 1.2), the strict-boundary variant of Erdős Problem 801 rather than the
problem as posed: there is `c > 0` such that for all large `n`, every graph on `n` vertices in
which every set of `⌊√n⌋` vertices spans an edge (every independent set has fewer than `⌊√n⌋`
vertices) has a set of at most `⌊√n⌋` vertices spanning at least `c √n log n` edges. -/
def lowIndependenceDenseSmallSet : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    (∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → s.card < Nat.sqrt n) →
      ∃ S : Finset (Fin n), S.card ≤ Nat.sqrt n ∧
        c * Real.sqrt n * Real.log n ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard

/--
Resolved true: this is Alon's Theorem 1.2: if every set of `⌊√n⌋` vertices spans an edge then some
`⌊√n⌋` vertices span `Ω(√n log n)` edges. erdosproblems.com/801 lists the problem as proved by Alon;
its form with independence number at most `⌊√n⌋` is not stated here.
Source: T. F. Bloom, Erdős Problems, Problem #801, https://www.erdosproblems.com/801 (status
PROVED); resolution: N. Alon, Independence numbers of locally sparse graphs and a Ramsey type
problem, Random Structures Algorithms 9 (1996), 271-278, Theorem 1.2: if a graph on n vertices has
independence number smaller than ⌊√n⌋ (any ⌊√n⌋ vertices span an edge), some set of ⌊√n⌋ vertices
spans Ω(√n log n) edges; this is tight and settles a problem of Erdős (conjectured in 1979),
https://web.math.princeton.edu/~nalon/PDFS/indrams1.pdf.
-/
theorem lowIndependenceDenseSmallSet_holds : lowIndependenceDenseSmallSet := by
  classical
  refine ⟨1 / 32000, by norm_num, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually (eventually_ge_atTop 160), eventually_ge_atTop 16]
    with n hlogn hn
  change 160 ≤ Real.log n at hlogn
  let t := Real.log n / 16
  let x := Real.exp t
  have ht : 0 < t := by unfold t; linarith
  have hx : 10 ≤ x := by
    have h := Real.add_one_le_exp t
    unfold x t at *
    linarith
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow : (n : ℝ) = x ^ 16 := by
    unfold x t
    rw [← Real.exp_nat_mul, show (↑(16 : ℕ) : ℝ) * (Real.log n / 16) = Real.log n by
      push_cast; ring, Real.exp_log hn0]
  have hsqrt : Real.sqrt n = x ^ 8 := by
    rw [Real.sqrt_eq_iff_eq_sq hn0.le (by positivity), hpow]
    ring
  have hfloor : (n.sqrt : ℝ) ≤ x ^ 8 := by
    have hs : (n.sqrt : ℝ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
    rw [hpow] at hs
    nlinarith [show 0 ≤ x ^ 8 by positivity]
  have hceil : x ^ 8 ≤ (n.sqrt : ℝ) + 1 := by
    have hs : (n : ℝ) < (n.sqrt + 1 : ℝ) * (n.sqrt + 1 : ℝ) := by
      exact_mod_cast Nat.lt_succ_sqrt n
    rw [hpow] at hs
    nlinarith [show 0 ≤ (n.sqrt : ℝ) by positivity]
  have hk : x ^ 8 ≤ 4 * ((n.sqrt / 2 : ℕ) : ℝ) := by
    apply hceil.trans
    have hs : 4 ≤ n.sqrt := Nat.le_sqrt.mpr hn
    exact_mod_cast (show n.sqrt + 1 ≤ 4 * (n.sqrt / 2) by omega)
  intro G hi
  by_contra! h
  apply impossible (G := G) hx ht rfl (by rw [Fintype.card_fin, hpow]) hk
  · intro s hs
    have hsmall := h s (by omega)
    rw [arcs_self]
    rw [hsqrt, show Real.log n = 16 * t by unfold t; ring] at hsmall
    linarith
  · intro I hI
    exact le_trans (by exact_mod_cast (hi I hI).le) hfloor

end

end MathlibExt.GraphTheory.LowIndependenceDenseSubsetErdosProblem801Wanted
