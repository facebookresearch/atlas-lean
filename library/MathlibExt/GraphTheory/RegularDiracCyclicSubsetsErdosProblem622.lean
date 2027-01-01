/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.GraphTheory.RegularDiracCyclic.CycleSupport
import MathlibExt.GraphTheory.RegularDiracCyclic.BiDenseSample
public import MathlibExt.GraphTheory.RegularDiracCyclic.Classification
import MathlibExt.GraphTheory.RegularDiracCyclic.NearCliqueSamples
import MathlibExt.GraphTheory.RegularDiracCyclic.NearBipartiteSamples
public import Mathlib.Combinatorics.SimpleGraph.Density
import MathlibExt.Combinatorics.SimpleGraph.Dirac
import Mathlib.Tactic.Positivity

/-!
# Cyclic vertex sets in regular Dirac graphs

Source: T. F. Bloom, Erdős Problems, Problem #622, https://www.erdosproblems.com/622 (status
PROVED). UnsolvedMath record UM-30006956 (`EP-622`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A subset is spanned by a cycle when some cycle of `G` (`Walk.IsCycle`) has exactly that vertex set.
`≫ 2^{2n}` is `∃ c > 0` with at least `c 2^{2n}` such subsets for every `n ≥ 1` and every such `G`,
the form of the question in the resolving paper; regularity is `(G.neighborSet v).ncard = n + 1`
for all `v`. The case `n = 0` is excluded: the graph on no vertices is vacuously `1`-regular and has
no cycle, so it would falsify the statement (`n = 1` is vacuous, no graph on `2` vertices being
`2`-regular).
-/

@[expose] public section

namespace MathlibExt.GraphTheory.RegularDiracCyclicSubsetsErdosProblem622Wanted

open Classical in
/-- The number of vertex sets `S` of `G` that are cyclic: some cycle of `G` has vertex set exactly
`S`. -/
noncomputable def cyclicSubsetCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter fun S : Finset V =>
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.support.toFinset = S).card

/-- Erdős Problem 622 (Erdős and Faudree): there is `c > 0` such that for every `n ≥ 1` every
`(n+1)`-regular graph on `2n` vertices has at least `c 2^{2n}` cyclic vertex sets. -/
def regularDiracManyCyclicSubsets : Prop :=
  ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ G : SimpleGraph (Fin (2 * n)),
    (∀ v, (G.neighborSet v).ncard = n + 1) → c * 2 ^ (2 * n) ≤ cyclicSubsetCount G

open Classical in
/-- Counting cycle supports is the same as counting Hamiltonian induced vertex sets of size
at least three. -/
public theorem cyclicSubsetCount_eq_card_filter_induce {V : Type*} [Fintype V] (G : SimpleGraph V) :
    cyclicSubsetCount G = (Finset.univ.filter fun S : Finset V ↦
      3 ≤ S.card ∧ (G.induce (S : Set V)).IsHamiltonian).card := by
  unfold cyclicSubsetCount
  apply congrArg Finset.card
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact SimpleGraph.exists_cycle_support_eq_iff

/-- An `(n+1)`-regular graph of order `2n`, with `n ≥ 1`, has at least one cyclic vertex set. -/
public theorem one_le_cyclicSubsetCount_of_regular {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin (2 * n))) (hreg : ∀ v, (G.neighborSet v).ncard = n + 1) :
    1 ≤ cyclicSubsetCount G := by
  classical
  have hd (v : Fin (2 * n)) : G.degree v = n + 1 := by
    simpa only [G.ncard_neighborSet] using hreg v
  let v : Fin (2 * n) := ⟨0, by omega⟩
  have hlt := G.degree_lt_card_verts v
  rw [hd, Fintype.card_fin] at hlt
  have hcard : 3 ≤ Fintype.card (Fin (2 * n)) := by
    rw [Fintype.card_fin]
    omega
  have hham := MathlibExt.Combinatorics.SimpleGraph.DiracWanted.dirac G hcard (fun x ↦ by
    rw [Fintype.card_fin, hd]
    omega)
  obtain ⟨a, p, hp⟩ := hham (by omega)
  unfold cyclicSubsetCount
  apply Finset.card_pos.mpr
  refine ⟨Finset.univ, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨a, p, hp.isCycle, ?_⟩
  ext x
  simp [hp.mem_support]

/-- An eventual positive-proportion bound implies the all-orders statement, by Dirac's theorem. -/
public theorem regularDiracManyCyclicSubsets_of_eventual {N : ℕ} {d : ℝ} (hd : 0 < d)
    (h : ∀ n ≥ N, ∀ G : SimpleGraph (Fin (2 * n)),
      (∀ v, (G.neighborSet v).ncard = n + 1) → d * 2 ^ (2 * n) ≤ cyclicSubsetCount G) :
    regularDiracManyCyclicSubsets := by
  have hpos : 0 < (2 : ℝ) ^ (2 * N) := pow_pos (by norm_num) _
  refine ⟨min d ((2 : ℝ) ^ (2 * N))⁻¹, lt_min hd (inv_pos.mpr hpos), ?_⟩
  intro n hn G hreg
  by_cases hN : N ≤ n
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans (h n hN G hreg)
  · have hpow : (2 : ℝ) ^ (2 * n) ≤ 2 ^ (2 * N) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ ≤ ((2 : ℝ) ^ (2 * N))⁻¹ * 2 ^ (2 * n) :=
        mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)
      _ ≤ ((2 : ℝ) ^ (2 * N))⁻¹ * 2 ^ (2 * N) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
      _ ≤ _ := by exact_mod_cast one_le_cyclicSubsetCount_of_regular hn G hreg

open Finset

private theorem scaled_family_count {n h L r : ℕ} (hn : 0 < n) (hnh : n ≤ 2 * L * h)
    (hN : 36 * r * (2 * L) ^ 4 ≤ n) : 36 * r * n ^ 3 ≤ h ^ 4 := by
  have hpow := Nat.pow_le_pow_left hnh 4
  rw [mul_pow] at hpow
  refine Nat.le_of_mul_le_mul_right (c := n) ?_ hn
  calc
    _ = 36 * r * n ^ 4 := by ring
    _ ≤ 36 * r * ((2 * L) ^ 4 * h ^ 4) := Nat.mul_le_mul_left _ hpow
    _ = 36 * r * (2 * L) ^ 4 * h ^ 4 := by ring
    _ ≤ n * h ^ 4 := Nat.mul_le_mul_right _ hN
    _ = _ := mul_comm ..

/-- For fixed half-set density `1/k` and any positive integer `r`, at most a fraction `1/r`
of all subsets fail to support a cycle once `n` is sufficiently large.

Source: [N. Draganić, P. Keevash and A. Müyesser, *Cyclic subsets in regular Dirac graphs*
(Lemma 2.3)][draganic2025cyclic]. -/
public theorem cyclicSubsetCount_of_biDense (k r : ℕ) (hk : 0 < k) : ∃ N : ℕ, ∀ n ≥ N,
    ∀ G : SimpleGraph (Fin (2 * n)), ∀ [DecidableRel G.Adj],
    (∀ v, (G.neighborSet v).ncard = n + 1) →
    (∀ A B : Finset (Fin (2 * n)), A.card = n → B.card = n → n * n ≤ k * (G.interedges A B).card) →
    r * (2 ^ (2 * n) - cyclicSubsetCount G) ≤ 2 ^ (2 * n) := by
  classical
  let η : ℝ := 1 / (100 * (k : ℝ))
  have hη : 0 < η := by dsimp [η]; positivity
  let T := ⌈(4 : ℝ) ^ (1 / η ^ 2)⌉₊
  let L := 100 * k * (T + 20)
  refine ⟨max (T + 1) (max L (36 * r * (2 * L) ^ 4)), ?_⟩
  intro n hN G inst hreg hdense
  have hL : 0 < L := by dsimp [L]; positivity
  have hn : 0 < n := by omega
  let h := n / L
  have hh : 0 < h := (Nat.le_div_iff_mul_le hL).mpr (by omega)
  have hnh : n ≤ 2 * L * h := by
    have hb := Nat.lt_mul_div_succ n hL
    change n < L * (h + 1) at hb
    have hl := Nat.mul_le_mul_left L (show h + 1 ≤ 2 * h by omega)
    nlinarith only [hb, hl]
  obtain ⟨P,w,hcount,hw,hmodel⟩ := G.exists_blockRect_approximation hη (by simp; omega)
  have hT : P.parts.card ≤ T := by exact_mod_cast hcount.trans (Nat.le_ceil _)
  have hscale : 100 * k * (P.parts.card + 20) * h ≤ n := by
    apply le_trans _ (Nat.mul_div_le n L)
    change _ ≤ L * h
    apply Nat.mul_le_mul_right
    dsimp [L]
    exact Nat.mul_le_mul_left _ (by omega)
  let neigh := fun v : Fin (2 * n) ↦ G.neighborFinset v
  let F := insert (univ : Finset (Fin (2 * n))) (P.parts ∪ univ.image neigh)
  have hcard : F.card ≤ 3 * n := by
    have hi := card_insert_le (univ : Finset (Fin (2 * n))) (P.parts ∪ univ.image neigh)
    have hj := card_union_le P.parts (univ.image neigh)
    have hm : (univ.image neigh).card ≤ 2 * n := by
      simpa only [card_univ, Fintype.card_fin] using
        (card_image_le (s := univ) (f := neigh))
    dsimp only [F]
    omega
  have hbig : r * F.card * 3 * Fintype.card (Fin (2 * n)) ^ 2 ≤ h ^ 4 := by
    rw [Fintype.card_fin]
    have h₀ := scaled_family_count (r := r) hn hnh (by omega)
    calc
      _ ≤ r * (3 * n) * 3 * (2 * n) ^ 2 := by gcongr
      _ = 36 * r * n ^ 3 := by ring
      _ ≤ _ := h₀
  have hb := mul_card_halfSizeFailures_le F hh hbig
  rw [Fintype.card_fin] at hb
  have hal : (F.halfSizeSamples h).card ≤ cyclicSubsetCount G := by
    rw [cyclicSubsetCount_eq_card_filter_induce]
    apply card_le_card
    intro S hS
    have hfits : ∀ C ∈ F, HalfSizeFits h C S := (mem_filter.mp hS).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    have hE : 100 * (k : ℝ) * (η * (Fintype.card (Fin (2 * n)) : ℝ)^2) ≤ 4 * (n : ℝ)^2 := by
      simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, η]
      field_simp
      nlinarith
    convert! G.isHamiltonian_of_biDense_sample (fun v ↦ (G.ncard_neighborSet v) ▸ hreg v) hk hh
      hdense P hw hmodel hE hscale S (hfits univ (mem_insert_self ..))
      (fun x ↦ hfits _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ x)))))
      (fun C hc ↦ hfits C (mem_insert_of_mem (mem_union_left _ hc))) using 2
  have htot := card_add_card_compl (F.halfSizeSamples h)
  rw [Fintype.card_finset, Fintype.card_fin] at htot
  have hfail : 2 ^ (2 * n) - cyclicSubsetCount G ≤ (F.halfSizeSamples h)ᶜ.card := by omega
  exact (Nat.mul_le_mul_left r hfail).trans hb

/-- In an `(n + 1)`-regular graph on `2n` vertices with a near-two-clique cut of edge error
budget `b ≤ n² / 100000`, the fraction of noncyclic vertex sets is at most `1/r` for every fixed
`r > 0` and sufficiently large `n` (depending on `r`).

Source: [N. Draganić, P. Keevash and A. Müyesser, *Cyclic subsets in regular Dirac graphs*
(Lemma 2.4)][draganic2025cyclic]. -/
public theorem cyclicSubsetCount_of_nearClique (r : ℕ) : ∃ N : ℕ, ∀ n ≥ N,
    ∀ G : SimpleGraph (Fin (2 * n)), ∀ [DecidableRel G.Adj], ∀ (b : ℕ) (A : Finset (Fin (2 * n))),
    (∀ v, (G.neighborSet v).ncard = n + 1) → 100000 * b ≤ n * n → G.IsNearCliqueCut A n b →
    r * (2 ^ (2 * n) - cyclicSubsetCount G) ≤ 2 ^ (2 * n) := by
  classical
  obtain ⟨N, hN⟩ := SimpleGraph.exists_many_nearClique_samples r
  refine ⟨N, ?_⟩
  intro n hn G inst b A hreg hb hcut
  obtain ⟨T, hT, hcyc⟩ := hN n hn G b A (fun v ↦ (G.ncard_neighborSet v) ▸ hreg v) hb hcut
  have hle : T.card ≤ cyclicSubsetCount G := by
    unfold cyclicSubsetCount
    apply card_le_card
    intro S hS
    simp only [mem_filter, mem_univ, true_and]
    obtain ⟨v, c, hc, he⟩ := hcyc S hS
    refine ⟨v, c, hc, ?_⟩
    ext x
    rw [← he]
    simp only [List.mem_toFinset]
  exact (Nat.mul_le_mul_left r (Nat.sub_le_sub_left hle _)).trans hT

private theorem eventual_cyclic : ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin (2 * n)),
    (∀ v, (G.neighborSet v).ncard = n + 1) → 2 ^ (2 * n) ≤ 200 * cyclicSubsetCount G := by
  classical
  obtain ⟨N₁,H₁⟩ := cyclicSubsetCount_of_biDense (10^12) 2 (by decide)
  obtain ⟨N₂,H₂⟩ := cyclicSubsetCount_of_nearClique 2
  obtain ⟨N₃,H₃⟩ := SimpleGraph.exists_many_nearBipartite_samples
  refine ⟨max 2 (max N₁ (max N₂ N₃)),?_⟩
  intro n hn G hreg
  have hb := Nat.mul_div_le (n*n) (10^12)
  have hg := Nat.mul_div_le n 10000
  have degree (v) : G.degree v = n+1 := (G.ncard_neighborSet v) ▸ hreg v
  rcases G.regular_dirac_cut_cases (n := n) (b := n*n/10^12) (g := n/10000) (by omega)
      (Fintype.card_fin _) degree (by omega) (by omega) with h | ⟨A,ha⟩ | ⟨A,ha⟩
  · have hs := H₁ n (by omega) G hreg (fun A B hA hB ↦ by
      have he := h A B hA hB
      omega)
    omega
  · have hs := H₂ n (by omega) G (n*n/10^12) A hreg (by omega) ha
    omega
  · obtain ⟨T, hT, hham⟩ := H₃ n (by omega) G A degree ha
    have hle : T.card ≤ cyclicSubsetCount G := by
      rw [cyclicSubsetCount_eq_card_filter_induce]
      apply card_le_card
      intro S hS
      simp only [mem_filter, mem_univ, true_and]
      convert! hham S hS using 2
    omega

/--
Resolved true: Draganić, Keevash and Müyesser answered the question of Erdős and Faudree (is there
`c > 0` such that every `(n+1)`-regular graph on `2n` vertices has at least `c 2^{2n}` cyclic vertex
sets?) in the affirmative: for large `n` a minimiser is `K_{n-1,n+1}` plus a `2`-factor in the part
of size `n + 1`, so the optimal `c` is `1/2`, that is, at least `(1/2 + o(1)) 2^{2n}` vertex sets
are spanned by a cycle; erdosproblems.com/622 lists the problem as proved. Source: T. F. Bloom,
Erdős Problems, Problem #622, https://www.erdosproblems.com/622 (status PROVED); resolution: N.
Draganić, P. Keevash and A. Müyesser, Cyclic subsets in regular Dirac graphs, arXiv:2503.01826
(2025), abstract: for n sufficiently large a minimiser is K_{n-1,n+1} plus a 2-factor in the part of
size n+1, so the optimal c is 1/2; erdosproblems.com/622: at least (1/2 + o(1)) 2^{2n} subsets
spanned by a cycle, https://arxiv.org/abs/2503.01826.
-/
public theorem regularDiracManyCyclicSubsets_holds : regularDiracManyCyclicSubsets := by
  obtain ⟨N,hN⟩ := eventual_cyclic
  apply regularDiracManyCyclicSubsets_of_eventual (N := N) (d := 1/200) (by norm_num)
  intro n hn G hreg
  have h : (2 : ℝ) ^ (2*n) ≤ 200 * (cyclicSubsetCount G : ℝ) := by exact_mod_cast hN n hn G hreg
  linarith

end MathlibExt.GraphTheory.RegularDiracCyclicSubsetsErdosProblem622Wanted
