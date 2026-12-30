/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.AlmostBlockLimit
public import MathlibExt.Combinatorics.Erdos625.GoodComposition
public import MathlibExt.Combinatorics.Erdos625.TwoBlockLimit
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Filter Real Topology

/-- **Three tests on a family of blocks.** Let $P$ be a finite block family on the $n$ vertices
of $G$. Reject $P$ if a homogeneous $u$-set meets $z$ blocks with $b\le u\le a$ and
$3\le z\le u-2(a-u)-2$. Also reject if distinct $A,B\in P$ contain subsets
$S\subseteq A$, $U\subseteq B$ with $|S|,|U|\ge2$, $|S|+|U|\ge b$, and $S\cup U$ a clique
or an independent set. This threshold counts shared vertices twice; it is a threshold on
$|S\cup U|$ when the blocks are disjoint. Finally, reject if the count of independent and
clique witnesses obtained by deleting at most one vertex from a block and adjoining a vertex
of a different block exceeds $\lfloor(\log n)^3\rfloor$. Distinct choices count separately.
Passing means none of these tests rejects; it does not require $P$ to be disjoint or homogeneous.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Definition 4.2)][heckelPanagiotou2024],
for the tests on independent color classes.
The formula above defines the version used here. -/
@[expose] public def passesBlockTests {n : ℕ} (P : Finset (Finset (Fin n))) (b a : ℕ)
    (G : SimpleGraph (Fin n)) : Prop :=
  ¬ ((∃ W ∈ intermediateTests P b a, G.IsIndepSet W ∨ G.IsClique W) ∨
    (badTwoBlock P b G ∨ badTwoBlock P b Gᶜ) ∨
    ⌊(log n) ^ 3⌋₊ < almostBlockCount P G + almostBlockCount P Gᶜ)

/-- **Count of good homogeneous block families.** For a graph $G$ on $n$ labeled vertices and a
multiset of sizes $m$, count unordered disjoint nonempty homogeneous blocks with size multiset
$m$ satisfying all three partition tests with test sizes $b,a$. If the sizes sum to $n$, these
families are cocolorings of the whole graph.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Definition 4.2)][heckelPanagiotou2024],
for the tests on independent color classes.
The formula above defines the version used here. -/
@[expose] public noncomputable def goodProfileCount {n : ℕ} (b a : ℕ) (m : Multiset ℕ)
    (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {P : (univ : Finset (Fin n)).profileFamilies m //
    (∀ S ∈ P.val, G.IsIndepSet S ∨ G.IsClique S) ∧ passesBlockTests P.val b a G}

open scoped Classical in
/-- **Good homogeneous profile first moment.** For $n$ labeled vertices, size multiset $m$ and
test sizes $b,a$, this is the sum over all labeled graphs of the number of good homogeneous
block families of those sizes, divided by the number of graphs.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Definition 4.2)][heckelPanagiotou2024],
for the tests on independent color classes.
The formula above defines the version used here. -/
@[expose] public noncomputable def goodProfileMean (n b a : ℕ) (m : Multiset ℕ) : ℝ :=
  (∑ G : SimpleGraph (Fin n), (goodProfileCount b a m G : ℝ)) / Nat.card (SimpleGraph (Fin n))

private noncomputable abbrev prob {Ω : Type*} (p : Ω → Prop) :=
  (Nat.card (Subtype p) : ℝ) / Nat.card Ω

private theorem rejection_bound {Ω : Type*} [Finite Ω] (p q r : Ω → Prop) :
    prob (fun x => ¬ ¬ (p x ∨ q x ∨ r x)) ≤ prob p + prob q + prob r := by
  classical
  let instΩ := Fintype.ofFinite Ω
  simp only [not_not]
  have h1 := Fintype.card_subtype_or p (fun x => q x ∨ r x)
  have h2 := Fintype.card_subtype_or q r
  unfold prob
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [← Nat.card_eq_fintype_card] at h1 h2
  exact_mod_cast ((h1.trans (Nat.add_le_add_left h2 _)).trans_eq (Nat.add_assoc ..).symm)

private theorem retained_card {Ω : Type*} [Finite Ω] (H Q : Ω → Prop) (hH : Nonempty (Subtype H))
    {e : ℝ} (he : prob (fun x : Subtype H => ¬ Q x.val) ≤ e) :
    (1 - e) * Nat.card (Subtype H) ≤ (Nat.card {x // H x ∧ Q x} : ℝ) ∧
      (Nat.card {x // H x ∧ Q x} : ℝ) ≤ Nat.card (Subtype H) := by
  classical
  let instΩ := Fintype.ofFinite Ω
  let R (x : Subtype H) := Q x.val
  have h := Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter H Q)
  have hadd : Nat.card {x : Subtype H // ¬ R x} + Nat.card {x // H x ∧ Q x} =
      Nat.card (Subtype H) := by
    rw [← h]; simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    exact Nat.sub_add_cancel (Fintype.card_subtype_le R)
  have hsum : (Nat.card {x : Subtype H // ¬ R x} : ℝ) + Nat.card {x // H x ∧ Q x} =
      Nat.card (Subtype H) := by exact_mod_cast hadd
  have hd : (0 : ℝ) < Nat.card (Subtype H) := by exact_mod_cast Nat.card_pos
  have hb := (div_le_iff₀ hd).mp he
  constructor
  · nlinarith only [hsum, hb]
  · linarith only [hsum, Nat.cast_nonneg (α := ℝ) (Nat.card {x : Subtype H // ¬ R x})]

private theorem swap {Ω I : Type*} [Fintype Ω] [Fintype I] (p : I → Ω → Prop) :
    (∑ G : Ω, (Nat.card {i : I // p i G} : ℝ)) = ∑ i : I, (Nat.card {G : Ω // p i G} : ℝ) := by
  classical
  have h : (∑ G : Ω, Nat.card {i : I // p i G}) = ∑ i : I, Nat.card {G : Ω // p i G} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]; rw [sum_comm]
  exact_mod_cast h

private theorem swap_all {Ω I : Type*} [Finite Ω] [Fintype I] (s : Finset Ω) (p : I → Ω → Prop)
    (hs : ∀ x, x ∈ s) :
    (∑ G ∈ s, (Nat.card {i : I // p i G} : ℝ)) = ∑ i : I, (Nat.card {G : Ω // p i G} : ℝ) := by
  classical
  let instΩ := Fintype.ofFinite Ω
  rw [show s = univ from Finset.eq_univ_iff_forall.mpr hs]
  exact swap p

private abbrev parts (n : ℕ) (m : Multiset ℕ) := (univ : Finset (Fin n)).profileFamilies m
private abbrev H {n : ℕ} (P : Finset (Finset (Fin n))) (G : SimpleGraph (Fin n)) :=
  ∀ S ∈ P, G.IsIndepSet S ∨ G.IsClique S

private theorem lift_first_moment {n b a : ℕ} {m : Multiset ℕ} {e : ℝ}
    (h : ∀ P : parts n m,
      prob (fun G : Subtype (H P.val) => ¬ passesBlockTests P.val b a G.val) ≤ e) :
    let E := coProfileMeanOn (univ : Finset (Fin n)) m
    (1 - e) * E ≤ goodProfileMean n b a m ∧ goodProfileMean n b a m ≤ E := by
  classical
  let I := parts n m
  let Ω := SimpleGraph (Fin n)
  let p (P : I) := H P.val
  let r (P : I) (G : Ω) := p P G ∧ passesBlockTests P.val b a G
  have hp (P : I) : Nonempty (Subtype (p P)) :=
    ⟨⟨⊥, fun _ _ => Or.inl (fun _ _ _ _ _ he => he)⟩⟩
  have hret (P : I) := retained_card (p P) (passesBlockTests P.val b a) (hp P) (h P)
  have hE : coProfileMeanOn (univ : Finset (Fin n)) m =
      (∑ P : I, (Nat.card (Subtype (p P)) : ℝ)) / Nat.card Ω := by
    unfold coProfileMeanOn
    apply congrArg (fun x : ℝ => x / (Nat.card Ω : ℝ))
    apply swap_all _ p
    simp only [Finset.mem_univ, implies_true]
  have hZ : goodProfileMean n b a m = (∑ P : I, (Nat.card (Subtype (r P)) : ℝ)) / Nat.card Ω := by
    unfold goodProfileMean goodProfileCount
    apply congrArg (fun x : ℝ => x / (Nat.card Ω : ℝ))
    apply swap_all _ r
    simp only [Finset.mem_univ, implies_true]
  dsimp only
  rw [hE, hZ, ← mul_div_assoc, Finset.mul_sum]
  exact ⟨div_le_div_of_nonneg_right (sum_le_sum fun P _ => (hret P).1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (sum_le_sum fun P _ => (hret P).2) (Nat.cast_nonneg _)⟩

private theorem system_facts {n k a j : ℕ} {y : ℕ → ℕ}
    (hk : ∑ i ∈ Ico j a, y i = k) (hn : ∑ i ∈ Ico j a, (a - i) * y i = n)
    (hnon : ∀ i, y i ≠ 0 → 2 ≤ a - i) (P : parts n (sizesFromDeficits a j y)) :
    P.val.biUnion id = univ ∧ P.val.card = k ∧ ∀ S ∈ P.val, 2 ≤ S.card ∧ S.card ≤ a := by
  have hc := congrArg Multiset.card P.property.1
  simp only [sizesFromDeficits, Multiset.card_map, Multiset.card_sum, Multiset.card_replicate,
    hk] at hc
  have hsum : (sizesFromDeficits a j y).sum = n := by
    simpa only [sizesFromDeficits, Multiset.sum_sum, Multiset.sum_replicate, nsmul_eq_mul,
      Nat.cast_id, mul_comm] using hn
  have hs := (congrArg Multiset.sum P.property.1).trans hsum
  refine ⟨Finset.eq_univ_of_card _ ?_, hc, ?_⟩
  · rw [card_biUnion P.property.2.2, Fintype.card_fin]; exact hs
  · intro S hS
    have hm := P.property.1 ▸ Multiset.mem_map_of_mem Finset.card hS
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hm
    have he := Multiset.eq_of_mem_replicate hi
    have hne : y i ≠ 0 := fun h0 => by simp [h0] at hi
    exact he ▸ ⟨hnon i hne, Nat.sub_le a i⟩

private theorem orient_mean {n k : ℕ} {m : Multiset ℕ}
    (h : ∀ P : parts n m, P.val.card = k ∧ ∀ S ∈ P.val, 2 ≤ S.card) :
    coProfileMeanOn (univ : Finset (Fin n)) m = 2 ^ k * profileMean n m := by
  classical
  have he := expected_homogeneous_eq_pow_mul_independent (V := Fin n) (ι := parts n m)
    (fun P => P.val) k (fun P => (h P).1) (fun P => P.property.2.2) (fun P => (h P).2)
  rw [Fintype.card_eq_nat_card] at he
  exact he

/-- **First moment of good rounded cocolorings.** Fix $j\ge0$, $R\in\mathbb R$, $D>0$ and
$\varepsilon>0$. Write $a=\lfloor\alpha_0(n)\rfloor$, $w=\lceil8\sqrt{\log n}\rceil$. Let
$y_i$ count classes of size $a-i$, with total count $k\le n$, total size $n$, no singletons,
and counts supported on $j\le i\le w$. Suppose $p_i\le D\exp(Ri-(\log2)i^2/2)$ on $j\le i<a$
and $\sum_{j\le i<a}|y_i-kp_i|\le2(w-j+1)$. In the uniform graph let $X$ count unordered
proper colorings of this profile, $Y$ its cocolorings, and $Z$ its cocolorings passing all three
tests with size window $[a-w,a]$. For all sufficiently large $n$, uniformly for such profiles,
$\mathbb E Y=2^k\mathbb E X$ and $(1-\varepsilon)\mathbb E Y\le\mathbb E Z\le\mathbb E Y$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Propositions 4.3–4.4)][heckelPanagiotou2024],
for restricted counts of ordinary colorings.
The count and its first-moment bounds here allow both independent sets and cliques. -/
public theorem good_first_moment (j : ℕ) (R : ℝ) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let a := ⌊alphaReal n⌋₊
      ∀ (k : ℕ) (y : ℕ → ℕ) (p : ℕ → ℝ), k ≤ n → (∑ i ∈ Ico j a, y i) = k →
      (∑ i ∈ Ico j a, (a - i) * y i) = n → (∀ i, y i ≠ 0 → 2 ≤ a - i) →
      (∀ i, i ∉ Icc j (retainedWidth n) → y i = 0) →
      (∀ i ∈ Ico j a, p i ≤ D * exp (R * i - log 2 / 2 * (i : ℝ) ^ 2)) →
      (∑ i ∈ Ico j a, |(y i : ℝ) - k * p i|) ≤ 2 * (retainedWidth n - j + 1 : ℕ) →
      let m := sizesFromDeficits a j y
      let U := coProfileMeanOn (univ : Finset (Fin n)) m
      let Z := goodProfileMean n (a - retainedWidth n) a m
      U = 2 ^ k * profileMean n m ∧ (1 - ε) * U ≤ Z ∧ Z ≤ U := by
  obtain ⟨M, hM, hthird⟩ := almost_witness_bound_rounded j R hD
  let E (n : ℕ) := 10 * (n : ℝ) ^ (-(1 / 16 : ℝ)) + n ^ (-(1 / 20 : ℝ)) + M / log n
  have htop := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp htop
  have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp htop
  have h3 := (tendsto_log_atTop.comp htop).const_div_atTop M
  have herr : Tendsto E atTop (𝓝 0) := by simpa [E] using ((h1.const_mul 10).add h2).add h3
  filter_upwards [intermediate_tail_bound, bad_two_block_uniform, hthird, retainedWidth_le_alpha,
    herr.eventually_lt_const hε] with n hB hC hD' hw herr
  intro a k y p hkn hk hn hnon hsup henv hdist m U Z
  have hf := system_facts hk hn hnon (n := n)
  refine ⟨orient_mean (fun P => ⟨(hf P).2.1, fun S hS => ((hf P).2.2 S hS).1⟩), ?_⟩
  apply lift_first_moment
  intro P
  let b := a - retainedWidth n
  let Ω := Subtype (H P.val)
  let B (G : Ω) := ∃ W ∈ intermediateTests P.val b a, G.val.IsIndepSet W ∨ G.val.IsClique W
  let C (G : Ω) := badTwoBlock P.val b G.val ∨ badTwoBlock P.val b G.valᶜ
  let T (G : Ω) := ⌊(log n) ^ 3⌋₊ < almostBlockCount P.val G.val + almostBlockCount P.val G.valᶜ
  have hcard := (hf P).2.1.le.trans hkn
  have hb : prob B ≤ 10 * (n : ℝ) ^ (-(1 / 16 : ℝ)) :=
    hB P.val P.property.2.2 (hf P).1 hcard (hf P).2.2
  have hbsize : a - a / 16 ≤ b := by
    change 16 * retainedWidth n ≤ a at hw
    dsimp only [b]; omega
  have hc : prob C ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) :=
    hC P.val b P.property.2.2 hcard (hf P).2.2 hbsize
  have ht : prob T ≤ M / log n := hD' k y p hk hn hsup henv hdist P.val P.property
  exact (rejection_bound B C T).trans ((add_le_add (add_le_add hb hc) ht).trans herr.le)

private theorem growth {η : ℝ} (he : 0 < η) : ∀ᶠ n : ℕ in atTop, log 2 ≤ η * n / log n := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hh := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hh.eventually_lt_const (div_pos he h2), eventually_ge_atTop 2] with n h hn
  change log n / (n : ℝ) < η / log 2 at h
  have hx : 0 < log n := log_pos (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply (le_div_iff₀ hx).mpr
  linarith only [(div_lt_div_iff₀ hn0 h2).mp h]

/-- **Exponential good-profile mean below both crossings.** For each $j=0,1$ there are constants
$\beta,\eta>0$ such that for every sufficiently large $n$ there is a complete profile of $k\le n$
classes with $k\le K_j-\beta n/(\log n)^3$. Here $K_j$ is the first proper-coloring crossing
with size cutoff $a-j$, $a=\lfloor\alpha_0(n)\rfloor$. Every class has size at least two and
between $b=a-\lceil8\sqrt{\log n}\rceil$ and $a-j-1$. Its expected number of unordered
cocolorings passing all three tests is at least $\exp(\eta n/\log n)$, while the logarithm of
its ordinary coloring mean is at least $-2n/\log n$. Both bounds concern the same profile.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Propositions 4.3–4.4)][heckelPanagiotou2024],
for restricted counts of ordinary colorings.
The count and its first-moment bounds here allow both independent sets and cliques. -/
public theorem exponential_good_profile {j : ℕ} (hj : j ≤ 1) : ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
    ∀ᶠ n : ℕ in atTop, let a := ⌊alphaReal n⌋₊
      ∃ (k : ℕ) (m : Multiset ℕ), 0 < k ∧ k ≤ n ∧ m.card = k ∧ m.sum = n ∧
        (∀ v ∈ m, 2 ≤ v ∧ a - retainedWidth n ≤ v ∧ v ≤ a - (j + 1)) ∧
        β * n / (log n) ^ 3 ≤ (threshold n (a - j) : ℝ) - k ∧
        exp (η * n / log n) ≤ goodProfileMean n (a - retainedWidth n) a m ∧
        -(2 * n / log n) ≤ log (profileMean n m) := by
  obtain ⟨β, η, R, D, hβ, he, _, hD, hprof⟩ := high_mass_rounded_profile hj
  refine ⟨β, η / 2, hβ, half_pos he, ?_⟩
  filter_upwards [hprof, good_first_moment (j + 1) R hD (by norm_num : (0 : ℝ) < 1 / 2),
    growth (half_pos he)] with n hP hgood hbig
  intro a
  obtain ⟨k, hk, hkn, hshift, u, _, y, hsup, hnon, hmass, hcover, hround, htail, _, hco, ho⟩ := hP
  let m := sizesFromDeficits a (j + 1) y
  let U := coProfileMeanOn (univ : Finset (Fin n)) m
  let x := η / 2 * n / log n
  obtain ⟨_, hret, _⟩ := hgood k y _ hkn hmass hcover hnon hsup htail hround
  refine ⟨k, m, hk, hkn, ?_, ?_, ?_, hshift, ?_, ho⟩
  · simpa only [m, sizesFromDeficits, Multiset.card_sum, Multiset.card_replicate] using hmass
  · simpa only [m, sizesFromDeficits, Multiset.sum_sum, Multiset.sum_replicate, nsmul_eq_mul,
      Nat.cast_id, mul_comm] using hcover
  · intro v hv
    obtain ⟨i, hi, hy⟩ := Multiset.mem_sum.mp hv
    have hev := Multiset.eq_of_mem_replicate hy
    have hne : y i ≠ 0 := fun hz => by simp [hz] at hy
    obtain ⟨hil, hir⟩ := Finset.mem_Icc.mp (not_imp_comm.mp (hsup i) hne)
    exact hev ▸ ⟨hnon i hne, by omega, by omega⟩
  · have hx : log 2 ≤ x := hbig
    have hex : 2 ≤ exp x := by
      simpa only [exp_log (by norm_num : (0 : ℝ) < 2)] using exp_le_exp.mpr hx
    have hlog : 2 * x ≤ log U := calc
      2 * x = η * n / log n := by dsimp only [x]; ring
      _ ≤ log U := hco
    have hUn : 0 ≤ U := by dsimp only [U, coProfileMeanOn]; positivity
    have hUp : 0 < U := by
      by_contra! hf
      rw [le_antisymm hf hUn, log_zero] at hlog
      linarith only [hx, hlog, log_pos (by norm_num : (1 : ℝ) < 2)]
    have ha : exp x * exp x ≤ U := by
      rw [← exp_add, ← two_mul, ← exp_log hUp, exp_le_exp]; exact hlog
    change (1 - 1 / 2 : ℝ) * U ≤ _ at hret
    nlinarith only [ha, hret, mul_le_mul_of_nonneg_right hex (exp_pos x).le]

end SimpleGraph.BoundedColoring
