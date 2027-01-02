/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Cast
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeUpper
import MathlibExt.Combinatorics.SimpleGraph.RandomGraphTriangleThreshold

/-!
# `R(3, 3, n)` versus `R(3, n)` (Erdős Problem 553)

Erdős Problem 553 (Erdős and Sós): let `R(3, 3, n)` be the smallest `m` such that every
`3`-colouring of the edges of `K_m` has a monochromatic triangle in one of the first two colours or
a monochromatic `K_n` in the third colour, and define `R(3, n)` similarly with two colours. Show
that `R(3, 3, n) / R(3, n) → ∞` as `n → ∞`.

## Main results

* `exists_mul_le_ramseyThreeThree`: there is `c > 0` with `R(3, 3, n) ≥ c n³ / (log n)⁶` for all
  large `n`.
* `ramseyThreeThreeRatioTendsToInfinity_holds`: `R(3, 3, n) / R(3, n) → ∞` as `n → ∞`.
-/

namespace MathlibExt.GraphTheory.MulticolourRamseyRatioErdosProblem553Wanted

@[expose] public section

/-!
Source: T. F. Bloom, Erdős Problems, Problem #553, https://www.erdosproblems.com/553 (status
PROVED). UnsolvedMath record UM-30006931 (`EP-553`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Colourings for `R(3, 3, n)` are functions `Sym2 (Fin m) → Fin 3` on the pairs of `Fin m`; only pairs
of distinct vertices matter. `R(3, n)` is MathlibExt's `SimpleGraph.graphRamsey 3 n` (a graph on
`Fin N` and its complement are the two colours). Both minima are `sInf`s of sets that are nonempty
by Ramsey's theorem. The quotient is taken in `ℝ`.
-/

/-- The edge colouring `c` of the complete graph on `Fin m` has a triangle all of whose edges have
colour `i`. -/
def HasMonoTriangle {m k : ℕ} (c : Sym2 (Fin m) → Fin k) (i : Fin k) : Prop :=
  ∃ x y z : Fin m, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ c s(x, y) = i ∧ c s(y, z) = i ∧ c s(x, z) = i

/-- The edge colouring `c` of the complete graph on `Fin m` has `n` vertices all of whose pairs
have colour `i` (a copy of `K_n` in colour `i`). -/
def HasMonoClique {m k : ℕ} (c : Sym2 (Fin m) → Fin k) (i : Fin k) (n : ℕ) : Prop :=
  ∃ S : Finset (Fin m), S.card = n ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = i

/-- `R(3, 3, n)`: the least `m` such that every `3`-colouring of the edges of `K_m` has a triangle
in colour `0` or `1` or a `K_n` in colour `2`. -/
noncomputable def ramseyThreeThree (n : ℕ) : ℕ :=
  sInf {m | ∀ c : Sym2 (Fin m) → Fin 3, HasMonoTriangle c 0 ∨ HasMonoTriangle c 1 ∨
    HasMonoClique c 2 n}

/-- Erdős Problem 553: `R(3, 3, n) / R(3, n) → ∞` as `n → ∞`. -/
def ramseyThreeThreeRatioTendsToInfinity : Prop :=
  Filter.Tendsto (fun n : ℕ => (ramseyThreeThree n : ℝ) / SimpleGraph.graphRamsey 3 n)
    Filter.atTop Filter.atTop

end

open Filter Finset MeasureTheory SimpleGraph unitInterval
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Combinatorics.RandomGraphTriangleThreshold
open MathlibExt.Probability.Combinatorics.RandomSubset

/- A random subset containing each element independently with probability `p` contains `U` and
avoids a set `W` disjoint from `U` with probability `p ^ |U| * (1 - p) ^ |W|`. -/
private lemma measureReal_contains_inter_avoid {α : Type*} [Fintype α] (p : I) {U W : Finset α}
    (h : Disjoint U W) :
    (randomSubsetLaw fun _ : α => p).real (containsEvent U ∩ avoidEvent W) =
      (p : ℝ) ^ #U * (1 - p) ^ #W := by
  classical
  have hpi : containsEvent U ∩ avoidEvent W =
      ((U ∪ W : Finset α) : Set α).pi fun a => {decide (a ∈ U)} := by
    ext ω
    simp only [containsEvent, avoidEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi,
      mem_coe, mem_union, Set.mem_singleton_iff]
    grind [Finset.disjoint_left]
  rw [hpi, measureReal_def, randomSubsetLaw, Measure.pi_pi_finset, ENNReal.toReal_prod,
    prod_union h]
  congr 1
  · exact prod_eq_pow_card fun a ha => by simp [ha]
  · exact prod_eq_pow_card fun a ha => by simp [Finset.disjoint_right.mp h ha]

/- At most `(|S| choose 2) * M` triples have two elements in `S`. -/
private lemma card_touching_le {M : ℕ} (S : Finset (Fin M)) :
    #{T ∈ powersetCard 3 (univ : Finset (Fin M)) | ¬ Disjoint (pairsIn T) (pairsIn S)} ≤
      (#S).choose 2 * M := by
  rw [← card_pairsIn]
  refine (card_le_card (t := (pairsIn S).biUnion fun e =>
    {T ∈ powersetCard 3 univ | e.1 ⊆ T}) fun T hT => ?_).trans
    (card_biUnion_le_card_mul _ _ _ fun e _ => ?_)
  · obtain ⟨hT, hd⟩ := mem_filter.mp hT
    obtain ⟨e, heT, heS⟩ := not_disjoint_iff.mp hd
    exact mem_biUnion.mpr ⟨e, heS, mem_filter.mpr ⟨hT, (mem_filter.mp heT).2⟩⟩
  · rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by simp [e.2])]
    simp [e.2]

/- Every graph has a family of edge-disjoint triangles whose deletion leaves no triangle. -/
private lemma exists_packing {M : ℕ} (ω : Pair M → Bool) :
    ∃ F : Finset (Finset (Fin M)), F ⊆ powersetCard 3 univ ∧
      (F : Set (Finset (Fin M))).PairwiseDisjoint pairsIn ∧
      ω ∈ containsEvent (F.biUnion pairsIn) ∧
      (pairGraph fun e => ω e && decide (e ∉ F.biUnion pairsIn)).CliqueFree 3 := by
  obtain ⟨F, ⟨hF, hd, hω⟩, hmax⟩ := (Set.toFinite {F : Finset (Finset (Fin M)) |
    F ⊆ powersetCard 3 univ ∧ (F : Set (Finset (Fin M))).PairwiseDisjoint pairsIn ∧
      ω ∈ containsEvent (F.biUnion pairsIn)}).exists_maximal ⟨∅, by simp [containsEvent]⟩
  refine ⟨F, hF, hd, hω, fun T hT => ?_⟩
  have hT' (e : Pair M) (he : e ∈ pairsIn T) : ω e = true ∧ e ∉ F.biUnion pairsIn := by
    simpa using (mem_containsEvent_iff_isNClique _ T hT.card_eq).mpr hT e he
  have hmem : T ∈ F := hmax (y := insert T F) ⟨?_, ?_, ?_⟩ (subset_insert T F)
    (mem_insert_self T F)
  · obtain ⟨e, he⟩ : (pairsIn T).Nonempty := by
      rw [← card_pos, card_pairsIn, hT.card_eq]
      decide
    exact (hT' e he).2 (mem_biUnion.mpr ⟨T, hmem, he⟩)
  · exact insert_subset (by simp [hT.card_eq]) hF
  · rw [coe_insert]
    refine hd.insert fun T' hT₁ _ => Finset.disjoint_left.mpr fun e he he' => ?_
    exact (hT' e he).2 (mem_biUnion.mpr ⟨T', hT₁, he'⟩)
  · intro e he
    rw [biUnion_insert, mem_union] at he
    exact he.elim (fun he => (hT' e he).1) (hω e)

/- The deletion method in a random graph on `M` vertices with edge probability `p`. -/
private lemma exists_triangleFree_indepSetFree {M a : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (hpM : 16 * p ^ 2 * M ≤ 1) (h : M.choose a * Real.exp (-(p * a.choose 2 / 2)) < 1) :
    ∃ G : SimpleGraph (Fin M), G.CliqueFree 3 ∧ G.IndepSetFree a := by
  classical
  have hq : 0 < 1 - p := by linarith
  let P : I := ⟨p, hp₀.le, by linarith⟩
  let μ := randomSubsetLaw fun _ : Pair M => P
  -- The triples with an edge inside `S`, and the families of edge-disjoint triples among them.
  let touching (S : Finset (Fin M)) : Finset (Finset (Fin M)) :=
    {T ∈ powersetCard 3 univ | ¬ Disjoint (pairsIn T) (pairsIn S)}
  let fam (S : Finset (Fin M)) : Finset (Finset (Finset (Fin M))) :=
    {F ∈ (touching S).powerset | (F : Set (Finset (Fin M))).PairwiseDisjoint pairsIn}
  -- Every edge of a triple in `F` is present, and every other pair inside `S` is not an edge.
  let bad (S : Finset (Fin M)) (F : Finset (Finset (Fin M))) : Set (Pair M → Bool) :=
    containsEvent (F.biUnion pairsIn) ∩ avoidEvent (pairsIn S \ F.biUnion pairsIn)
  have hbad (S : Finset (Fin M)) (hS : #S = a) (F : Finset (Finset (Fin M))) (hF : F ∈ fam S) :
      μ.real (bad S F) ≤ (1 - p) ^ a.choose 2 * (8 * p ^ 3) ^ #F := by
    obtain ⟨hF, hd⟩ := mem_filter.mp hF
    have hcard : #(F.biUnion pairsIn) = 3 * #F := by
      rw [card_biUnion hd, mul_comm]
      refine sum_const_nat fun T hT => ?_
      rw [card_pairsIn, (mem_powersetCard.mp (mem_filter.mp (mem_powerset.mp hF hT)).1).2]
      rfl
    have hm : a.choose 2 ≤ #(pairsIn S \ F.biUnion pairsIn) + 3 * #F := by
      rw [← hcard, ← hS, ← card_pairsIn]
      exact card_le_card_sdiff_add_card
    calc μ.real (bad S F) = p ^ (3 * #F) * (1 - p) ^ #(pairsIn S \ F.biUnion pairsIn) := by
          rw [measureReal_contains_inter_avoid P disjoint_sdiff, hcard]
      _ ≤ p ^ (3 * #F) * (1 - p) ^ #(pairsIn S \ F.biUnion pairsIn) * ((2 * (1 - p)) ^ 3) ^ #F :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ (by linarith)))
      _ = (1 - p) ^ (#(pairsIn S \ F.biUnion pairsIn) + 3 * #F) * (8 * p ^ 3) ^ #F := by
          generalize 1 - p = q
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le (by linarith) hm)
          (by positivity)
  have hsum (S : Finset (Fin M)) (hS : #S = a) :
      ∑ F ∈ fam S, μ.real (bad S F) ≤ Real.exp (-(p * a.choose 2 / 2)) :=
    calc _ ≤ ∑ F ∈ (touching S).powerset, (1 - p) ^ a.choose 2 * (8 * p ^ 3) ^ #F :=
          (sum_le_sum (hbad S hS)).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => by positivity)
      _ = (1 - p) ^ a.choose 2 * (1 + 8 * p ^ 3) ^ #(touching S) := by
          simp [← mul_sum, ← prod_const, prod_one_add]
      _ ≤ Real.exp (-p) ^ a.choose 2 * Real.exp (8 * p ^ 3) ^ (a.choose 2 * M) := by
          have hz := Real.add_one_le_exp (8 * p ^ 3)
          gcongr ?_ ^ _ * ?_
          · exact Real.one_sub_le_exp_neg p
          · exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
              (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (hS ▸ card_touching_le S))
      _ = Real.exp (a.choose 2 * (-p + 8 * p ^ 3 * M)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          push_cast
          ring_nf
      _ ≤ _ := by
          gcongr
          nlinarith [mul_le_mul_of_nonneg_left hpM (by positivity : 0 ≤ p * a.choose 2)]
  have hlt : μ.real (⋃ S ∈ powersetCard a univ, ⋃ F ∈ fam S, bad S F) < 1 :=
    calc _ ≤ ∑ S ∈ powersetCard a (univ : Finset (Fin M)), Real.exp (-(p * a.choose 2 / 2)) :=
          (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun S hS =>
            (measureReal_biUnion_finset_le _ _).trans (hsum S (mem_powersetCard.mp hS).2))
      _ < 1 := by simpa using h
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ ⋃ S ∈ powersetCard a univ, ⋃ F ∈ fam S, bad S F := by
    by_contra! hall
    rw [Set.eq_univ_of_forall hall, probReal_univ] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨F, hF, hd, hωF, hfree⟩ := exists_packing ω
  refine ⟨_, hfree, (cliqueFree_compl _).mp (not_not.mp fun hfree' => ?_)⟩
  obtain ⟨S, hS, hSω⟩ := exists_of_isContained _ false
    ((not_cliqueFree_iff_top_isContained a).mp hfree')
  refine hω (Set.mem_iUnion₂.mpr ⟨S, hS, Set.mem_iUnion₂.mpr
    ⟨{T ∈ F | ¬ Disjoint (pairsIn T) (pairsIn S)}, ?_, fun e he => ?_, fun e he => ?_⟩⟩)
  · exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset_filter _ hF),
      hd.subset (coe_subset.mpr (filter_subset _ _))⟩
  · exact hωF e (biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _) he)
  · obtain ⟨heS, heF⟩ := mem_sdiff.mp he
    by_contra hωe
    obtain ⟨T, hT, heT⟩ : ∃ T ∈ F, e ∈ pairsIn T := by simpa [hωe] using hSω e heS
    exact heF (mem_biUnion.mpr
      ⟨T, mem_filter.mpr ⟨hT, not_disjoint_iff.mpr ⟨e, heT, heS⟩⟩, heT⟩)

/- Given few small subsets of `X`, some map from `Fin N` to `X` sends fewer than `n` points into
each of them. -/
private lemma exists_map_card_filter_lt {ι X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    {Q : Finset ι} {P : ι → Finset X} {s n N : ℕ} (hs : ∀ i ∈ Q, #(P i) ≤ s)
    (h : #Q * Real.exp (N * (s / Fintype.card X)) < 2 ^ n) :
    ∃ f : Fin N → X, ∀ i ∈ Q, #{j | f j ∈ P i} < n := by
  by_contra! hbad
  refine h.not_ge (le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < Fintype.card X ^ N))
  calc (Fintype.card X : ℝ) ^ N * 2 ^ n = ∑ _f : Fin N → X, 2 ^ n := by simp
    _ ≤ ∑ f : Fin N → X, ∑ i ∈ Q, ∏ j, (if f j ∈ P i then 2 else 1) := by
        refine sum_le_sum fun f _ => ?_
        obtain ⟨i, hi, hn⟩ := hbad f
        calc (2 : ℝ) ^ n ≤ 2 ^ #{j | f j ∈ P i} := pow_le_pow_right₀ one_le_two hn
          _ = ∏ j, (if f j ∈ P i then 2 else 1) := by simp [prod_ite]
          _ ≤ _ := single_le_sum (f := fun i => ∏ j, if f j ∈ P i then (2 : ℝ) else 1)
            (fun _ _ => prod_nonneg fun _ _ => by positivity) hi
    _ = ∑ i ∈ Q, (Fintype.card X + #(P i) : ℝ) ^ N := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← Fintype.sum_pow fun x => if x ∈ P i then (2 : ℝ) else 1]
        have h₁ (x : X) : (if x ∈ P i then (2 : ℝ) else 1) = 1 + if x ∈ P i then 1 else 0 := by
          split <;> norm_num
        simp [h₁, sum_add_distrib]
    _ ≤ ∑ _i ∈ Q, (Fintype.card X * Real.exp (s / Fintype.card X)) ^ N := by
        gcongr with i hi
        calc (Fintype.card X + #(P i) : ℝ) ≤ Fintype.card X * (s / Fintype.card X + 1) := by
              have := hs i hi
              field_simp
              rw [add_comm]
              gcongr
          _ ≤ _ := by
              gcongr
              exact Real.add_one_le_exp _
    _ = _ := by
        rw [sum_const, nsmul_eq_mul, Real.exp_nat_mul]
        ring

/- Pulling a triangle-free graph back along any map keeps it triangle-free. -/
private lemma cliqueFree_three_comap {α β : Type*} {H : SimpleGraph α} (hH : H.CliqueFree 3)
    (g : β → α) : (H.comap g).CliqueFree 3 := fun _ hT => by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp hT
  exact hH {g x, g y, g z} (is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)

/- Two pullbacks to `Fin N` of one triangle-free graph on `Fin M` have no common independent set of
size `n`, for a suitable pair of maps. -/
private lemma exists_triangleFree_pair_of_indepSetFree {M a n N : ℕ} {H : SimpleGraph (Fin M)}
    (hH : H.CliqueFree 3) (hα : H.IndepSetFree a) (ha₀ : 0 < a) (ha : a ≤ M)
    (h : (M.choose a : ℝ) ^ 2 * Real.exp (N * (a / M) ^ 2) < 2 ^ n) :
    ∃ G₁ G₂ : SimpleGraph (Fin N), G₁.CliqueFree 3 ∧ G₂.CliqueFree 3 ∧
      (G₁ ⊔ G₂).IndepSetFree n := by
  classical
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  obtain ⟨f, hf⟩ := exists_map_card_filter_lt (X := Fin M × Fin M) (N := N) (n := n)
    (Q := powersetCard a univ ×ˢ powersetCard a univ) (P := fun A => A.1 ×ˢ A.2) (s := a ^ 2)
    (fun A hA => by
      obtain ⟨h₁, h₂⟩ := mem_product.mp hA
      rw [card_product, (mem_powersetCard.mp h₁).2, (mem_powersetCard.mp h₂).2, sq])
    (by simpa [← sq, div_pow] using h)
  refine ⟨H.comap fun i => (f i).1, H.comap fun i => (f i).2, cliqueFree_three_comap hH _,
    cliqueFree_three_comap hH _, fun S hS => ?_⟩
  have key (g : Fin N → Fin M) (hg : ∀ i j, H.Adj (g i) (g j) →
      (H.comap (fun i => (f i).1) ⊔ H.comap fun i => (f i).2).Adj i j) :
      ∃ A ∈ powersetCard a univ, S.image g ⊆ A := by
    have hle : #(S.image g) ≤ a := by
      by_contra! hlt
      obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hlt.le
      refine hα T ⟨fun x hx y hy hxy hadj => ?_, hcard⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (hT hx)
      obtain ⟨j, hj, rfl⟩ := mem_image.mp (hT hy)
      exact hS.isIndepSet hi hj (fun h => hxy (h ▸ rfl)) (hg i j hadj)
    obtain ⟨A, hA, hcard⟩ := exists_superset_card_eq hle (by simpa using ha)
    exact ⟨A, by simp [hcard], hA⟩
  obtain ⟨A, hA, hSA⟩ := key (fun i => (f i).1) fun _ _ => Or.inl
  obtain ⟨B, hB, hSB⟩ := key (fun i => (f i).2) fun _ _ => Or.inr
  refine (hf (A, B) (mk_mem_product hA hB)).not_ge (hS.card_eq ▸ card_le_card fun i hi => ?_)
  exact mem_filter.mpr ⟨mem_univ i, mem_product.mpr
    ⟨hSA (mem_image_of_mem _ hi), hSB (mem_image_of_mem _ hi)⟩⟩

/- Edge probability `2 ^ (-k) / 4` on `4 ^ k` vertices, then pullbacks to `8 ^ k` vertices. -/
private lemma exists_triangleFree_pair {k : ℕ} (hk : 8 ≤ k) :
    ∃ G₁ G₂ : SimpleGraph (Fin ((2 ^ k) ^ 3)), G₁.CliqueFree 3 ∧ G₂.CliqueFree 3 ∧
      (G₁ ⊔ G₂).IndepSetFree (2048 * k ^ 2 * 2 ^ k) := by
  have hexp (j : ℕ) : (2 : ℝ) ^ j = Real.exp (j * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  obtain ⟨a, ha⟩ : ∃ a, a = 32 * k * 2 ^ k := ⟨_, rfl⟩
  have haR : (a : ℝ) = 32 * k * 2 ^ k := by rw [ha]; push_cast; rfl
  have ha₀ : 0 < a := by rw [ha]; positivity
  have haM : a ≤ (2 ^ k) ^ 2 := by
    rw [ha, sq]
    exact Nat.mul_le_mul_right _ (Nat.le_induction (by norm_num)
      (fun k _ ih => by rw [pow_succ]; omega) k hk)
  have hka : (0 : ℝ) < k * a := by positivity
  have hchoose : (((2 ^ k) ^ 2).choose a : ℝ) ≤ 2 ^ (k * 2 * a) := by
    rw [pow_mul, pow_mul]
    exact_mod_cast Nat.choose_le_pow _ _
  obtain ⟨H, hH, hα⟩ : ∃ H : SimpleGraph (Fin ((2 ^ k) ^ 2)), H.CliqueFree 3 ∧
      H.IndepSetFree a := by
    refine exists_triangleFree_indepSetFree (p := 1 / (4 * 2 ^ k)) (by positivity) ?_ ?_ ?_
    · have h : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
      exact one_div_le_one_div_of_le two_pos (by linarith)
    · refine le_of_eq ?_
      push_cast
      field_simp
      norm_num
    · have hp : 1 / (4 * 2 ^ k) * (a.choose 2 : ℝ) / 2 = 2 * k * (a - 1) := by
        rw [Nat.cast_choose_two, haR]
        field_simp
        ring
      calc _ ≤ 2 ^ (k * 2 * a) * Real.exp (-(2 * k * (a - 1))) := by rw [hp]; gcongr
        _ < 1 := by
            rw [hexp, ← Real.exp_add, Real.exp_lt_one_iff]
            push_cast
            have h : (4 : ℝ) * k ≤ k * a := by
              rw [mul_comm]
              gcongr
              exact_mod_cast (by nlinarith [ha, Nat.one_le_two_pow (n := k)] : 4 ≤ a)
            nlinarith [mul_lt_mul_of_pos_left Real.log_two_lt_d9 hka]
  refine exists_triangleFree_pair_of_indepSetFree hH hα ha₀ haM ?_
  have hN : (((2 ^ k) ^ 3 : ℕ) : ℝ) * (a / ((2 ^ k) ^ 2 : ℕ)) ^ 2 = 32 * (k * a) := by
    push_cast
    rw [haR]
    field_simp
  calc _ ≤ (2 ^ (k * 2 * a)) ^ 2 * Real.exp (32 * (k * a)) := by rw [hN]; gcongr
    _ < 2 ^ (64 * (k * a)) := by
        rw [← pow_mul, hexp, hexp, ← Real.exp_add]
        gcongr
        push_cast
        nlinarith [mul_lt_mul_of_pos_left Real.log_two_gt_d9 hka]
    _ = _ := by rw [ha]; ring

/- Two triangle-free graphs on `N` vertices whose union has no independent set of size `n` give a
`3`-colouring of the edges of `K_N` that shows `N < R(3, 3, n)`. -/
private lemma lt_ramseyThreeThree {N n : ℕ} {G₁ G₂ : SimpleGraph (Fin N)}
    (h₁ : G₁.CliqueFree 3) (h₂ : G₂.CliqueFree 3) (h : (G₁ ⊔ G₂).IndepSetFree n) :
    N < ramseyThreeThree n := by
  classical
  have hne : {m | ∀ c : Sym2 (Fin m) → Fin 3, HasMonoTriangle c 0 ∨ HasMonoTriangle c 1 ∨
      HasMonoClique c 2 n}.Nonempty := by
    obtain ⟨m, hm⟩ := MathlibExt.Combinatorics.Ramsey.ramsey_two_uniform (r := 3)
      (k := max 3 n) (by decide)
    refine ⟨m, fun c => ?_⟩
    have hinj : Function.Injective (Sym2.toFinset : Sym2 (Fin m) → Finset (Fin m)) :=
      fun e e' h => Sym2.ext fun x => by rw [← Sym2.mem_toFinset, h, Sym2.mem_toFinset]
    obtain ⟨S, hS, i, hmono⟩ := hm (Function.extend Sym2.toFinset c fun _ => 0)
    have hc (x : Fin m) (hx : x ∈ S) (y : Fin m) (hy : y ∈ S) (hxy : x ≠ y) : c s(x, y) = i := by
      rw [← hmono {x, y} (mem_powersetCard.mpr ⟨by simp [insert_subset_iff, hx, hy],
        card_pair hxy⟩), ← Sym2.toFinset_mk_eq, hinj.extend_apply]
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp (by omega : 2 < #S)
    have ht : HasMonoTriangle c i :=
      ⟨x, y, z, hxy, hyz, hxz, hc x hx y hy hxy, hc y hy z hz hyz, hc x hx z hz hxz⟩
    obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (by omega : n ≤ #S)
    have hk : HasMonoClique c i n := ⟨T, hcard, fun x hx y hy => hc x (hT hx) y (hT hy)⟩
    fin_cases i
    exacts [Or.inl ht, Or.inr (Or.inl ht), Or.inr (Or.inr hk)]
  by_contra! hle
  obtain ⟨m, hm, hmem⟩ : ∃ m ≤ N, ∀ c : Sym2 (Fin m) → Fin 3, HasMonoTriangle c 0 ∨
      HasMonoTriangle c 1 ∨ HasMonoClique c 2 n := ⟨_, hle, Nat.sInf_mem hne⟩
  let e := Fin.castLEEmb hm
  let c (z : Sym2 (Fin m)) : Fin 3 :=
    if z.map e ∈ G₁.edgeSet then 0 else if z.map e ∈ G₂.edgeSet then 1 else 2
  have hc (x y : Fin m) : (c s(x, y) = 0 → G₁.Adj (e x) (e y)) ∧
      (c s(x, y) = 1 → G₂.Adj (e x) (e y)) ∧ (c s(x, y) = 2 → ¬ (G₁ ⊔ G₂).Adj (e x) (e y)) := by
    simp only [c, Sym2.map_mk, mem_edgeSet, sup_adj]
    split_ifs <;> simp_all
  rcases hmem c with ⟨x, y, z, -, -, -, hxy, hyz, hxz⟩ | ⟨x, y, z, -, -, -, hxy, hyz, hxz⟩ |
    ⟨S, hS, hSc⟩
  · exact h₁ {e x, e y, e z} (is3Clique_triple_iff.mpr
      ⟨(hc x y).1 hxy, (hc x z).1 hxz, (hc y z).1 hyz⟩)
  · exact h₂ {e x, e y, e z} (is3Clique_triple_iff.mpr
      ⟨(hc x y).2.1 hxy, (hc x z).2.1 hxz, (hc y z).2.1 hyz⟩)
  · refine h (S.map e) ⟨?_, by rw [card_map, hS]⟩
    rw [coe_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact (hc x y).2.2 (hSc x hx y hy fun h => hxy (h ▸ rfl))

/-- **A lower bound for `R(3, 3, n)`, cubic up to logarithms.** There is a constant `c > 0` such
that `R(3, 3, n) ≥ c n³ / (log n)⁶` for all sufficiently large `n`, where `log` is the natural
logarithm. The exponent `6` is not claimed to be optimal.

Source: derived here. -/
public theorem exists_mul_le_ramseyThreeThree :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * ((n : ℝ) ^ 3 / Real.log n ^ 6) ≤ ramseyThreeThree n := by
  let f (k : ℕ) : ℕ := 2048 * k ^ 2 * 2 ^ k
  have hf : Monotone f := fun i j hij => by dsimp only [f]; gcongr
  refine ⟨1 / (2048 ^ 3 * 512), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (f 8)] with n hn
  obtain ⟨k, hkn, hnk⟩ : ∃ k, f k ≤ n ∧ n < f (k + 1) := by
    have hex : ∃ j, n < f j := ⟨n + 1, (Nat.lt_two_pow_self.trans
      (Nat.pow_lt_pow_right one_lt_two n.lt_succ_self)).trans_le
      (Nat.le_mul_of_pos_left _ (by positivity))⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero
      (fun h => by simpa [h, f] using Nat.find_spec hex : Nat.find hex ≠ 0)
    exact ⟨k, not_lt.mp (Nat.find_min hex (by omega)), hk ▸ Nat.find_spec hex⟩
  have hk : 8 ≤ k := by
    by_contra! hk
    exact (hnk.trans_le (hf (by omega : k + 1 ≤ 8))).not_ge hn
  obtain ⟨G₁, G₂, h₁, h₂, h⟩ := exists_triangleFree_pair hk
  have hlow : (2 ^ k) ^ 3 < ramseyThreeThree n := lt_ramseyThreeThree h₁ h₂
    ((cliqueFree_compl _).mp (((cliqueFree_compl _).mpr h).mono hkn))
  have hlog : ((k : ℝ) + 1) / 2 ≤ Real.log n := by
    have hpow : 2 ^ (k + 1) ≤ f k := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by nlinarith)
    have hle := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).mpr (hpow.trans hkn))
    push_cast at hle
    rw [Real.log_pow] at hle
    push_cast at hle
    nlinarith [Real.log_two_gt_d9]
  calc _ ≤ 1 / (2048 ^ 3 * 512) *
        ((2048 * (k + 1) ^ 2 * 2 ^ (k + 1)) ^ 3 / (((k : ℝ) + 1) / 2) ^ 6) := by
        gcongr
        exact_mod_cast hnk.le
    _ = ((2 : ℝ) ^ k) ^ 3 := by
        field_simp
        ring
    _ ≤ _ := by exact_mod_cast hlow.le

/--
Resolved true: Alon and Rödl proved `R(3, 3, n) = Θ(n³ (log n)^{O(1)})` (their abstract: `r(K₃, K₃,
K_m) = Θ(m³ poly log m)`), while Shearer proved `R(3, n) ≪ n² / log n`, so the ratio tends to
infinity; erdosproblems.com/553 lists the problem as proved. Source: T. F. Bloom, Erdős Problems,
Problem #553, https://www.erdosproblems.com/553 (status PROVED); resolution: N. Alon and V. Rödl,
Sharp bounds for some multicolor Ramsey numbers, Combinatorica (2005), 125-141, abstract: r(K₃, K₃,
K_m) = Θ(m³ poly log m), solving in a strong form the conjecture of Erdős and Sós; with Shearer's
R(3, n) ≪ n² / log n the ratio tends to infinity (erdosproblems.com/553),
https://www.erdosproblems.com/553.
-/
public theorem ramseyThreeThreeRatioTendsToInfinity_holds :
    ramseyThreeThreeRatioTendsToInfinity := by
  obtain ⟨c, hc, hlow⟩ := exists_mul_le_ramseyThreeThree
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hlow, eventually_ge_atTop 3,
    MathlibExt.Combinatorics.RamseyThreeTWanted.graphRamsey_three_upper 1 one_pos,
    (Real.isLittleO_pow_log_id_atTop (n := 5)).natCast_atTop.bound
      (by positivity : 0 < c / (2 * |b| + 1))] with n hlow hn hup hlog
  have hpos : 0 < graphRamsey 3 n := by
    rw [Nat.pos_iff_ne_zero, graphRamsey, Ne, Nat.sInf_eq_zero, not_or]
    refine ⟨fun h => ?_, Set.Nonempty.ne_empty (exists_classicalRamsey 3 n)⟩
    rcases h ⊥ with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    exacts [(f 0).elim0, (f ⟨0, by omega⟩).elim0]
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog' : 2 * |b| * Real.log n ^ 5 ≤ c * n := by
    have h : Real.log n ^ 5 ≤ c / (2 * |b| + 1) * n := by simpa [abs_of_pos hL] using hlog
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
    nlinarith [pow_pos hL 5]
  rw [le_div_iff₀ (by exact_mod_cast hpos)]
  calc b * graphRamsey 3 n ≤ |b| * ((1 + 1) * (n ^ 2 / Real.log n)) := by
        gcongr
        exact le_abs_self b
    _ = 2 * |b| * Real.log n ^ 5 * (n ^ 2 / Real.log n ^ 6) := by
        field_simp
        ring
    _ ≤ c * n * (n ^ 2 / Real.log n ^ 6) := by gcongr
    _ = c * (n ^ 3 / Real.log n ^ 6) := by ring
    _ ≤ _ := hlow

end MathlibExt.GraphTheory.MulticolourRamseyRatioErdosProblem553Wanted
