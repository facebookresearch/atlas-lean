/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProductBondPercolation
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import MathlibExt.GroupTheory.GroupGrowthGenerators
import MathlibExt.Probability.PercolationPhaseTransitionCayleyAMR11Problem0026.Enclosure
import Mathlib

/-!
# Percolation along two commuting directions

For each lattice bond, test all pairs of sites in the intersection of two word balls around
its endpoints' images. If every test succeeds, a short word connects the images by an open path.
Each pair occurs in boundedly many tests, so a closed circuit of length `n` needs at least a
fixed fraction of `n` distinct closed pairs.
-/

open Function MeasureTheory SimpleGraph StatMech StatMech.Lattice StatMech.Percolation
open MathlibExt.Probability.ProductBondPercolation
open scoped NNReal ENNReal

namespace MathlibExt.Probability.CayleyPhaseTransition

variable {G ι : Type} [Group G] (P : Group.Generators G ι)

open Finset

private noncomputable def distWord (x y : G) := P.wordLength (x⁻¹ * y)

private lemma swap (x y : G) : distWord P x y = distWord P y x := by
  unfold distWord
  rw [← P.wordLength_inv (x⁻¹ * y), mul_inv_rev, inv_inv]

private lemma triangle (x y z : G) : distWord P x z ≤ distWord P x y + distWord P y z := by
  simpa [distWord, mul_assoc] using P.wordLength_mul_le (x⁻¹ * y) (y⁻¹ * z)

private lemma follow (x y : G) (ω : Sym2 G → Bool) (M : ℕ) (h : distWord P x y ≤ M)
    (ht : ∀ a b, distWord P x a ≤ 2 * M → distWord P y a ≤ 2 * M →
      distWord P x b ≤ 2 * M → distWord P y b ≤ 2 * M → ω s(a, b) = true) :
    (ProductBondPercolation.openSubgraph (mulCayley (Set.range P.val)) ω).Reachable x y := by
  suffices aux : ∀ (l : List (ι × Bool)) (u : G), distWord P x u + l.length ≤ M →
      (ProductBondPercolation.openSubgraph (mulCayley (Set.range P.val)) ω).Reachable
        u (u * P.wordProd l) by
    obtain ⟨l, hl, hw⟩ := (P.wordLength_le_iff _).mp h
    simpa [hw] using aux l x (by simpa [distWord] using hl)
  intro l
  induction l with
  | nil => intro u _; rw [P.wordProd_nil, mul_one]
  | cons a l ih =>
    intro u hu
    obtain ⟨i, b⟩ := a
    let d := cond b (P.val i) (P.val i)⁻¹
    have hd : distWord P u (u*d) ≤ 1 := by
      simp only [distWord, inv_mul_cancel_left]
      exact (P.wordLength_le_iff _).mpr
        ⟨[(i, b)], le_rfl, by simp [d, P.wordProd_cons, P.wordProd_nil]⟩
    rw [List.length_cons] at hu
    have hv := triangle P x u (u*d)
    rw [P.wordProd_cons, ← mul_assoc]
    refine Reachable.trans ?_ (ih (u*d) (by omega))
    by_cases he : u = u*d
    · rw [← he]
    have hadj : (mulCayley (Set.range P.val)).Adj u (u*d) := by
      refine (mulCayley_adj' _ _ _).mpr ⟨he, _, ⟨i, rfl⟩, ?_⟩
      cases b <;> simp [d]
    have h' : distWord P y x ≤ M := by rw [swap]; exact h
    have hy := triangle P y x u
    have hy' := triangle P y x (u*d)
    apply Adj.reachable
    exact ⟨(fromEdgeSet_adj _).mpr ⟨ht _ _ (by omega) (by omega) (by omega) (by omega), he⟩, hadj⟩

variable [Finite ι]

private theorem paths (φ : Multiplicative (ℤ × ℤ) →* G) (hi : Injective φ) :
    ∃ (v : Site 2 → G) (w : Sym2 (Site 2) → Finset (Sym2 G)) (L : ℕ), Injective v ∧
      (∀ a b, (hypercubicLattice 2).Adj a b → (w s(a, b)).card ≤ L ∧
        ∀ ω : Sym2 G → Bool, (∀ e ∈ w s(a, b), ω e = true) →
          (ProductBondPercolation.openSubgraph (mulCayley (Set.range P.val)) ω).Reachable
            (v a) (v b)) ∧
      ∀ e : Sym2 G, {a | e ∈ w a}.Finite ∧ {a | e ∈ w a}.ncard ≤ L := by
  classical
  let v (a : Site 2) := φ (Multiplicative.ofAdd (a 0, a 1))
  have hv : Injective v := by
    intro a b h
    have he : (a 0, a 1) = (b 0, b 1) := congrArg Multiplicative.toAdd (hi h)
    funext k
    fin_cases k
    · exact (Prod.mk.inj he).1
    · exact (Prod.mk.inj he).2
  let U : Finset (ℤ × ℤ) := {(1,0), (-1,0), (0,1), (0,-1)}
  let M := U.sup fun a => P.wordLength (φ (Multiplicative.ofAdd a))
  have hm (a b : Site 2) (ha : (hypercubicLattice 2).Adj a b) : distWord P (v a) (v b) ≤ M := by
    have he : (b 0 - a 0, b 1 - a 1) ∈ U := by
      rw [hypercubicLattice_adj, Fin.sum_univ_two] at ha
      simp only [U, mem_insert, mem_singleton, Prod.mk.injEq]
      omega
    have hp : (v a)⁻¹ * v b = φ (Multiplicative.ofAdd (b 0 - a 0, b 1 - a 1)) := by
      unfold v
      rw [← map_inv, ← map_mul]
      congr 1
      apply Multiplicative.toAdd.injective
      ext <;> simp <;> abel
    rw [distWord, hp]
    exact le_sup (f := fun a => P.wordLength (φ (Multiplicative.ofAdd a))) he
  let B := (show {g | P.wordLength g ≤ 2 * M}.Finite from
    Set.finite_coe_iff.mp (P.finite_wordLength_le _)).toFinset
  let N (x : G) := B.image (x * ·)
  have hn (x y : G) : y ∈ N x ↔ distWord P x y ≤ 2 * M := by
    simp only [N, B, mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, distWord]
    exact ⟨fun ⟨g,hg,he⟩ => by rwa [← he, inv_mul_cancel_left],
      fun h => ⟨_, h, mul_inv_cancel_left _ _⟩⟩
  let W : Sym2 (Site 2) → Finset G := Sym2.lift ⟨fun a b => N (v a) ∩ N (v b),
    fun _ _ => Finset.inter_comm _ _⟩
  let w (a : Sym2 (Site 2)) := ((W a) ×ˢ (W a)).image (fun p => s(p.1,p.2))
  refine ⟨v, w, B.card * B.card, hv, fun a b hab => ⟨?_, ?_⟩, ?_⟩
  · have hw : (W s(a, b)).card ≤ B.card :=
      (card_le_card (inter_subset_left (s₁ := N (v a)) (s₂ := N (v b)))).trans card_image_le
    exact card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul hw hw)
  · intro ω hω
    apply follow P _ _ ω M (hm a b hab)
    intro x y hx hx' hy hy'
    refine hω _ (mem_image.mpr ⟨(x,y), mem_product.mpr ⟨?_, ?_⟩, rfl⟩)
    · exact mem_inter.mpr ⟨(hn _ _).mpr hx, (hn _ _).mpr hx'⟩
    · exact mem_inter.mpr ⟨(hn _ _).mpr hy, (hn _ _).mpr hy'⟩
  rintro ⟨x,y⟩
  let T := (N x).preimage v hv.injOn
  have ht : T.card ≤ B.card := (card_le_card_of_injOn (t := N x) v
    (fun a ha => (mem_preimage.mp ha)) hv.injOn).trans card_image_le
  let R := (T ×ˢ T).image (fun p => s(p.1,p.2))
  have hsub : {a | s(x,y) ∈ w a} ⊆ (R : Set (Sym2 (Site 2))) := by
    rintro ⟨a,b⟩ he
    obtain ⟨⟨c,d⟩, hm', he'⟩ := mem_image.mp he
    obtain ⟨hc, hd⟩ := mem_product.mp hm'
    have hx : x ∈ N (v a) ∩ N (v b) := by
      rcases Sym2.eq_iff.mp he' with h | h
      · exact h.1 ▸ hc
      · exact h.2 ▸ hd
    have hh (u : Site 2) (hu : x ∈ N (v u)) : u ∈ T := by
      unfold T
      rw [mem_preimage, hn, swap]; exact (hn _ _).mp hu
    exact mem_image.mpr ⟨(a,b), mem_product.mpr
      ⟨hh a (mem_inter.mp hx).1, hh b (mem_inter.mp hx).2⟩, rfl⟩
  refine ⟨R.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub R.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul ht ht)

omit [Group G] in
private theorem closedFamily (L : ℕ) (w : Sym2 (Site 2) → Finset (Sym2 G))
    (hover : ∀ e : Sym2 G, {a | e ∈ w a}.Finite ∧ {a | e ∈ w a}.ncard ≤ L)
    (F : Finset (Sym2 (Site 2))) (hlen : ∀ a ∈ F, (w a).card ≤ L)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hdef : 1 - p = q ^ (L + 1)) :
    gbernoulliLaw p h0 h1 {ω : Sym2 G → Bool | ∀ a ∈ F, (w a).toList.all ω = false} ≤
      ENNReal.ofReal (((2 : ℝ) ^ L * q) ^ F.card) := by
  classical
  let E := F.biUnion w
  let T := E.powerset.filter fun B => F.card ≤ (L + 1) * B.card
  let U := fun B : Finset (Sym2 G) => (B : Set (Sym2 G)).pi (fun _ => ({false} : Set Bool))
  let μ := gbernoulliLaw (V := G) p h0 h1
  have hsub : {ω : Sym2 G → Bool | ∀ a ∈ F, (w a).toList.all ω = false} ⊆ ⋃ B ∈ T, U B := by
    intro ω hω
    let B := E.filter fun e => ω e = false
    have hh (a) (ha : a ∈ F) : ∃ e ∈ B, e ∈ w a := by
      obtain ⟨e, he, hfalse⟩ := List.all_eq_false.mp (hω a ha)
      have he' := mem_toList.mp he
      exact ⟨e, mem_filter.mpr ⟨mem_biUnion.mpr ⟨a, ha, he'⟩, by simpa using hfalse⟩, he'⟩
    have hc : F.card ≤ (L + 1) * B.card := by
      let V (e : Sym2 G) := F.filter fun a => e ∈ w a
      have hV (e) : (V e).card ≤ L + 1 := by
        rw [← Set.ncard_coe_finset]
        exact (Set.ncard_le_ncard (fun a ha => (mem_filter.mp ha).2)
          (hover e).1).trans ((hover e).2.trans (Nat.le_succ _))
      calc
        F.card ≤ (B.biUnion V).card := by
          apply card_le_card
          intro a ha
          obtain ⟨e,he,hw⟩ := hh a ha
          exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨ha,hw⟩⟩
        _ ≤ ∑ e ∈ B, (V e).card := card_biUnion_le
        _ ≤ ∑ _e ∈ B, (L + 1) := sum_le_sum fun e _ => hV e
        _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
    exact Set.mem_iUnion₂.mpr ⟨B, mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), hc⟩,
      fun _ he => (mem_filter.mp he).2⟩
  have hb (B) (hB : B ∈ T) : μ (U B) ≤ ENNReal.ofReal (q ^ F.card) := by
    unfold μ U gbernoulliLaw
    rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton false)]
    have hw : ∀ _e ∈ B, ProbabilityTheory.bernoulliMeasure true false ⟨p, h0, h1⟩ {false} =
        ENNReal.ofReal (1-p) := by
      intro e he
      rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
        (measurableSet_singleton false) (by simp) rfl, ← ENNReal.ofReal_coe_nnreal]
      rfl
    rw [prod_congr rfl hw, prod_const, ← ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - p),
      hdef, ← pow_mul]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hq.le hq' (mem_filter.mp hB).2)
  have he : E.card ≤ L * F.card := by
    calc
      _ ≤ ∑ a ∈ F, (w a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ F, L := sum_le_sum hlen
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  have ht : T.card ≤ (2 ^ L) ^ F.card := by
    rw [← pow_mul]
    exact (card_le_card (filter_subset _ _)).trans (by rw [card_powerset]; gcongr)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le T U).trans
    ((sum_le_sum hb).trans ?_))
  rw [sum_const, nsmul_eq_mul, mul_pow, ENNReal.ofReal_mul (by positivity)]
  gcongr
  convert ENNReal.ofReal_le_ofReal (show (T.card : ℝ) ≤ (2 ^ L) ^ F.card from by exact_mod_cast ht)
  rw [ENNReal.ofReal_natCast]

omit [Group G] in
private theorem closedTests (L : ℕ) (w : Sym2 (Site 2) → Finset (Sym2 G))
    (hlen : ∀ a b, (hypercubicLattice 2).Adj a b → (w s(a, b)).card ≤ L)
    (hover : ∀ e : Sym2 G, {a | e ∈ w a}.Finite ∧ {a | e ∈ w a}.ncard ≤ L) :
    ∃ (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1), p < 1 ∧
      0 < gbernoulliLaw p h0 h1 {ω : Sym2 G → Bool |
        (StatMech.Lattice.cluster 2 (fun a => (w a).toList.all ω) (origin 2)).Infinite} := by
  classical
  let q := (1 / 32 : ℝ) / 2 ^ L
  let p := 1 - q ^ (L + 1)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1 := by
    unfold q
    rw [div_le_iff₀ (by positivity), one_mul]
    exact (by norm_num : (1:ℝ)/32 ≤ 1).trans (one_le_pow₀ (by norm_num))
  have h0 : 0 ≤ p := sub_nonneg.mpr (pow_le_one₀ hq.le hq')
  have h1 : p < 1 := sub_lt_self _ (by positivity)
  refine ⟨p, h0, h1.le, h1, ?_⟩
  let μ := gbernoulliLaw (V := G) p h0 h1.le
  have : IsProbabilityMeasure μ := by unfold μ gbernoulliLaw; infer_instance
  let lift := fun (ω : Sym2 G → Bool) (a : Sym2 (Site 2)) => (w a).toList.all ω
  let A := lift ⁻¹' percolationEvent 2
  let test := fun σ : (Σ u : Site 2, (hypercubicLattice 2).Walk u u) =>
    lift ⁻¹' closedCircuitEvent σ.2
  have hb (n) (σ) (hσ : σ ∈ cyclesAtLen n) :
      μ (test σ) ≤ ENNReal.ofReal ((1 / 32 : ℝ) ^ n) := by
    rw [cyclesAtLen, mem_sigma, mem_filter, SimpleGraph.mem_finsetWalkLength_iff] at hσ
    obtain ⟨_, hlen', hcy⟩ := hσ
    have hs : ∀ a ∈ primalEdgeFinset σ.2, (w a).card ≤ L := by
      intro a ha
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      obtain ⟨x, y, he, hadj⟩ := sharedPrimalEdge_isLatticeEdge d.adj
      rw [he]; exact hlen x y hadj
    have hb := closedFamily L w hover _ hs q hq hq' p h0 h1.le (by unfold p; ring)
    rw [primalEdgeFinset_card_cycle _ hcy, hlen', show 2 ^ L * q = (1 / 32 : ℝ) by
      unfold q; field_simp] at hb
    apply le_trans _ hb
    refine measure_mono fun ω hω a ha => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact hω d hd
  have hc : μ Aᶜ < 1 := by
    have hsub : Aᶜ ⊆ ⋃ n, ⋃ σ ∈ cyclesAtLen n, test σ := by
      intro ω hω
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (percolationEventCompl_subset squareEnclosure
        (show lift ω ∈ (percolationEvent 2)ᶜ from hω))
      obtain ⟨σ, hσ, ha⟩ := Set.mem_iUnion₂.mp hn
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨σ, hσ, ha⟩⟩
    have hr : ‖pcRatio (31 / 32)‖ < 1 := by norm_num [pcRatio, Real.norm_eq_abs]
    refine lt_of_le_of_lt ((measure_mono hsub).trans (measure_iUnion_le _)) ?_
    refine lt_of_le_of_lt (b := ∑' n, ENNReal.ofReal (pcSummandTwo (31 / 32) n))
      (tsum_le_tsum fun n => ?_) ?_
    · apply (measure_biUnion_finset_le _ _).trans
      refine (sum_le_sum (hb n)).trans ?_
      rw [sum_const, nsmul_eq_mul, pcSummandTwo, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast, show (1:ℝ) - 31 / 32 = 1 / 32 by norm_num]
      gcongr
      exact cyclesAtLen_card n
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pcSummandTwo_nonneg (by norm_num) n)
        (summable_pcSummandTwo _ hr), tsum_pcSummandTwo, pcUpperBound_eq_closedForm _ hr,
        ENNReal.ofReal_lt_one]
      norm_num [pcRatio]
  change 0 < μ A
  by_contra! h
  have h' := measure_union_le (μ := μ) A Aᶜ
  rw [Set.union_compl_self, measure_univ, nonpos_iff_eq_zero.mp h, zero_add] at h'
  exact hc.not_ge h'

public theorem thresholdOfSquare [Countable G] (φ : Multiplicative (ℤ × ℤ) →* G)
    (hi : Injective φ) : criticalProb (mulCayley (Set.range P.val)) < 1 := by
  obtain ⟨v, w, L, hv, hp, how⟩ := paths P φ hi
  obtain ⟨p, h0, h1, hlt, hpos⟩ := closedTests L w (fun a b hab => (hp a b hab).1) how
  let g := mulCayley (Set.range P.val)
  have hm (ω : Sym2 G → Bool) (x y : Site 2)
      (hr : (StatMech.Lattice.openSubgraph 2 (fun a => (w a).toList.all ω)).Reachable x y) :
      (ProductBondPercolation.openSubgraph g ω).Reachable (v x) (v y) := by
    obtain ⟨q⟩ := hr
    induction q with
    | nil => exact .refl _
    | @cons x y z hxy q ih =>
      obtain ⟨ha, hb⟩ := (StatMech.Lattice.openSubgraph_adj _ _ _).mp hxy
      exact ((hp x y ha).2 ω (fun e he => List.all_eq_true.mp hb e
        (Finset.mem_toList.mpr he))).trans ih
  have hs : 0 < gbernoulliLaw p h0 h1 {ω | ∃ x, (gcluster g ω x).Infinite} := by
    refine hpos.trans_le (measure_mono fun ω hω => ⟨v (origin 2), ?_⟩)
    apply (Set.Infinite.image hv.injOn hω).mono
    rintro _ ⟨y, hy, rfl⟩
    exact hm ω _ _ hy
  unfold criticalProb
  refine lt_of_le_of_lt (csInf_le ?_ (Set.mem_insert_of_mem 1 ⟨h0, h1, hs⟩)) hlt
  refine ⟨0, ?_⟩
  rintro x (rfl | ⟨hx, -⟩)
  · exact zero_le_one
  · exact hx

end MathlibExt.Probability.CayleyPhaseTransition
