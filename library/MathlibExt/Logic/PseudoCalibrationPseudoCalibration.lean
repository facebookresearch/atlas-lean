/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Logic.PseudoCalibration

/-!
# Pseudo-calibration for planted clique

The graph and Boolean-cube encodings identify the uniform graph average with cube averaging.
Public Fourier inversion recovers the reconstructed coefficients. The conditional graph law
and the independent-inclusion weights yield the planted mixed moments. Finite-sum linearity
then gives exact fooling for degree-bounded tests satisfying the vertex cutoff.

## Main results

* `MathlibExt.Logic.PseudoCalibrationWanted.pseudoCalibration`: the retained Fourier
  coefficients, planted mixed moments, null averages, and exact fooling statement.

Source: B. Barak, S. B. Hopkins, J. A. Kelner, P. K. Kothari, A. Moitra and A. Potechin,
*A nearly tight sum-of-squares lower bound for the planted clique problem*, SIAM Journal on
Computing 48(2), 2019, 687–735, https://doi.org/10.1137/17M1138236; arXiv:1604.03084v2, §2.1,
Definition 5.1, Lemmas 5.2–5.3 and Appendix A.1.
-/

@[expose] public section

namespace MathlibExt.Logic.PseudoCalibrationWanted

open scoped BigOperators
open MathlibExt.Logic.PseudoCalibration

private theorem graphCube_graphOfCube (n : ℕ) (b : BooleanCube.BoolCube (edgeCount n)) :
    graphCube n (graphOfCube n b) = b := by
  classical
  funext i
  have hi : (∃ j, (edgeAt n j).val = (edgeAt n i).val ∧ b j = true) ↔ b i = true := by
    constructor
    · rintro ⟨j, hj, hb⟩
      have hji : j = i := (edgeAt n).injective (Subtype.ext hj)
      simpa [hji] using hb
    · intro hb
      exact ⟨i, rfl, hb⟩
  simp only [graphCube, graphOfCube, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
    Set.mem_ofPred_eq, Sym2.mem_diagSet, (edgeAt n i).property, not_false_eq_true,
    and_true, hi]
  cases b i <;> rfl

private theorem graphOfCube_graphCube (n : ℕ) (G : SimpleGraph (Fin n)) :
    graphOfCube n (graphCube n G) = G := by
  classical
  unfold graphOfCube
  have hset : {e | ∃ i, (edgeAt n i).val = e ∧ graphCube n G i = true} = G.edgeSet := by
    ext e
    constructor
    · rintro ⟨i, rfl, hi⟩
      simpa [graphCube] using hi
    · intro he
      let e' : Edge n := ⟨e, G.not_isDiag_of_mem_edgeSet he⟩
      refine ⟨(edgeAt n).symm e', ?_, ?_⟩
      · exact congrArg Subtype.val ((edgeAt n).apply_symm_apply e')
      · simp [graphCube, (edgeAt n).apply_symm_apply e', e', he]
  rw [hset, SimpleGraph.fromEdgeSet_edgeSet]

private theorem character_graphOfCube (n : ℕ) (T : Finset (Fin (edgeCount n)))
    (b : BooleanCube.BoolCube (edgeCount n)) :
    character n T (graphOfCube n b) = BooleanCube.cubeChi (edgeCount n) T b := by
  rw [character, graphCube_graphOfCube]

private theorem edgeCount_eq (n : ℕ) : edgeCount n = n.choose 2 := by
  simpa [edgeCount, Edge] using (Sym2.card_subtype_not_diag (α := Fin n))

private theorem nullMean_eq_cubeMean (n : ℕ) (f : SimpleGraph (Fin n) → ℝ) :
    nullMean n f = (∑ b : BooleanCube.BoolCube (edgeCount n), f (graphOfCube n b)) /
      (Fintype.card (BooleanCube.BoolCube (edgeCount n)) : ℝ) := by
  classical
  let e : BooleanCube.BoolCube (edgeCount n) ≃ SimpleGraph (Fin n) :=
    ⟨graphOfCube n, graphCube n, graphCube_graphOfCube n, graphOfCube_graphCube n⟩
  have hmass : ∀ G : SimpleGraph (Fin n),
      ((SimpleGraph.plantedCliqueModel n).nullLaw G).toReal =
        (1 / 2 : ℝ) ^ edgeCount n := by
    intro G
    rw [SimpleGraph.plantedCliqueModel_nullLaw_apply, ← edgeCount_eq,
      ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  simp_rw [nullMean, hmass]
  rw [← Finset.mul_sum, ← e.sum_comp f, BooleanCube.card_boolCube]
  simp [e, div_eq_mul_inv, Nat.cast_pow, mul_comm]

private theorem map_mean {α β : Type*} [Fintype α] [Fintype β] (p : PMF α)
    (g : α → β) (f : β → ℝ) :
    (∑ b, (p.map g b).toReal * f b) = ∑ a, (p a).toReal * f (g a) := by
  classical
  have hmass (b : β) : (p.map g b).toReal =
      ∑ a, if b = g a then (p a).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> simp
    · intro a _
      split_ifs
      · exact p.apply_ne_top a
      · exact ENNReal.zero_ne_top
  simp_rw [hmass, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_mul]

private theorem inclusionMoment (n : ℕ) (p : ℝ) (R : Finset (Fin n)) :
    (∑ K : Finset (Fin n), p ^ K.card * (1 - p) ^ (n - K.card) *
      (if R ⊆ K then 1 else 0)) = p ^ R.card := by
  classical
  let E : Finset (Fin n) := Finset.univ \ R
  have hsum : (∑ K ∈ (Finset.univ : Finset (Finset (Fin n))).filter (R ⊆ ·),
      p ^ K.card * (1 - p) ^ (n - K.card)) =
      ∑ U ∈ E.powerset, p ^ (R.card + U.card) * (1 - p) ^ (E.card - U.card) := by
    refine Finset.sum_bij (fun K _ => K \ R) ?_ ?_ ?_ ?_
    · intro K hK
      apply Finset.mem_powerset.mpr
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    · intro K hK L hL h
      have hK' := (Finset.mem_filter.mp hK).2
      have hL' := (Finset.mem_filter.mp hL).2
      rw [← Finset.union_sdiff_of_subset hK', ← Finset.union_sdiff_of_subset hL', h]
    · intro U hU
      have hU' := Finset.mem_powerset.mp hU
      refine ⟨R ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
      ext x
      have hx : x ∈ U → x ∉ R := fun hx => (Finset.mem_sdiff.mp (hU' hx)).2
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    · intro K hK
      have hR := (Finset.mem_filter.mp hK).2
      have hcard : R.card + (K \ R).card = K.card := by
        rw [Finset.card_sdiff_of_subset hR]
        exact Nat.add_sub_of_le (Finset.card_le_card hR)
      have hE : E.card = n - R.card := by
        simp [E, Finset.card_sdiff_of_subset (Finset.subset_univ R)]
      rw [hcard, hE, Nat.sub_sub, hcard]
  calc
    _ = ∑ K ∈ (Finset.univ : Finset (Finset (Fin n))).filter (R ⊆ ·),
        p ^ K.card * (1 - p) ^ (n - K.card) := by
          simp [Finset.sum_filter, mul_ite]
    _ = ∑ U ∈ E.powerset, p ^ (R.card + U.card) * (1 - p) ^ (E.card - U.card) := hsum
    _ = p ^ R.card * ∑ U ∈ E.powerset, p ^ U.card * (1 - p) ^ (E.card - U.card) := by
          simp_rw [pow_add, mul_assoc]
          rw [Finset.mul_sum]
    _ = p ^ R.card := by
          rw [Finset.sum_pow_mul_eq_add_pow]
          simp

private theorem plantedEdge (n : ℕ) (K : Finset (Fin n)) (e : Edge n) :
    e.val ∈ (⊤ : SimpleGraph (K : Set (Fin n))).spanningCoe.edgeSet ↔
      e.val.toFinset ⊆ K := by
  classical
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := he
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.map_adj', SimpleGraph.top_adj,
      Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    constructor
    · rintro ⟨_, u, v, _, rfl, rfl⟩
      exact ⟨u.property, v.property⟩
    · rintro ⟨hx, hy⟩
      exact ⟨hxy, ⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Subtype.val h), rfl, rfl⟩

private theorem graphCube_plant (n : ℕ) (K : Finset (Fin n))
    (b : BooleanCube.BoolCube (edgeCount n)) :
    graphCube n (graphOfCube n b ⊔ (⊤ : SimpleGraph (K : Set (Fin n))).spanningCoe) =
      fun i => if (edgeAt n i).val.toFinset ⊆ K then true else b i := by
  classical
  funext i
  have hbase := congrFun (graphCube_graphOfCube n b) i
  simp only [graphCube] at hbase ⊢
  simp only [SimpleGraph.edgeSet_sup, Set.mem_union, plantedEdge]
  by_cases hi : (edgeAt n i).val.toFinset ⊆ K <;> simp [hi, hbase]

private theorem conditionalMean_eq (n : ℕ) (K : Finset (Fin n))
    (f : SimpleGraph (Fin n) → ℝ) :
    (∑ G, ((SimpleGraph.plantedCliqueModel n).conditionalLaw K G).toReal * f G) =
      nullMean n (fun G => f (G ⊔ (⊤ : SimpleGraph (K : Set (Fin n))).spanningCoe)) := by
  rw [(SimpleGraph.plantedCliqueModel n).conditionalLaw_eq_map]
  exact map_mean _ _ _

private theorem conditionalCharacter (n : ℕ) (K : Finset (Fin n))
    (T : Finset (Fin (edgeCount n))) :
    (∑ G, ((SimpleGraph.plantedCliqueModel n).conditionalLaw K G).toReal * character n T G) =
      if vertices n T ⊆ K then 1 else 0 := by
  classical
  rw [conditionalMean_eq, nullMean_eq_cubeMean]
  simp_rw [character, graphCube_plant]
  have hfac : (∑ b : BooleanCube.BoolCube (edgeCount n),
      BooleanCube.cubeChi (edgeCount n) T
        (fun i => if (edgeAt n i).val.toFinset ⊆ K then true else b i)) =
      ∏ i : Fin (edgeCount n), ∑ b : Bool,
        if i ∈ T then BooleanCube.cubeVal
          (if (edgeAt n i).val.toFinset ⊆ K then true else b) else 1 := by
    have h := Finset.sum_prod_piFinset (R := ℝ) (Finset.univ : Finset Bool)
      (fun i b => if i ∈ T then BooleanCube.cubeVal
        (if (edgeAt n i).val.toFinset ⊆ K then true else b) else 1)
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro b _
    simp [BooleanCube.cubeChi, Finset.prod_ite_mem]
  rw [hfac]
  have hv : vertices n T ⊆ K ↔ ∀ i ∈ T, (edgeAt n i).val.toFinset ⊆ K := by
    simp [vertices]
  have hBool : (Finset.univ : Finset Bool) = {false, true} := by decide
  by_cases hK : vertices n T ⊆ K
  · have hprod : (∏ i : Fin (edgeCount n), ∑ b : Bool,
        if i ∈ T then BooleanCube.cubeVal
          (if (edgeAt n i).val.toFinset ⊆ K then true else b) else 1) =
        2 ^ edgeCount n := by
      calc
        _ = ∏ _i : Fin (edgeCount n), (2 : ℝ) := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases hi : i ∈ T
          · simp [hBool, hi, hv.mp hK i hi]
          · simp [hBool, hi]
        _ = _ := by simp
    rw [hprod, ite_eq_left hK, BooleanCube.card_boolCube]
    simp
  · have hnot : ¬ ∀ i ∈ T, (edgeAt n i).val.toFinset ⊆ K := fun h => hK (hv.mpr h)
    push Not at hnot
    obtain ⟨i, hi, hiK⟩ := hnot
    rw [ite_eq_right hK]
    have hprod : (∏ i : Fin (edgeCount n), ∑ b : Bool,
        if i ∈ T then BooleanCube.cubeVal
          (if (edgeAt n i).val.toFinset ⊆ K then true else b) else 1) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hBool, hi, hiK]
    rw [hprod, zero_div]

private theorem plantedMixedMoment (n : ℕ) (ω : ℝ) (S : Finset (Fin n))
    (T : Finset (Fin (edgeCount n))) :
    plantedMean n ω (fun G K => character n T G * monomialValue n S K) =
      (ω / n) ^ (vertices n T ∪ S).card := by
  classical
  unfold plantedMean
  simp_rw [← mul_assoc, ← Finset.sum_mul, conditionalCharacter, monomialValue]
  convert inclusionMoment n (ω / n) (vertices n T ∪ S) using 1
  apply Finset.sum_congr rfl
  intro K _
  by_cases hT : vertices n T ⊆ K <;> by_cases hS : S ⊆ K <;>
    simp [hT, hS, Finset.union_subset_iff]

private noncomputable def coordinateEquiv (m : ℕ) :
    Fin m ≃ Fin (Finset.univ : Finset (Fin m)).card :=
  (⟨fun i => ⟨i, Finset.mem_univ i⟩, fun i => i.val, fun _ => rfl,
    fun _ => Subtype.ext rfl⟩ : Fin m ≃ ↥(Finset.univ : Finset (Fin m))).trans
      (Finset.equivFin Finset.univ)

private theorem reindex_univ (m : ℕ) (S : Finset (Fin m)) :
    BooleanCube.reindexFinset Finset.univ S (Finset.subset_univ S) =
      ((coordinateEquiv m).finsetCongr S) := by
  classical
  ext i
  simp only [BooleanCube.reindexFinset, Finset.mem_map, Finset.mem_attach, true_and,
    Equiv.finsetCongr_apply, coordinateEquiv]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.val, a.property, ha⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨a, ha⟩, h⟩

private theorem synthesisCoefficient_aux (m : ℕ)
    (c : Finset (Fin (Finset.univ : Finset (Fin m)).card) → ℝ)
    (T : Finset (Fin (Finset.univ : Finset (Fin m)).card)) :
    BooleanCube.boolFourierCoeff (Finset.univ : Finset (Fin m)).card
      (fun b => ∑ U, c U * BooleanCube.cubeChi (Finset.univ : Finset (Fin m)).card U b) T =
        c T := by
  classical
  let E : Finset (Fin m) := Finset.univ
  let e := coordinateEquiv m
  let r := e.finsetCongr
  let c' : Finset (Fin m) → ℝ := fun S => c (r S)
  suffices h : BooleanCube.boolFourierCoeff E.card
      (fun b => ∑ U, c U * BooleanCube.cubeChi E.card U b) (r (r.symm T)) = c (r (r.symm T)) by
    simpa only [Equiv.apply_symm_apply] using h
  have hS (S : Finset (Fin m)) : S ∈ E.powerset := by simp [E]
  have hr (S : Finset (Fin m)) : BooleanCube.reindexFinset E S (Finset.subset_univ S) = r S :=
    reindex_univ m S
  have hfun : (fun b : BooleanCube.BoolCube E.card =>
      ∑ U, c U * BooleanCube.cubeChi E.card U b) =
      fun b => 2 ^ E.card * BooleanCube.fourierCoeff E c' (BooleanCube.decodeBoolCube E b) := by
    funext b
    let V := BooleanCube.decodeBoolCube E b
    have hV : V ∈ E.powerset := ((BooleanCube.powersetEquivBoolCube E).symm b).property
    have hb : BooleanCube.powersetEquivBoolCube E ⟨V, hV⟩ = b :=
      (BooleanCube.powersetEquivBoolCube E).apply_symm_apply b
    rw [← r.sum_comp (fun U => c U * BooleanCube.cubeChi E.card U b)]
    have hpowerset : E.powerset = (Finset.univ : Finset (Finset (Fin m))) := by simp [E]
    unfold BooleanCube.fourierCoeff
    rw [hpowerset, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ E.card ≠ 0)]
    apply Finset.sum_congr rfl
    intro S _
    have hchar := BooleanCube.fourierChar_eq_cubeChi E S V (Finset.subset_univ S) hV
    rw [hr S, hb] at hchar
    change c (r S) * BooleanCube.cubeChi E.card (r S) b =
      c (r S) * BooleanCube.fourierChar V S
    rw [← hchar]
    simp [BooleanCube.fourierChar, Finset.inter_comm]
  rw [hfun, ← hr (r.symm T)]
  rw [← BooleanCube.fourierCoeff_eq_boolFourierCoeff E
    (fun V => 2 ^ E.card * BooleanCube.fourierCoeff E c' V)]
  unfold BooleanCube.fourierCoeff
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ E.card ≠ 0)]
  simpa only [BooleanCube.fourierCoeff, BooleanCube.fourierChar, Finset.inter_comm, c', hr]
    using (BooleanCube.fourier_inversion E c' (r.symm T) (hS _)).symm

private theorem synthesisCoefficient (m : ℕ) (c : Finset (Fin m) → ℝ)
    (T : Finset (Fin m)) :
    BooleanCube.boolFourierCoeff m
      (fun b => ∑ U, c U * BooleanCube.cubeChi m U b) T = c T := by
  have h := synthesisCoefficient_aux m
  have hdim : (Finset.univ : Finset (Fin m)).card = m := by simp
  rw [hdim] at h
  exact h c T

private theorem momentCoefficient (n τ : ℕ) (ω : ℝ) (S : Finset (Fin n))
    (T : Finset (Fin (edgeCount n))) :
    BooleanCube.boolFourierCoeff (edgeCount n)
      (fun b => moment n ω τ S (graphOfCube n b)) T = truncatedCoefficient n ω τ S T := by
  simpa only [moment, character_graphOfCube] using
    synthesisCoefficient (edgeCount n) (truncatedCoefficient n ω τ S) T

private theorem momentNullMean (n τ : ℕ) (ω : ℝ) (S : Finset (Fin n))
    (T : Finset (Fin (edgeCount n))) :
    nullMean n (fun G => moment n ω τ S G * character n T G) =
      truncatedCoefficient n ω τ S T := by
  rw [nullMean_eq_cubeMean]
  simpa only [BooleanCube.boolFourierCoeff, character_graphOfCube] using
    momentCoefficient n τ ω S T

private theorem nullMean_sum {ι : Type*} [Fintype ι] (n : ℕ)
    (f : ι → SimpleGraph (Fin n) → ℝ) :
    nullMean n (fun G => ∑ i, f i G) = ∑ i, nullMean n (f i) := by
  simp_rw [nullMean, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem nullMean_mul (n : ℕ) (a : ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    nullMean n (fun G => a * f G) = a * nullMean n f := by
  simp only [nullMean, Finset.mul_sum, mul_left_comm]

private theorem plantedMean_sum {ι : Type*} [Fintype ι] (n : ℕ) (ω : ℝ)
    (f : ι → SimpleGraph (Fin n) → Finset (Fin n) → ℝ) :
    plantedMean n ω (fun G K => ∑ i, f i G K) = ∑ i, plantedMean n ω (f i) := by
  classical
  have hG (K : Finset (Fin n)) :
      (∑ G, ((SimpleGraph.plantedCliqueModel n).conditionalLaw K G).toReal * ∑ i, f i G K) =
      ∑ i, ∑ G, ((SimpleGraph.plantedCliqueModel n).conditionalLaw K G).toReal * f i G K := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [plantedMean, hG, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem plantedMean_mul (n : ℕ) (ω a : ℝ)
    (f : SimpleGraph (Fin n) → Finset (Fin n) → ℝ) :
    plantedMean n ω (fun G K => a * f G K) = a * plantedMean n ω f := by
  simp only [plantedMean, Finset.mul_sum, mul_left_comm]

/-- Pseudo-calibration for planted clique: for $n > 0$ and $0 \le \omega \le n$, the reconstructed
moments have the normalized Fourier coefficients of the independent-inclusion planted law on
retained terms, and zero coefficients beyond the vertex cutoff. The planted mixed moment is
$(\omega / n)^{|V(T) \cup S|}$. Consequently the null average of the linear pseudo-expectation
fools every test whose nonzero Fourier terms satisfy $|S| \le d$ and $|V(T) \cup S| \le \tau$.
Here the degree bound is built into `Monomial n d`.

Source: B. Barak, S. B. Hopkins, J. A. Kelner, P. K. Kothari, A. Moitra and A. Potechin,
*A nearly tight sum-of-squares lower bound for the planted clique problem*, SIAM Journal on
Computing 48(2), 2019, 687–735, https://doi.org/10.1137/17M1138236; arXiv:1604.03084v2, §2.1,
Definition 5.1, Lemmas 5.2–5.3 and Appendix A.1.
-/
public theorem pseudoCalibration (n d τ : ℕ) (ω : ℝ)
    (hn : 0 < n) (hω : 0 ≤ ω) (hωn : ω ≤ n) :
    (∀ (S : Monomial n d) (T : Finset (Fin (edgeCount n))),
      BooleanCube.boolFourierCoeff (edgeCount n)
          (fun b => moment n ω τ S.val (graphOfCube n b)) T =
        (if (vertices n T ∪ S.val).card ≤ τ then
          plantedMean n ω (fun G K => character n T G * monomialValue n S.val K)
        else 0) ∧
      plantedMean n ω (fun G K => character n T G * monomialValue n S.val K) =
        (ω / n) ^ (vertices n T ∪ S.val).card ∧
      nullMean n (fun G => moment n ω τ S.val G * character n T G) =
        truncatedCoefficient n ω τ S.val T) ∧
    (∀ c : Monomial n d → Finset (Fin (edgeCount n)) → ℝ,
      (∀ S T, c S T ≠ 0 → (vertices n T ∪ S.val).card ≤ τ) →
      nullMean n (fun G =>
        pseudoExpectation n d ω τ G (fun S => ∑ T, c S T * character n T G)) =
      plantedMean n ω (fun G K =>
        polynomialValue n d (fun S => ∑ T, c S T * character n T G) K))
    := by
  classical
  by_cases hprob : 0 ≤ ω / n ∧ ω / n ≤ 1
  · constructor
    · intro S T
      refine ⟨?_, plantedMixedMoment n ω S.val T, momentNullMean n τ ω S.val T⟩
      rw [momentCoefficient, plantedMixedMoment]
      rfl
    · intro c hc
      have hp (G : SimpleGraph (Fin n)) :
          pseudoExpectation n d ω τ G (fun S => ∑ T, c S T * character n T G) =
          ∑ S, ∑ T, c S T * (moment n ω τ S.val G * character n T G) := by
        simp [pseudoExpectation, Finset.mul_sum, mul_left_comm]
      have hf (G : SimpleGraph (Fin n)) (K : Finset (Fin n)) :
          polynomialValue n d (fun S => ∑ T, c S T * character n T G) K =
          ∑ S, ∑ T, c S T * (character n T G * monomialValue n S.val K) := by
        simp [polynomialValue, Finset.sum_mul, mul_assoc]
      simp_rw [hp, nullMean_sum, nullMean_mul, momentNullMean,
        hf, plantedMean_sum, plantedMean_mul, plantedMixedMoment]
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro T _
      by_cases h : c S T = 0
      · simp [h]
      · rw [truncatedCoefficient, ite_eq_left (hc S T h)]
  · exact (hprob ⟨div_nonneg hω (Nat.cast_nonneg n),
      (div_le_one (Nat.cast_pos.mpr hn)).mpr hωn⟩).elim

end MathlibExt.Logic.PseudoCalibrationWanted
