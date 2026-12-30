/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ValuativeTropicalization
import MathlibExt.AlgebraicGeometry.TropicalVarietyTropicalVarietyEqClosureValuationsOfVariety

/-!
# Support of a translated initial degeneration

Over an algebraically closed field `K` with a nontrivial `NNReal`-valued valuation, the initial
ideal at a torus point `t` is proper if and only if the weight of `t` lies in the closure of
the valuation vectors of the `K`-points of the variety. The statement assumes completeness of
`K`, but the proof does not require it.

## References

* [W. Gubler, *A guide to tropicalizations* (Theorem 5.6)][gubler2011guide] (not read; unverified).
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.GeometricTropicalizationWanted

open MathlibExt.AlgebraicGeometry.ValuativeTropicalization
open MathlibExt.AlgebraicGeometry.TropicalVarietyWanted

variable {K : Type} [Field K] [Valued K NNReal] {n : ℕ}

private def negLog (r : NNReal) : WithTop ℝ :=
  if r = 0 then ⊤ else ((-Real.log (r : ℝ) : ℝ) : WithTop ℝ)

private lemma negLog_le_iff {r s : NNReal} : negLog r ≤ negLog s ↔ s ≤ r := by
  by_cases hr : r = 0 <;> by_cases hs : s = 0
  · simp [negLog, hr, hs]
  · simp [negLog, hr, hs]
  · simp [negLog, hr, hs]
  · simp only [negLog, hr, hs, ↓reduceIte, WithTop.coe_le_coe, neg_le_neg_iff]
    exact Real.log_le_log_iff (NNReal.coe_pos.mpr <| pos_iff_ne_zero.mpr hs)
      (NNReal.coe_pos.mpr <| pos_iff_ne_zero.mpr hr)

private def logVal (v : Valuation K NNReal) : AddValuation K (WithTop ℝ) :=
  AddValuation.of (fun x => negLog (v x)) (by simp [negLog]) (by simp [negLog])
    (fun x y => by
      rcases le_max_iff.mp (v.map_add x y) with h | h
      · exact min_le_of_left_le (negLog_le_iff.mpr h)
      · exact min_le_of_right_le (negLog_le_iff.mpr h))
    (fun x y => by
      by_cases hx : v x = 0 <;> by_cases hy : v y = 0
      all_goals simp [negLog, hx, hy, Real.log_mul, WithTop.coe_add, add_comm])

private lemma logVal_unit (u : Kˣ) : logVal Valued.v (u : K) =
    ((-Real.log ((Valued.v : Valuation K NNReal) (u : K) : ℝ) : ℝ) : WithTop ℝ) := by
  simp [logVal, negLog]

private def termCoeff (t : Fin n → Kˣ) (f : CoordinateRing K n) (a : CharacterLattice n) : K :=
  f.coeff a * (charVal t a : K)

private lemma tropTerm_eq (t : Fin n → Kˣ) (f : CoordinateRing K n) (a : CharacterLattice n) :
    tropTerm (logVal Valued.v) f (weightVector t) a = negLog (Valued.v (termCoeff t f a)) :=
  (valuation_mul_charVal (logVal Valued.v) f t (w := weightVector t)
    (fun i => logVal_unit (t i)) a).symm

omit [Valued K NNReal] in
private lemma coeff_scale (t : Fin n → Kˣ) (f : CoordinateRing K n) (a : CharacterLattice n) :
    (scale t f).coeff a = termCoeff t f a := by
  classical
  induction f using AddMonoidAlgebra.induction_on with
  | of b =>
    by_cases h : b = a <;>
      simp [scale, scaledMonomials, AddMonoidAlgebra.of_apply, termCoeff,
        AddMonoidAlgebra.coeff_single, h, charVal, characterEval]
  | add f g hf hg => simp [termCoeff, map_add, hf, hg, add_mul]
  | smul r f hf => simp [termCoeff, map_smul, hf, mul_assoc]

private lemma coeff_integralEmbedding (t : Fin n → Kˣ)
    (g : CoordinateRing (valuationRing (K := K)) n) (a : CharacterLattice n) :
    (integralEmbedding t g).coeff a = (g.coeff a : K) / (charVal t a : K) := by
  change (scale _ _).coeff a = _
  rw [coeff_scale]
  change (g.coeff a : K) * (charVal (fun i => (t i)⁻¹) a : K) = _
  simp [charVal, div_eq_mul_inv, Finset.prod_inv_distrib]

/-- The weighted coefficient at `a` strictly dominates all the others. -/
private def Dominates (t : Fin n → Kˣ) (f : CoordinateRing K n) (a : CharacterLattice n) : Prop :=
  termCoeff t f a ≠ 0 ∧ ∀ b, b ≠ a → Valued.v (termCoeff t f b) < Valued.v (termCoeff t f a)

private lemma not_mem_hypersurface_iff {t : Fin n → Kˣ} {f : CoordinateRing K n} (hf : f ≠ 0) :
    weightVector t ∉ tropicalHypersurface (logVal Valued.v) f ↔ ∃ a, Dominates t f a := by
  classical
  let V a := Valued.v (termCoeff t f a)
  have hs a : a ∈ f.coeff.support ↔ termCoeff t f a ≠ 0 := by
    simp [termCoeff, Finsupp.mem_support_iff]
  have hnonempty := Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_eq_zero.not.mpr hf)
  constructor
  · intro hn
    obtain ⟨a, ha, hm⟩ := Finset.exists_max_image f.coeff.support V hnonempty
    refine ⟨a, (hs a).mp ha, fun b hba => ?_⟩
    by_cases hb : b ∈ f.coeff.support
    · refine (hm b hb).lt_of_ne fun he => hn ⟨a, ha, b, hb, hba.symm, ?_, ?_⟩
      · simpa only [tropTerm_eq] using congrArg negLog he.symm
      · exact fun c hc => by simpa only [tropTerm_eq, negLog_le_iff] using hm c hc
    · have hz := not_ne_iff.mp (mt (hs b).mpr hb)
      rw [hz, map_zero]
      exact pos_iff_ne_zero.mpr ((map_ne_zero _).mpr ((hs a).mp ha))
  · rintro ⟨a, ha, hm⟩ ⟨b, _, c, _, hbc, he, hl⟩
    have hle := hl a ((hs a).mpr ha)
    simp only [tropTerm_eq, negLog_le_iff] at hle
    have hb : b = a := by_contra fun h => (hm b h).not_ge hle
    subst b
    have hle' := he.ge
    simp only [tropTerm_eq, negLog_le_iff] at hle'
    exact (hm c hbc.symm).not_ge hle'

private lemma exists_normalized (t : Fin n → Kˣ) (f : CoordinateRing K n)
    {a : CharacterLattice n} (ha : Dominates t f a) :
    ∃ g : CoordinateRing (valuationRing (K := K)) n,
      ∀ b, (g.coeff b : K) = termCoeff t f b / termCoeff t f a := by
  classical
  have hpos : 0 < Valued.v (termCoeff t f a) := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr ha.1)
  let c (b : CharacterLattice n) : valuationRing (K := K) :=
    ⟨termCoeff t f b / termCoeff t f a, by
      change Valued.v (termCoeff t f b / termCoeff t f a) ≤ 1
      rw [map_div₀, div_le_one₀ hpos]
      rcases eq_or_ne b a with rfl | h
      · exact le_rfl
      · exact (ha.2 b h).le⟩
  have hs b (hb : c b ≠ 0) : b ∈ f.coeff.support := by
    by_contra hn
    apply hb
    apply Subtype.ext
    simp [c, termCoeff, Finsupp.notMem_support_iff.mp hn]
  exact ⟨AddMonoidAlgebra.ofCoeff (Finsupp.onFinset f.coeff.support c hs), fun _ => rfl⟩

private lemma initialIdeal_eq_top_of_dominates (I : Ideal (CoordinateRing K n)) (t : Fin n → Kˣ)
    {f : CoordinateRing K n} (hf : f ∈ I) {a : CharacterLattice n} (ha : Dominates t f a) :
    initialIdeal I t = ⊤ := by
  classical
  obtain ⟨g, hg⟩ := exists_normalized t f ha
  have he : integralEmbedding t g = (termCoeff t f a)⁻¹ • f := by
    ext b
    rw [coeff_integralEmbedding, hg, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    rw [show termCoeff t f b = f.coeff b * (charVal t b : K) from rfl]
    field_simp
  have hmem : g ∈ I.comap (integralEmbedding t) := by
    rw [Ideal.mem_comap, he, Algebra.smul_def]
    exact I.mul_mem_left _ hf
  have hred : reduction g = (characterUnit (Residue (K := K)) n a).val := by
    ext b
    change (IsLocalRing.residue _) (g.coeff b) = (AddMonoidAlgebra.single a 1).coeff b
    rcases eq_or_ne a b with rfl | hab
    · have h : g.coeff a = 1 := Subtype.ext ((hg a).trans (div_self ha.1))
      simp [h]
    · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hab, ↓reduceIte]
      apply (IsLocalRing.residue_eq_zero_iff _).mpr
      rw [Valuation.mem_maximalIdeal_iff, hg, map_div₀, div_lt_one₀]
      · exact ha.2 b hab.symm
      · exact pos_iff_ne_zero.mpr ((map_ne_zero _).mpr ha.1)
  exact (initialIdeal I t).eq_top_of_isUnit_mem (hred ▸ Ideal.mem_map_of_mem reduction hmem)
    (characterUnit _ n a).isUnit

private lemma exists_dominates_of_initialIdeal_eq_top (I : Ideal (CoordinateRing K n))
    (t : Fin n → Kˣ) (ht : initialIdeal I t = ⊤) :
    ∃ f ∈ I, Dominates t f 0 := by
  classical
  have hsurj : Function.Surjective (reduction (K := K) (n := n)) :=
    AddMonoidAlgebra.map_surjective _ IsLocalRing.residue_surjective
  obtain ⟨g, hg, hred⟩ := (Ideal.mem_map_iff_of_surjective reduction hsurj).mp
    (show 1 ∈ initialIdeal I t by simp [ht])
  have hc b : IsLocalRing.residue _ (g.coeff b) = (if b = 0 then 1 else 0) := by
    simpa [reduction, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, eq_comm] using congrArg (fun p => p.coeff b) hred
  have hval : Valued.v (g.coeff 0 : K) = 1 := by
    refine le_antisymm ?_ (le_of_not_gt ?_)
    · exact (g.coeff 0).property
    intro h
    have hz := (IsLocalRing.residue_eq_zero_iff _).mpr ((Valued.v.mem_maximalIdeal_iff K).mpr h)
    simpa [hz] using hc 0
  have he b : termCoeff t (integralEmbedding t g) b = (g.coeff b : K) := by
    simp [termCoeff, coeff_integralEmbedding]
  refine ⟨integralEmbedding t g, hg, ?_, fun b hb => ?_⟩
  · rw [he]
    exact fun hz => one_ne_zero (hval.symm.trans (hz ▸ map_zero _))
  · rw [he, he, hval]
    exact (Valued.v.mem_maximalIdeal_iff K).mp ((IsLocalRing.residue_eq_zero_iff _).mp
      (by simpa [hb] using hc b))

private lemma initialIdeal_ne_top_iff {I : Ideal (CoordinateRing K n)} {t : Fin n → Kˣ} :
    initialIdeal I t ≠ ⊤ ↔ weightVector t ∈ tropicalVariety (logVal Valued.v) I := by
  simp only [tropicalVariety, Set.mem_iInter]
  constructor
  · intro hp f hf hne
    by_contra hn
    obtain ⟨a, ha⟩ := (not_mem_hypersurface_iff (t := t) hne).mp hn
    exact hp (initialIdeal_eq_top_of_dominates I t hf ha)
  · intro hw ht
    obtain ⟨f, hf, hdom⟩ := exists_dominates_of_initialIdeal_eq_top I t ht
    have hne : f ≠ 0 := by
      rintro rfl
      exact hdom.1 (by simp [termCoeff])
    exact (not_mem_hypersurface_iff (t := t) hne).mpr ⟨0, hdom⟩ (hw f hf hne)

private lemma valuationsOfVariety_eq_range (I : Ideal (CoordinateRing K n)) :
    valuationsOfVariety (logVal Valued.v) I =
      Set.range (valuationVectorOver (I := I) (L := K)) := by
  classical
  ext w
  constructor
  · rintro ⟨y, hy, hw⟩
    let φ := AddMonoidAlgebra.lift K K (CharacterLattice n)
      ((Units.coeHom K).comp (characterEval y))
    let p : Point I K := ⟨φ, fun f hf => hy f hf⟩
    have hc i : coordinates p i = y i := by
      apply Units.ext
      change φ (AddMonoidAlgebra.single (coordinateExponent i) 1) = _
      simp [φ, characterEval, coordinateExponent, Pi.single_apply]
    refine ⟨p, funext fun i => WithTop.coe_injective ?_⟩
    simpa only [valuationVectorOver, hc, logVal_unit] using hw i
  · rintro ⟨p, rfl⟩
    exact ⟨coordinates p, fun f hf => (evalTorus_eq_algHom f p.hom).trans (p.annihilates hf),
      fun i => logVal_unit _⟩

/-- Fundamental theorem of tropical geometry, support version: let $K$ be a complete,
algebraically closed field with a nontrivial valuation $v$ with values in $ℝ_{≥0}$, $I$ an ideal
of the Laurent polynomial ring $K[\mathbb{Z}^n]$ and $t ∈ (K^×)^n$. Then the initial ideal
$\mathrm{in}_t(I)$ is not the unit ideal if and only if the weight vector
$(-\log v(t_i))_i$ lies in the tropicalization of $I$ over $K$, the closure of the set of
valuation vectors of the $K$-points of $V(I)$. -/
@[nolint explicitVarsOfIff unusedArguments]
public theorem initial_support {K : Type} [Field K] [Valued K NNReal]
    [CompleteSpace K] [IsAlgClosed K]
    (_nontrivial : (Valued.v : Valuation K NNReal).IsNontrivial) {n : ℕ}
    (I : Ideal (CoordinateRing K n)) (t : Fin n → Kˣ) :
    initialIdeal I t ≠ ⊤ ↔ weightVector t ∈ tropicalizationOver (L := K) I := by
  have hv : ∃ x : K, x ≠ 0 ∧ logVal Valued.v x ≠ 0 := by
    obtain ⟨x, hx, hx'⟩ := _nontrivial.exists_val_nontrivial
    refine ⟨x, (map_ne_zero _).mp hx, fun h => hx' ?_⟩
    have he : negLog (Valued.v x) = negLog 1 := h.trans (by simp [negLog])
    exact le_antisymm (negLog_le_iff.mp he.ge) (negLog_le_iff.mp he.le)
  rw [initialIdeal_ne_top_iff, tropicalVariety_eq_closure_valuationsOfVariety _ hv,
    valuationsOfVariety_eq_range, tropicalizationOver]

end WantedExt.AlgebraicGeometry.GeometricTropicalizationWanted
