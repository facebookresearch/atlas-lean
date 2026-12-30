/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.NumberTheory.DiophantineApproximation.DistToNearestInt
public import MathlibExt.Dynamics.IndefiniteValues.CompactRepresentatives
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy

/-!
# Exceptions to Littlewood's conjecture: lattices

Pairs `(α, β)` with `n ‖nα‖ ‖nβ‖ ≥ c > 0` for all `n ≥ 1` give lattices `u(α, β) ℤ³` whose orbits
under the cone of diagonal matrices `diag(e^{-(s+t)}, e^s, e^t)`, `s, t ≥ 0`, avoid short vectors.

This file sets up the space `SL₃(ℝ)/SL₃(ℤ)` of unimodular lattices. The sets `K δ` of unimodular
lattices with no nonzero vector of sup norm `< δ` are closed. For `δ > 0` they are compact by
Mahler's criterion (`isCompact_K`), and for each lattice and each root subgroup there is a diagonal
element followed by a root element that takes the lattice outside `K δ`
(`exists_rootG_smul_notMem_K`).

## References

* [M. Einsiedler, A. Katok and E. Lindenstrauss, *Invariant measures and the set of exceptions to
  Littlewood's conjecture* (Proposition 11.1)][einsiedler2006invariant], for the link between
  Littlewood's conjecture and bounded cone orbits; the implication from a uniform positive lower
  bound to bounded cone orbits is formalized here
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

open MetaMathlibExt (distToNearestInt)
open MeasureTheory Filter Topology Set
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy (ksEntropy)
open MathlibExt.Dynamics.IndefiniteValues (Separated realCol compact_representatives)
open scoped ENNReal Matrix

/-! ### Distance to the nearest integer -/

private theorem distToNearestInt_le (x : ℝ) (z : ℤ) : distToNearestInt x ≤ |x - z| := round_le x z

private theorem distToNearestInt_nonneg (x : ℝ) : 0 ≤ distToNearestInt x := abs_nonneg _

private theorem distToNearestInt_intCast (z : ℤ) : distToNearestInt z = 0 := by
  simp [distToNearestInt, round_intCast]

private theorem distToNearestInt_sub_int (x : ℝ) (z : ℤ) :
    distToNearestInt (x - z) = distToNearestInt x := by
  apply le_antisymm
  · calc distToNearestInt (x - z) ≤ |x - z - ((round x - z : ℤ) : ℝ)| :=
          distToNearestInt_le _ _
      _ = distToNearestInt x := by
          simp only [distToNearestInt]; push_cast; congr 1; ring
  · calc distToNearestInt x ≤ |x - ((round (x - z) + z : ℤ) : ℝ)| := distToNearestInt_le _ _
      _ = distToNearestInt (x - z) := by
          simp only [distToNearestInt]; push_cast; congr 1; ring

private theorem distToNearestInt_abs_mul_le (n : ℤ) (x : ℝ) (k : ℤ) :
    distToNearestInt (|(n : ℝ)| * x) ≤ |x * n + k| := by
  rcases abs_choice (n : ℝ) with h | h
  · rw [h]
    calc distToNearestInt (n * x) ≤ |(n : ℝ) * x - ((-k : ℤ) : ℝ)| := distToNearestInt_le _ _
      _ = |x * n + k| := by push_cast; congr 1; ring
  · rw [h]
    calc distToNearestInt (-(n : ℝ) * x) ≤ |-(n : ℝ) * x - (k : ℝ)| := distToNearestInt_le _ _
      _ = |x * n + k| := by rw [← abs_neg]; congr 1; ring

private theorem distToNearestInt_natCast_mul_of_eq_zero {x : ℝ} (hx : distToNearestInt x = 0)
    (m : ℕ) : distToNearestInt (m * x) = 0 := by
  have hx' : x = round x := by
    have := abs_eq_zero.1 hx
    linarith
  rw [hx']
  have : (m : ℝ) * (round x : ℝ) = ((m * round x : ℤ) : ℝ) := by push_cast; ring
  rw [this, distToNearestInt_intCast]

/-! ### Elementary reductions -/

/-- Pairs `(α, β)` with `c ≤ n ‖nα‖ ‖nβ‖` for every `n ≥ 1`. -/
def uniformSet (c : ℝ) : Set (ℝ × ℝ) :=
  {p | ∀ n : ℕ, 1 ≤ n → c ≤ n * distToNearestInt (n * p.1) * distToNearestInt (n * p.2)}

/-- Pairs with a positive lower limit lie in one of the sets `uniformSet (1 / (k + 1))`. -/
theorem subset_iUnion_uniformSet :
    {(α, β) : ℝ × ℝ | Filter.atTop.liminf
      (fun n : ℕ ↦ n * distToNearestInt (n * α) * distToNearestInt (n * β)) > 0} ⊆
      ⋃ k : ℕ, uniformSet (1 / ((k : ℝ) + 1)) := by
  rintro ⟨α, β⟩ hp
  simp only [mem_ofPred_eq, gt_iff_lt] at hp
  set u : ℕ → ℝ := fun n : ℕ ↦ n * distToNearestInt (n * α) * distToNearestInt (n * β)
    with hu_def
  set L := Filter.atTop.liminf u with hL
  have hu0 : ∀ n, 0 ≤ u n := fun n ↦
    mul_nonneg (mul_nonneg n.cast_nonneg (distToNearestInt_nonneg _)) (distToNearestInt_nonneg _)
  have hev : ∀ᶠ n in atTop, L / 2 < u n :=
    eventually_lt_of_lt_liminf (half_lt_self hp) (isBoundedUnder_of ⟨0, hu0⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < u n := by
    intro n hn
    rcases (hu0 n).lt_or_eq with h | h
    · exact h
    · exfalso
      have hn' : (n : ℝ) ≠ 0 := by positivity
      have h' : (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β) = 0 := h.symm
      have hm : u (n * (N + 1)) = 0 := by
        have hcast : ∀ y : ℝ, ((n * (N + 1) : ℕ) : ℝ) * y = ((N + 1 : ℕ) : ℝ) * (n * y) := by
          intro y; push_cast; ring
        simp only [hu_def, hcast]
        rcases mul_eq_zero.1 h' with h1 | h1
        · rcases mul_eq_zero.1 h1 with h2 | h2
          · exact absurd h2 hn'
          · rw [distToNearestInt_natCast_mul_of_eq_zero h2]; ring
        · rw [distToNearestInt_natCast_mul_of_eq_zero h1]; ring
      have := hN (n * (N + 1)) (by nlinarith)
      linarith [half_pos hp]
  have hfin : ∀ M : ℕ, ∃ c > 0, ∀ n : ℕ, 1 ≤ n → n < M → c ≤ u n := by
    intro M
    induction M with
    | zero => exact ⟨1, one_pos, fun n _ hn ↦ absurd hn (Nat.not_lt_zero _)⟩
    | succ M ih =>
      obtain ⟨c, hc, hcM⟩ := ih
      by_cases hM : 1 ≤ M
      · refine ⟨min c (u M), lt_min hc (hpos M hM), fun n hn hnM ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hnM with h | h
        · exact (min_le_left _ _).trans (hcM n hn h)
        · rw [h]; exact min_le_right _ _
      · exact ⟨c, hc, fun n hn hnM ↦ hcM n hn (by omega)⟩
  obtain ⟨c, hc, hcN⟩ := hfin N
  have hc' : 0 < min c (L / 2) := lt_min hc (half_pos hp)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc'
  refine mem_iUnion.2 ⟨k, fun n hn ↦ ?_⟩
  have : min c (L / 2) ≤ u n := by
    rcases lt_or_ge n N with h | h
    · exact (min_le_left _ _).trans (hcN n hn h)
    · exact (min_le_right _ _).trans (hN n h).le
  exact hk.le.trans this

/-- `uniformSet c` is covered by the integer translates of its part in the unit square. -/
theorem uniformSet_subset_iUnion_translate (c : ℝ) :
    uniformSet c ⊆ ⋃ z : ℤ × ℤ,
      (fun p : ℝ × ℝ ↦ p + ((z.1 : ℝ), (z.2 : ℝ))) ''
        (uniformSet c ∩ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  intro p hp
  refine mem_iUnion.2 ⟨(⌊p.1⌋, ⌊p.2⌋), ⟨(p.1 - ⌊p.1⌋, p.2 - ⌊p.2⌋), ⟨?_, ?_⟩, ?_⟩⟩
  · intro n hn
    change c ≤ (n : ℝ) * distToNearestInt (n * (p.1 - ⌊p.1⌋)) *
      distToNearestInt (n * (p.2 - ⌊p.2⌋))
    have h1 : (n : ℝ) * (p.1 - ⌊p.1⌋) = n * p.1 - ((n * ⌊p.1⌋ : ℤ) : ℝ) := by push_cast; ring
    have h2 : (n : ℝ) * (p.2 - ⌊p.2⌋) = n * p.2 - ((n * ⌊p.2⌋ : ℤ) : ℝ) := by push_cast; ring
    rw [h1, h2, distToNearestInt_sub_int, distToNearestInt_sub_int]
    exact hp n hn
  · have a1 := Int.floor_le p.1
    have a2 := Int.lt_floor_add_one p.1
    have b1 := Int.floor_le p.2
    have b2 := Int.lt_floor_add_one p.2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · ext <;> simp

/-! ### Orbits in the space of lattices -/

/-- The lower unipotent matrix `u(α, β)`. -/
def uMat (p : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; p.1, 1, 0; p.2, 0, 1]

/-- The diagonal matrix `a(s, t) = diag(e^{-(s+t)}, e^s, e^t)`. -/
noncomputable def aMat (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![Real.exp (-(s + t)), Real.exp s, Real.exp t]

/-- Pairs `(α, β)` such that for all `s, t ≥ 0` the lattice `a(s, t) u(α, β) ℤ³` has no nonzero
vector of sup norm `< δ`. -/
def boundedOrbitSet (δ : ℝ) : Set (ℝ × ℝ) :=
  {p | ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → Separated δ (aMat s t * uMat p)}

/-- The diagonal entries of `aMat s t` multiply to `1`. -/
private theorem exp_mul_exp_mul_exp (s t : ℝ) :
    Real.exp (-(s + t)) * Real.exp s * Real.exp t = 1 := by
  rw [← Real.exp_add, ← Real.exp_add, show -(s + t) + s + t = 0 by ring, Real.exp_zero]

private theorem mulVec_aMat_uMat (s t : ℝ) (p : ℝ × ℝ) (w : Fin 3 → ℝ) :
    (aMat s t * uMat p) *ᵥ w = ![Real.exp (-(s + t)) * w 0, Real.exp s * (p.1 * w 0 + w 1),
      Real.exp t * (p.2 * w 0 + w 2)] := by
  rw [← Matrix.mulVec_mulVec]
  ext i
  fin_cases i <;>
    simp [aMat, uMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- For `c > 0`, the pairs in `uniformSet c` lie in `boundedOrbitSet (min 1 c)`. -/
theorem uniformSet_subset_boundedOrbitSet {c : ℝ} (hc : 0 < c) :
    uniformSet c ⊆ boundedOrbitSet (min 1 c) := by
  intro p hp s t hs ht v hv
  set δ := min 1 c with hδ_def
  have hδ : 0 < δ := lt_min one_pos hc
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδc : δ ≤ c := min_le_right _ _
  by_contra hlt
  push Not at hlt
  have hcomp : ∀ i, ‖((aMat s t * uMat p) *ᵥ (fun i ↦ (v i : ℝ))) i‖ < δ := fun i ↦
    (norm_le_pi_norm _ i).trans_lt hlt
  rw [mulVec_aMat_uMat] at hcomp
  have h0 := hcomp 0
  have h1 := hcomp 1
  have h2 := hcomp 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Real.norm_eq_abs] at h0 h1 h2
  by_cases hv0 : v 0 = 0
  · have e1 : |(v 1 : ℝ)| < 1 := by
      have : |(v 1 : ℝ)| ≤ |Real.exp s * (p.1 * v 0 + v 1)| := by
        rw [hv0, abs_mul, Real.abs_exp]
        simp only [Int.cast_zero, mul_zero, zero_add]
        exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp hs)
      linarith
    have e2 : |(v 2 : ℝ)| < 1 := by
      have : |(v 2 : ℝ)| ≤ |Real.exp t * (p.2 * v 0 + v 2)| := by
        rw [hv0, abs_mul, Real.abs_exp]
        simp only [Int.cast_zero, mul_zero, zero_add]
        exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp ht)
      linarith
    have hv1 : v 1 = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast e1)
    have hv2 : v 2 = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast e2)
    apply hv
    ext i
    fin_cases i <;> simp [hv0, hv1, hv2]
  · set m := (v 0).natAbs with hm_def
    have hm1 : 1 ≤ m := Int.natAbs_pos.2 hv0
    have hm_cast : (m : ℝ) = |(v 0 : ℝ)| := by
      rw [hm_def, Nat.cast_natAbs, Int.cast_abs]
    have key : (m : ℝ) * distToNearestInt (m * p.1) * distToNearestInt (m * p.2) ≤
        |Real.exp (-(s + t)) * v 0| * |Real.exp s * (p.1 * v 0 + v 1)| *
          |Real.exp t * (p.2 * v 0 + v 2)| := by
      have hE : |Real.exp (-(s + t)) * v 0| * |Real.exp s * (p.1 * v 0 + v 1)| *
          |Real.exp t * (p.2 * v 0 + v 2)| =
          |(v 0 : ℝ)| * |p.1 * v 0 + v 1| * |p.2 * v 0 + v 2| := by
        simp only [abs_mul, Real.abs_exp]
        calc _ = (Real.exp (-(s + t)) * Real.exp s * Real.exp t) *
              (|(v 0 : ℝ)| * |p.1 * v 0 + v 1| * |p.2 * v 0 + v 2|) := by ring
          _ = _ := by rw [exp_mul_exp_mul_exp, one_mul]
      rw [hE, hm_cast]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (distToNearestInt_abs_mul_le _ _ _) (abs_nonneg _))
        (distToNearestInt_abs_mul_le _ _ _) (distToNearestInt_nonneg _)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hlt3 : |Real.exp (-(s + t)) * v 0| * |Real.exp s * (p.1 * v 0 + v 1)| *
        |Real.exp t * (p.2 * v 0 + v 2)| < δ * δ * δ :=
      mul_lt_mul'' (mul_lt_mul'' h0 h1 (abs_nonneg _) (abs_nonneg _)) h2
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    have hδ3 : δ * δ * δ ≤ c := by
      have : δ * δ ≤ 1 := by nlinarith
      nlinarith
    have := hp m hm1
    linarith

/-- `SL₃(ℝ)`. -/
abbrev G : Type := Matrix.SpecialLinearGroup (Fin 3) ℝ

/-- `SL₃(ℤ)` inside `SL₃(ℝ)`. -/
def Γ : Subgroup G := (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)).range

/-- The space `SL₃(ℝ)/SL₃(ℤ)` of unimodular lattices in `ℝ³`. -/
abbrev X : Type := G ⧸ Γ

/-- The Borel σ-algebra on the space of lattices. -/
instance instMeasurableSpaceX : MeasurableSpace X := borel X

/-- The σ-algebra on the space of lattices is the Borel one. -/
instance instBorelSpaceX : BorelSpace X := ⟨rfl⟩

/-- Real `3 × 3` matrices are locally compact. -/
private instance instLocallyCompactMatrix3 : LocallyCompactSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
  inferInstanceAs (LocallyCompactSpace (Fin 3 → Fin 3 → ℝ))

/-- `SL₃(ℝ)` is locally compact. -/
instance instLocallyCompactG : LocallyCompactSpace G :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 3) (R := ℝ)).locallyCompactSpace

/-- `SL₃(ℝ)` is second countable. -/
instance instSecondCountableG : SecondCountableTopology G := by
  have : SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℝ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 3)
    (R := ℝ)).isEmbedding.secondCountableTopology

/-- The entries of a matrix of determinant one depend continuously on it. -/
theorem continuous_entry (i j : Fin 3) :
    Continuous fun g : G ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) i j :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 3) (R := ℝ)).continuous.matrix_elem i j

/-- `SL₃(ℤ)` is closed in `SL₃(ℝ)`. -/
instance instIsClosedΓ : IsClosed (Γ : Set G) :=
  Real.isClosedEmbedding_intCast.specialLinearGroup_map.isClosed_range

/-- `a(s, t)` as an element of `SL₃(ℝ)`. -/
noncomputable def aG (s t : ℝ) : G :=
  ⟨aMat s t, by
    rw [aMat, Matrix.det_diagonal, Fin.prod_univ_three]
    simpa using exp_mul_exp_mul_exp s t⟩

/-- `u(α, β)` as an element of `SL₃(ℝ)`. -/
def uG (p : ℝ × ℝ) : G := ⟨uMat p, by simp [uMat, Matrix.det_fin_three]⟩

/-- Matrices `g` such that the lattice `g ℤ³` has no nonzero vector of sup norm `< δ`. -/
def shortFree (δ : ℝ) : Set G := {g | Separated δ (g : Matrix (Fin 3) (Fin 3) ℝ)}

/-- Lattices with no nonzero vector of sup norm `< δ`. -/
def K (δ : ℝ) : Set X := QuotientGroup.mk '' shortFree δ

private theorem shortFree_mul_mem {δ : ℝ} {g : G} (hg : g ∈ shortFree δ) {γ : G} (hγ : γ ∈ Γ) :
    g * γ ∈ shortFree δ := by
  obtain ⟨γ₀, rfl⟩ := hγ
  exact Separated.change hg ⟨γ₀, γ₀.2, rfl⟩

private theorem mk_preimage_K (δ : ℝ) : (QuotientGroup.mk : G → X) ⁻¹' (K δ) = shortFree δ := by
  ext g
  constructor
  · rintro ⟨g', hg', hgg'⟩
    have h := QuotientGroup.eq.1 hgg'
    have : g = g' * (g'⁻¹ * g) := by group
    rw [this]
    exact shortFree_mul_mem hg' h
  · intro hg
    exact ⟨g, hg, rfl⟩

private theorem isClosed_shortFree (δ : ℝ) : IsClosed (shortFree δ) := by
  have : shortFree δ = ⋂ v : Fin 3 → ℤ, ⋂ _ : v ≠ 0,
      {g : G | δ ≤ ‖(g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ realCol v‖} := by
    ext g
    simp [shortFree, Separated]
  rw [this]
  refine isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const ?_
  exact continuous_norm.comp (continuous_subtype_val.matrix_mulVec continuous_const)

/-- The set `K δ` of lattices without nonzero vectors of sup norm `< δ` is closed. -/
theorem isClosed_K (δ : ℝ) : IsClosed (K δ) := by
  rw [← (QuotientGroup.isQuotientMap_mk Γ).isClosed_preimage, mk_preimage_K]
  exact isClosed_shortFree δ

/-- The root subgroup element `1 + r E_{ij}` of `SL₃(ℝ)`, written `rootG hij r`: the transvection
`Matrix.SpecialLinearGroup.transvection` of Mathlib. -/
scoped notation "rootG" => Matrix.SpecialLinearGroup.transvection (F := ℝ)

private theorem exists_aMat_scale (i : Fin 3) (T : ℚ) : ∃ s t : ℚ, ∀ w : Fin 3 → ℝ,
    aMat s t *ᵥ w = fun l ↦ (if l = i then Real.exp (2 * T) else Real.exp (-T)) * w l := by
  have e1 : (T : ℝ) + T = 2 * T := by ring
  have e2 : (T : ℝ) + -(2 * T) = -T := by ring
  have e3 : -(2 * (T : ℝ)) + T = -T := by ring
  fin_cases i
  · refine ⟨-T, -T, fun w ↦ ?_⟩
    ext l
    fin_cases l <;> simp [aMat, Matrix.mulVec_diagonal, e1]
  · refine ⟨2 * T, -T, fun w ↦ ?_⟩
    ext l
    fin_cases l <;> simp [aMat, Matrix.mulVec_diagonal, e2]
  · refine ⟨-T, 2 * T, fun w ↦ ?_⟩
    ext l
    fin_cases l <;> simp [aMat, Matrix.mulVec_diagonal, e3]

/-- For `δ > 0`, every lattice is carried out of `K δ` by some product `u_{ij}(r) a`, with `r`
rational and `a = aG s t` a diagonal element with rational parameters `s` and `t`. -/
theorem exists_rootG_smul_notMem_K {δ : ℝ} (hδ : 0 < δ) {i j : Fin 3} (hij : i ≠ j) (x : X) :
    ∃ q : ℚ × ℚ × ℚ, rootG hij q.2.2 • aG q.1 q.2.1 • x ∉ K δ := by
  by_contra! hall
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨m, hm⟩ : ∃ m, (g : Matrix (Fin 3) (Fin 3) ℝ) j m ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : (g : Matrix (Fin 3) (Fin 3) ℝ).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero j fun m ↦ h m
    rw [g.2] at h1
    exact one_ne_zero h1
  set w : Fin 3 → ℝ := fun l ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) l m with hw
  set C : ℝ := ∑ l, |w l| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun l _ ↦ abs_nonneg (w l)
  obtain ⟨T, hT⟩ := exists_nat_gt (C / δ)
  have hexp : Real.exp (-(T : ℝ)) * C < δ := by
    have h1 : (T : ℝ) + 1 ≤ Real.exp T := Real.add_one_le_exp _
    rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _)]
    have h2 : C < (T : ℝ) * δ := by rwa [div_lt_iff₀ hδ] at hT
    nlinarith
  obtain ⟨s, t, hst⟩ := exists_aMat_scale i (T : ℚ)
  have hwj : w j ≠ 0 := hm
  have hdj : Real.exp (-(T : ℝ)) * w j ≠ 0 := mul_ne_zero (Real.exp_pos _).ne' hwj
  set r₀ : ℝ := -(Real.exp (2 * (T : ℝ)) * w i) / (Real.exp (-(T : ℝ)) * w j) with hr₀
  set ε : ℝ := δ / |Real.exp (-(T : ℝ)) * w j| with hε
  have hε0 : 0 < ε := div_pos hδ (abs_pos.2 hdj)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show r₀ - ε < r₀ + ε by linarith)
  have hr : |(r : ℝ) - r₀| < ε := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  have hmem : rootG hij r • aG s t • (QuotientGroup.mk g : X) ∈ K δ := hall (s, t, r)
  have hrep : rootG hij r • aG s t • (QuotientGroup.mk g : X) =
      QuotientGroup.mk (rootG hij r * (aG s t * g)) := rfl
  rw [hrep] at hmem
  have hsf : rootG hij r * (aG s t * g) ∈ shortFree δ := by
    rw [← mk_preimage_K]
    exact hmem
  set e : Fin 3 → ℤ := fun l ↦ if l = m then 1 else 0 with he
  have he0 : e ≠ 0 := by
    intro h
    have := congrFun h m
    simp [he] at this
  have h1 : δ ≤ ‖((rootG hij r * (aG s t * g) : G) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      (fun l ↦ (e l : ℝ))‖ := hsf e he0
  have hge : (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (fun l ↦ (e l : ℝ)) = w := by
    ext l
    simp [he, hw, Matrix.mulVec, dotProduct]
  have hz : ((rootG hij r * (aG s t * g) : G) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      (fun l ↦ (e l : ℝ)) = fun l ↦
        (if l = i then Real.exp (2 * (T : ℝ)) else Real.exp (-(T : ℝ))) * w l +
          (if l = i then (r : ℝ) * (Real.exp (-(T : ℝ)) * w j) else 0) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hge]
    have ha : ((aG s t : G) : Matrix (Fin 3) (Fin 3) ℝ) = aMat s t := rfl
    have hu : ((rootG hij r : G) : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.transvection i j (r : ℝ) := rfl
    rw [ha, hu, hst]
    ext l
    simp only [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec,
      Pi.add_apply, Function.update_apply, Pi.zero_apply, hij.symm, ite_false]
    push_cast
    split_ifs <;> ring
  rw [hz] at h1
  have h2 : ‖fun l : Fin 3 ↦
      (if l = i then Real.exp (2 * (T : ℝ)) else Real.exp (-(T : ℝ))) * w l +
        (if l = i then (r : ℝ) * (Real.exp (-(T : ℝ)) * w j) else 0)‖ < δ := by
    rw [pi_norm_lt_iff hδ]
    intro l
    rw [Real.norm_eq_abs]
    by_cases hl : l = i
    · subst hl
      simp only [ite_true]
      have heq : Real.exp (2 * (T : ℝ)) * w l + (r : ℝ) * (Real.exp (-(T : ℝ)) * w j) =
          (Real.exp (-(T : ℝ)) * w j) * ((r : ℝ) - r₀) := by
        rw [hr₀]
        field_simp
        ring
      rw [heq, abs_mul]
      calc |Real.exp (-(T : ℝ)) * w j| * |(r : ℝ) - r₀|
          < |Real.exp (-(T : ℝ)) * w j| * ε := mul_lt_mul_of_pos_left hr (abs_pos.2 hdj)
        _ = δ := by rw [hε]; field_simp
    · simp only [hl, ite_false, add_zero]
      have hwl : |w l| ≤ C :=
        Finset.single_le_sum (fun l _ ↦ abs_nonneg (w l)) (Finset.mem_univ l)
      calc |Real.exp (-(T : ℝ)) * w l| = Real.exp (-(T : ℝ)) * |w l| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (-(T : ℝ)) * C := mul_le_mul_of_nonneg_left hwl (Real.exp_pos _).le
        _ < δ := hexp
  linarith

/-- **Mahler's criterion.** For `δ > 0`, the set `K δ` of lattices without nonzero vectors of sup
norm `< δ` is compact: a compact set of matrices contains a basis of each of them
(`MathlibExt.Dynamics.IndefiniteValues.compact_representatives`). -/
theorem isCompact_K {δ : ℝ} (hδ : 0 < δ) : IsCompact (K δ) := by
  obtain ⟨C, hC, hrep⟩ := compact_representatives hδ 1
  have hC' : IsCompact {g : G | (g : Matrix (Fin 3) (Fin 3) ℝ) ∈ C} :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 3) (R := ℝ)).isCompact_preimage hC
  refine (hC'.image QuotientGroup.continuous_mk).of_isClosed_subset (isClosed_K δ) ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hmem⟩ := hrep g (by rw [g.2, abs_one]) hg
  have hΓ : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)
      (⟨γ, hγ⟩ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : G) ∈ Γ := ⟨_, rfl⟩
  refine ⟨_, hmem, ((QuotientGroup.mk_mul_of_mem g hΓ : _) : (_ : X) = _)⟩

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal
