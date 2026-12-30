/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.CharacteristicPolynomial
import MathlibExt.Combinatorics.Matroid.HodgeTheory
import MathlibExt.Combinatorics.Matroid.MixedDegrees
import MathlibExt.RingTheory.PoincareDuality.Deformation

/-!
# Log-concavity of the reduced characteristic polynomial

This file proves `reducedCharPolyCoeff_logConcave`: for a finite matroid `M` of rank `r + 1`
and `0 < k < r`, the coefficients `μ_k(M)` of the reduced characteristic polynomial satisfy
`μ_{k-1}(M) μ_{k+1}(M) ≤ μ_k(M)^2` (K. Adiprasito, J. Huh and E. Katz, *Hodge theory for
combinatorial geometries*, Ann. of Math. 188 (2018), 381–452,
https://doi.org/10.4007/annals.2018.188.2.1).

The proof follows the source. This proof uses ideas from the works above and makes no claim of independence or
priority. With a loop, the subsets containing a fixed loop cancel the
subsets not containing it, so every `μ_k` vanishes. For a loopless matroid we pass to the
truncation of `M` to rank `k + 2`: it has the same rank on sets of rank at most `k + 1`, hence
the same `μ_{k-1}`, `μ_k` and `μ_{k+1}`, and in it `k + 1` is the top index. There the
coefficients are the mixed degrees `deg(α^{k+1-j} β^j)` in the Chow ring. The inequality
`deg(ℓ₁² ℓ^{r-2}) deg(ℓ^r) ≤ deg(ℓ₁ ℓ^{r-1})²` holds for the class `ℓ` of a strictly submodular
function, by the Hodge–Riemann relations in degrees zero and one. The class `β` is the class of a
submodular function, so the segment from `β` to such an `ℓ` consists of classes of strictly
submodular functions away from `β`, and the inequality for `β` follows by continuity.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.MatroidReducedCharacteristicPolynomialWanted

open MathlibExt.Combinatorics.MatroidCharacteristicPolynomialLogConcaveAMR156Problem0026Wanted

section Helpers

open MathlibExt.Combinatorics.Matroid.Chow MathlibExt.RingTheory.PoincareDuality
  MathlibExt.Combinatorics.MatroidHodgeTheoryWanted

variable {α : Type*}

/-! ### Matroids with a loop -/

/-- With a loop `e`, toggling `e` preserves the rank and flips the sign, so every coefficient of
the characteristic polynomial vanishes. -/
private theorem charPolyCoeff_eq_zero_of_isLoop (M : _root_.Matroid α) [M.Finite] {e : α}
    (he : M.IsLoop e) (j : ℕ) : charPolyCoeff M j = 0 := by
  classical
  have hrk : ∀ I : Finset α, finRank M ((insert e I : Finset α) : Set α) = finRank M I := by
    intro I
    simp only [finRank, Finset.coe_insert]
    rw [Set.insert_eq, Set.union_comm, M.eRk_eq_eRk_union_eRk_le_zero _ he.eRk_eq.le]
  unfold charPolyCoeff
  refine Finset.sum_involution (fun I _ => if e ∈ I then I.erase e else insert e I) ?_ ?_ ?_ ?_
  · intro I _
    by_cases h : e ∈ I
    · simp only [h, ↓reduceIte]
      rw [← Finset.card_erase_add_one h, pow_succ]
      ring
    · simp only [h, ↓reduceIte]
      rw [Finset.card_insert_of_notMem h, pow_succ]
      ring
  · intro I _ _
    by_cases h : e ∈ I
    · simp only [h, ↓reduceIte]
      exact fun h' => Finset.notMem_erase e I (h'.symm ▸ h)
    · simp only [h, ↓reduceIte]
      exact fun h' => h (h' ▸ Finset.mem_insert_self e I)
  · intro I hI
    simp only [Finset.mem_filter, Finset.mem_powerset] at hI ⊢
    by_cases h : e ∈ I
    · simp only [h, ↓reduceIte]
      refine ⟨(Finset.erase_subset _ _).trans hI.1, ?_⟩
      rw [← hrk (I.erase e), Finset.insert_erase h]
      exact hI.2
    · simp only [h, ↓reduceIte]
      refine ⟨Finset.insert_subset (by simpa using he.mem_ground) hI.1, ?_⟩
      rw [hrk]
      exact hI.2
  · intro I _
    by_cases h : e ∈ I
    · simp [h, Finset.insert_erase h]
    · simp [h, Finset.erase_insert h]

/-! ### Truncation -/

/-- The truncation of a finite matroid to rank `n`: the independent sets of `M` with at most
`n` elements. -/
private noncomputable def trunc (M : _root_.Matroid α) [M.Finite] (n : ℕ) : _root_.Matroid α :=
  (IndepMatroid.ofFinite M.ground_finite (fun I => M.Indep I ∧ I.encard ≤ n)
    ⟨M.empty_indep, by simp⟩
    (fun _ _ hJ hIJ => ⟨hJ.1.subset hIJ, (Set.encard_le_encard hIJ).trans hJ.2⟩)
    (fun I J hI hJ hlt => by
      have hIf : I.Finite := M.ground_finite.subset hI.1.subset_ground
      have hJf : J.Finite := M.ground_finite.subset hJ.1.subset_ground
      have hlt' : I.encard < J.encard := by
        rw [← hIf.cast_ncard_eq, ← hJf.cast_ncard_eq]
        exact_mod_cast hlt
      obtain ⟨e, he, hins⟩ := hI.1.exists_insert_of_encard_lt hJ.1 hlt'
      refine ⟨e, he.1, he.2, hins, ?_⟩
      rw [Set.encard_insert_of_notMem he.2]
      exact (Order.add_one_le_of_lt hlt').trans hJ.2)
    (fun _ hI => hI.1.subset_ground)).matroid

private theorem trunc_indep (M : _root_.Matroid α) [M.Finite] (n : ℕ) (I : Set α) :
    (trunc M n).Indep I ↔ M.Indep I ∧ I.encard ≤ n :=
  Iff.rfl

private theorem trunc_E (M : _root_.Matroid α) [M.Finite] (n : ℕ) : (trunc M n).E = M.E :=
  rfl

private instance trunc_finite (M : _root_.Matroid α) [M.Finite] (n : ℕ) : (trunc M n).Finite :=
  ⟨M.ground_finite⟩

private theorem eRk_trunc (M : _root_.Matroid α) [M.Finite] (n : ℕ) (X : Set α) :
    (trunc M n).eRk X = min (M.eRk X) n := by
  apply le_antisymm
  · rw [le_min_iff]
    constructor
    · rw [_root_.Matroid.eRk_le_iff]
      intro I hIX hI
      exact ((trunc_indep M n I).1 hI).1.encard_le_eRk_of_subset hIX
    · rw [_root_.Matroid.eRk_le_iff]
      intro I _ hI
      exact ((trunc_indep M n I).1 hI).2
  · obtain ⟨I, hIX, hI, hIc⟩ := _root_.Matroid.le_eRk_iff.1 (min_le_left (M.eRk X) (n : ℕ∞))
    rw [← hIc]
    exact ((trunc_indep M n I).2 ⟨hI, hIc ▸ min_le_right _ _⟩).encard_le_eRk_of_subset hIX

private theorem eRk_ne_top (M : _root_.Matroid α) [M.Finite] (X : Set α) : M.eRk X ≠ ⊤ :=
  ((M.eRk_le_eRank X).trans_lt (_root_.Matroid.eRank_lt_top_iff.2 inferInstance)).ne

private theorem finRank_trunc (M : _root_.Matroid α) [M.Finite] (n : ℕ) (X : Set α) :
    finRank (trunc M n) X = min (finRank M X) n := by
  unfold finRank
  rw [eRk_trunc]
  have h := eRk_ne_top M X
  lift M.eRk X to ℕ using h with m
  rcases le_total m n with hmn | hmn
  · rw [min_eq_left (by exact_mod_cast hmn), ENat.toNat_natCast, min_eq_left hmn]
  · rw [min_eq_right (by exact_mod_cast hmn), ENat.toNat_natCast, ENat.toNat_natCast,
      min_eq_right hmn]

private theorem finRank_le_finRank_ground (M : _root_.Matroid α) [M.Finite] {X : Set α}
    (hX : X ⊆ M.E) : finRank M X ≤ finRank M M.E :=
  ENat.toNat_le_toNat (M.eRk_mono hX) (eRk_ne_top M M.E)

private theorem trunc_loopless (M : _root_.Matroid α) [M.Finite] [M.Loopless] {n : ℕ}
    (hn : 1 ≤ n) : (trunc M n).Loopless := by
  rw [_root_.Matroid.loopless_iff_forall_isNonloop]
  intro e he
  rw [← _root_.Matroid.indep_singleton, trunc_indep]
  refine ⟨_root_.Matroid.indep_singleton.2 (_root_.Matroid.isNonloop_of_loopless he), ?_⟩
  rw [Set.encard_singleton]
  exact_mod_cast hn

private theorem charPolyCoeff_trunc (M : _root_.Matroid α) [M.Finite] {n i : ℕ} (hi : i < n)
    (hn : n ≤ finRank M M.E) :
    charPolyCoeff (trunc M n) (finRank (trunc M n) (trunc M n).E - i) =
      charPolyCoeff M (finRank M M.E - i) := by
  have hE : finRank (trunc M n) (trunc M n).E = n := by
    rw [finRank_trunc, trunc_E]
    exact min_eq_right hn
  unfold charPolyCoeff
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext I
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset,
    Set.Finite.subset_toFinset, Set.Finite.subset_toFinset, hE, finRank_trunc]
  exact and_congr_right fun (hIE : (I : Set α) ⊆ M.E) => by
    have := finRank_le_finRank_ground M hIE
    omega

private theorem reducedCharPolyCoeff_trunc (M : _root_.Matroid α) [M.Finite] {n j : ℕ}
    (hj : j < n) (hn : n ≤ finRank M M.E) :
    reducedCharPolyCoeff (trunc M n) j = reducedCharPolyCoeff M j := by
  unfold reducedCharPolyCoeff
  congr 1
  refine Finset.sum_congr rfl fun i hi => charPolyCoeff_trunc M ?_ hn
  rw [Finset.mem_range] at hi
  omega

/-! ### The mixed degree inequality -/

/-- The reverse Cauchy–Schwarz inequality from a form that is nonpositive on the orthogonal
complement of `ℓ`. -/
private theorem lorentz_ineq {R : Type*} [CommRing R] [Algebra ℝ R] (deg : R →ₗ[ℝ] ℝ)
    (ℓ a : R) (s : ℕ) (hD : 0 < deg (ℓ ^ (s + 2) * 1))
    (key : ∀ t u : ℝ, t * deg (ℓ ^ (s + 1) * a) = u * deg (ℓ ^ (s + 2) * 1) →
      deg ((t • a - u • ℓ) * (ℓ ^ s * (t • a - u • ℓ))) ≤ 0) :
    deg (ℓ ^ s * (a * a)) * deg (ℓ ^ (s + 2) * 1) ≤ deg (ℓ ^ (s + 1) * a) ^ 2 := by
  have h := key (deg (ℓ ^ (s + 2) * 1)) (deg (ℓ ^ (s + 1) * a)) (mul_comm _ _)
  have hexp : ∀ t u : ℝ, (t • a - u • ℓ) * (ℓ ^ s * (t • a - u • ℓ)) =
      (t * t) • (ℓ ^ s * (a * a)) - (2 * t * u) • (ℓ ^ (s + 1) * a) +
        (u * u) • (ℓ ^ (s + 2) * 1) := by
    intro t u
    simp only [Algebra.smul_def, map_mul, map_ofNat]
    ring
  rw [hexp, map_add, map_sub, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul] at h
  by_contra hne
  replace hne := not_le.1 hne
  nlinarith [mul_pos hD (sub_pos.2 hne)]

/-- The mixed degree inequality for the class of a strictly submodular function. -/
private theorem ample_ineq (N : _root_.Matroid α) [N.Finite] [N.Loopless] {s : ℕ}
    (hr : N.eRank = (s + 2 : ℕ) + 1) {c : Set α → ℝ} (hc : IsStrictlySubmodular N c)
    {a : ChowRing N} (ha : a ∈ gradedPiece N 1) :
    chowDegree N hr (ellClass N c ^ s * (a * a)) * chowDegree N hr (ellClass N c ^ (s + 2) * 1) ≤
      chowDegree N hr (ellClass N c ^ (s + 1) * a) ^ 2 := by
  have hdeg := chowDegree_isDegreeMap N hr
  have hℓ1 := ellClass_mem_gradedPiece_one N c
  have hA := isPoincareDualityAlgebra_chowRing N hr
  have hD : 0 < chowDegree N hr (ellClass N c ^ (s + 2) * 1) := by
    have h := hodgeRiemann N (s + 2) hr _ hdeg c hc 0 (by omega) 1 (one_mem_gradedPiece_zero N)
      (one_ne_zero_of_eRank_eq N hr) (by
        rw [mul_one, ← pow_succ']
        exact hA.eq_zero_of_lt (by omega) (hA.pow_mem hℓ1 _))
    simpa using h
  refine lorentz_ineq _ _ a s hD fun t u htu => ?_
  have hb1 : t • a - u • ellClass N c ∈ gradedPiece N 1 :=
    sub_mem (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hℓ1)
  by_cases hb0 : t • a - u • ellClass N c = 0
  · rw [hb0, zero_mul, map_zero]
  have hprod : ellClass N c * (ellClass N c ^ (s + 2 - 2 * 1) * (t • a - u • ellClass N c)) =
      t • (ellClass N c ^ (s + 1) * a) - u • (ellClass N c ^ (s + 2) * 1) := by
    rw [show s + 2 - 2 * 1 = s by omega, mul_sub, mul_smul_comm, mul_smul_comm, mul_sub,
      mul_smul_comm, mul_smul_comm]
    congr 1 <;> congr 1 <;> ring
  have hker : ellClass N c * (ellClass N c ^ (s + 2 - 2 * 1) * (t • a - u • ellClass N c)) =
      0 := by
    have hmem := mul_mem_gradedPiece N hℓ1
      (mul_mem_gradedPiece N (hA.pow_mem hℓ1 (s + 2 - 2 * 1)) hb1)
    rw [show 1 + (s + 2 - 2 * 1 + 1) = s + 2 by omega] at hmem
    refine hA.deg_injOn (gradedPiece_zero N) hmem (zero_mem _) ?_
    rw [map_zero, hprod, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, htu, sub_self]
  have h := hodgeRiemann N (s + 2) hr _ hdeg c hc 1 (by omega) _ hb1 hb0 hker
  rw [show s + 2 - 2 * 1 = s by omega, pow_one, neg_one_mul] at h
  linarith

/-- A representative of `β_M` as the class of a submodular function: the indicator of the
nonempty sets not containing `i`. -/
private noncomputable def betaFn (i : α) (K : Set α) : ℝ :=
  open Classical in if K.Nonempty ∧ i ∉ K then 1 else 0

private theorem isSubmodular_betaFn (N : _root_.Matroid α) {i : α} (hi : i ∈ N.E) :
    IsSubmodular N (betaFn i) := by
  refine ⟨by simp [betaFn], by simp [betaFn, hi], fun I₁ I₂ _ _ => ?_⟩
  have h1 : (I₁ ∩ I₂).Nonempty → I₁.Nonempty := fun h => h.mono Set.inter_subset_left
  have h2 : (I₁ ∩ I₂).Nonempty → I₂.Nonempty := fun h => h.mono Set.inter_subset_right
  unfold betaFn
  by_cases a1 : i ∈ I₁ <;> by_cases a2 : i ∈ I₂ <;> by_cases n1 : I₁.Nonempty <;>
    by_cases n2 : I₂.Nonempty <;> by_cases n3 : (I₁ ∩ I₂).Nonempty <;> simp_all

private theorem betaClass_eq_ellClass (N : _root_.Matroid α) (i : α) :
    betaClass N i = ellClass N (betaFn i) := by
  classical
  unfold betaClass ellClass
  congr 1
  refine finsum_congr fun K => ?_
  by_cases h : i ∈ K.1 <;> simp [finsum_eq_if, h, betaFn, K.2.2.1]

/-- The mixed degree inequality for `β_M` (Adiprasito, Huh and Katz, Lemma 9.6 with
`ℓ₂ = β_M`), as a limit of the inequality for classes of strictly submodular functions. -/
private theorem nef_ineq (N : _root_.Matroid α) [N.Finite] [N.Loopless] {s : ℕ}
    (hr : N.eRank = (s + 2 : ℕ) + 1) {i : α} (hi : i ∈ N.E) {a : ChowRing N}
    (ha : a ∈ gradedPiece N 1) :
    chowDegree N hr (betaClass N i ^ s * (a * a)) *
        chowDegree N hr (betaClass N i ^ (s + 2) * 1) ≤
      chowDegree N hr (betaClass N i ^ (s + 1) * a) ^ 2 := by
  have hc0 := isStrictlySubmodular_ncard_mul_ncard_diff N
  have hβ := isSubmodular_betaFn N hi
  set c0 : Set α → ℝ := fun I => (I.ncard : ℝ) * ((N.E \ I).ncard : ℝ) with hc0_def
  have hL : ∀ t : ℝ, (1 - t) • betaClass N i + t • ellClass N c0 =
      ellClass N (t • c0 + (1 - t) • betaFn i) := by
    intro t
    rw [ellClass_add, ellClass_smul, ellClass_smul, betaClass_eq_ellClass, add_comm]
  have hcont := fun k z => IsPoincareDualityAlgebra.continuous_apply_segment_pow_mul
    (chowDegree N hr) (betaClass N i) (ellClass N c0) k z
  have hf : Continuous fun t : ℝ =>
      chowDegree N hr (((1 - t) • betaClass N i + t • ellClass N c0) ^ s * (a * a)) *
          chowDegree N hr (((1 - t) • betaClass N i + t • ellClass N c0) ^ (s + 2) * 1) -
        chowDegree N hr (((1 - t) • betaClass N i + t • ellClass N c0) ^ (s + 1) * a) ^ 2 :=
    ((hcont s _).mul (hcont (s + 2) _)).sub ((hcont (s + 1) _).pow 2)
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      chowDegree N hr (((1 - t) • betaClass N i + t • ellClass N c0) ^ s * (a * a)) *
          chowDegree N hr (((1 - t) • betaClass N i + t • ellClass N c0) ^ (s + 2) * 1) -
        chowDegree N hr (((1 - t) • betaClass N i + t • ellClass N c0) ^ (s + 1) * a) ^ 2 ≤ 0 := by
    intro t ht
    have h := ample_ineq N hr (hc0.smul_add_one_sub_smul hβ ht.1 ht.2.le) ha
    rw [hL t]
    linarith
  have h0 := le_of_tendsto ((hf.tendsto 0).mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) hpos)
  simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
  linarith

end Helpers

/-- **Log-concavity of the reduced characteristic polynomial** (K. Adiprasito, J. Huh and E. Katz,
*Hodge theory for combinatorial geometries*, Ann. of Math. 188 (2018), 381–452,
https://doi.org/10.4007/annals.2018.188.2.1).
For every finite matroid `M` of rank `r + 1` and every positive integer
`k < r`, `μ_{k-1}(M) μ_{k+1}(M) ≤ μ_k(M)^2`. (AHK state this for loopless matroids; with a loop
every `μ_k` is `0`.) -/
public theorem reducedCharPolyCoeff_logConcave {α : Type*} (M : _root_.Matroid α) [M.Finite]
    (k : ℕ) (hk : 0 < k) (hkr : k + 1 < finRank M M.E) :
    reducedCharPolyCoeff M (k - 1) * reducedCharPolyCoeff M (k + 1) ≤
      reducedCharPolyCoeff M k ^ 2 := by
  classical
  open MathlibExt.Combinatorics.Matroid.Chow MathlibExt.Combinatorics.MatroidHodgeTheoryWanted in
  by_cases hl : M.Loopless
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hn : m + 3 ≤ finRank M M.E := by omega
    have := trunc_loopless M (n := m + 3) (by omega)
    have hfin : M.eRk M.E = (finRank M M.E : ℕ∞) := (ENat.natCast_toNat (eRk_ne_top M M.E)).symm
    have hrT : (trunc M (m + 3)).eRank = ((m + 2 : ℕ) : ℕ∞) + 1 := by
      rw [_root_.Matroid.eRank_def, eRk_trunc, trunc_E, hfin, min_eq_right (by exact_mod_cast hn)]
      push_cast
      ring
    obtain ⟨i, hi⟩ : M.E.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h
      rw [h] at hkr
      simp [finRank] at hkr
    have hiT : i ∈ (trunc M (m + 3)).E := hi
    have hdeg := chowDegree_isDegreeMap (trunc M (m + 3)) hrT
    have e0 := reducedCharPolyCoeff_eq_deg _ (m + 2) hrT _ hdeg i hiT m (by omega)
    have e1 := reducedCharPolyCoeff_eq_deg _ (m + 2) hrT _ hdeg i hiT (m + 1) (by omega)
    have e2 := reducedCharPolyCoeff_eq_deg _ (m + 2) hrT _ hdeg i hiT (m + 2) le_rfl
    rw [show m + 2 - m = 2 by omega, pow_two,
      show alphaClass (trunc M (m + 3)) i * alphaClass (trunc M (m + 3)) i *
          betaClass (trunc M (m + 3)) i ^ m =
        betaClass (trunc M (m + 3)) i ^ m *
          (alphaClass (trunc M (m + 3)) i * alphaClass (trunc M (m + 3)) i) by ring] at e0
    rw [show m + 2 - (m + 1) = 1 by omega, pow_one, mul_comm] at e1
    rw [Nat.sub_self, pow_zero, one_mul, ← mul_one (betaClass _ i ^ (m + 2))] at e2
    have hα : alphaClass (trunc M (m + 3)) i ∈ gradedPiece (trunc M (m + 3)) 1 := by
      rw [alphaClass_eq_ellClass_indicator]
      exact ellClass_mem_gradedPiece_one _ _
    have hN := nef_ineq (trunc M (m + 3)) hrT hiT hα
    rw [← e0, ← e1, ← e2] at hN
    rw [← reducedCharPolyCoeff_trunc M (by omega : m < m + 3) hn,
      ← reducedCharPolyCoeff_trunc M (by omega : m + 1 < m + 3) hn,
      ← reducedCharPolyCoeff_trunc M (by omega : m + 1 + 1 < m + 3) hn]
    exact_mod_cast hN
  · rw [_root_.Matroid.loopless_iff_forall_not_isLoop] at hl
    simp only [not_forall, not_not, exists_prop] at hl
    obtain ⟨e, -, he⟩ := hl
    have h0 : ∀ j, reducedCharPolyCoeff M j = 0 := fun j => by
      simp [reducedCharPolyCoeff, charPolyCoeff_eq_zero_of_isLoop M he]
    simp [h0]

end MathlibExt.Combinatorics.MatroidReducedCharacteristicPolynomialWanted
