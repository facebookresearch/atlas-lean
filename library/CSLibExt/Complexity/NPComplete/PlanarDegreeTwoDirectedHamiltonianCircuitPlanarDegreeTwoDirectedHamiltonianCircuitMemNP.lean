/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuitDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP
import CSLibExt.Complexity.NPComplete.IrredundanceNumberBipartiteMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# DIRECTED HAMILTONIAN CIRCUIT (planar, in- and out-degree at most 2) belongs to NP

A certificate numbers the vertices along a directed Hamiltonian circuit and puts every arc on one
of two pages, so that no two chords of the same page interleave in this numbering. The verifier
checks the arc list, the degree bounds, the circuit and the two pages.

Such a certificate exists exactly for the yes-instances.

* If the arcs fit on two pages, place the vertex with number `k` at abscissa `k`. The heights must
  put the vertices between the ends of a chord below it on the first page and above it on the
  second. If these strict linear inequalities had no solution, a separating hyperplane would give
  a nonnegative dependency between them, that is, two sums of tent functions over the chords of the
  two pages that agree. A longest chord in use contradicts this (`exists_heights`). Two chords
  then meet only in a common end, so the straight-line drawing has no crossings.
* Conversely, shear a crossing-free straight-line drawing so that the vertices have different
  abscissas. For two disjoint segments `PQ` and `RS`, the combined count of ends of `RS` below `PQ`
  and ends of `PQ` above `RS` is even (`balance`). Summed over two closed walks made of an interval
  of the circuit and one chord, this
  parity shows that interleaving chords leave the circuit on different sides (`Drawn.colours`).

The degree bounds are checked on triples of arcs with a common head or a common tail.

Source: J. Plesník, "The NP-completeness of the Hamiltonian cycle problem in planar digraphs
with degree bound two", Information Processing Letters 8(4) (1979), 199-201,
doi:10.1016/0020-0190(79)90023-1 (not read; unverified); M. R. Garey and D. S. Johnson,
*Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979),
problem [GT38] DIRECTED HAMILTONIAN CIRCUIT (not read; unverified).

## Main results

* `MetaMathlibExt.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuit.`
  `planarDegreeTwoDirectedHamiltonianCircuit_mem_NP`: the problem belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuit

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.ListChecks (polyNatSuccEq)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open BanksWinner (arcRaw arcRaw_eq polyArcRaw nodupRaw nodupRaw_pair polyNodupRaw)
open ConjunctiveBooleanQuery (length_encode_pairs_le)
open IrredundanceNumberBipartite (allF_iff)
open MinimumEquivalentDigraph (size_decodeNat_le arcOk arcOkRaw arcOkRaw_eq polyArcOkRaw)
open Finset (Ico range)

/-! ### Heights for two pages -/

private theorem gordan {E ι : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] (φ : ι → E →ₗ[ℝ] ℝ)
    (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∀ x, ∑ i, w i * φ i x = 0) → ∀ i, w i = 0) :
    ∃ x, ∀ i, 0 < φ i x := by
  classical
  by_contra hno
  push Not at hno
  let P : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Ioi 0
  let Φ : E →ₗ[ℝ] (ι → ℝ) := LinearMap.pi φ
  have hPc : Convex ℝ P := convex_pi fun _ _ => convex_Ioi 0
  have hPo : IsOpen P := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
  have hdis : Disjoint P (LinearMap.range Φ : Set (ι → ℝ)) := by
    rw [Set.disjoint_left]
    rintro _ hp ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := hno x
    exact absurd (hp i (Set.mem_univ i)) (not_lt.mpr hi)
  obtain ⟨f, u, hfP, hfM⟩ := geometric_hahn_banach_open hPc hPo
    (LinearMap.range Φ).convex hdis
  have hu : u ≤ 0 := by simpa using hfM 0 (Submodule.zero_mem _)
  have hf0 (x : E) : f (Φ x) = 0 := by
    by_contra hne
    have := hfM (Φ (((u - 1) / f (Φ x)) • x)) ⟨_, rfl⟩
    rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  have hneg (y : ι → ℝ) (hy : ∀ i, 0 < y i) : f y < 0 := (hfP y fun i _ => hy i).trans_le hu
  have hsum (y : ι → ℝ) : f y = ∑ i, y i * f (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  have hw : ∀ i, f (Pi.single i 1) = 0 := by
    have := h (fun i => -f (Pi.single i 1)) (fun i => ?_) (fun x => ?_)
    · intro i
      have := this i
      linarith
    · rw [neg_nonneg]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hk : 0 < |f 1| + 1 := by positivity
      have h1 := hneg (Pi.single i 1 + (ε / (|f 1| + 1)) • 1) (fun j => by
        have : (0 : ℝ) ≤ (Pi.single i 1 : ι → ℝ) j := by
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        have h2 : 0 < ε / (|f 1| + 1) := by positivity
        simpa using add_pos_of_nonneg_of_pos this h2)
      rw [map_add, map_smul, smul_eq_mul] at h1
      have h3 : -(ε / (|f 1| + 1) * f 1) ≤ ε := by
        have h4 : ε / (|f 1| + 1) * (|f 1| + 1) = ε := div_mul_cancel₀ _ hk.ne'
        have h5 : 0 < ε / (|f 1| + 1) := by positivity
        nlinarith [neg_abs_le (f 1)]
      linarith
    · have := hf0 x
      rw [hsum] at this
      simp only [Φ, LinearMap.pi_apply] at this
      rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← this]
      exact Finset.sum_congr rfl fun i _ => by ring
  have := hneg 1 fun _ => one_pos
  rw [hsum] at this
  simp [hw] at this

/-- The vertex `k` lies below the chord `c`: the gap, scaled by the length of the chord. -/
private def gap (c : ℕ × ℕ) (k : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ :=
  ((c.2 : ℝ) - k) • LinearMap.proj c.1 + ((k : ℝ) - c.1) • LinearMap.proj c.2 -
    ((c.2 : ℝ) - c.1) • LinearMap.proj k

private theorem gap_apply (c : ℕ × ℕ) (k : ℕ) (y : ℕ → ℝ) :
    gap c k y = (c.2 - k) * y c.1 + (k - c.1) * y c.2 - (c.2 - c.1) * y k := rfl

private theorem gap_ramp {c : ℕ × ℕ} {k : ℕ} (h₁ : c.1 < k) (h₂ : k < c.2) (x : ℕ) :
    0 ≤ gap c k (fun t => max ((t : ℝ) - x) 0) ∧
      (0 < gap c k (fun t => max ((t : ℝ) - x) 0) ↔ c.1 < x ∧ x < c.2) := by
  obtain ⟨i, j⟩ := c
  simp only at h₁ h₂ ⊢
  have a₁ : (i : ℝ) < k := by exact_mod_cast h₁
  have a₂ : (k : ℝ) < j := by exact_mod_cast h₂
  rw [gap_apply]
  simp only
  rcases le_or_gt x i with hx | hx
  · have b : (x : ℝ) ≤ i := by exact_mod_cast hx
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    have : ((j : ℝ) - k) * (i - x) + (k - i) * (j - x) - (j - i) * (k - x) = 0 := by ring
    rw [this]
    exact ⟨le_rfl, fun h => absurd h (lt_irrefl _), fun h => absurd h.1 (not_lt.mpr hx)⟩
  · rcases le_or_gt j x with hy | hy
    · have b : (j : ℝ) ≤ x := by exact_mod_cast hy
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      simp only [mul_zero, add_zero, sub_zero]
      exact ⟨le_rfl, fun h => absurd h (lt_irrefl _), fun h => absurd h.2 (not_lt.mpr hy)⟩
    · have b₁ : (i : ℝ) < x := by exact_mod_cast hx
      have b₂ : (x : ℝ) < j := by exact_mod_cast hy
      have : 0 < ((j : ℝ) - k) * max ((i : ℝ) - x) 0 + (k - i) * max ((j : ℝ) - x) 0 -
          (j - i) * max ((k : ℝ) - x) 0 := by
        rw [max_eq_right (by linarith : (i : ℝ) - x ≤ 0),
          max_eq_left (by linarith : 0 ≤ (j : ℝ) - x)]
        rcases le_total (k : ℝ) x with hk | hk
        · rw [max_eq_right (by linarith)]
          nlinarith [mul_pos (sub_pos.mpr a₁) (sub_pos.mpr b₂)]
        · rw [max_eq_left (by linarith)]
          nlinarith [mul_pos (sub_pos.mpr a₂) (sub_pos.mpr b₁)]
      exact ⟨this.le, fun _ => ⟨hx, hy⟩, fun _ => this⟩

/-- No two chords interleave. -/
private def Laminar (K : List (ℕ × ℕ)) : Prop :=
  ∀ c ∈ K, ∀ d ∈ K, ¬(c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2)

private theorem longest_absurd {A B : List (ℕ × ℕ)} (hA : Laminar A) (hB : Laminar B)
    (hd : ∀ c ∈ A, c ∉ B)
    (cov : ∀ x, (∃ c ∈ A, c.1 < x ∧ x < c.2) ↔ ∃ c ∈ B, c.1 < x ∧ x < c.2)
    {a b : ℕ} (hab : (a, b) ∈ A) (hlt : a + 1 < b) (hmax : ∀ c ∈ A, c.2 - c.1 ≤ b - a) :
    False := by
  have inside : ∀ c ∈ B, ∀ x, a < x → x < b → c.1 < x → x < c.2 → a ≤ c.1 ∧ c.2 ≤ b := by
    intro c hc x h₁ h₂ h₃ h₄
    constructor
    · by_contra hlt'
      obtain ⟨d, hdA, h₅, h₆⟩ := (cov a).mpr ⟨c, hc, by omega, by omega⟩
      have := hmax d hdA
      have := hA d hdA _ hab
      simp only at this
      omega
    · by_contra hlt'
      obtain ⟨d, hdA, h₅, h₆⟩ := (cov b).mpr ⟨c, hc, by omega, by omega⟩
      have := hmax d hdA
      have := hA _ hab d hdA
      simp only at this
      omega
  let S := (B.toFinset.filter fun c => c.1 = a ∧ a + 1 < c.2)
  have hS : S.Nonempty := by
    obtain ⟨c, hc, h₁, h₂⟩ := (cov (a + 1)).mp ⟨_, hab, by simp, hlt⟩
    have := inside c hc (a + 1) (by omega) hlt h₁ h₂
    exact ⟨c, by simp only [S, Finset.mem_filter, List.mem_toFinset]; exact ⟨hc, by omega, h₂⟩⟩
  obtain ⟨c, hcS, hcm⟩ := S.exists_max_image Prod.snd hS
  simp only [S, Finset.mem_filter, List.mem_toFinset] at hcS hcm
  obtain ⟨hcB, hca, hc2⟩ := hcS
  have h₁ := inside c hcB (a + 1) (by omega) hlt (by omega) hc2
  have hne : c.2 ≠ b := fun h => hd _ hab (by rwa [← hca, ← h])
  obtain ⟨d, hdB, h₂, h₃⟩ := (cov c.2).mp ⟨_, hab, by simp only; omega, by simp only; omega⟩
  have h₄ := inside d hdB c.2 (by omega) (by omega) h₂ h₃
  have h₅ := hB c hcB d hdB
  have h₆ := hcm d ⟨hdB, by omega, by omega⟩
  omega

private theorem cover_empty {A B : List (ℕ × ℕ)} (hA : Laminar A) (hB : Laminar B)
    (hd : ∀ c ∈ A, c ∉ B) (la : ∀ c ∈ A, c.1 + 1 < c.2) (lb : ∀ c ∈ B, c.1 + 1 < c.2)
    (cov : ∀ x, (∃ c ∈ A, c.1 < x ∧ x < c.2) ↔ ∃ c ∈ B, c.1 < x ∧ x < c.2) :
    (∀ c, c ∉ A) ∧ ∀ c, c ∉ B := by
  have key : ∀ {A B : List (ℕ × ℕ)}, Laminar A → Laminar B → (∀ c ∈ A, c ∉ B) →
      (∀ c ∈ A, c.1 + 1 < c.2) →
      (∀ x, (∃ c ∈ A, c.1 < x ∧ x < c.2) ↔ ∃ c ∈ B, c.1 < x ∧ x < c.2) → ∀ c, c ∉ A := by
    intro A B hA hB hd la cov c hc
    obtain ⟨m, hm, hmm⟩ := A.toFinset.exists_max_image (fun c => c.2 - c.1)
      ⟨c, List.mem_toFinset.mpr hc⟩
    rw [List.mem_toFinset] at hm
    exact longest_absurd hA hB hd cov (a := m.1) (b := m.2) hm (la m hm)
      fun c hc => hmm c (List.mem_toFinset.mpr hc)
  exact ⟨key hA hB hd la cov, key hB hA (fun c h h' => hd c h' h) lb fun x => (cov x).symm⟩

private theorem exists_heights {K L : List (ℕ × ℕ)} (hK : Laminar K) (hL : Laminar L)
    (hd : ∀ c ∈ K, c ∉ L) :
    ∃ y : ℕ → ℝ, (∀ c ∈ K, ∀ k, c.1 < k → k < c.2 → 0 < gap c k y) ∧
      ∀ c ∈ L, ∀ k, c.1 < k → k < c.2 → gap c k y < 0 := by
  classical
  let J (M : List (ℕ × ℕ)) := {t : {c // c ∈ M} × ℕ // t.1.val.1 < t.2 ∧ t.2 < t.1.val.2}
  have fin (M : List (ℕ × ℕ)) : Finite (J M) := by
    refine Finite.of_injective (β := {c // c ∈ M.toFinset} × Fin ((M.map Prod.snd).sum + 1))
      (fun t => (⟨t.1.1.1, List.mem_toFinset.mpr t.1.1.2⟩, ⟨t.1.2, ?_⟩)) ?_
    · have := List.single_le_sum (l := M.map Prod.snd) (by simp) t.1.1.1.2
        (List.mem_map_of_mem t.1.1.2)
      have := t.2.2
      omega
    · intro s t hst
      simp only [Prod.mk.injEq, Subtype.mk.injEq, Fin.mk.injEq] at hst
      exact Subtype.ext (Prod.ext (Subtype.ext hst.1) hst.2)
  have := fin K
  have := fin L
  have := Fintype.ofFinite (J K)
  have := Fintype.ofFinite (J L)
  obtain ⟨y, hy⟩ := gordan (ι := J K ⊕ J L)
    (Sum.elim (fun t => gap t.1.1.1 t.1.2) (fun t => -gap t.1.1.1 t.1.2)) (by
      intro w hw hs
      let A := K.filter fun c => decide (∃ t : J K, t.1.1.1 = c ∧ 0 < w (.inl t))
      let B := L.filter fun c => decide (∃ t : J L, t.1.1.1 = c ∧ 0 < w (.inr t))
      have mA (c) : c ∈ A ↔ ∃ t : J K, t.1.1.1 = c ∧ 0 < w (.inl t) := by
        simp only [A, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
        rintro ⟨t, rfl, -⟩
        exact t.1.1.2
      have mB (c) : c ∈ B ↔ ∃ t : J L, t.1.1.1 = c ∧ 0 < w (.inr t) := by
        simp only [B, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
        rintro ⟨t, rfl, -⟩
        exact t.1.1.2
      have pos {M : List (ℕ × ℕ)} [Fintype (J M)] (v : J M → ℝ) (hv : ∀ t, 0 ≤ v t) (x : ℕ) :
          0 < ∑ t, v t * gap t.1.1.1 t.1.2 (fun t => max ((t : ℝ) - x) 0) ↔
            ∃ t, 0 < v t ∧ t.1.1.1.1 < x ∧ x < t.1.1.1.2 := by
        have hr (t : J M) := gap_ramp t.2.1 t.2.2 x
        rw [Finset.sum_pos_iff_of_nonneg fun t _ => mul_nonneg (hv t) (hr t).1]
        refine exists_congr fun t => ?_
        rw [← (hr t).2]
        simp only [Finset.mem_univ, true_and]
        refine ⟨fun h => ?_, fun h => mul_pos h.1 h.2⟩
        refine ⟨(hv t).lt_of_ne fun e => ?_, (hr t).1.lt_of_ne fun e => ?_⟩
        · rw [← e, zero_mul] at h; exact lt_irrefl _ h
        · rw [← e, mul_zero] at h; exact lt_irrefl _ h
      have cov (x) : (∃ c ∈ A, c.1 < x ∧ x < c.2) ↔ ∃ c ∈ B, c.1 < x ∧ x < c.2 := by
        have h₁ := pos (fun t : J K => w (.inl t)) (fun t => hw _) x
        have h₂ := pos (fun t : J L => w (.inr t)) (fun t => hw _) x
        have h₃ := hs fun t => max ((t : ℝ) - x) 0
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply,
          mul_neg, Finset.sum_neg_distrib] at h₃
        rw [add_neg_eq_zero.mp h₃, h₂] at h₁
        constructor
        · rintro ⟨c, hc, hx⟩
          obtain ⟨t, rfl, ht⟩ := (mA c).mp hc
          obtain ⟨s, hs, hsx⟩ := h₁.mpr ⟨t, ht, hx⟩
          exact ⟨_, (mB _).mpr ⟨s, rfl, hs⟩, hsx⟩
        · rintro ⟨c, hc, hx⟩
          obtain ⟨t, rfl, ht⟩ := (mB c).mp hc
          obtain ⟨s, hs, hsx⟩ := h₁.mp ⟨t, ht, hx⟩
          exact ⟨_, (mA _).mpr ⟨s, rfl, hs⟩, hsx⟩
      have hAK : ∀ c ∈ A, c ∈ K := fun c hc => List.mem_of_mem_filter hc
      have hBL : ∀ c ∈ B, c ∈ L := fun c hc => List.mem_of_mem_filter hc
      have emp := cover_empty (A := A) (B := B)
        (fun c hc d hd => hK c (hAK c hc) d (hAK d hd))
        (fun c hc d hd => hL c (hBL c hc) d (hBL d hd))
        (fun c hc h => hd c (hAK c hc) (hBL c h))
        (fun c hc => by
          obtain ⟨t, rfl, -⟩ := (mA c).mp hc
          have := t.2
          omega)
        (fun c hc => by
          obtain ⟨t, rfl, -⟩ := (mB c).mp hc
          have := t.2
          omega) cov
      rintro (t | t)
      · by_contra hne
        exact emp.1 _ ((mA _).mpr ⟨t, rfl, (hw _).lt_of_ne (Ne.symm hne)⟩)
      · by_contra hne
        exact emp.2 _ ((mB _).mpr ⟨t, rfl, (hw _).lt_of_ne (Ne.symm hne)⟩))
  refine ⟨y, fun c hc k h₁ h₂ => ?_, fun c hc k h₁ h₂ => ?_⟩
  · exact hy (.inl ⟨(⟨c, hc⟩, k), h₁, h₂⟩)
  · simpa using hy (.inr ⟨(⟨c, hc⟩, k), h₁, h₂⟩)

/-! ### Drawing two pages without crossings -/

private theorem mem_segment_symm {a b P : ℝ × ℝ} (h : P ∈ SimpleGraph.Segment a b) :
    P ∈ SimpleGraph.Segment b a := by
  obtain ⟨t, h₀, h₁, hx, hy⟩ := h
  exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩

private theorem affine_pos {A B k j X : ℝ} (h₁ : k ≤ X) (h₂ : X ≤ j) (hk : 0 < A + B * k)
    (hj : 0 < A + B * j) : 0 < A + B * X := by
  rcases le_total 0 B with h | h
  · nlinarith
  · nlinarith

/-- The line through the ends of a chord, on which a given point of the chord lies. -/
private theorem chord_line {y : ℕ → ℝ} {c : ℕ × ℕ} (hc : c.1 < c.2) {P : ℝ × ℝ}
    (hP : P ∈ SimpleGraph.Segment ((c.1 : ℝ), y c.1) ((c.2 : ℝ), y c.2)) :
    ∃ α β : ℝ, y c.1 = α + β * c.1 ∧ y c.2 = α + β * c.2 ∧ P.2 = α + β * P.1 ∧
      (c.1 : ℝ) ≤ P.1 ∧ P.1 ≤ c.2 ∧
      ∀ k, (0 < (c.2 - k) * y c.1 + (k - c.1) * y c.2 - (c.2 - c.1) * y k →
          y k < α + β * k) ∧
        ((c.2 - k) * y c.1 + (k - c.1) * y c.2 - (c.2 - c.1) * y k < 0 → α + β * k < y k) := by
  obtain ⟨t, h₀, h₁, hx, hy⟩ := hP
  have hl : (0 : ℝ) < c.2 - c.1 := sub_pos.mpr (by exact_mod_cast hc)
  obtain ⟨β, hβ⟩ : ∃ β, β * ((c.2 : ℝ) - c.1) = y c.2 - y c.1 :=
    ⟨(y c.2 - y c.1) / (c.2 - c.1), div_mul_cancel₀ _ hl.ne'⟩
  simp only at hx hy
  refine ⟨y c.1 - β * c.1, β, by ring, by linarith, ?_, by nlinarith, by nlinarith,
    fun k => ?_⟩
  · rw [hx, hy, ← hβ]
    ring
  · have e : ((c.2 : ℝ) - k) * y c.1 + (k - c.1) * y c.2 - (c.2 - c.1) * y k =
        (c.2 - c.1) * (y c.1 - β * c.1 + β * k - y k) := by
      linear_combination -((k : ℝ) - c.1) * hβ
    rw [e]
    constructor
    · intro h
      by_contra hn
      push Not at hn
      nlinarith
    · intro h
      by_contra hn
      push Not at hn
      nlinarith

/-- Two chords drawn on the two pages meet only in a common end. -/
private theorem chords_meet {K L : List (ℕ × ℕ)} (hK : Laminar K) (hL : Laminar L)
    {y : ℕ → ℝ} (yK : ∀ c ∈ K, ∀ k, c.1 < k → k < c.2 → 0 < gap c k y)
    (yL : ∀ c ∈ L, ∀ k, c.1 < k → k < c.2 → gap c k y < 0) {c d : ℕ × ℕ}
    (hc : c ∈ K ∨ c ∈ L) (hd : d ∈ K ∨ d ∈ L) (lc : c.1 < c.2) (ld : d.1 < d.2) (hne : c ≠ d)
    {P : ℝ × ℝ} (hP : P ∈ SimpleGraph.Segment ((c.1 : ℝ), y c.1) ((c.2 : ℝ), y c.2))
    (hQ : P ∈ SimpleGraph.Segment ((d.1 : ℝ), y d.1) ((d.2 : ℝ), y d.2)) :
    ∃ m : ℕ, P = ((m : ℝ), y m) ∧ (m = c.1 ∨ m = c.2) ∧ (m = d.1 ∨ m = d.2) := by
  wlog hle : c.1 ≤ d.1 generalizing c d
  · obtain ⟨m, h₁, h₂, h₃⟩ := this hd hc ld lc hne.symm hQ hP (by omega)
    exact ⟨m, h₁, h₃, h₂⟩
  obtain ⟨α, β, c₁, c₂, cP, cl, cr, cg⟩ := chord_line lc hP
  obtain ⟨γ, δ, d₁, d₂, dP, dl, dr, dg⟩ := chord_line ld hQ
  have eq : α + β * P.1 = γ + δ * P.1 := cP.symm.trans dP
  -- The strict position of a vertex between the ends of a chord.
  have offc : ∀ k : ℕ, c.1 < k → k < c.2 → y k ≠ α + β * k := fun k h₁ h₂ => by
    rcases hc with hc | hc
    · exact ((cg k).1 (yK c hc k h₁ h₂)).ne
    · exact ((cg k).2 (yL c hc k h₁ h₂)).ne'
  have offd : ∀ k : ℕ, d.1 < k → k < d.2 → y k ≠ γ + δ * k := fun k h₁ h₂ => by
    rcases hd with hd | hd
    · exact ((dg k).1 (yK d hd k h₁ h₂)).ne
    · exact ((dg k).2 (yL d hd k h₁ h₂)).ne'
  -- Two lines through a common vertex meet only there, or they coincide.
  have common : ∀ m : ℕ, y m = α + β * m → y m = γ + δ * m →
      P = ((m : ℝ), y m) ∨ (α = γ ∧ β = δ) := by
    intro m h₁ h₂
    have : (β - δ) * (P.1 - m) = 0 := by linear_combination eq - h₂ + h₁
    rcases mul_eq_zero.mp this with h | h
    · right
      have hb : β = δ := sub_eq_zero.mp h
      subst hb
      exact ⟨by linarith, rfl⟩
    · left
      have hx : P.1 = m := sub_eq_zero.mp h
      exact Prod.ext hx (by rw [cP, hx, h₁])
  rcases hle.eq_or_lt with h | h
  · rcases common c.1 c₁ (h ▸ d₁) with hp | ⟨rfl, rfl⟩
    · exact ⟨c.1, hp, .inl rfl, .inl h⟩
    · rcases lt_trichotomy c.2 d.2 with h' | h' | h'
      · exact absurd c₂ (offd c.2 (by omega) h')
      · exact absurd (Prod.ext h h') hne
      · exact absurd d₂ (offc d.2 (by omega) h')
  · rcases lt_trichotomy c.2 d.1 with h' | h' | h'
    · have : (c.2 : ℝ) < d.1 := by exact_mod_cast h'
      linarith
    · refine ⟨c.2, Prod.ext (le_antisymm cr (h' ▸ dl)) ?_, .inr rfl, .inl h'⟩
      rw [cP, c₂, le_antisymm cr (h' ▸ dl)]
    · rcases lt_trichotomy d.2 c.2 with h'' | h'' | h''
      · exfalso
        rcases hc with hc | hc
        · have a₁ := (cg _).1 (yK c hc d.1 h h')
          have a₂ := (cg _).1 (yK c hc d.2 (by omega) h'')
          have := affine_pos (A := α - γ) (B := β - δ) dl dr (by linarith) (by linarith)
          linarith
        · have a₁ := (cg _).2 (yL c hc d.1 h h')
          have a₂ := (cg _).2 (yL c hc d.2 (by omega) h'')
          have := affine_pos (A := γ - α) (B := δ - β) dl dr (by linarith) (by linarith)
          linarith
      · rcases common c.2 c₂ (h'' ▸ d₂) with hp | ⟨rfl, rfl⟩
        · exact ⟨c.2, hp, .inr rfl, .inr h''.symm⟩
        · exact absurd d₁ (offc d.1 h h')
      · exfalso
        rcases hc with hc | hc <;> rcases hd with hd | hd
        · exact hK c hc d hd ⟨h, h', h''⟩
        · have a₁ := (cg _).1 (yK c hc d.1 h h')
          have a₂ := (dg _).2 (yL d hd c.2 h' h'')
          have := affine_pos (A := α - γ) (B := β - δ) dl cr (by linarith) (by linarith)
          linarith
        · have a₁ := (cg _).2 (yL c hc d.1 h h')
          have a₂ := (dg _).1 (yK d hd c.2 h' h'')
          have := affine_pos (A := γ - α) (B := δ - β) dl cr (by linarith) (by linarith)
          linarith
        · exact hL c hc d hd ⟨h, h', h''⟩

/-- A graph whose edges lie on two pages without interleaving is straight-line planar. -/
private theorem planar_of_pages {V : Type*} {G : SimpleGraph V} {K L : List (ℕ × ℕ)}
    (hK : Laminar K) (hL : Laminar L) (hd : ∀ c ∈ K, c ∉ L) (pos : V → ℕ)
    (hpos : Function.Injective pos)
    (hG : ∀ ⦃u v⦄, G.Adj u v → pos u < pos v → (pos u, pos v) ∈ K ∨ (pos u, pos v) ∈ L) :
    G.IsPlanar := by
  obtain ⟨y, yK, yL⟩ := exists_heights hK hL hd
  let f (v : V) : ℝ × ℝ := ((pos v : ℝ), y (pos v))
  have hf : Function.Injective f := fun u v h =>
    hpos (Nat.cast_injective (R := ℝ) (congrArg Prod.fst h))
  have chord : ∀ ⦃u v⦄, G.Adj u v → ∃ c : ℕ × ℕ, (c ∈ K ∨ c ∈ L) ∧ c.1 < c.2 ∧
      (c = (pos u, pos v) ∨ c = (pos v, pos u)) ∧
      ∀ P ∈ SimpleGraph.Segment (f u) (f v),
        P ∈ SimpleGraph.Segment ((c.1 : ℝ), y c.1) ((c.2 : ℝ), y c.2) := by
    intro u v h
    rcases lt_or_gt_of_ne (hpos.ne h.ne) with hlt | hlt
    · exact ⟨_, hG h hlt, hlt, .inl rfl, fun _ hP => hP⟩
    · exact ⟨_, hG h.symm hlt, hlt, .inr rfl, fun _ hP => mem_segment_symm hP⟩
  refine .inr ⟨f, hf, fun u v h => hf.ne h.ne, ?_⟩
  rintro u v u' v' h h' hne P ⟨hP, hQ⟩
  obtain ⟨c, hc, lc, ec, sc⟩ := chord h
  obtain ⟨d, hd, ld, ed, sd⟩ := chord h'
  have hcd : c ≠ d := by
    rintro rfl
    apply hne
    rcases ec with rfl | rfl <;> rcases ed with e | e <;>
      simp only [Prod.mk.injEq, hpos.eq_iff] at e <;> obtain ⟨rfl, rfl⟩ := e
    · rfl
    · exact Set.pair_comm _ _
    · exact Set.pair_comm _ _
    · rfl
  obtain ⟨m, rfl, h₁, h₂⟩ := chords_meet hK hL yK yL hc hd lc ld hcd (sc P hP) (sd P hQ)
  constructor
  · rcases ec with rfl | rfl <;> rcases h₁ with rfl | rfl <;> simp [f]
  · rcases ed with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp [f]

/-! ### Segments modulo two -/

/-- The point `R` lies strictly below the segment `PQ`. -/
private def Below (P Q R : ℝ × ℝ) : Prop :=
  (P.1 < R.1 ∧ R.1 < Q.1 ∧ (Q.1 - P.1) * R.2 < (Q.1 - R.1) * P.2 + (R.1 - P.1) * Q.2) ∨
    (Q.1 < R.1 ∧ R.1 < P.1 ∧ (P.1 - Q.1) * R.2 < (P.1 - R.1) * Q.2 + (R.1 - Q.1) * P.2)

/-- The point `R` lies strictly above the segment `PQ`. -/
private def Above (P Q R : ℝ × ℝ) : Prop :=
  (P.1 < R.1 ∧ R.1 < Q.1 ∧ (Q.1 - R.1) * P.2 + (R.1 - P.1) * Q.2 < (Q.1 - P.1) * R.2) ∨
    (Q.1 < R.1 ∧ R.1 < P.1 ∧ (P.1 - R.1) * Q.2 + (R.1 - Q.1) * P.2 < (P.1 - Q.1) * R.2)

open Classical in
/-- The truth value of a proposition modulo two. -/
private noncomputable def bit (p : Prop) : ZMod 2 := if p then 1 else 0

private theorem bit_true {p : Prop} (h : p) : bit p = 1 := ite_eq_left h

private theorem bit_false {p : Prop} (h : ¬p) : bit p = 0 := ite_eq_right h

private theorem bit_congr {p q : Prop} (h : p ↔ q) : bit p = bit q := by rw [propext h]

private theorem add_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

private theorem below_comm (P Q R : ℝ × ℝ) : Below P Q R ↔ Below Q P R := or_comm

private theorem above_comm (P Q R : ℝ × ℝ) : Above P Q R ↔ Above Q P R := or_comm

private theorem slopes {P Q : ℝ × ℝ} (h : P.1 < Q.1) :
    ∃ α β : ℝ, P.2 = α + β * P.1 ∧ Q.2 = α + β * Q.1 ∧
      (∀ R, Below P Q R ↔ P.1 < R.1 ∧ R.1 < Q.1 ∧ R.2 < α + β * R.1) ∧
      (∀ R, Above P Q R ↔ P.1 < R.1 ∧ R.1 < Q.1 ∧ α + β * R.1 < R.2) ∧
      ∀ X, P.1 ≤ X → X ≤ Q.1 → (X, α + β * X) ∈ SimpleGraph.Segment P Q := by
  have hl : 0 < Q.1 - P.1 := sub_pos.mpr h
  obtain ⟨β, hβ⟩ : ∃ β, β * (Q.1 - P.1) = Q.2 - P.2 :=
    ⟨(Q.2 - P.2) / (Q.1 - P.1), div_mul_cancel₀ _ hl.ne'⟩
  have e (R : ℝ × ℝ) : (Q.1 - R.1) * P.2 + (R.1 - P.1) * Q.2 =
      (Q.1 - P.1) * (P.2 - β * P.1 + β * R.1) := by
    linear_combination -(R.1 - P.1) * hβ
  refine ⟨P.2 - β * P.1, β, by ring, by linarith, fun R => ?_, fun R => ?_, fun X h₁ h₂ => ?_⟩
  · unfold Below
    rw [or_iff_left (fun h' => by linarith [h'.1, h'.2.1]), e, mul_lt_mul_iff_right₀ hl]
  · unfold Above
    rw [or_iff_left (fun h' => by linarith [h'.1, h'.2.1]), e, mul_lt_mul_iff_right₀ hl]
  · have ht : (X - P.1) / (Q.1 - P.1) * (Q.1 - P.1) = X - P.1 := div_mul_cancel₀ _ hl.ne'
    refine ⟨(X - P.1) / (Q.1 - P.1), div_nonneg (by linarith) hl.le,
      (div_le_one hl).mpr (by linarith), by simp only; linarith, ?_⟩
    simp only
    rw [← hβ]
    linear_combination -β * ht

private theorem same_sign {A B l r : ℝ} (hlr : l ≤ r) (h : ∀ X, l ≤ X → X ≤ r → A + B * X ≠ 0) :
    0 < A + B * l ↔ 0 < A + B * r := by
  have key : ∀ u v : ℝ, l ≤ u → u ≤ r → l ≤ v → v ≤ r → 0 < A + B * u → 0 < A + B * v := by
    intro u v hu hu' hv hv' h₁
    by_contra h₂
    have h₃ : A + B * v < 0 := (not_lt.mp h₂).lt_of_ne (h v hv hv')
    have hB : B ≠ 0 := by rintro rfl; linarith
    have hz : A + B * (-A / B) = 0 := by field_simp; ring
    refine h (-A / B) ?_ ?_ hz
    · rcases lt_or_gt_of_ne hB with hB | hB
      · have : u ≤ -A / B := by rw [le_div_iff_of_neg hB]; linarith
        linarith
      · have : v ≤ -A / B := by rw [le_div_iff₀ hB]; linarith
        linarith
    · rcases lt_or_gt_of_ne hB with hB | hB
      · have : -A / B ≤ v := by rw [div_le_iff_of_neg hB]; linarith
        linarith
      · have : -A / B ≤ u := by rw [div_le_iff₀ hB]; linarith
        linarith
  exact ⟨key l r le_rfl hlr hlr le_rfl, key r l hlr le_rfl le_rfl hlr⟩

/-- Disjoint segments have an even number of ends below, respectively above, each other. -/
private theorem balance {P Q R S : ℝ × ℝ} (h₁ : P.1 ≠ Q.1) (h₂ : R.1 ≠ S.1) (h₃ : P.1 ≠ R.1)
    (h₄ : P.1 ≠ S.1) (h₅ : Q.1 ≠ R.1) (h₆ : Q.1 ≠ S.1)
    (hd : ∀ X ∈ SimpleGraph.Segment P Q, X ∉ SimpleGraph.Segment R S) :
    bit (Below P Q R) + bit (Below P Q S) + bit (Above R S P) + bit (Above R S Q) = 0 := by
  wlog hPQ : P.1 < Q.1 generalizing P Q
  · have := this h₁.symm h₅ h₆ h₃ h₄ (fun X hX => hd X (mem_segment_symm hX))
      ((not_lt.mp hPQ).lt_of_ne h₁.symm)
    rw [below_comm P Q R, below_comm P Q S]
    linear_combination this
  wlog hRS : R.1 < S.1 generalizing R S
  · have := this h₂.symm h₄ h₃ h₆ h₅ (fun X hX hX' => hd X hX (mem_segment_symm hX'))
      ((not_lt.mp hRS).lt_of_ne h₂.symm)
    rw [above_comm R S P, above_comm R S Q]
    linear_combination this
  obtain ⟨α, β, eP, eQ, hB, -, sP⟩ := slopes hPQ
  obtain ⟨γ, δ, eR, eS, -, hA, sR⟩ := slopes hRS
  have off : ∀ X, P.1 ≤ X → X ≤ Q.1 → R.1 ≤ X → X ≤ S.1 → α - γ + (β - δ) * X ≠ 0 := by
    intro X a₁ a₂ a₃ a₄ h
    have e : α + β * X = γ + δ * X := by linear_combination h
    exact hd _ (sP X a₁ a₂) (e ▸ sR X a₃ a₄)
  rw [bit_congr (hB R), bit_congr (hB S), bit_congr (hA P), bit_congr (hA Q), eP, eQ, eR, eS]
  rcases lt_or_gt_of_ne h₅ with a | a
  · rw [bit_false (by intro h; linarith [h.2.1]), bit_false (by intro h; linarith [h.2.1]),
      bit_false (by intro h; linarith [h.1]), bit_false (by intro h; linarith [h.1])]
    simp
  rcases lt_or_gt_of_ne h₄ with b | b
  swap
  · rw [bit_false (by intro h; linarith [h.1]), bit_false (by intro h; linarith [h.1]),
      bit_false (by intro h; linarith [h.2.1]), bit_false (by intro h; linarith [h.2.1])]
    simp
  rcases lt_or_gt_of_ne h₃ with c | c <;> rcases lt_or_gt_of_ne h₆ with d | d
  · have := same_sign (A := α - γ) (B := β - δ) a.le fun X k₁ k₂ =>
      off X (by linarith) k₂ k₁ (by linarith)
    rw [bit_false (p := P.1 < S.1 ∧ _) (by intro h; linarith [h.2.1]),
      bit_false (p := R.1 < P.1 ∧ _) (by intro h; linarith [h.1]),
      bit_congr (q := 0 < α - γ + (β - δ) * R.1)
        ⟨fun h => by linarith [h.2.2], fun h => ⟨c, a, by linarith⟩⟩,
      bit_congr (p := R.1 < Q.1 ∧ _) (q := 0 < α - γ + (β - δ) * R.1)
        (Iff.trans ⟨fun h => by linarith [h.2.2], fun h => ⟨a, d, by linarith⟩⟩ this.symm)]
    linear_combination add_self (bit (0 < α - γ + (β - δ) * R.1))
  · have := same_sign (A := α - γ) (B := β - δ) hRS.le fun X k₁ k₂ =>
      off X (by linarith) (by linarith) k₁ k₂
    rw [bit_false (p := R.1 < P.1 ∧ _) (by intro h; linarith [h.1]),
      bit_false (p := R.1 < Q.1 ∧ _) (by intro h; linarith [h.2.1]),
      bit_congr (q := 0 < α - γ + (β - δ) * R.1)
        ⟨fun h => by linarith [h.2.2], fun h => ⟨c, a, by linarith⟩⟩,
      bit_congr (p := P.1 < S.1 ∧ _) (q := 0 < α - γ + (β - δ) * R.1)
        (Iff.trans ⟨fun h => by linarith [h.2.2], fun h => ⟨b, d, by linarith⟩⟩ this.symm)]
    linear_combination add_self (bit (0 < α - γ + (β - δ) * R.1))
  · have := same_sign (A := α - γ) (B := β - δ) hPQ.le fun X k₁ k₂ =>
      off X k₁ k₂ (by linarith) (by linarith)
    rw [bit_false (p := P.1 < R.1 ∧ _) (by intro h; linarith [h.1]),
      bit_false (p := P.1 < S.1 ∧ _) (by intro h; linarith [h.2.1]),
      bit_congr (q := 0 < α - γ + (β - δ) * P.1)
        ⟨fun h => by linarith [h.2.2], fun h => ⟨c, b, by linarith⟩⟩,
      bit_congr (p := R.1 < Q.1 ∧ _) (q := 0 < α - γ + (β - δ) * P.1)
        (Iff.trans ⟨fun h => by linarith [h.2.2], fun h => ⟨a, d, by linarith⟩⟩ this.symm)]
    linear_combination add_self (bit (0 < α - γ + (β - δ) * P.1))
  · have := same_sign (A := α - γ) (B := β - δ) b.le fun X k₁ k₂ =>
      off X k₁ (by linarith) (by linarith) k₂
    rw [bit_false (p := P.1 < R.1 ∧ _) (by intro h; linarith [h.1]),
      bit_false (p := R.1 < Q.1 ∧ _) (by intro h; linarith [h.2.1]),
      bit_congr (p := R.1 < P.1 ∧ _) (q := 0 < α - γ + (β - δ) * P.1)
        ⟨fun h => by linarith [h.2.2], fun h => ⟨c, b, by linarith⟩⟩,
      bit_congr (q := 0 < α - γ + (β - δ) * P.1)
        (Iff.trans ⟨fun h => by linarith [h.2.2], fun h => ⟨b, d, by linarith⟩⟩ this.symm)]
    linear_combination add_self (bit (0 < α - γ + (β - δ) * P.1))

private theorem beside {P Q R : ℝ × ℝ} (h : P.1 ≠ Q.1) (hR : R ∉ SimpleGraph.Segment P Q) :
    bit (Below P Q R) + bit (Above P Q R) =
      bit (P.1 < R.1 ∧ R.1 < Q.1 ∨ Q.1 < R.1 ∧ R.1 < P.1) := by
  wlog hPQ : P.1 < Q.1 generalizing P Q
  · have := this h.symm (fun h' => hR (mem_segment_symm h')) ((not_lt.mp hPQ).lt_of_ne h.symm)
    rwa [below_comm, above_comm, or_comm]
  obtain ⟨α, β, -, -, hB, hA, sP⟩ := slopes hPQ
  rw [bit_congr (hB R), bit_congr (hA R)]
  by_cases hb : P.1 < R.1 ∧ R.1 < Q.1
  · rw [bit_true (p := _ ∨ _) (.inl hb)]
    have hne : R.2 ≠ α + β * R.1 := fun e => hR (by
      have := sP R.1 hb.1.le hb.2.le
      rwa [← e] at this)
    rcases lt_or_gt_of_ne hne with e | e
    · rw [bit_true ⟨hb.1, hb.2, e⟩, bit_false (fun h' => lt_asymm h'.2.2 e), add_zero]
    · rw [bit_true (p := _ ∧ _ ∧ α + β * R.1 < _) ⟨hb.1, hb.2, e⟩,
        bit_false (fun h' => lt_asymm h'.2.2 e), zero_add]
  · rw [bit_false (fun h' => hb ⟨h'.1, h'.2.1⟩), bit_false (fun h' => hb ⟨h'.1, h'.2.1⟩),
      bit_false (by
        rintro (h' | h')
        · exact hb h'
        · linarith [h'.1, h'.2]), add_zero]

/-- At a common end, exactly the relative position of two segments on one side matters. -/
private theorem turning {P Q R : ℝ × ℝ} (h₁ : P.1 ≠ Q.1) (h₂ : P.1 ≠ R.1) (h₃ : Q.1 ≠ R.1)
    (hR : R ∉ SimpleGraph.Segment P Q) (hQ : Q ∉ SimpleGraph.Segment P R) :
    bit (Below P Q R) + bit (Above P R Q) + (bit (Below P R Q) + bit (Above P Q R)) =
      bit (Q.1 < P.1 ↔ R.1 < P.1) := by
  have e₁ := beside h₁ hR
  have e₂ := beside h₂ hQ
  have : bit (P.1 < R.1 ∧ R.1 < Q.1 ∨ Q.1 < R.1 ∧ R.1 < P.1) +
      bit (P.1 < Q.1 ∧ Q.1 < R.1 ∨ R.1 < Q.1 ∧ Q.1 < P.1) = bit (Q.1 < P.1 ↔ R.1 < P.1) := by
    rcases lt_or_gt_of_ne h₁ with a | a <;> rcases lt_or_gt_of_ne h₂ with b | b <;>
      rcases lt_or_gt_of_ne h₃ with c | c <;>
      first
      | (exfalso; linarith)
      | simp [bit, a, b, c, a.not_gt, b.not_gt, c.not_gt]
  linear_combination e₁ + e₂ + this

private theorem three_sides (p q r : Prop) : bit (p ↔ q) + bit (p ↔ r) + bit (q ↔ r) = 1 := by
  have h : (1 : ZMod 2) + 1 + 1 = 1 := by decide
  by_cases a : p <;> by_cases b : q <;> by_cases c : r <;> simp [bit, a, b, c, h]

/-! ### Chords of a drawn circuit -/

private theorem telescope (f : ℕ → ZMod 2) {a b : ℕ} (h : a ≤ b) :
    ∑ i ∈ Ico a b, (f i + f (i + 1)) + f a + f b = 0 := by
  induction b, h using Nat.le_induction with
  | base => simpa using add_self (f a)
  | succ b hb ih =>
    rw [Finset.sum_Ico_succ_top hb]
    linear_combination ih + add_self (f b) - add_self (f b) + add_self (f (b + 1))

/-- The pairing of two edges: ends of the second below the first, and of the first above the
second. -/
private def pairing (U D : ℕ → ℕ → ℕ → ZMod 2) (u v p q : ℕ) : ZMod 2 :=
  U u v p + U u v q + D p q u + D p q v

/-- Two closed walks, each an interval of the cycle closed by an edge, pair to zero. -/
private theorem closed_pairing (U D : ℕ → ℕ → ℕ → ZMod 2) {a b x y : ℕ} (hab : a ≤ b)
    (hxy : x ≤ y) :
    ∑ j ∈ Ico x y, ∑ i ∈ Ico a b, pairing U D i (i + 1) j (j + 1) +
      ∑ j ∈ Ico x y, pairing U D a b j (j + 1) +
      ∑ i ∈ Ico a b, pairing U D i (i + 1) x y + pairing U D a b x y = 0 := by
  let w (q : ℕ) : ZMod 2 := ∑ i ∈ Ico a b, U i (i + 1) q + U a b q
  have e (p q : ℕ) : ∑ i ∈ Ico a b, pairing U D i (i + 1) p q + pairing U D a b p q =
      w p + w q := by
    have := telescope (D p q) hab
    simp only [w, pairing, Finset.sum_add_distrib] at this ⊢
    linear_combination this
  have h := telescope w hxy
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => e j (j + 1)]
  linear_combination h + e x y

private theorem level_sub {x b : ℕ} (h : x < b) (T : ℕ → ZMod 2) :
    ∑ i ∈ range (b + 1), T i = ∑ i ∈ range (x + 1), T i + ∑ i ∈ Ico (x + 1) b, T i + T b := by
  rw [Finset.sum_range_succ, Finset.sum_range_add_sum_Ico _ (by omega)]

section
variable {N : ℕ} {Adj : ℕ → ℕ → Prop} {U D S : ℕ → ℕ → ℕ → ZMod 2}

/-- The local crossing of two edges at a common end. -/
private def corner (U D : ℕ → ℕ → ℕ → ZMod 2) (u v q : ℕ) : ZMod 2 := U u v q + D u q v

/-- What the pairing needs to know about a crossing-free drawing. -/
private structure Drawn (N : ℕ) (Adj : ℕ → ℕ → Prop) (U D S : ℕ → ℕ → ℕ → ZMod 2) : Prop where
  path : ∀ i < N, Adj i (i + 1)
  close : Adj 0 N
  u₀ : ∀ u v, U u v u = 0
  d₀ : ∀ u v, D u v u = 0
  us : ∀ u v w, U u v w = U v u w
  ds : ∀ u v w, D u v w = D v u w
  bal : ∀ u v p q, u ≤ N → v ≤ N → p ≤ N → q ≤ N → u ≠ v → p ≠ q → u ≠ p → u ≠ q → v ≠ p →
    v ≠ q → Adj u v → Adj p q → pairing U D u v p q = 0
  turn : ∀ u v q, u ≤ N → v ≤ N → q ≤ N → u ≠ v → u ≠ q → v ≠ q → Adj u v → Adj u q →
    corner U D u v q + corner U D u q v = S u v q
  three : ∀ u v q r, S u v q + S u v r + S u q r = 1
  symm : ∀ u v, Adj u v → Adj v u

variable (H : Drawn N Adj U D S)
include H

private theorem Drawn.u₁ (u v : ℕ) : U u v v = 0 := by rw [H.us, H.u₀]

private theorem Drawn.d₁ (u v : ℕ) : D u v v = 0 := by rw [H.ds, H.d₀]

private theorem Drawn.path_pairing {i j : ℕ} (hi : i < N) (hj : j < N) :
    pairing U D i (i + 1) j (j + 1) =
      (if j = i + 1 then corner U D j (j - 1) (j + 1) else 0) +
        (if j + 1 = i then corner U D i (i + 1) (i - 1) else 0) := by
  by_cases h₁ : j = i + 1
  · subst h₁
    rw [ite_eq_left rfl, ite_eq_right (by omega), pairing, corner, H.u₁, H.d₀, H.us]
    simp
  by_cases h₂ : j + 1 = i
  · subst h₂
    rw [ite_eq_right h₁, ite_eq_left rfl, pairing, corner, H.u₀, H.d₁, H.ds j]
    simp
  rw [ite_eq_right h₁, ite_eq_right h₂, add_zero]
  by_cases h₃ : i = j
  · subst h₃
    simp [pairing, H.u₀, H.u₁, H.d₀, H.d₁]
  exact H.bal _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h₃
    (Ne.symm h₂) (Ne.symm h₁) (by omega) (H.path i hi) (H.path j hj)

/-- The sum of the corners along the part of the second closed walk on the first one. -/
private theorem Drawn.path_sum {a b x y : ℕ} (hb : b ≤ N) (hy : y ≤ N) (hax : a < x) :
    ∑ j ∈ Ico x y, ∑ i ∈ Ico a b, pairing U D i (i + 1) j (j + 1) =
      ∑ j ∈ Ico x y, ((if j ≤ b then corner U D j (j - 1) (j + 1) else 0) +
        if j + 1 < b then corner U D (j + 1) (j + 1 + 1) j else 0) := by
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  rw [Finset.sum_congr rfl fun i hi => H.path_pairing (i := i) (j := j)
    (by rw [Finset.mem_Ico] at hi; omega) (by omega), Finset.sum_add_distrib]
  congr 1
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq, Finset.mem_Ico]
    exact if_congr (by omega) rfl rfl
  · simp only [Finset.sum_ite_eq, Finset.mem_Ico, Nat.add_sub_cancel]
    exact if_congr (by omega) rfl rfl

/-- The pairing of a chord with the path sees only the two neighbours of each end. -/
private theorem Drawn.end_pairing {a b : ℕ} (hb : 0 < b) (hbN : b < N) (hab : a ≠ b)
    (h₁ : a + 1 ≠ b) (h₂ : b + 1 ≠ a) (h : Adj a b) :
    pairing U D a b (b - 1) b = corner U D b a (b - 1) ∧
      pairing U D a b b (b + 1) = corner U D b a (b + 1) ∧
      pairing U D (b - 1) b a b = corner U D b (b - 1) a ∧
      pairing U D b (b + 1) a b = corner U D b (b + 1) a := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pairing, corner, H.u₁, H.d₁, H.us a, H.ds b]; ring
  · rw [pairing, corner, H.u₁, H.d₀, H.us a]; ring
  · rw [pairing, corner, H.u₁, H.d₁, H.us b, H.ds a]; ring
  · rw [pairing, corner, H.u₀, H.d₁, H.ds a]; ring

/-- The side of the cycle on which the edge from `u` to `v` leaves `u`, seen locally. -/
private def side (U D : ℕ → ℕ → ℕ → ZMod 2) (u v : ℕ) : ZMod 2 :=
  corner U D u (u - 1) (u + 1) + corner U D u (u - 1) v + corner U D u (u + 1) v

/-- The local side plus the parity of `S i (i - 1) (i + 1)` for `0 ≤ i ≤ u` (with `0 - 1 = 0`). -/
private def level (U D S : ℕ → ℕ → ℕ → ZMod 2) (u v : ℕ) : ZMod 2 :=
  side U D u v + ∑ i ∈ range (u + 1), S i (i - 1) (i + 1)

private theorem Drawn.turn_path {v : ℕ} (h₀ : 0 < v) (h₁ : v < N) :
    corner U D v (v - 1) (v + 1) + corner U D v (v + 1) (v - 1) = S v (v - 1) (v + 1) := by
  obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
  exact H.turn _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (H.symm _ _ (H.path _ (by omega))) (H.path _ h₁)

/-- Interleaving chords leave the cycle on different sides. -/
private theorem Drawn.cross {a x b y : ℕ} (h₁ : a < x) (h₂ : x < b) (h₃ : b < y) (h₄ : y ≤ N)
    (hab : Adj a b) (hxy : Adj x y) : level U D S x y + level U D S b a = 1 := by
  have Z := closed_pairing U D (show a ≤ b by omega) (show x ≤ y by omega)
  have E₁ : ∑ j ∈ Ico x y, pairing U D a b j (j + 1) =
      corner U D b a (b - 1) + corner U D b a (b + 1) := by
    have e := H.end_pairing (a := a) (b := b) (by omega) (by omega) (by omega)
      (by omega) (by omega) hab
    rw [Finset.sum_eq_add_of_mem (b - 1) b (Finset.mem_Ico.mpr (by omega))
        (Finset.mem_Ico.mpr (by omega)) (by omega),
      Nat.sub_add_cancel (by omega), e.1, e.2.1]
    intro j hj hne
    rw [Finset.mem_Ico] at hj
    exact H.bal _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hab (H.path j (by omega))
  have E₂ : ∑ i ∈ Ico a b, pairing U D i (i + 1) x y =
      corner U D x (x - 1) y + corner U D x (x + 1) y := by
    have e := H.end_pairing (a := y) (b := x) (by omega) (by omega) (by omega)
      (by omega) (by omega) (H.symm _ _ hxy)
    have sw (i : ℕ) : pairing U D i (i + 1) x y = pairing U D i (i + 1) y x := by
      rw [pairing, pairing, H.ds x, H.ds x]; ring
    rw [Finset.sum_eq_add_of_mem (x - 1) x (Finset.mem_Ico.mpr (by omega))
        (Finset.mem_Ico.mpr (by omega)) (by omega),
      sw, sw, Nat.sub_add_cancel (by omega), e.2.2.1, e.2.2.2]
    intro j hj hne
    rw [Finset.mem_Ico] at hj
    exact H.bal _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (H.path j (by omega)) hxy
  have E₃ : pairing U D a b x y = 0 := H.bal _ _ _ _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hab hxy
  have E₄ : ∑ j ∈ Ico x y, ∑ i ∈ Ico a b, pairing U D i (i + 1) j (j + 1) =
      corner U D x (x - 1) (x + 1) + ∑ v ∈ Ico (x + 1) b, S v (v - 1) (v + 1) +
        corner U D b (b - 1) (b + 1) := by
    rw [H.path_sum (by omega) h₄ h₁, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter,
      show (Ico x y).filter (fun j => j ≤ b) = Ico x (b + 1) by ext; simp; omega,
      show (Ico x y).filter (fun j => j + 1 < b) = Ico x (b - 1) by ext; simp; omega,
      Finset.sum_Ico_succ_top (by omega), Finset.sum_eq_sum_Ico_succ_bot h₂]
    have e := Finset.sum_Ico_add' (fun v => corner U D v (v + 1) (v - 1)) x (b - 1) 1
    simp only [Nat.add_sub_cancel] at e
    rw [e, Nat.sub_add_cancel (by omega), ← Finset.sum_congr rfl fun v hv => H.turn_path
      (v := v) (by rw [Finset.mem_Ico] at hv; omega) (by rw [Finset.mem_Ico] at hv; omega),
      Finset.sum_add_distrib]
    ring
  rw [E₁, E₂, E₃, E₄] at Z
  have adj₁ : Adj b (b - 1) := H.symm _ _ (by
    have := H.path (b - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this)
  have t₁ := H.turn b a (b - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (H.symm _ _ hab) adj₁
  have t₂ := H.turn b a (b + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (H.symm _ _ hab) (H.path b (by omega))
  have t₃ := H.three b a (b - 1) (b + 1)
  have l := level_sub h₂ fun i => S i (i - 1) (i + 1)
  simp only [level, side]
  rw [l]
  have two : (2 : ZMod 2) = 0 := rfl
  generalize ∑ i ∈ range (x + 1), S i (i - 1) (i + 1) = T at *
  generalize ∑ i ∈ Ico (x + 1) b, S i (i - 1) (i + 1) = R at *
  linear_combination Z + t₁ + t₂ + t₃ + (T - corner U D b a (b - 1) - corner U D b a (b + 1)) * two

/-- Both ends of a chord agree on its side. -/
private theorem Drawn.agree {a b : ℕ} (h₁ : 0 < a) (h₂ : a + 1 < b) (h₃ : b < N) (hab : Adj a b) :
    level U D S a b + level U D S b a = 0 := by
  have Z := closed_pairing U D (Nat.zero_le N) (show a ≤ b by omega)
  have E₁ : ∑ j ∈ Ico a b, pairing U D 0 N j (j + 1) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    exact H.bal _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) H.close (H.path j (by omega))
  have E₂ : ∑ i ∈ Ico 0 N, pairing U D i (i + 1) a b =
      corner U D a (a - 1) b + corner U D a (a + 1) b +
        (corner U D b (b - 1) a + corner U D b (b + 1) a) := by
    have e := H.end_pairing (a := b) (b := a) (by omega) (by omega) (by omega)
      (by omega) (by omega) (H.symm _ _ hab)
    have e' := H.end_pairing (a := a) (b := b) (by omega) (by omega) (by omega)
      (by omega) (by omega) hab
    have sw (i : ℕ) : pairing U D i (i + 1) a b = pairing U D i (i + 1) b a := by
      rw [pairing, pairing, H.ds a, H.ds a]; ring
    rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le (a + 1)) (show a + 1 ≤ N by omega),
      Finset.sum_eq_add_of_mem (a - 1) a (Finset.mem_Ico.mpr (by omega))
        (Finset.mem_Ico.mpr (by omega)) (by omega),
      Finset.sum_eq_add_of_mem (b - 1) b (Finset.mem_Ico.mpr (by omega))
        (Finset.mem_Ico.mpr (by omega)) (by omega),
      sw (a - 1), sw a, Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega),
      e.2.2.1, e.2.2.2, e'.2.2.1, e'.2.2.2]
    · intro j hj hne
      rw [Finset.mem_Ico] at hj
      exact H.bal _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (H.path j (by omega)) hab
    · intro j hj hne
      rw [Finset.mem_Ico] at hj
      exact H.bal _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (H.path j (by omega)) hab
  have E₃ : pairing U D 0 N a b = 0 := H.bal _ _ _ _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) H.close hab
  have E₄ : ∑ j ∈ Ico a b, ∑ i ∈ Ico 0 N, pairing U D i (i + 1) j (j + 1) =
      corner U D a (a - 1) (a + 1) + ∑ v ∈ Ico (a + 1) b, S v (v - 1) (v + 1) +
        corner U D b (b + 1) (b - 1) := by
    rw [H.path_sum le_rfl (by omega) h₁, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter,
      show (Ico a b).filter (fun j => j ≤ N) = Ico a b by ext; simp; omega,
      show (Ico a b).filter (fun j => j + 1 < N) = Ico a b by ext; simp; omega,
      Finset.sum_eq_sum_Ico_succ_bot (show a < b by omega)]
    have e := Finset.sum_Ico_add' (fun v => corner U D v (v + 1) (v - 1)) a b 1
    simp only [Nat.add_sub_cancel] at e
    rw [e, Finset.sum_Ico_succ_top (by omega), ← Finset.sum_congr rfl fun v hv => H.turn_path
      (v := v) (by rw [Finset.mem_Ico] at hv; omega) (by rw [Finset.mem_Ico] at hv; omega),
      Finset.sum_add_distrib]
    ring
  rw [E₁, E₂, E₃, E₄] at Z
  have t := H.turn_path (v := b) (by omega) h₃
  have l := level_sub (show a < b by omega) fun i => S i (i - 1) (i + 1)
  simp only [level, side]
  rw [l]
  have two : (2 : ZMod 2) = 0 := rfl
  generalize ∑ i ∈ range (a + 1), S i (i - 1) (i + 1) = T at *
  generalize ∑ i ∈ Ico (a + 1) b, S i (i - 1) (i + 1) = R at *
  linear_combination Z - t + (T + corner U D b (b - 1) (b + 1)) * two

/-- The chords of a drawn Hamiltonian cycle have two sides, and interleaving chords lie on
different sides. -/
private theorem Drawn.colours : ∃ col : ℕ → ℕ → ZMod 2, ∀ a x b y, a < x → x < b → b < y → y ≤ N →
    Adj a b → Adj x y → col x y ≠ col a b := by
  refine ⟨fun a b => if b < N then level U D S b a else level U D S a b, ?_⟩
  intro a x b y h₁ h₂ h₃ h₄ hab hxy he
  have c := H.cross h₁ h₂ h₃ h₄ hab hxy
  simp only at he
  rw [ite_eq_left (show b < N by omega)] at he
  have e : (if y < N then level U D S y x else level U D S x y) = level U D S x y := by
    split_ifs with hy
    · exact (eq_neg_of_add_eq_zero_right (H.agree (by omega) (by omega) hy hxy)).trans
        (ZMod.neg_eq_self_mod_two _)
    · rfl
  rw [e] at he
  rw [he, add_self] at c
  exact zero_ne_one c

end

/-! ### Two pages from a drawing -/

/-- Finitely many distinct points have distinct first coordinates after a shear. -/
private theorem exists_shear {N : ℕ} (p : ℕ → ℝ × ℝ) (hp : ∀ i ≤ N, ∀ j ≤ N, i ≠ j → p i ≠ p j) :
    ∃ ε : ℝ, ∀ i ≤ N, ∀ j ≤ N, i ≠ j →
      (p i).1 + ε * (p i).2 ≠ (p j).1 + ε * (p j).2 := by
  classical
  obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset
    ((range (N + 1) ×ˢ range (N + 1)).image fun t =>
      ((p t.2).1 - (p t.1).1) / ((p t.1).2 - (p t.2).2))
  refine ⟨ε, fun i hi j hj hij he => ?_⟩
  by_cases hy : (p i).2 = (p j).2
  · rw [hy] at he
    exact hp i hi j hj hij (Prod.ext (add_right_cancel he) hy)
  · refine hε (Finset.mem_image.mpr ⟨(i, j), by simp; omega, ?_⟩)
    rw [div_eq_iff (sub_ne_zero.mpr hy)]
    linear_combination -he

/-- In a planar graph the chords of a Hamiltonian cycle can be put on two pages. -/
private theorem exists_colours {V : Type*} {G : SimpleGraph V} (hG : G.IsPlanar) {N : ℕ} (c : ℕ → V)
    (hc : ∀ i ≤ N, ∀ j ≤ N, c i = c j → i = j) (path : ∀ i < N, G.Adj (c i) (c (i + 1)))
    (close : G.Adj (c 0) (c N)) :
    ∃ col : ℕ → ℕ → ZMod 2, ∀ a x b y, a < x → x < b → b < y → y ≤ N →
      G.Adj (c a) (c b) → G.Adj (c x) (c y) → col x y ≠ col a b := by
  obtain ⟨f, hf, -, hcross⟩ := hG.resolve_left (not_not_intro ⟨c 0⟩)
  obtain ⟨ε, hε⟩ := exists_shear (N := N) (fun i => f (c i)) fun i hi j hj hij h =>
    hij (hc i hi j hj (hf h))
  let g (i : ℕ) : ℝ × ℝ := ((f (c i)).1 + ε * (f (c i)).2, (f (c i)).2)
  have back {i j : ℕ} {P : ℝ × ℝ} (h : P ∈ SimpleGraph.Segment (g i) (g j)) :
      (P.1 - ε * P.2, P.2) ∈ SimpleGraph.Segment (f (c i)) (f (c j)) := by
    obtain ⟨t, h₀, h₁, hx, hy⟩ := h
    simp only [g] at hx hy
    refine ⟨t, h₀, h₁, ?_, hy⟩
    simp only
    rw [hx, hy]
    ring
  have hg (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) (hij : i ≠ j) : (g i).1 ≠ (g j).1 :=
    hε i hi j hj hij
  have ne {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hij : i ≠ j) : f (c i) ≠ f (c j) := fun h =>
    hij (hc i hi j hj (hf h))
  -- Edges without a common end are disjoint.
  have disjoint {u v p q : ℕ} (hu : u ≤ N) (hv : v ≤ N) (hp : p ≤ N) (hq : q ≤ N)
      (h₁ : u ≠ p) (h₂ : u ≠ q) (h₃ : v ≠ p) (h₄ : v ≠ q) (huv : G.Adj (c u) (c v))
      (hpq : G.Adj (c p) (c q)) : ∀ P ∈ SimpleGraph.Segment (g u) (g v),
        P ∉ SimpleGraph.Segment (g p) (g q) := by
    intro P hP hQ
    have hs : ({c u, c v} : Set V) ≠ {c p, c q} := by
      intro h
      have : c u ∈ ({c p, c q} : Set V) := h ▸ Set.mem_insert _ _
      rcases this with h | h
      · exact h₁ (hc u hu p hp h)
      · exact h₂ (hc u hu q hq h)
    obtain ⟨h₅, h₆⟩ := hcross huv hpq hs ⟨back hP, back hQ⟩
    rcases h₅ with h₅ | h₅ <;> rcases h₆ with h₆ | h₆
    · exact ne hu hp h₁ (h₅.symm.trans h₆)
    · exact ne hu hq h₂ (h₅.symm.trans h₆)
    · exact ne hv hp h₃ (h₅.symm.trans h₆)
    · exact ne hv hq h₄ (h₅.symm.trans h₆)
  -- An end of one edge does not lie on another edge with the same other end.
  have apart {u v q : ℕ} (hu : u ≤ N) (hv : v ≤ N) (hq : q ≤ N) (h₁ : u ≠ q) (h₂ : v ≠ q)
      (huv : G.Adj (c u) (c v)) (huq : G.Adj (c u) (c q)) :
      g q ∉ SimpleGraph.Segment (g u) (g v) := by
    intro hP
    have hs : ({c u, c v} : Set V) ≠ {c u, c q} := by
      intro h
      have : c q ∈ ({c u, c v} : Set V) := h ▸ Set.mem_insert_of_mem _ rfl
      rcases this with h | h
      · exact h₁ (hc q hq u hu h).symm
      · exact h₂ (hc q hq v hv h).symm
    have hQ : g q ∈ SimpleGraph.Segment (g u) (g q) :=
      ⟨1, zero_le_one, le_rfl, by ring, by ring⟩
    obtain ⟨h₅, -⟩ := hcross huv huq hs ⟨back hP, back hQ⟩
    have e : ((g q).1 - ε * (g q).2, (g q).2) = f (c q) :=
      Prod.ext (by simp only [g]; ring) rfl
    rw [e] at h₅
    rcases h₅ with h₅ | h₅
    · exact ne hq hu h₁.symm h₅
    · exact ne hq hv h₂.symm h₅
  refine Drawn.colours (N := N) (Adj := fun i j => G.Adj (c i) (c j))
    (U := fun u v p => bit (Below (g u) (g v) (g p)))
    (D := fun u v p => bit (Above (g u) (g v) (g p)))
    (S := fun u v q => bit ((g v).1 < (g u).1 ↔ (g q).1 < (g u).1)) ?_
  exact
    { path := path
      close := close
      u₀ := fun u v => bit_false (by
        rintro (h | h)
        · exact lt_irrefl _ h.1
        · exact lt_irrefl _ h.2.1)
      d₀ := fun u v => bit_false (by
        rintro (h | h)
        · exact lt_irrefl _ h.1
        · exact lt_irrefl _ h.2.1)
      us := fun u v w => bit_congr (below_comm _ _ _)
      ds := fun u v w => bit_congr (above_comm _ _ _)
      bal := fun u v p q hu hv hp hq h₁ h₂ h₃ h₄ h₅ h₆ huv hpq =>
        balance (hg _ _ hu hv h₁) (hg _ _ hp hq h₂) (hg _ _ hu hp h₃) (hg _ _ hu hq h₄)
          (hg _ _ hv hp h₅) (hg _ _ hv hq h₆) (disjoint hu hv hp hq h₃ h₄ h₅ h₆ huv hpq)
      turn := fun u v q hu hv hq h₁ h₂ h₃ huv huq =>
        turning (hg _ _ hu hv h₁) (hg _ _ hu hq h₂) (hg _ _ hv hq h₃)
          (apart hu hv hq h₂ h₃ huv huq) (apart hu hq hv h₁ h₃.symm huq huv)
      three := fun u v q r => three_sides _ _ _
      symm := fun u v h => h.symm }

/-! ### Certificates -/

private abbrev Pairs := List (ℕ × ℕ)

/-- A certificate pairs each vertex with its position on the circuit and lists the chords of the
two pages by the positions of their ends. -/
private abbrev Certificate := Pairs × Pairs × Pairs

/-- Among any three arcs with a common head, or with a common tail, two coincide. -/
private def Small (E : Pairs) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E,
    ¬(a.2 = b.2 ∧ b.2 = c.2) ∧ ¬(a.1 = b.1 ∧ b.1 = c.1) ∨ a = b ∨ b = c ∨ a = c

/-- The pairs in `R` number the vertices along a directed Hamiltonian circuit. -/
private def Cyclic (n : ℕ) (E R : Pairs) : Prop :=
  (∀ a ∈ R, a.1 < n ∧ a.2 < n) ∧ (∀ a ∈ R, ∀ b ∈ R, (a.1 = b.1 ↔ a.2 = b.2)) ∧
    (∃ a ∈ R, a.2 = 0) ∧
    ∀ a ∈ R, ∃ b ∈ R, (a.1, b.1) ∈ E ∧ (a.2 + 1 = b.2 ∨ a.2 + 1 = n ∧ b.2 = 0)

/-- The arc `e` joins the vertices recorded in `a` and `b`, in some direction. -/
private def Joins (e a b : ℕ × ℕ) : Prop :=
  a.1 = e.1 ∧ b.1 = e.2 ∨ a.1 = e.2 ∧ b.1 = e.1

/-- Every arc is a chord of one of two disjoint pages, neither with interleaving chords. -/
private def Pages (E R K L : Pairs) : Prop :=
  Laminar K ∧ Laminar L ∧ (∀ c ∈ K, c ∉ L) ∧
    ∀ e ∈ E, ∀ a ∈ R, ∀ b ∈ R, Joins e a b → a.2 < b.2 → (a.2, b.2) ∈ K ∨ (a.2, b.2) ∈ L

private def Accept (i : PlanarDegreeTwoDirectedHamiltonianCircuitInstance) (T : Certificate) :
    Prop :=
  HamiltonianCycleDirected.WellFormed i ∧ Small i.2 ∧ Cyclic i.1 i.2 T.1 ∧
    Pages i.2 T.1 T.2.1 T.2.2

private theorem filter_le_two {E : Pairs} (hE : E.Nodup) (p : ℕ × ℕ → Bool) :
    (E.filter p).length ≤ 2 ↔
      ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, p a → p b → p c → a = b ∨ b = c ∨ a = c := by
  constructor
  · intro h a ha b hb c hc pa pb pc
    by_contra hne
    push Not at hne
    have hn : [a, b, c].Nodup := by simp [hne]
    have hs : [a, b, c] ⊆ E.filter p := by simp [*]
    have := (List.subperm_of_subset hn hs).length_le
    simp only [List.length_cons, List.length_nil] at this
    omega
  · intro h
    have hn := hE.filter p
    have hm : ∀ a ∈ E.filter p, a ∈ E ∧ p a := fun a ha => by simpa using ha
    match hl : E.filter p with
    | [] | [_] | [_, _] => simp
    | a :: b :: c :: l =>
      rw [hl] at hn hm
      have ha := hm a (by simp)
      have hb := hm b (by simp)
      have hc := hm c (by simp)
      have := h a ha.1 b hb.1 c hc.1 ha.2 hb.2 hc.2
      simp only [List.nodup_cons, List.mem_cons, not_or] at hn
      tauto

private theorem small_iff {n : ℕ} {E : Pairs} (hE : E.Nodup)
    (hr : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    Small E ↔ ∀ v < n, (E.filter fun a => a.2 = v).length ≤ 2 ∧
      (E.filter fun a => a.1 = v).length ≤ 2 := by
  simp only [filter_le_two hE, decide_eq_true_eq]
  constructor
  · intro h v _
    constructor <;> intro a ha b hb c hc h₁ h₂ h₃ <;> have := h a ha b hb c hc
    · exact this.resolve_left fun h' => h'.1 ⟨h₁.trans h₂.symm, h₂.trans h₃.symm⟩
    · exact this.resolve_left fun h' => h'.2 ⟨h₁.trans h₂.symm, h₂.trans h₃.symm⟩
  · intro h a ha b hb c hc
    by_cases h₁ : a.2 = b.2 ∧ b.2 = c.2
    · exact .inr ((h b.2 (hr b hb).2.1).1 a ha b hb c hc h₁.1 rfl h₁.2.symm)
    by_cases h₂ : a.1 = b.1 ∧ b.1 = c.1
    · exact .inr ((h b.1 (hr b hb).1).2 a ha b hb c hc h₂.1 rfl h₂.2.symm)
    exact .inl ⟨h₁, h₂⟩

private theorem sound {i : PlanarDegreeTwoDirectedHamiltonianCircuitInstance} {T : Certificate}
    (h : Accept i T) :
    WellFormed i ∧ PlanarDegreeTwoDirectedHamiltonianCircuitFeasible i := by
  obtain ⟨n, E⟩ := i
  obtain ⟨R, K, L⟩ := T
  obtain ⟨hw, hs, ⟨hR, hf, ⟨z, hz, hz₀⟩, hstep⟩, hK, hL, hd, hc⟩ := h
  simp only at hw hs hR hf hstep hK hL hd hc hz
  -- Following the arcs from position zero reaches every position.
  have reach : ∀ p < n, ∃ u, (u, p) ∈ R := by
    intro p
    induction p with
    | zero => exact fun _ => ⟨z.1, by rwa [← hz₀]⟩
    | succ p ih =>
      intro hp
      obtain ⟨u, hu⟩ := ih (by omega)
      obtain ⟨b, hb, -, h | h⟩ := hstep _ hu
      · exact ⟨b.1, by simpa only [h] using hb⟩
      · simp only at h
        omega
  choose! u hu using reach
  have uinj : ∀ p < n, ∀ q < n, u p = u q → p = q := fun p hp q hq h =>
    (hf _ (hu p hp) _ (hu q hq)).mp h
  have usurj : ∀ v < n, ∃ p < n, u p = v := by
    intro v hv
    let U (p : Fin n) : Fin n := ⟨u p, (hR _ (hu p p.isLt)).1⟩
    have hU : Function.Injective U := fun p q h =>
      Fin.ext (uinj p p.isLt q q.isLt (congrArg Fin.val h))
    obtain ⟨p, hp⟩ := Finite.surjective_of_injective hU ⟨v, hv⟩
    exact ⟨p, p.isLt, congrArg Fin.val hp⟩
  choose! pos hpos₁ hpos₂ using usurj
  have hpos : ∀ v < n, (v, pos v) ∈ R := fun v hv => by
    have := hu (pos v) (hpos₁ v hv)
    rwa [hpos₂ v hv] at this
  refine ⟨⟨hw, ?_, (small_iff hw.2.1 hw.2.2).mp hs⟩, (List.range n).map u, ?_, by simp, ?_, ?_⟩
  · refine planar_of_pages (V := Fin n) hK hL hd (fun v => pos v) (fun v w h => ?_) ?_
    · exact Fin.ext ((hf _ (hpos v v.isLt) _ (hpos w w.isLt)).mpr h)
    · rintro v w ⟨-, h | h⟩ hlt
      · exact hc _ h _ (hpos v v.isLt) _ (hpos w w.isLt) (.inl ⟨rfl, rfl⟩) hlt
      · exact hc _ h _ (hpos v v.isLt) _ (hpos w w.isLt) (.inr ⟨rfl, rfl⟩) hlt
  · refine List.Nodup.map_on (fun p hp q hq h => ?_) List.nodup_range
    exact uinj p (List.mem_range.mp hp) q (List.mem_range.mp hq) h
  · intro v hv
    exact List.mem_map.mpr ⟨pos v, List.mem_range.mpr (hpos₁ v hv), hpos₂ v hv⟩
  · intro j hj
    simp only at hj
    have hj' : (j + 1) % n < n := Nat.mod_lt _ (by omega)
    obtain ⟨b, hb, ha, h⟩ := hstep _ (hu j hj)
    have e : b.2 = (j + 1) % n := by
      rcases h with h | h
      · have := (hR b hb).2
        simp only at h
        rw [Nat.mod_eq_of_lt (by omega), h]
      · simp only at h
        rw [h.1, Nat.mod_self, h.2]
    have e' : b.1 = u ((j + 1) % n) := (hf _ hb _ (hu _ hj')).mpr e
    have g (p : ℕ) (hp : p < n) : ((List.range n).map u).getD p 0 = u p := by
      simp [List.getD, hp]
    simp only [HamiltonianCycleDirected.DAdj, List.contains_iff_mem]
    rw [g j hj, g _ hj', ← e']
    exact ha

private theorem complete {i : PlanarDegreeTwoDirectedHamiltonianCircuitInstance}
    (hw : WellFormed i) (hf : PlanarDegreeTwoDirectedHamiltonianCircuitFeasible i) :
    ∃ T : Certificate, Accept i T ∧
      (∀ M ∈ [T.1, T.2.1, T.2.2], M.length ≤ i.2.length ∧ ∀ a ∈ M, a.1 < i.1 ∧ a.2 < i.1) := by
  obtain ⟨n, E⟩ := i
  obtain ⟨hw, hG, hdeg⟩ := hw
  obtain ⟨C, hCn, hCl, hCm, hCa⟩ := hf
  simp only [HamiltonianCycleDirected.DAdj, List.contains_iff_mem] at hdeg hCl hCm hCa
  have hn : 0 < n := hw.1
  have hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := hw.2.2
  have hperm : (List.range n).Perm C :=
    (List.subperm_of_subset List.nodup_range fun v hv =>
      hCm v (List.mem_range.mp hv)).perm_of_length_le (by simp [hCl])
  have hlt : ∀ v ∈ C, v < n := fun v hv => List.mem_range.mp (hperm.mem_iff.mpr hv)
  let c (j : ℕ) : ℕ := C.getD j 0
  have hc (j : ℕ) (hj : j < n) : c j = C[j]'(hCl ▸ hj) := by
    simp [c, List.getD, hCl, hj]
  have hcn (j : ℕ) : c j < n := by
    by_cases hj : j < n
    · rw [hc j hj]
      exact hlt _ (List.getElem_mem _)
    · simpa [c, List.getD, List.getElem?_eq_none (show C.length ≤ j by omega)] using hn
  have cinj : ∀ p < n, ∀ q < n, c p = c q → p = q := by
    intro p hp q hq h
    rw [hc p hp, hc q hq] at h
    exact (hCn.getElem_inj_iff).mp h
  let pos (v : ℕ) : ℕ := C.idxOf v
  have posn (v : ℕ) (hv : v < n) : pos v < n := hCl ▸ List.idxOf_lt_length_of_mem (hCm v hv)
  have cpos (v : ℕ) (hv : v < n) : c (pos v) = v := by
    rw [hc _ (posn v hv)]
    exact List.getElem_idxOf _
  have posc (p : ℕ) (hp : p < n) : pos (c p) = p :=
    cinj _ (posn _ (hcn p)) _ hp (cpos _ (hcn p))
  -- The crossing-free drawing splits the chords of the circuit into two pages.
  obtain ⟨col, hcol⟩ := exists_colours (N := n - 1) hG (fun j => ⟨c j, hcn j⟩)
    (fun p hp q hq h => cinj p (by omega) q (by omega) (congrArg Fin.val h))
    (fun j hj => by
      have h := hCa j (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at h
      exact ⟨fun e => (hE _ h).2.2 (congrArg Fin.val e), .inl h⟩)
    (by
      have h := hCa (n - 1) (by omega)
      rw [Nat.sub_add_cancel hn, Nat.mod_self] at h
      exact ⟨fun e => (hE _ h).2.2 (congrArg Fin.val e).symm, .inr h⟩)
  let q (e : ℕ × ℕ) : ℕ × ℕ := (min (pos e.1) (pos e.2), max (pos e.1) (pos e.2))
  have hq : ∀ e ∈ E, (q e).1 < n ∧ (q e).2 < n ∧
      (UnderlyingGraph (n, E)).Adj ⟨c (q e).1, hcn _⟩ ⟨c (q e).2, hcn _⟩ := by
    intro e he
    obtain ⟨h₁, h₂, h₃⟩ := hE e he
    have p₁ := posn _ h₁
    have p₂ := posn _ h₂
    refine ⟨by simp only [q]; omega, by simp only [q]; omega, ?_⟩
    rcases le_total (pos e.1) (pos e.2) with h | h
    · simp only [q, min_eq_left h, max_eq_right h, cpos _ h₁, cpos _ h₂]
      exact ⟨fun h' => h₃ (congrArg Fin.val h'), .inl he⟩
    · simp only [q, min_eq_right h, max_eq_left h, cpos _ h₁, cpos _ h₂]
      exact ⟨fun h' => h₃ (congrArg Fin.val h').symm, .inr he⟩
  let R : Pairs := (List.range n).map fun p => (c p, p)
  let K : Pairs := (E.map q).filter fun d => decide (col d.1 d.2 = 0)
  let L : Pairs := (E.map q).filter fun d => decide (col d.1 d.2 ≠ 0)
  have mR (a) : a ∈ R ↔ a.2 < n ∧ a.1 = c a.2 := by
    simp only [R, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp, rfl⟩
    · rintro ⟨hp, h⟩
      exact ⟨a.2, hp, Prod.ext h.symm rfl⟩
  have mK (d) : d ∈ K ↔ (∃ e ∈ E, q e = d) ∧ col d.1 d.2 = 0 := by
    simp [K]
  have mL (d) : d ∈ L ↔ (∃ e ∈ E, q e = d) ∧ col d.1 d.2 ≠ 0 := by
    simp [L]
  have lam : ∀ {M : Pairs}, (∀ d ∈ M, ∃ e ∈ E, q e = d) →
      (∀ d ∈ M, ∀ d' ∈ M, col d.1 d.2 = col d'.1 d'.2) → Laminar M := by
    intro M hM hcM d hd d' hd' ⟨h₁, h₂, h₃⟩
    obtain ⟨e, he, rfl⟩ := hM d hd
    obtain ⟨e', he', rfl⟩ := hM d' hd'
    have := (hq e' he').2.1
    exact hcol _ _ _ _ h₁ h₂ h₃ (by omega) (hq e he).2.2 (hq e' he').2.2 (hcM _ hd' _ hd)
  have two : ∀ s t : ZMod 2, s ≠ 0 → t ≠ 0 → s = t := by decide
  refine ⟨(R, K, L), ⟨hw, (small_iff hw.2.1 hw.2.2).mpr hdeg, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
    ?_⟩
  · intro a ha
    obtain ⟨h₁, h₂⟩ := (mR a).mp ha
    exact ⟨h₂ ▸ hcn _, h₁⟩
  · intro a ha b hb
    obtain ⟨h₁, h₂⟩ := (mR a).mp ha
    obtain ⟨h₃, h₄⟩ := (mR b).mp hb
    rw [h₂, h₄]
    exact ⟨cinj _ h₁ _ h₃, fun h => by rw [h]⟩
  · exact ⟨(c 0, 0), (mR _).mpr ⟨hn, rfl⟩, rfl⟩
  · intro a ha
    obtain ⟨h₁, h₂⟩ := (mR a).mp ha
    refine ⟨(c ((a.2 + 1) % n), (a.2 + 1) % n), (mR _).mpr ⟨Nat.mod_lt _ hn, rfl⟩, ?_, ?_⟩
    · rw [h₂]
      exact hCa _ h₁
    · by_cases h : a.2 + 1 = n
      · exact .inr ⟨h, by simp only [h, Nat.mod_self]⟩
      · exact .inl (Nat.mod_eq_of_lt (by omega)).symm
  · exact lam (fun d hd => ((mK d).mp hd).1) fun d hd d' hd' =>
      ((mK d).mp hd).2.trans ((mK d').mp hd').2.symm
  · exact lam (fun d hd => ((mL d).mp hd).1) fun d hd d' hd' =>
      two _ _ ((mL d).mp hd).2 ((mL d').mp hd').2
  · exact fun d hd hd' => ((mL d).mp hd').2 ((mK d).mp hd).2
  · intro e he a ha b hb hj hab
    obtain ⟨h₁, h₂⟩ := (mR a).mp ha
    obtain ⟨h₃, h₄⟩ := (mR b).mp hb
    have hqe : q e = (a.2, b.2) := by
      rcases hj with ⟨h₅, h₆⟩ | ⟨h₅, h₆⟩ <;>
        simp only [q, ← h₅, ← h₆, h₂, h₄, posc _ h₁, posc _ h₃]
      · rw [min_eq_left hab.le, max_eq_right hab.le]
      · rw [min_eq_right hab.le, max_eq_left hab.le]
    by_cases h : col a.2 b.2 = 0
    · exact .inl ((mK _).mpr ⟨⟨e, he, hqe⟩, h⟩)
    · exact .inr ((mL _).mpr ⟨⟨e, he, hqe⟩, h⟩)
  · have hRE : R.length ≤ E.length := by
      let A : Pairs := (List.range n).map fun j => (c j, c ((j + 1) % n))
      have hA : A.Nodup := List.Nodup.map_on (fun p hp q hq h =>
        cinj p (List.mem_range.mp hp) q (List.mem_range.mp hq) (Prod.mk.inj h).1)
        List.nodup_range
      have hAE : A ⊆ E := by
        intro a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
        exact hCa j (List.mem_range.mp hj)
      simpa [A, R] using (List.subperm_of_subset hA hAE).length_le
    have hKE : K.length ≤ E.length := (List.length_filter_le _ _).trans (by simp)
    have hLE : L.length ≤ E.length := (List.length_filter_le _ _).trans (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro M (rfl | rfl | rfl)
    · refine ⟨hRE, fun a ha => ?_⟩
      obtain ⟨h₁, h₂⟩ := (mR a).mp ha
      exact ⟨h₂ ▸ hcn _, h₁⟩
    · refine ⟨hKE, fun a ha => ?_⟩
      obtain ⟨⟨e, he, rfl⟩, -⟩ := (mK a).mp ha
      exact ⟨(hq e he).1, (hq e he).2.1⟩
    · refine ⟨hLE, fun a ha => ?_⟩
      obtain ⟨⟨e, he, rfl⟩, -⟩ := (mL a).mp ha
      exact ⟨(hq e he).1, (hq e he).2.1⟩

private theorem short {n : ℕ} {E : Pairs} {T : Certificate} {x : List Bool}
    (hx : bitDecode x = some (n, E))
    (h : ∀ M ∈ [T.1, T.2.1, T.2.2], M.length ≤ E.length ∧ ∀ a ∈ M, a.1 < n ∧ a.2 < n) :
    (bitEncode T).length ≤ 47 * (x.length + 1) ^ 2 := by
  have hE := decoded_snd_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have he : decodeNat p = n := Option.some.inj hp
    have := size_decodeNat_le p
    rw [he] at this
    rw [List.length_append, length_delimit]
    omega
  have bound (M : Pairs) (hM : M ∈ [T.1, T.2.1, T.2.2]) :
      (bitEncode M).length ≤ x.length * (9 * (x.length + 1)) := by
    obtain ⟨hl, hv⟩ := h M hM
    refine (length_encode_pairs_le M n.size n.size fun a ha =>
      ⟨Nat.size_le_size (hv a ha).1.le, Nat.size_le_size (hv a ha).2.le⟩).trans ?_
    exact Nat.mul_le_mul (hl.trans hE) (by omega)
  have h₁ := bound T.1 (by simp)
  have h₂ := bound T.2.1 (by simp)
  have h₃ := bound T.2.2 (by simp)
  change (delimit (bitEncode T.1) ++ (delimit (bitEncode T.2.1) ++ bitEncode T.2.2)).length ≤ _
  rw [List.length_append, List.length_append, length_delimit, length_delimit]
  nlinarith

/-! ### Verification on the original encodings -/

private structure RawLeaf where
  eqN : List Bool → List Bool → Bool
  ltN : List Bool → List Bool → Bool
  smallRaw₃ : List Bool → List Bool → Bool
  apartRaw : List Bool → List Bool → Bool
  nextRaw : List Bool → List Bool → Bool
  stepRaw : List Bool → List Bool → Bool
  pageRaw₃ : List Bool → List Bool → Bool
  pageRaw₂ : List Bool → List Bool → Bool
  pageRaw₁ : List Bool → List Bool → Bool

private def rawLeaf : RawLeaf :=
  let eqN (a b : List Bool) : Bool := decide (decodeNat a = decodeNat b)
  let ltN (a b : List Bool) : Bool := decide (decodeNat a < decodeNat b)
  let sameRaw (a b : List Bool) : Bool :=
    eqN (firstFrame a) (firstFrame b) && eqN (afterFrame a) (afterFrame b)
  let smallRaw₃ (c d : List Bool) : Bool :=
    let a := firstFrame c
    let b := afterFrame c
    !(eqN (afterFrame a) (afterFrame b) && eqN (afterFrame b) (afterFrame d)) &&
        !(eqN (firstFrame a) (firstFrame b) && eqN (firstFrame b) (firstFrame d)) ||
      (sameRaw a b || (sameRaw b d || sameRaw a d))
  let apartRaw (c d : List Bool) : Bool :=
    !(ltN (firstFrame c) (firstFrame d) &&
      (ltN (firstFrame d) (afterFrame c) && ltN (afterFrame c) (afterFrame d)))
  let nextRaw (c b : List Bool) : Bool :=
    let N := firstFrame c
    let E := firstFrame (afterFrame c)
    let a := afterFrame (afterFrame c)
    arcRaw E (firstFrame a) (firstFrame b) &&
      (decide (decodeNat (afterFrame a) + 1 = decodeNat (afterFrame b)) ||
        (decide (decodeNat (afterFrame a) + 1 = decodeNat N) && eqN (afterFrame b) []))
  let stepRaw (c a : List Bool) : Bool :=
    anyF nextRaw (delimit (firstFrame c) ++ (delimit (firstFrame (afterFrame c)) ++ a))
      (afterFrame (afterFrame c))
  let pageRaw₃ (c b : List Bool) : Bool :=
    let K := firstFrame c
    let L := firstFrame (afterFrame c)
    let e := firstFrame (afterFrame (afterFrame c))
    let a := afterFrame (afterFrame (afterFrame c))
    !((eqN (firstFrame a) (firstFrame e) && eqN (firstFrame b) (afterFrame e) ||
          eqN (firstFrame a) (afterFrame e) && eqN (firstFrame b) (firstFrame e)) &&
        ltN (afterFrame a) (afterFrame b)) ||
      (arcRaw K (afterFrame a) (afterFrame b) || arcRaw L (afterFrame a) (afterFrame b))
  let pageRaw₂ (c a : List Bool) : Bool :=
    let K := firstFrame (afterFrame c)
    let L := firstFrame (afterFrame (afterFrame c))
    let e := afterFrame (afterFrame (afterFrame c))
    allF pageRaw₃ (delimit K ++ (delimit L ++ (delimit e ++ a))) (firstFrame c)
  let pageRaw₁ (c e : List Bool) : Bool :=
    let R := firstFrame c
    let K := firstFrame (afterFrame c)
    let L := afterFrame (afterFrame c)
    allF pageRaw₂ (delimit R ++ (delimit K ++ (delimit L ++ e))) R
  { eqN, ltN, smallRaw₃, apartRaw, nextRaw, stepRaw, pageRaw₃, pageRaw₂, pageRaw₁ }

private def sameRaw (a b : List Bool) : Bool :=
  rawLeaf.eqN (firstFrame a) (firstFrame b) && rawLeaf.eqN (afterFrame a) (afterFrame b)

private def smallRaw₂ (c b : List Bool) : Bool :=
  allF rawLeaf.smallRaw₃ (delimit (afterFrame c) ++ b) (firstFrame c)

private def smallRaw₁ (E a : List Bool) : Bool := allF smallRaw₂ (delimit E ++ a) E

/-- Test every ordered pair of entries of a list. -/
private def pairsRaw (P : List Bool → List Bool → Bool) (X : List Bool) : Bool :=
  allF (fun X a => allF P a X) X X

private def agreeRaw (a b : List Bool) : Bool :=
  rawLeaf.eqN (firstFrame a) (firstFrame b) == rawLeaf.eqN (afterFrame a) (afterFrame b)

private def rangeRaw (N a : List Bool) : Bool :=
  rawLeaf.ltN (firstFrame a) N && rawLeaf.ltN (afterFrame a) N

private def zeroRaw (_ a : List Bool) : Bool := rawLeaf.eqN (afterFrame a) []

private def absentRaw (L c : List Bool) : Bool := !arcRaw L (firstFrame c) (afterFrame c)

private def graphRaw (N E : List Bool) : Bool :=
  (rawLeaf.ltN [] N && (nodupRaw false E && allF arcOkRaw N E)) && allF smallRaw₁ E E

private def cyclicRaw (N E R : List Bool) : Bool :=
  allF rangeRaw N R && (pairsRaw agreeRaw R &&
    (anyF zeroRaw [] R && allF rawLeaf.stepRaw (delimit N ++ (delimit E ++ R)) R))

private def pagesRaw (E R K L : List Bool) : Bool :=
  pairsRaw rawLeaf.apartRaw K && (pairsRaw rawLeaf.apartRaw L &&
    (allF absentRaw L K && allF rawLeaf.pageRaw₁ (delimit R ++ (delimit K ++ L)) E))

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PlanarDegreeTwoDirectedHamiltonianCircuitInstance) q.1).isSome &&
    ((bitDecode (α := Certificate) q.2).isSome &&
      (graphRaw (firstFrame q.1) (afterFrame q.1) &&
        (cyclicRaw (firstFrame q.1) (afterFrame q.1) (firstFrame q.2) &&
          pagesRaw (afterFrame q.1) (firstFrame q.2) (firstFrame (afterFrame q.2))
            (afterFrame (afterFrame q.2)))))

private theorem fields {b : List Bool} {p : ℕ × ℕ} (h : bitDecode b = some p) :
    decodeNat (firstFrame b) = p.1 ∧ decodeNat (afterFrame b) = p.2 :=
  ⟨Option.some.inj (decode_pair_fields h).1, Option.some.inj (decode_pair_fields h).2⟩

private theorem all_iff {P : List Bool → List Bool → Bool} {c X : List Bool} {M : Pairs}
    (hX : bitDecode X = some M) (Q : ℕ × ℕ → Prop)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c X = true ↔ ∀ a ∈ M, Q a :=
  allF_iff hX Q fun b a _ hb => h b a hb

private theorem any_iff {P : List Bool → List Bool → Bool} {c X : List Bool} {M : Pairs}
    (hX : bitDecode X = some M) (Q : ℕ × ℕ → Prop)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    anyF P c X = true ↔ ∃ a ∈ M, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) hX fun b a hb => by
    rw [Bool.eq_iff_iff, h b a hb, decide_eq_true_eq]]
  simp

private theorem pairsRaw_iff {P : List Bool → List Bool → Bool} {X : List Bool} {M : Pairs}
    (hX : bitDecode X = some M) (Q : ℕ × ℕ → ℕ × ℕ → Prop)
    (h : ∀ b a b' a', bitDecode b = some a → bitDecode b' = some a' → (P b b' = true ↔ Q a a')) :
    pairsRaw P X = true ↔ ∀ a ∈ M, ∀ a' ∈ M, Q a a' :=
  all_iff hX _ fun b a hb => all_iff hX _ fun b' a' hb' => h b a b' a' hb hb'

private theorem graphRaw_iff {N Er : List Bool} {E : Pairs} (hE : bitDecode Er = some E) :
    graphRaw N Er = true ↔
      HamiltonianCycleDirected.WellFormed (decodeNat N, E) ∧ Small E := by
  have h₁ : allF arcOkRaw N Er = true ↔
      ∀ e ∈ E, e.1 < decodeNat N ∧ e.2 < decodeNat N ∧ e.1 ≠ e.2 :=
    all_iff hE _ fun b a hb => by
      rw [arcOkRaw_eq N hb]
      simp [arcOk, and_assoc]
  have h₂ : allF smallRaw₁ Er Er = true ↔ Small E := by
    refine all_iff hE _ fun a p ha => ?_
    refine all_iff hE _ fun b q hb => ?_
    simp only [smallRaw₂, firstFrame_delimit, afterFrame_delimit]
    refine all_iff hE _ fun d r hd => ?_
    simp only [rawLeaf, firstFrame_delimit, afterFrame_delimit, (fields ha).1,
      (fields ha).2, (fields hb).1, (fields hb).2, (fields hd).1, (fields hd).2, Bool.or_eq_true,
      Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq,
      decide_eq_false_iff_not, Prod.ext_iff, not_and_or]
  have hzero : decodeNat [] = 0 := rfl
  simp only [graphRaw, rawLeaf, Bool.and_eq_true, h₁, h₂, nodupRaw_pair hE, decide_eq_true_eq,
      hzero, HamiltonianCycleDirected.WellFormed]

private theorem cyclicRaw_iff {N Er Rr : List Bool} {E R : Pairs} (hE : bitDecode Er = some E)
    (hR : bitDecode Rr = some R) :
    cyclicRaw N Er Rr = true ↔ Cyclic (decodeNat N) E R := by
  have hzero : decodeNat [] = 0 := rfl
  simp only [cyclicRaw, Bool.and_eq_true, Cyclic]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · refine all_iff hR _ fun a p ha => ?_
    simp [rangeRaw, rawLeaf, (fields ha).1, (fields ha).2]
  · refine pairsRaw_iff hR _ fun a p b q ha hb => ?_
    simp only [agreeRaw, rawLeaf, (fields ha).1, (fields ha).2, (fields hb).1, (fields hb).2,
      beq_iff_eq, decide_eq_decide]
  · refine any_iff hR _ fun a p ha => ?_
    simp [zeroRaw, rawLeaf, (fields ha).2, hzero]
  · refine all_iff hR _ fun a p ha => ?_
    simp only [rawLeaf, firstFrame_delimit, afterFrame_delimit]
    refine any_iff hR _ fun b q hb => ?_
    simp only [firstFrame_delimit, afterFrame_delimit, arcRaw_eq hE, (fields ha).1,
      (fields ha).2, (fields hb).1, (fields hb).2, hzero, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, List.contains_iff_mem]

private theorem pagesRaw_iff {Er Rr Kr Lr : List Bool} {E R K L : Pairs}
    (hE : bitDecode Er = some E) (hR : bitDecode Rr = some R) (hK : bitDecode Kr = some K)
    (hL : bitDecode Lr = some L) :
    pagesRaw Er Rr Kr Lr = true ↔ Pages E R K L := by
  have lam {Xr : List Bool} {X : Pairs} (hX : bitDecode Xr = some X) :
      pairsRaw rawLeaf.apartRaw Xr = true ↔ Laminar X := by
    refine pairsRaw_iff hX _ fun a p b q ha hb => ?_
    simp only [rawLeaf, (fields ha).1, (fields ha).2, (fields hb).1, (fields hb).2,
      Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  simp only [pagesRaw, Bool.and_eq_true, Pages, lam hK, lam hL]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · refine all_iff hK _ fun a p ha => ?_
    simp only [absentRaw, arcRaw_eq hL, (fields ha).1, (fields ha).2, Bool.not_eq_true',
      ← Bool.not_eq_true, List.contains_iff_mem]
  · refine all_iff hE _ fun e s he => ?_
    simp only [rawLeaf, firstFrame_delimit, afterFrame_delimit]
    refine all_iff hR _ fun a p ha => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    refine all_iff hR _ fun b q hb => ?_
    simp only [firstFrame_delimit, afterFrame_delimit, arcRaw_eq hK, arcRaw_eq hL,
      (fields he).1, (fields he).2, (fields ha).1, (fields ha).2, (fields hb).1, (fields hb).2,
      Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.contains_iff_mem, Joins]
    tauto

private theorem verify_iff {x w : List Bool}
    {i : PlanarDegreeTwoDirectedHamiltonianCircuitInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = true ↔ Accept i T := by
  obtain ⟨n, E⟩ := i
  obtain ⟨R, K, L⟩ := T
  obtain ⟨hn, hE⟩ := decode_pair_fields hx
  obtain ⟨hR, h₁⟩ := decode_pair_fields hw
  obtain ⟨hK, hL⟩ := decode_pair_fields h₁
  have hn' : decodeNat (firstFrame x) = n := Option.some.inj hn
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true, graphRaw_iff hE,
      cyclicRaw_iff hE hR, pagesRaw_iff hE hR hK hL, hn', Accept, and_assoc]

/-! ### Polynomial time and membership -/

private theorem polyPairs {P : List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) {f : List Bool → List Bool}
    (hf : IsPolyTime f) : IsPolyTime fun s => pairsRaw P (f s) :=
  polyAllF (P := fun X a => allF P a X) (polyAllF hP polyAfterFrame polyFirstFrame) hf hf

private theorem polyGraph {n e : List Bool → List Bool} (hn : IsPolyTime n) (he : IsPolyTime e) :
    IsPolyTime fun s => graphRaw (n s) (e s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have same {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime fun s => sameRaw (f s) (g s) :=
    combine Bool.and (polyNatEq (hf.comp hF) (hg.comp hF)) (polyNatEq (hf.comp hA) (hg.comp hA))
  have h₃ : IsPolyTime fun s => rawLeaf.smallRaw₃ (firstFrame s) (afterFrame s) := by
    have ha := hF.comp hF
    have hb := hF.comp hA
    exact combine Bool.or
      (combine Bool.and
        (polyNotB (combine Bool.and (polyNatEq (ha.comp hA) (hb.comp hA))
          (polyNatEq (hb.comp hA) (hA.comp hA))))
        (polyNotB (combine Bool.and (polyNatEq (ha.comp hF) (hb.comp hF))
          (polyNatEq (hb.comp hF) (hA.comp hF)))))
      (combine Bool.or (same ha hb) (combine Bool.or (same hb hA) (same ha hA)))
  have h₂ : IsPolyTime fun s => smallRaw₂ (firstFrame s) (afterFrame s) :=
    polyAllF h₃ (polyPack (hF.comp hA) hA) (hF.comp hF)
  have h₁ : IsPolyTime fun s => smallRaw₁ (firstFrame s) (afterFrame s) :=
    polyAllF h₂ (polyPack hF hA) hF
  exact combine Bool.and
    (combine Bool.and (polyNatLt (polyConst []) hn)
      (combine Bool.and (polyNodupRaw false he) (polyAllF polyArcOkRaw hn he)))
    (polyAllF h₁ he he)

private theorem polyCyclic {n e r : List Bool → List Bool} (hn : IsPolyTime n)
    (he : IsPolyTime e) (hr : IsPolyTime r) :
    IsPolyTime fun s => cyclicRaw (n s) (e s) (r s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h₁ : IsPolyTime fun s => rangeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (hA.comp hF) hF) (polyNatLt (hA.comp hA) hF)
  have h₂ : IsPolyTime fun s => agreeRaw (firstFrame s) (afterFrame s) :=
    combine (fun a b : Bool => a == b) (polyNatEq (hF.comp hF) (hA.comp hF))
      (polyNatEq (hF.comp hA) (hA.comp hA))
  have h₃ : IsPolyTime fun s => zeroRaw (firstFrame s) (afterFrame s) :=
    polyNatEq (hA.comp hA) (polyConst [])
  have h₄ : IsPolyTime fun s => rawLeaf.nextRaw (firstFrame s) (afterFrame s) := by
    have ha := (hF.comp hA).comp hA
    exact combine Bool.and (polyArcRaw ((hF.comp hA).comp hF) (ha.comp hF) (hA.comp hF))
      (combine Bool.or (polyNatSuccEq (ha.comp hA) (hA.comp hA))
        (combine Bool.and (polyNatSuccEq (ha.comp hA) (hF.comp hF))
          (polyNatEq (hA.comp hA) (polyConst []))))
  have h₅ : IsPolyTime fun s => rawLeaf.stepRaw (firstFrame s) (afterFrame s) :=
    polyAnyF h₄ (polyPack (hF.comp hF) (polyPack ((hF.comp hA).comp hF) hA))
      ((hF.comp hA).comp hA)
  exact combine Bool.and (polyAllF h₁ hn hr) (combine Bool.and (polyPairs h₂ hr)
    (combine Bool.and (polyAnyF h₃ (polyConst []) hr)
      (polyAllF h₅ (polyPack hn (polyPack he hr)) hr)))

private theorem polyPages {e r k l : List Bool → List Bool} (he : IsPolyTime e)
    (hr : IsPolyTime r) (hk : IsPolyTime k) (hl : IsPolyTime l) :
    IsPolyTime fun s => pagesRaw (e s) (r s) (k s) (l s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h₁ : IsPolyTime fun s => rawLeaf.apartRaw (firstFrame s) (afterFrame s) :=
    polyNotB (combine Bool.and (polyNatLt (hF.comp hF) (hA.comp hF))
      (combine Bool.and (polyNatLt (hA.comp hF) (hF.comp hA))
        (polyNatLt (hF.comp hA) (hA.comp hA))))
  have h₂ : IsPolyTime fun s => absentRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyArcRaw hF (hA.comp hF) (hA.comp hA))
  have hc₁ := hF.comp hA
  have hc₂ := hc₁.comp hA
  have h₃ : IsPolyTime fun s => rawLeaf.pageRaw₃ (firstFrame s) (afterFrame s) := by
    have hd := hc₂.comp hF
    have ha := hc₂.comp hA
    exact combine Bool.or
      (polyNotB (combine Bool.and
        (combine Bool.or
          (combine Bool.and (polyNatEq (ha.comp hF) (hd.comp hF))
            (polyNatEq (hA.comp hF) (hd.comp hA)))
          (combine Bool.and (polyNatEq (ha.comp hF) (hd.comp hA))
            (polyNatEq (hA.comp hF) (hd.comp hF))))
        (polyNatLt (ha.comp hA) (hA.comp hA))))
      (combine Bool.or (polyArcRaw (hF.comp hF) (ha.comp hA) (hA.comp hA))
        (polyArcRaw (hc₁.comp hF) (ha.comp hA) (hA.comp hA)))
  have h₄ : IsPolyTime fun s => rawLeaf.pageRaw₂ (firstFrame s) (afterFrame s) :=
    polyAllF h₃ (polyPack (hc₁.comp hF) (polyPack (hc₂.comp hF) (polyPack (hc₂.comp hA) hA)))
      (hF.comp hF)
  have h₅ : IsPolyTime fun s => rawLeaf.pageRaw₁ (firstFrame s) (afterFrame s) :=
    polyAllF h₄ (polyPack (hF.comp hF) (polyPack (hc₁.comp hF) (polyPack hc₂ hA)))
      (hF.comp hF)
  exact combine Bool.and (polyPairs h₁ hk) (combine Bool.and (polyPairs h₁ hl)
    (combine Bool.and (polyAllF h₂ hl hk) (polyAllF h₅ (polyPack hr (polyPack hk hl)) he)))

private theorem polyVerify : IsPolyTime verify := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := hF.comp hu
  have hw := hA.comp hu
  have hp := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hn := hx.comp hF
  have he := hx.comp hA
  have hr := hw.comp hF
  have hraw := combine Bool.and (polyDecodable_prod polyDecodable_nat hp _ hx)
    (combine Bool.and (polyDecodable_prod hp (polyDecodable_prod hp hp) _ hw)
      (combine Bool.and (polyGraph hn he) (combine Bool.and (polyCyclic hn he hr)
        (polyPages he hr ((hw.comp hA).comp hF) ((hw.comp hA).comp hA)))))
  refine polyFromRaw hraw ?_
  rintro ⟨x, w⟩
  have e : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
      verify]

/-- **DIRECTED HAMILTONIAN CIRCUIT (planar, in- and out-degree at most 2) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem planarDegreeTwoDirectedHamiltonianCircuit_mem_NP :
    planarDegreeTwoDirectedHamiltonianCircuitDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨Polynomial.C 47 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PlanarDegreeTwoDirectedHamiltonianCircuitInstance) x with
  | none => simp [planarDegreeTwoDirectedHamiltonianCircuitDec, hx, verify]
  | some i =>
    simp only [planarDegreeTwoDirectedHamiltonianCircuitDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨T, ha, hT⟩ := complete hw hf
      exact ⟨bitEncode T, by simpa using short (n := i.1) (E := i.2) hx hT,
        (verify_iff hx (bitDecode_bitEncode _)).mpr ha⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some T => exact sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuit
