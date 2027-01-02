/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReversibilityClasses
public import Mathlib.Order.Filter.Extr
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Domains.Biology.Dynamics.ConformalElementaryVectors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear programming tests and reduction rules for flux coupling

For a metabolic network `(S, Irr)` with flux cone `C = fluxCone S Irr`, this module proves which
reactions can be coupled, how linear programs decide the couplings, and rules that find couplings or
make the network smaller without changing them. `fluxCoupling_tests` collects the results.

## Main results

* If no reaction is blocked and every reversible reaction has fluxes of both signs, `coupling_cases`
  lists the pairs of reversibility classes that can be coupled, and `coupling_reversible`,
  `coupling_mixed` and `coupling_irreversible` give the linear programs that decide the couplings.
* For every network, blocked reactions or not: `isBlocked_of_isDeadEnd`, `blocked_or_fullyCoupled`,
  `directional_of_unique_producer` and `directional_of_unique_consumer` read blocked reactions and
  couplings off the matrix.
* `sameCouplings_delete_blocked`, `sameCouplings_merge` and `sameCouplings_delete_fullyReversible`
  give smaller networks with the same couplings (`SameCouplings`). Fully reversible reactions can be
  removed exactly `reversibleKernelDim S Irr` times (`reversibleKernelDim_pos_iff`,
  `reversibleKernelDim_delete`, `exists_delete_fullyReversible`).

The rules are stated without the assumption that no reaction is blocked. Under that assumption, no
metabolite that occurs in a reaction is a dead end.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57, Eqs. (2)–(5),
Observations 1–7 and Lemma 2, https://doi.org/10.1186/1471-2105-13-57.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.FluxCoupling

open WantedExt.Biology.FluxCouplingWanted WantedExt.Biology.ReversibilityClassesWanted
open Domains.Biology.Dynamics.ConformalElementaryVectors

variable {m n m' n' : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} {Irr : Finset (Fin n)} {i j : Fin n}

/-! ### The flux cone -/

private theorem add_mem {v w : Fin n → ℝ} (hv : v ∈ fluxCone S Irr) (hw : w ∈ fluxCone S Irr) :
    v + w ∈ fluxCone S Irr :=
  ⟨by rw [Matrix.mulVec_add, hv.1, hw.1, add_zero], fun k hk => add_nonneg (hv.2 k hk) (hw.2 k hk)⟩

private theorem smul_mem {v : Fin n → ℝ} (hv : v ∈ fluxCone S Irr) {a : ℝ} (ha : 0 ≤ a) :
    a • v ∈ fluxCone S Irr :=
  ⟨by rw [Matrix.mulVec_smul, hv.1, smul_zero], fun k hk => mul_nonneg ha (hv.2 k hk)⟩

private theorem zero_mem : (0 : Fin n → ℝ) ∈ fluxCone S Irr :=
  ⟨Matrix.mulVec_zero S, fun _ _ => le_rfl⟩

private theorem exists_ne_zero (h : ¬IsBlocked S Irr j) : ∃ v ∈ fluxCone S Irr, v j ≠ 0 := by
  simpa [IsBlocked] using h

-- A feasible flux that is positive on all irreversible reactions.
private theorem exists_positive (h : ∀ k ∈ Irr, ¬IsBlocked S Irr k) :
    ∃ w ∈ fluxCone S Irr, ∀ k ∈ Irr, 0 < w k := by
  suffices ∀ T ⊆ Irr, ∃ w ∈ fluxCone S Irr, ∀ k ∈ T, 0 < w k from this Irr subset_rfl
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ => ⟨0, zero_mem, by simp⟩
  | insert l T _ ih =>
    intro hT
    obtain ⟨w, hw, hpos⟩ := ih ((Finset.subset_insert l T).trans hT)
    have hl := hT (Finset.mem_insert_self l T)
    obtain ⟨v, hv, hvl⟩ := exists_ne_zero (h l hl)
    refine ⟨w + v, add_mem hw hv, fun k hk => ?_⟩
    have hkI := hT hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact add_pos_of_nonneg_of_pos (hw.2 _ hkI) (lt_of_le_of_ne (hv.2 _ hkI) hvl.symm)
    · exact add_pos_of_pos_of_nonneg (hpos k hk) (hv.2 _ hkI)

-- Adding a large multiple of a positive flux makes a vector of the kernel feasible.
private theorem exists_add_smul_mem {u w : Fin n → ℝ} (hu : S.mulVec u = 0)
    (hw : w ∈ fluxCone S Irr) (hpos : ∀ k ∈ Irr, 0 < w k) :
    ∃ t : ℝ, u + t • w ∈ fluxCone S Irr := by
  obtain ⟨t, ht⟩ := (Irr.image fun k => -u k / w k).exists_le
  refine ⟨t, by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hu, hw.1, smul_zero, add_zero],
    fun k hk => ?_⟩
  have h1 := (div_le_iff₀ (hpos k hk)).mp (ht _ (Finset.mem_image_of_mem _ hk))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-! ### Where couplings can occur -/

-- For a reaction with fluxes of both signs, directional coupling ignores the sign constraints.
private theorem directional_iff_ker (h : ∀ k ∈ Irr, ¬IsBlocked S Irr k)
    (hp : ∃ v ∈ fluxCone S Irr, 0 < v i) (hn : ∃ v ∈ fluxCone S Irr, v i < 0) :
    DirectionalCoupling S Irr i j ↔ ∀ v, S.mulVec v = 0 → v i = 0 → v j = 0 := by
  refine ⟨fun hD u hu hui => ?_, fun hD v hv => hD v hv.1⟩
  obtain ⟨w, hw, hpos⟩ := exists_positive h
  obtain ⟨w', hw', hpos', hi'⟩ :
      ∃ w' ∈ fluxCone S Irr, (∀ k ∈ Irr, 0 < w' k) ∧ w' i = 0 := by
    obtain ⟨p, hp, hpi⟩ := hp
    obtain ⟨q, hq, hqi⟩ := hn
    have key {v : Fin n → ℝ} (hv : v ∈ fluxCone S Irr) {a : ℝ} (ha : 0 ≤ a)
        (hz : w i + a * v i = 0) : ∃ w' ∈ fluxCone S Irr, (∀ k ∈ Irr, 0 < w' k) ∧ w' i = 0 :=
      ⟨w + a • v, add_mem hw (smul_mem hv ha), fun k hk =>
        add_pos_of_pos_of_nonneg (hpos k hk) (mul_nonneg ha (hv.2 k hk)), hz⟩
    rcases le_total 0 (w i) with h0 | h0
    · exact key hq (a := w i / -q i) (div_nonneg h0 (by linarith))
        (by have := hqi.ne; field_simp; ring)
    · exact key hp (a := -w i / p i) (div_nonneg (by linarith) hpi.le) (by field_simp; ring)
  obtain ⟨t, ht⟩ := exists_add_smul_mem hu hw' hpos'
  have h1 := hD _ ht (by simp [hui, hi'])
  have h2 := hD _ hw' hi'
  simpa [h2] using h1

-- Then the two fluxes are proportional on the kernel.
private theorem exists_factor (hj : ¬IsBlocked S Irr j)
    (h : ∀ v, S.mulVec v = 0 → v i = 0 → v j = 0) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ v, S.mulVec v = 0 → v j = a * v i := by
  obtain ⟨w, hw, hwj⟩ := exists_ne_zero hj
  have hwi : w i ≠ 0 := fun h0 => hwj (h w hw.1 h0)
  refine ⟨w j / w i, div_ne_zero hwj hwi, fun v hv => ?_⟩
  have h1 := h (v - (v i / w i) • w)
    (by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hv, hw.1, smul_zero, sub_zero])
    (by simp [hwi])
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
  field_simp at h1 ⊢
  linarith

private theorem directional_of_fully (h : FullyCoupled S Irr i j) :
    DirectionalCoupling S Irr i j := by
  obtain ⟨a, -, ha⟩ := h
  exact fun v hv h0 => by rw [ha v hv, h0, mul_zero]

private theorem partial_of_fully (h : FullyCoupled S Irr i j) : PartialCoupling S Irr i j := by
  obtain ⟨a, ha0, ha⟩ := h
  exact fun v hv => by simp [ha v hv, ha0]

private theorem mem_frev_iff : i ∈ (reversibilityClasses m n S Irr).frev ↔
    IsFullyReversible S Irr i := Iff.rfl

section Normalized

variable (hblk : ∀ k, ¬IsBlocked S Irr k)
  (hsign : ∀ k ∉ Irr, (∃ v ∈ fluxCone S Irr, 0 < v k) ∧ ∃ v ∈ fluxCone S Irr, v k < 0)

include hsign in
private theorem mem_prev_iff' : i ∈ (reversibilityClasses m n S Irr).prev ↔
    i ∉ Irr ∧ ¬IsFullyReversible S Irr i := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨⟨p, hp, hpi⟩, q, hq, hqi⟩ := hsign i h.1
  exact ⟨p, hp, q, hq, hpi, hqi⟩

include hblk hsign in
/-- **The irreversible class.** Suppose that no reaction is blocked and that every reversible
reaction has feasible fluxes of both signs. Then the class `irev` of
`reversibilityClasses m n S Irr` is the set of irreversible reactions.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Eqs. (2)–(5). -/
theorem irev_eq : (reversibilityClasses m n S Irr).irev = (Irr : Set (Fin n)) := by
  ext k
  refine ⟨fun h => ?_, fun h => ⟨?_, exists_ne_zero (hblk k)⟩⟩
  · by_contra hk
    refine h.1 ?_
    by_cases hf : IsFullyReversible S Irr k
    · exact Or.inl hf
    · exact Or.inr ((mem_prev_iff' hsign).mpr ⟨hk, hf⟩)
  · rintro (h' | h')
    · exact h'.1 h
    · exact h'.1.1 h

include hblk hsign in
private theorem factor_of_directional (hi : i ∉ Irr) (h : DirectionalCoupling S Irr i j) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ v, S.mulVec v = 0 → v j = a * v i :=
  exists_factor (hblk j) ((directional_iff_ker (fun k _ => hblk k) (hsign i hi).1
    (hsign i hi).2).mp h)

include hblk hsign in
/-- **Where couplings can occur.** Suppose that no reaction is blocked and that every reversible
reaction has feasible fluxes of both signs. If `i` is directionally, partially or fully coupled to
`j`, then both are in `prev`, both are in `frev`, `i` is in `irev` and `j` in `prev`, or both are in
`irev`, for the classes of `reversibilityClasses m n S Irr`.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Eqs. (2)–(5). -/
theorem coupling_cases
    (h : DirectionalCoupling S Irr i j ∨ PartialCoupling S Irr i j ∨ FullyCoupled S Irr i j) :
    let R := reversibilityClasses m n S Irr
    (i ∈ R.prev ∧ j ∈ R.prev) ∨ (i ∈ R.frev ∧ j ∈ R.frev) ∨ (i ∈ R.irev ∧ j ∈ R.prev) ∨
      (i ∈ R.irev ∧ j ∈ R.irev) := by
  have hD : DirectionalCoupling S Irr i j := by
    rcases h with h | h | h
    · exact h
    · exact fun v hv => (h v hv).mp
    · exact directional_of_fully h
  simp only [irev_eq hblk hsign, mem_prev_iff' hsign, mem_frev_iff, Finset.mem_coe]
  by_cases hi : i ∈ Irr
  · by_cases hj : j ∈ Irr
    · exact Or.inr (Or.inr (Or.inr ⟨hi, hj⟩))
    · refine Or.inr (Or.inr (Or.inl ⟨hi, hj, ?_⟩))
      rintro ⟨-, v, hv, hvj, h0⟩
      exact hvj (hD v hv (h0 i hi))
  · obtain ⟨a, ha0, ha⟩ := factor_of_directional hblk hsign hi hD
    have hj : j ∉ Irr := by
      intro hj
      obtain ⟨⟨p, hp, hpi⟩, q, hq, hqi⟩ := hsign i hi
      have h1 := ha p hp.1 ▸ hp.2 j hj
      have h2 := ha q hq.1 ▸ hq.2 j hj
      rcases lt_or_gt_of_ne ha0 with h0 | h0 <;> nlinarith
    have hf : IsFullyReversible S Irr i ↔ IsFullyReversible S Irr j := by
      constructor
      · rintro ⟨-, v, hv, hvi, h0⟩
        exact ⟨hj, v, hv, by rw [ha v hv.1]; exact mul_ne_zero ha0 hvi, h0⟩
      · rintro ⟨-, v, hv, hvj, h0⟩
        exact ⟨hi, v, hv, right_ne_zero_of_mul (ha v hv.1 ▸ hvj), h0⟩
    by_cases hfi : IsFullyReversible S Irr i
    · exact Or.inr (Or.inl ⟨hfi, hf.mp hfi⟩)
    · exact Or.inl ⟨⟨hi, hfi⟩, hj, fun h => hfi (hf.mpr h)⟩

include hblk hsign in
/-- **Two reversible reactions of the same type.** Suppose that no reaction is blocked and that
every reversible reaction has feasible fluxes of both signs. Let `i` and `j` be both in `prev` or
both in `frev`. Then directional coupling of `i` to `j`, partial coupling and full coupling are
equivalent. They hold exactly if every `v` with `S v = 0` and `v i = 0` has `v j = 0`, so they
depend only on `S`. The linear program that maximizes `v j` over the `v` with `S v = 0`, `v i = 0`
and `0 ≤ v j ≤ 1` has an optimal solution, and the couplings hold exactly if an optimal solution
`v`, whichever it is, has `v j = 0`.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Eqs. (2)–(5). -/
theorem coupling_reversible
    (h : let R := reversibilityClasses m n S Irr
      (i ∈ R.prev ∧ j ∈ R.prev) ∨ (i ∈ R.frev ∧ j ∈ R.frev)) :
    (DirectionalCoupling S Irr i j ↔ PartialCoupling S Irr i j) ∧
    (DirectionalCoupling S Irr i j ↔ FullyCoupled S Irr i j) ∧
    (DirectionalCoupling S Irr i j ↔ ∀ v, S.mulVec v = 0 → v i = 0 → v j = 0) ∧
    let P := {v : Fin n → ℝ | S.mulVec v = 0 ∧ v i = 0 ∧ 0 ≤ v j ∧ v j ≤ 1}
    (∃ v ∈ P, IsMaxOn (fun w => w j) P v) ∧
      ∀ v ∈ P, IsMaxOn (fun w => w j) P v → (DirectionalCoupling S Irr i j ↔ v j = 0) := by
  have hi : i ∉ Irr := by
    rcases h with h | h
    · exact h.1.1.1
    · exact h.1.1
  have hF (hD : DirectionalCoupling S Irr i j) : FullyCoupled S Irr i j := by
    obtain ⟨a, ha0, ha⟩ := factor_of_directional hblk hsign hi hD
    exact ⟨a, ha0, fun v hv => ha v hv.1⟩
  have hker := directional_iff_ker (j := j) (fun k _ => hblk k) (hsign i hi).1 (hsign i hi).2
  have hval (hD : ¬DirectionalCoupling S Irr i j) :
      ∃ v : Fin n → ℝ, S.mulVec v = 0 ∧ v i = 0 ∧ v j = 1 := by
    rw [hker] at hD
    push Not at hD
    obtain ⟨v, hv, hvi, hvj⟩ := hD
    exact ⟨(v j)⁻¹ • v, by rw [Matrix.mulVec_smul, hv, smul_zero], by simp [hvi], by simp [hvj]⟩
  refine ⟨⟨fun hD => partial_of_fully (hF hD), fun hP v hv => (hP v hv).mp⟩,
    ⟨hF, directional_of_fully⟩, hker, ?_, fun v hv hmax => ?_⟩
  · by_cases hD : DirectionalCoupling S Irr i j
    · refine ⟨0, ⟨Matrix.mulVec_zero S, rfl, le_rfl, zero_le_one⟩, fun w hw => ?_⟩
      exact (hker.mp hD w hw.1 hw.2.1).le
    · obtain ⟨v, hv, hvi, hvj⟩ := hval hD
      exact ⟨v, ⟨hv, hvi, by rw [hvj]; exact zero_le_one, hvj.le⟩, fun w hw =>
        hw.2.2.2.trans hvj.ge⟩
  · refine ⟨fun hD => hker.mp hD v hv.1 hv.2.1, fun h0 => ?_⟩
    by_contra hD
    obtain ⟨w, hw, hwi, hwj⟩ := hval hD
    have h1 : w j ≤ v j := hmax ⟨hw, hwi, by rw [hwj]; exact zero_le_one, hwj.le⟩
    linarith

include hblk hsign in
/-- **An irreversible and a pseudo-irreversible reaction.** Suppose that no reaction is blocked and
that every reversible reaction has feasible fluxes of both signs. Let `i` be in `irev` and `j` in
`prev`. Then `j` is not directionally coupled to `i`, and `i` and `j` are neither partially nor
fully coupled. Over the feasible fluxes `v` with `v i = 0` and `|v j| ≤ 1`, the flux `v j` has a
maximum and a minimum, and `i` is directionally coupled to `j` exactly if both are `0`.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Eqs. (2)–(5). -/
theorem coupling_mixed (hi : i ∈ (reversibilityClasses m n S Irr).irev)
    (hj : j ∈ (reversibilityClasses m n S Irr).prev) :
    ¬DirectionalCoupling S Irr j i ∧ ¬PartialCoupling S Irr i j ∧ ¬FullyCoupled S Irr i j ∧
    let X := {x : ℝ | ∃ v ∈ fluxCone S Irr, v i = 0 ∧ |v j| ≤ 1 ∧ v j = x}
    ∃ a b, IsGreatest X a ∧ IsLeast X b ∧ (DirectionalCoupling S Irr i j ↔ a = 0 ∧ b = 0) := by
  have hiI : i ∈ Irr := by
    rw [irev_eq hblk hsign] at hi
    exact hi
  have hjI : j ∉ Irr := hj.1.1
  have hji : ¬DirectionalCoupling S Irr j i := by
    intro h
    have h1 := coupling_cases hblk hsign (Or.inl h)
    simp only [irev_eq hblk hsign, mem_prev_iff' hsign, mem_frev_iff, Finset.mem_coe] at h1
    rcases h1 with h1 | h1 | h1 | h1
    · exact h1.2.1 hiI
    · exact h1.2.1 hiI
    · exact hjI h1.1
    · exact hjI h1.1
  have hP : ¬PartialCoupling S Irr i j := fun h => hji fun v hv => (h v hv).mpr
  refine ⟨hji, hP, fun h => hP (partial_of_fully h), ?_⟩
  have hscale {v : Fin n → ℝ} (hv : v ∈ fluxCone S Irr) (hvi : v i = 0) (hvj : v j ≠ 0) :
      ∃ w ∈ fluxCone S Irr, w i = 0 ∧ |w j| ≤ 1 ∧ w j = v j / |v j| := by
    refine ⟨|v j|⁻¹ • v, smul_mem hv (by positivity), by simp [hvi], ?_, ?_⟩
    · simp [abs_mul, hvj]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_comm, div_eq_mul_inv]
  have h0 : ∃ v ∈ fluxCone S Irr, v i = 0 ∧ |v j| ≤ 1 ∧ v j = 0 :=
    ⟨0, zero_mem, rfl, by simp, rfl⟩
  obtain ⟨a, ha, ha'⟩ : ∃ a, IsGreatest {x : ℝ | ∃ v ∈ fluxCone S Irr, v i = 0 ∧ |v j| ≤ 1 ∧
      v j = x} a ∧ (a = 0 ↔ ∀ v ∈ fluxCone S Irr, v i = 0 → v j ≤ 0) := by
    by_cases h : ∀ v ∈ fluxCone S Irr, v i = 0 → v j ≤ 0
    · exact ⟨0, ⟨h0, by rintro x ⟨v, hv, hvi, -, rfl⟩; exact h v hv hvi⟩, by simpa using h⟩
    · have h' := h
      push Not at h'
      obtain ⟨v, hv, hvi, hvj⟩ := h'
      obtain ⟨w, hw, hwi, hw1, hwj⟩ := hscale hv hvi hvj.ne'
      rw [abs_of_pos hvj, div_self hvj.ne'] at hwj
      refine ⟨1, ⟨⟨w, hw, hwi, hw1, hwj⟩, ?_⟩, by simpa using h⟩
      rintro x ⟨v, -, -, h1, rfl⟩
      exact (abs_le.mp h1).2
  obtain ⟨b, hb, hb'⟩ : ∃ b, IsLeast {x : ℝ | ∃ v ∈ fluxCone S Irr, v i = 0 ∧ |v j| ≤ 1 ∧
      v j = x} b ∧ (b = 0 ↔ ∀ v ∈ fluxCone S Irr, v i = 0 → 0 ≤ v j) := by
    by_cases h : ∀ v ∈ fluxCone S Irr, v i = 0 → 0 ≤ v j
    · exact ⟨0, ⟨h0, by rintro x ⟨v, hv, hvi, -, rfl⟩; exact h v hv hvi⟩, by simpa using h⟩
    · have h' := h
      push Not at h'
      obtain ⟨v, hv, hvi, hvj⟩ := h'
      obtain ⟨w, hw, hwi, hw1, hwj⟩ := hscale hv hvi hvj.ne
      rw [abs_of_neg hvj, div_neg, div_self hvj.ne] at hwj
      refine ⟨-1, ⟨⟨w, hw, hwi, hw1, hwj⟩, ?_⟩, by simpa using h⟩
      rintro x ⟨v, -, -, h1, rfl⟩
      exact (abs_le.mp h1).1
  refine ⟨a, b, ha, hb, ?_⟩
  rw [ha', hb']
  exact ⟨fun hD => ⟨fun v hv hvi => (hD v hv hvi).le, fun v hv hvi => (hD v hv hvi).ge⟩,
    fun h v hv hvi => le_antisymm (h.1 v hv hvi) (h.2 v hv hvi)⟩

end Normalized

/-! ### Two irreversible reactions -/

-- The least flux through `i` among the feasible fluxes with `v j = 1` is attained: up to scaling,
-- every feasible flux is a sum of vectors from a finite set.
private theorem exists_isLeast (hi : i ∈ Irr) (hj : j ∈ Irr) (hb : ¬IsBlocked S Irr j) :
    ∃ a, IsLeast {x : ℝ | ∃ v ∈ fluxCone S Irr, v j = 1 ∧ v i = x} a := by
  classical
  let K := LinearMap.ker S.mulVecLin
  have hK {v : Fin n → ℝ} : v ∈ sCone K Irr ↔ v ∈ fluxCone S Irr := Iff.rfl
  obtain ⟨F, hF⟩ := exists_finset_isElementaryMode K (Irr : Set (Fin n))
  -- a feasible flux through `j` uses a vector of `F` with a flux through `j`
  have hdec {v : Fin n → ℝ} (hv : v ∈ fluxCone S Irr) (hvj : 0 < v j) {a : ℝ}
      (ha : ∀ f ∈ F, f ∈ fluxCone S Irr → 0 < f j → a ≤ f i / f j) : a * v j ≤ v i := by
    obtain ⟨E, hE, -, -, -, rfl⟩ := exists_conformal_sum_of_mem_sCone K (Irr : Set (Fin n))
      (hK.mpr hv) (fun h0 => by simp [h0] at hvj)
    rw [Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have heC := hK.mp (hE e he).1.1
    obtain ⟨f, hf, c, hc, rfl⟩ := hF e (hE e he).1
    have hfC : f ∈ fluxCone S Irr := by
      simpa [smul_smul, hc.ne'] using smul_mem heC (inv_nonneg.mpr hc.le)
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases (hfC.2 j hj).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, mul_zero]
      exact mul_nonneg hc.le (hfC.2 i hi)
    · have h1 := (le_div_iff₀ h0).mp (ha f hf hfC h0)
      calc a * (c * f j) = c * (a * f j) := by ring
        _ ≤ c * f i := mul_le_mul_of_nonneg_left h1 hc.le
  obtain ⟨v, hv, hvj⟩ := exists_ne_zero hb
  have hvj' : 0 < v j := lt_of_le_of_ne (hv.2 j hj) hvj.symm
  let F' := F.filter fun f => f ∈ fluxCone S Irr ∧ 0 < f j
  have hne : F'.Nonempty := by
    by_contra h
    have h1 := hdec hv hvj' (a := v i / v j + 1) fun f hf hfC hfj =>
      absurd ⟨f, Finset.mem_filter.mpr ⟨hf, hfC, hfj⟩⟩ h
    rw [add_mul, div_mul_cancel₀ _ hvj, one_mul] at h1
    linarith
  obtain ⟨f, hf, hmin⟩ := F'.exists_min_image (fun f => f i / f j) hne
  obtain ⟨-, hfC, hfj⟩ := Finset.mem_filter.mp hf
  refine ⟨f i / f j, ⟨(f j)⁻¹ • f, smul_mem hfC (inv_nonneg.mpr hfj.le), by simp [hfj.ne'], ?_⟩, ?_⟩
  · simp [div_eq_inv_mul]
  · rintro x ⟨w, hw, hwj, rfl⟩
    have h1 := hdec hw (by rw [hwj]; exact one_pos) fun g hg hgC hgj =>
      hmin g (Finset.mem_filter.mpr ⟨hg, hgC, hgj⟩)
    rwa [hwj, mul_one] at h1

/-- **Two irreversible reactions.** Let `i` and `j` be irreversible reactions that are not blocked.
The minimum `a` of `v i` over the feasible fluxes `v` with `v j = 1` and the minimum `b` of `v j`
over the feasible fluxes `v` with `v i = 1` exist. The reaction `i` is directionally coupled to `j`
exactly if `a ≠ 0`, and `j` to `i` exactly if `b ≠ 0`. They are fully coupled exactly if `a` and `b`
are nonzero and `a * b = 1`.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Eqs. (2)–(5). -/
theorem coupling_irreversible (hi : i ∈ Irr) (hj : j ∈ Irr) (hbi : ¬IsBlocked S Irr i)
    (hbj : ¬IsBlocked S Irr j) :
    ∃ a b, IsLeast {x : ℝ | ∃ v ∈ fluxCone S Irr, v j = 1 ∧ v i = x} a ∧
      IsLeast {x : ℝ | ∃ v ∈ fluxCone S Irr, v i = 1 ∧ v j = x} b ∧
      (DirectionalCoupling S Irr i j ↔ a ≠ 0) ∧ (DirectionalCoupling S Irr j i ↔ b ≠ 0) ∧
      (FullyCoupled S Irr i j ↔ a ≠ 0 ∧ b ≠ 0 ∧ a * b = 1) := by
  have hdir {i j : Fin n} (hj : j ∈ Irr) {a : ℝ}
      (ha : IsLeast {x : ℝ | ∃ v ∈ fluxCone S Irr, v j = 1 ∧ v i = x} a) (hi : i ∈ Irr) :
      DirectionalCoupling S Irr i j ↔ a ≠ 0 := by
    constructor
    · rintro hD rfl
      obtain ⟨v, hv, hvj, hvi⟩ := ha.1
      exact one_ne_zero (hvj.symm.trans (hD v hv hvi))
    · intro ha0 v hv hvi
      by_contra hvj
      have h1 : a ≤ 0 := ha.2 ⟨(v j)⁻¹ • v, smul_mem hv (inv_nonneg.mpr (hv.2 j hj)),
        by simp [hvj], by simp [hvi]⟩
      obtain ⟨w, hw, -, hwi⟩ := ha.1
      exact ha0 (le_antisymm h1 (hwi ▸ hw.2 i hi))
  have hratio {i j : Fin n} (hj : j ∈ Irr) {a : ℝ}
      (ha : IsLeast {x : ℝ | ∃ v ∈ fluxCone S Irr, v j = 1 ∧ v i = x} a) (hi : i ∈ Irr)
      {v : Fin n → ℝ} (hv : v ∈ fluxCone S Irr) : a * v j ≤ v i := by
    rcases (hv.2 j hj).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact hv.2 i hi
    · have h1 : a ≤ (v j)⁻¹ * v i := ha.2 ⟨(v j)⁻¹ • v, smul_mem hv (inv_nonneg.mpr h0.le),
        by simp [h0.ne'], rfl⟩
      rwa [inv_mul_eq_div, le_div_iff₀ h0] at h1
  obtain ⟨a, ha⟩ := exists_isLeast hi hj hbj
  obtain ⟨b, hb⟩ := exists_isLeast hj hi hbi
  refine ⟨a, b, ha, hb, hdir hj ha hi, hdir hi hb hj, ?_, ?_⟩
  · intro hF
    refine ⟨(hdir hj ha hi).mp (directional_of_fully hF), (hdir hi hb hj).mp
      fun v hv => (partial_of_fully hF v hv).mpr, ?_⟩
    obtain ⟨c, hc0, hc⟩ := hF
    obtain ⟨v, hv, hvj, hvi⟩ := ha.1
    obtain ⟨w, hw, hwi, hwj⟩ := hb.1
    have h1 := hc v hv
    have h2 := hc w hw
    rw [hvj, hvi] at h1
    rw [hwi, hwj, mul_one] at h2
    rw [h2, mul_comm]
    exact h1.symm
  · rintro ⟨ha0, hb0, hab⟩
    refine ⟨b, hb0, fun v hv => le_antisymm ?_ (hratio hi hb hj hv)⟩
    have h1 := hratio hj ha hi hv
    have hb1 : 0 ≤ b := by
      obtain ⟨w, hw, -, hwj⟩ := hb.1
      exact hwj ▸ hw.2 j hj
    calc v j = b * (a * v j) := by rw [← mul_assoc, mul_comm b, hab, one_mul]
      _ ≤ b * v i := mul_le_mul_of_nonneg_left h1 hb1

/-! ### Dead ends and metabolites in two reactions -/

/-- **Dead-end metabolites.** The metabolite `k` is a dead end of the network `(S, Irr)` if it
occurs in at most one reaction, or if it occurs only in irreversible reactions and these all produce
it or all consume it.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Observations 1–7. -/
def IsDeadEnd (S : Matrix (Fin m) (Fin n) ℝ) (Irr : Finset (Fin n)) (k : Fin m) : Prop :=
  (∃ j, ∀ j', S k j' ≠ 0 → j' = j) ∨
    (∀ j, S k j ≠ 0 → j ∈ Irr) ∧ ((∀ j, 0 ≤ S k j) ∨ ∀ j, S k j ≤ 0)

private theorem sum_eq_zero {v : Fin n → ℝ} (hv : v ∈ fluxCone S Irr) (k : Fin m) :
    ∑ j, S k j * v j = 0 := congrFun hv.1 k

-- A steady-state equation with terms of one sign has only zero terms.
private theorem mul_eq_zero_of_sign {v : Fin n → ℝ} (hv : v ∈ fluxCone S Irr) {k : Fin m}
    (h : (∀ j, 0 ≤ S k j * v j) ∨ ∀ j, S k j * v j ≤ 0) (j : Fin n) : S k j * v j = 0 := by
  rcases h with h | h
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h j).mp (sum_eq_zero hv k) j
      (Finset.mem_univ j)
  · exact (Finset.sum_eq_zero_iff_of_nonpos fun j _ => h j).mp (sum_eq_zero hv k) j
      (Finset.mem_univ j)

/-- **Dead ends block their reactions.** Every reaction in which a dead-end metabolite occurs is
blocked.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Observations 1–7. -/
theorem isBlocked_of_isDeadEnd {k : Fin m} (hk : IsDeadEnd S Irr k) (hj : S k j ≠ 0) :
    IsBlocked S Irr j := by
  intro v hv
  rcases hk with ⟨l, hl⟩ | ⟨hI, hs⟩
  · obtain rfl := hl j hj
    have h := sum_eq_zero hv k
    rw [Finset.sum_eq_single j (fun b _ hb => by
      rw [not_not.mp fun h0 => hb (hl b h0), zero_mul]) (by simp)] at h
    exact (mul_eq_zero.mp h).resolve_left hj
  · have hnn (l : Fin n) (hl : S k l ≠ 0) : 0 ≤ v l := hv.2 l (hI l hl)
    refine (mul_eq_zero.mp (mul_eq_zero_of_sign hv (hs.imp (fun h l => ?_) fun h l => ?_) j)
      ).resolve_left hj
    · by_cases hl : S k l = 0
      · simp [hl]
      · exact mul_nonneg (h l) (hnn l hl)
    · by_cases hl : S k l = 0
      · simp [hl]
      · exact mul_nonpos_of_nonpos_of_nonneg (h l) (hnn l hl)

/-- **Trivial full coupling.** If a metabolite `k` occurs in exactly two reactions `i` and `j`,
then both are blocked, or neither is blocked and they are fully coupled.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Observations 1–7. -/
theorem blocked_or_fullyCoupled {k : Fin m} (hij : i ≠ j) (hi : S k i ≠ 0) (hj : S k j ≠ 0)
    (h : ∀ l, S k l ≠ 0 → l = i ∨ l = j) :
    (IsBlocked S Irr i ∧ IsBlocked S Irr j) ∨
      ¬IsBlocked S Irr i ∧ ¬IsBlocked S Irr j ∧ FullyCoupled S Irr i j := by
  have hF {v : Fin n → ℝ} (hv : v ∈ fluxCone S Irr) : v j = -S k i / S k j * v i := by
    have h1 := sum_eq_zero hv k
    rw [Finset.sum_eq_add i j hij (fun l _ hl => by
      rw [not_not.mp fun h0 => (h l h0).elim hl.1 hl.2, zero_mul]) (by simp) (by simp)] at h1
    field_simp
    linarith
  have h0 : -S k i / S k j ≠ 0 := div_ne_zero (neg_ne_zero.mpr hi) hj
  have hiff : IsBlocked S Irr i ↔ IsBlocked S Irr j :=
    forall₂_congr fun v hv => by rw [hF hv, mul_eq_zero, or_iff_right h0]
  by_cases hb : IsBlocked S Irr i
  · exact Or.inl ⟨hb, hiff.mp hb⟩
  · exact Or.inr ⟨hb, fun h => hb (hiff.mpr h), _, h0, fun v hv => hF hv⟩

/-- **Unique producer.** If a metabolite `k` occurs only in irreversible reactions and `i` is
the only reaction that produces it, then `i` is directionally coupled to every reaction `j` that
consumes it.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Observations 1–7. -/
theorem directional_of_unique_producer {k : Fin m} (hI : ∀ l, S k l ≠ 0 → l ∈ Irr)
    (hi : ∀ l, 0 < S k l ↔ l = i) (hj : S k j < 0) : DirectionalCoupling S Irr i j := by
  intro v hv hvi
  refine (mul_eq_zero.mp (mul_eq_zero_of_sign hv (Or.inr fun l => ?_) j)).resolve_left hj.ne
  rcases lt_trichotomy (S k l) 0 with h | h | h
  · exact mul_nonpos_of_nonpos_of_nonneg h.le (hv.2 l (hI l h.ne))
  · simp [h]
  · rw [(hi l).mp h, hvi, mul_zero]

/-- **Unique consumer.** If a metabolite `k` occurs only in irreversible reactions and `i` is
the only reaction that consumes it, then `i` is directionally coupled to every reaction `j` that
produces it.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Observations 1–7. -/
theorem directional_of_unique_consumer {k : Fin m} (hI : ∀ l, S k l ≠ 0 → l ∈ Irr)
    (hi : ∀ l, S k l < 0 ↔ l = i) (hj : 0 < S k j) : DirectionalCoupling S Irr i j := by
  intro v hv hvi
  refine (mul_eq_zero.mp (mul_eq_zero_of_sign hv (Or.inl fun l => ?_) j)).resolve_left hj.ne'
  rcases lt_trichotomy (S k l) 0 with h | h | h
  · rw [(hi l).mp h, hvi, mul_zero]
  · simp [h]
  · exact mul_nonneg h.le (hv.2 l (hI l h.ne'))

/-! ### Smaller networks with the same couplings -/

/-- **Networks with the same couplings.** Let `c` send each reaction of a network `(S', Irr')`
to a reaction of `(S, Irr)`. The reactions `i` and `j` of the first network have the same couplings
as `c i` and `c j` if directional, partial and full coupling and the existence of an uncoupling
witness, each from the first to the second reaction, hold in one network exactly if they hold in the
other. -/
def SameCouplings (S : Matrix (Fin m) (Fin n) ℝ) (Irr : Finset (Fin n))
    (S' : Matrix (Fin m') (Fin n') ℝ) (Irr' : Finset (Fin n')) (c : Fin n' → Fin n)
    (i j : Fin n') : Prop :=
  (DirectionalCoupling S' Irr' i j ↔ DirectionalCoupling S Irr (c i) (c j)) ∧
  (PartialCoupling S' Irr' i j ↔ PartialCoupling S Irr (c i) (c j)) ∧
  (FullyCoupled S' Irr' i j ↔ FullyCoupled S Irr (c i) (c j)) ∧
  (UncouplingWitness S' Irr' i j ↔ UncouplingWitness S Irr (c i) (c j))

-- The couplings of `i` and `j` depend only on the pairs of fluxes through them.
private theorem sameCouplings_of {S' : Matrix (Fin m') (Fin n') ℝ} {Irr' : Finset (Fin n')}
    {c : Fin n' → Fin n} {i j : Fin n'}
    (h1 : ∀ v ∈ fluxCone S' Irr', ∃ w ∈ fluxCone S Irr, w (c i) = v i ∧ w (c j) = v j)
    (h2 : ∀ w ∈ fluxCone S Irr, ∃ v ∈ fluxCone S' Irr', v i = w (c i) ∧ v j = w (c j)) :
    SameCouplings S Irr S' Irr' c i j := by
  have h (P : ℝ → ℝ → Prop) : (∀ v ∈ fluxCone S' Irr', P (v i) (v j)) ↔
      ∀ w ∈ fluxCone S Irr, P (w (c i)) (w (c j)) := by
    constructor
    · intro hP w hw
      obtain ⟨v, hv, hi, hj⟩ := h2 w hw
      rw [← hi, ← hj]
      exact hP v hv
    · intro hP v hv
      obtain ⟨w, hw, hi, hj⟩ := h1 v hv
      rw [← hi, ← hj]
      exact hP w hw
  refine ⟨h fun x y => x = 0 → y = 0, h fun x y => (x = 0 ↔ y = 0),
    exists_congr fun a => and_congr_right fun _ => h fun x y => y = a * x, ?_⟩
  have := not_congr (h fun x y => ¬(x = 0 ∧ y ≠ 0))
  simpa [UncouplingWitness] using this

-- A vector on the remaining reactions, extended by zero to the deleted ones.
private theorem mulVec_extend {ι κ : Type*} [Fintype ι] {c : ι → Fin n}
    (hc : Function.Injective c) (r : κ → Fin m) (v : ι → ℝ) (a : κ) :
    (S.submatrix r c).mulVec v a = S.mulVec (Function.extend c v 0) (r a) := by
  refine Fintype.sum_of_injective c hc (fun l => S (r a) (c l) * v l)
    (fun l => S (r a) l * Function.extend c v 0 l) (fun l hl => ?_) fun l => ?_
  · rw [Function.extend_apply' _ _ _ (by simpa using hl)]
    simp
  · rw [hc.extend_apply]

private theorem extend_succAbove (r : Fin (n + 1)) (v : Fin n → ℝ) :
    Function.extend r.succAbove v 0 r = 0 :=
  Function.extend_apply' _ _ _ (by simp [Fin.succAbove_ne])

/-- **Deleting blocked reactions.** Keep the reactions in the range of an injective map `c` and
the metabolites in the range of `r`. If every deleted reaction is blocked and no deleted metabolite
occurs in a remaining reaction, then all remaining reactions have the same couplings as before. This
applies to dead-end metabolites, whose reactions are blocked, if they are deleted with all their
reactions.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Observations 1–7. -/
theorem sameCouplings_delete_blocked (r : Fin m' → Fin m) {c : Fin n' → Fin n}
    (hc : Function.Injective c) (hb : ∀ l ∉ Set.range c, IsBlocked S Irr l)
    (hr : ∀ k ∉ Set.range r, ∀ l, S k (c l) = 0) (i j : Fin n') :
    SameCouplings S Irr (S.submatrix r c) (Finset.univ.filter fun l => c l ∈ Irr) c i j := by
  refine sameCouplings_of (fun v hv => ?_) fun w hw => ⟨w ∘ c, ⟨?_, ?_⟩, rfl, rfl⟩
  · refine ⟨Function.extend c v 0, ⟨?_, fun l hl => ?_⟩, hc.extend_apply .., hc.extend_apply ..⟩
    · funext k
      by_cases hk : k ∈ Set.range r
      · obtain ⟨a, rfl⟩ := hk
        rw [← mulVec_extend hc r v a, hv.1]
        rfl
      · change ∑ l, S k l * Function.extend c v 0 l = 0
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : l ∈ Set.range c
        · obtain ⟨l, rfl⟩ := hl
          rw [hr k hk l, zero_mul]
        · rw [Function.extend_apply' _ _ _ (by simpa using hl)]
          simp
    · by_cases hl' : l ∈ Set.range c
      · obtain ⟨l, rfl⟩ := hl'
        rw [hc.extend_apply]
        exact hv.2 l (by simpa using hl)
      · rw [Function.extend_apply' _ _ _ (by simpa using hl')]
        exact le_rfl
  · funext a
    have he : Function.extend c (w ∘ c) 0 = w := by
      funext l
      by_cases hl : l ∈ Set.range c
      · obtain ⟨l, rfl⟩ := hl
        exact hc.extend_apply ..
      · rw [Function.extend_apply' _ _ _ (by simpa using hl), hb l hl w hw]
        rfl
    rw [mulVec_extend hc, he, hw.1]
    rfl
  · exact fun l hl => hw.2 (c l) (by simpa using hl)

/-- **Merging fully coupled reactions.** Let `l` and `k' = l.succAbove k` be two reactions with
`v l = a * v k'` for all feasible fluxes `v`, where `a > 0`. Delete the column of `l`, add `a` times
it to the column of `k'`, and make `k'` irreversible if `l` is. Then all remaining reactions, `k'`
included, have the same couplings as before.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Observations 1–7. -/
theorem sameCouplings_merge {S : Matrix (Fin m) (Fin (n + 1)) ℝ} {Irr : Finset (Fin (n + 1))}
    {k : Fin n} {l : Fin (n + 1)} {a : ℝ} (ha : 0 < a)
    (h : ∀ v ∈ fluxCone S Irr, v l = a * v (l.succAbove k)) (i j : Fin n) :
    SameCouplings S Irr
      (fun b x => S b (l.succAbove x) + if x = k then a * S b l else 0)
      (Finset.univ.filter fun x => l.succAbove x ∈ Irr ∨ x = k ∧ l ∈ Irr) l.succAbove i j := by
  have hmul (w : Fin (n + 1) → ℝ) (hw : w l = a * w (l.succAbove k)) (b : Fin m) :
      Matrix.mulVec (fun b x => S b (l.succAbove x) + if x = k then a * S b l else 0)
        (fun x => w (l.succAbove x)) b = S.mulVec w b := by
    simp only [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Fin.sum_univ_succAbove _ l, hw]
    ring
  refine sameCouplings_of (fun v hv => ?_) fun w hw =>
    ⟨fun x => w (l.succAbove x), ⟨?_, fun x hx => ?_⟩, rfl, rfl⟩
  · let w : Fin (n + 1) → ℝ := l.insertNth (a * v k) v
    have hw (x : Fin n) : w (l.succAbove x) = v x := Fin.insertNth_apply_succAbove ..
    have hwl : w l = a * w (l.succAbove k) := by rw [hw]; exact Fin.insertNth_apply_same ..
    refine ⟨w, ⟨?_, fun x hx => ?_⟩, hw i, hw j⟩
    · funext b
      rw [← hmul w hwl b, funext hw, hv.1]
    · rcases Fin.eq_self_or_eq_succAbove l x with rfl | ⟨x, rfl⟩
      · rw [hwl, hw]
        exact mul_nonneg ha.le (hv.2 k (by simp [hx]))
      · rw [hw]
        exact hv.2 x (by simp [hx])
  · funext b
    rw [hmul w (h w hw) b, hw.1]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with hx | ⟨rfl, hl⟩
    · exact hw.2 _ hx
    · exact nonneg_of_mul_nonneg_right (h w hw ▸ hw.2 l hl) ha

/-- **Removing a fully reversible reaction.** If `r` is fully reversible, then removing it does
not change the couplings of two reactions that are not fully reversible.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Lemma 2. -/
theorem sameCouplings_delete_fullyReversible {S : Matrix (Fin m) (Fin (n + 1)) ℝ}
    {Irr : Finset (Fin (n + 1))} {r : Fin (n + 1)} (hr : IsFullyReversible S Irr r) {i j : Fin n}
    (hi : ¬IsFullyReversible S Irr (r.succAbove i))
    (hj : ¬IsFullyReversible S Irr (r.succAbove j)) :
    SameCouplings S Irr (S.submatrix id r.succAbove)
      (Finset.univ.filter fun l => r.succAbove l ∈ Irr) r.succAbove i j := by
  obtain ⟨-, u, hu, hur, hu0⟩ := hr
  have hc : Function.Injective r.succAbove := Fin.succAbove_right_injective
  have hzero {l : Fin n} (hl : ¬IsFullyReversible S Irr (r.succAbove l)) :
      u (r.succAbove l) = 0 := by
    by_contra h0
    exact hl ⟨fun hI => h0 (hu0 _ hI), u, hu, h0, hu0⟩
  have hext (v : Fin (n + 1) → ℝ) (hv : v r = 0) :
      Function.extend r.succAbove (v ∘ r.succAbove) 0 = v := by
    funext l
    rcases Fin.eq_self_or_eq_succAbove r l with rfl | ⟨l, rfl⟩
    · rw [extend_succAbove, hv]
    · exact hc.extend_apply ..
  refine sameCouplings_of (fun v hv => ?_) fun w hw => ?_
  · refine ⟨Function.extend r.succAbove v 0, ⟨?_, fun l hl => ?_⟩, hc.extend_apply ..,
      hc.extend_apply ..⟩
    · funext a
      exact (mulVec_extend hc id v a).symm.trans (congrFun hv.1 a)
    · rcases Fin.eq_self_or_eq_succAbove r l with rfl | ⟨l, rfl⟩
      · rw [extend_succAbove]
      · rw [hc.extend_apply]
        exact hv.2 l (by simpa using hl)
  · let w' : Fin (n + 1) → ℝ := w - (w r / u r) • u
    have hw'r : w' r = 0 := by simp [w', hur]
    have hw'S : S.mulVec w' = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hw.1, hu.1, smul_zero, sub_zero]
    refine ⟨w' ∘ r.succAbove, ⟨?_, fun l hl => ?_⟩, ?_, ?_⟩
    · funext a
      rw [mulVec_extend hc id, hext w' hw'r, hw'S]
      rfl
    · have hl' : r.succAbove l ∈ Irr := by simpa using hl
      simpa [w', hu0 _ hl'] using hw.2 _ hl'
    · simp [w', hzero hi]
    · simp [w', hzero hj]

/-! ### How many fully reversible reactions can be removed -/

/-- **Kernel dimension of the reversible reactions.** The dimension of the kernel of the matrix
that consists of the columns of `S` of the reversible reactions. -/
noncomputable def reversibleKernelDim (S : Matrix (Fin m) (Fin n) ℝ) (Irr : Finset (Fin n)) : ℕ :=
  Module.finrank ℝ
    (LinearMap.ker (S.submatrix id (Subtype.val : {l // l ∉ Irr} → Fin n)).mulVecLin)

-- The kernel vectors without flux through irreversible reactions.
private def revKer (S : Matrix (Fin m) (Fin n) ℝ) (Irr : Finset (Fin n)) :
    Submodule ℝ (Fin n → ℝ) where
  carrier := {w | S.mulVec w = 0 ∧ ∀ l ∈ Irr, w l = 0}
  zero_mem' := ⟨Matrix.mulVec_zero S, fun _ _ => rfl⟩
  add_mem' := fun hv hw => ⟨by rw [Matrix.mulVec_add, hv.1, hw.1, add_zero],
    fun l hl => by simp [hv.2 l hl, hw.2 l hl]⟩
  smul_mem' := fun a v hv => ⟨by rw [Matrix.mulVec_smul, hv.1, smul_zero],
    fun l hl => by simp [hv.2 l hl]⟩

private theorem isFullyReversible_iff : IsFullyReversible S Irr i ↔ ∃ w ∈ revKer S Irr, w i ≠ 0 :=
  ⟨fun ⟨_, w, hw, hi, h0⟩ => ⟨w, ⟨hw.1, h0⟩, hi⟩, fun ⟨w, hw, hi⟩ =>
    ⟨fun h => hi (hw.2 i h), w, ⟨hw.1, fun l hl => (hw.2 l hl).ge⟩, hi, hw.2⟩⟩

private theorem reversibleKernelDim_eq :
    reversibleKernelDim S Irr = Module.finrank ℝ (revKer S Irr) := by
  let e := Function.ExtendByZero.linearMap ℝ ℝ (Subtype.val : {l // l ∉ Irr} → Fin n)
  have hc : Function.Injective (Subtype.val : {l // l ∉ Irr} → Fin n) := Subtype.val_injective
  have he : Function.Injective e := Function.extend_injective hc 0
  have hmap : (LinearMap.ker (S.submatrix id (Subtype.val : {l // l ∉ Irr} → Fin n)).mulVecLin).map
      e = revKer S Irr := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨funext fun a => (mulVec_extend hc id v a).symm.trans (congrFun hv a), fun l hl => ?_⟩
      exact Function.extend_apply' _ _ _ (by rintro ⟨x, rfl⟩; exact x.2 hl)
    · intro hw
      have hext : Function.extend (Subtype.val : {l // l ∉ Irr} → Fin n)
          (w ∘ Subtype.val) 0 = w := by
        funext l
        by_cases hl : l ∈ Irr
        · rw [hw.2 l hl]
          exact Function.extend_apply' _ _ _ (by rintro ⟨x, rfl⟩; exact x.2 hl)
        · exact hc.extend_apply _ _ ⟨l, hl⟩
      refine ⟨w ∘ Subtype.val, funext fun a => ?_, hext⟩
      exact (mulVec_extend hc id _ a).trans (by rw [hext, hw.1]; rfl)
  rw [reversibleKernelDim, ← hmap]
  exact (Submodule.equivMapOfInjective e he _).finrank_eq

/-- **Existence of fully reversible reactions.** The network has a fully reversible reaction
exactly if the columns of the reversible reactions are linearly dependent, that is, if
`reversibleKernelDim S Irr` is positive.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Lemma 2. -/
theorem reversibleKernelDim_pos_iff :
    0 < reversibleKernelDim S Irr ↔ ∃ l, IsFullyReversible S Irr l := by
  rw [reversibleKernelDim_eq, Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot,
    Submodule.ne_bot_iff]
  simp only [isFullyReversible_iff]
  constructor
  · rintro ⟨w, hw, h0⟩
    obtain ⟨l, hl⟩ := Function.ne_iff.mp h0
    exact ⟨l, w, hw, hl⟩
  · rintro ⟨l, w, hw, hl⟩
    exact ⟨w, hw, fun h0 => hl (by rw [h0]; rfl)⟩

/-- **Removing a fully reversible reaction lowers the dimension by one.** With
`reversibleKernelDim_pos_iff` this says that fully reversible reactions can be removed one after the
other exactly `reversibleKernelDim S Irr` times, whichever are chosen.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Lemma 2. -/
theorem reversibleKernelDim_delete {S : Matrix (Fin m) (Fin (n + 1)) ℝ}
    {Irr : Finset (Fin (n + 1))} {r : Fin (n + 1)} (hr : IsFullyReversible S Irr r) :
    reversibleKernelDim (S.submatrix id r.succAbove)
      (Finset.univ.filter fun l => r.succAbove l ∈ Irr) + 1 = reversibleKernelDim S Irr := by
  obtain ⟨u, hu, hur⟩ := isFullyReversible_iff.mp hr
  have hc : Function.Injective r.succAbove := Fin.succAbove_right_injective
  let e := Function.ExtendByZero.linearMap ℝ ℝ r.succAbove
  have he : Function.Injective e := Function.extend_injective hc 0
  let φ : revKer S Irr →ₗ[ℝ] ℝ := (LinearMap.proj r).comp (revKer S Irr).subtype
  have hφ : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun x => ⟨(x / u r) • ⟨u, hu⟩, ?_⟩
    change x / u r * u r = x
    exact div_mul_cancel₀ x hur
  have hmap : (revKer (S.submatrix id r.succAbove)
      (Finset.univ.filter fun l => r.succAbove l ∈ Irr)).map e =
        (LinearMap.ker φ).map (revKer S Irr).subtype := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨e v, funext fun a => (mulVec_extend hc id v a).symm.trans (congrFun hv.1 a),
        fun l hl => ?_⟩, ?_, rfl⟩
      · rcases Fin.eq_self_or_eq_succAbove r l with rfl | ⟨l, rfl⟩
        · exact extend_succAbove _ v
        · exact (hc.extend_apply ..).trans (hv.2 l (by simpa using hl))
      · exact extend_succAbove r v
    · rintro ⟨⟨w, hw⟩, h0, rfl⟩
      have hwr : w r = 0 := h0
      have hext : Function.extend r.succAbove (w ∘ r.succAbove) 0 = w := by
        funext l
        rcases Fin.eq_self_or_eq_succAbove r l with rfl | ⟨l, rfl⟩
        · rw [hwr]
          exact extend_succAbove _ _
        · exact hc.extend_apply ..
      refine ⟨w ∘ r.succAbove, ⟨funext fun a => ?_, fun l hl => hw.2 _ (by simpa using hl)⟩, hext⟩
      exact (mulVec_extend hc id _ a).trans (by rw [hext, hw.1]; rfl)
  have h1 := φ.finrank_range_add_finrank_ker
  rw [hφ, finrank_top, Module.finrank_self] at h1
  rw [reversibleKernelDim_eq, reversibleKernelDim_eq, ← h1, add_comm,
    (Submodule.equivMapOfInjective e he _).finrank_eq, hmap,
    ← (Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) _).finrank_eq]

private theorem isFullyReversible_of_delete {S : Matrix (Fin m) (Fin (n + 1)) ℝ}
    {Irr : Finset (Fin (n + 1))} {r : Fin (n + 1)} {l : Fin n}
    (h : IsFullyReversible (S.submatrix id r.succAbove)
      (Finset.univ.filter fun l => r.succAbove l ∈ Irr) l) :
    IsFullyReversible S Irr (r.succAbove l) := by
  have hc : Function.Injective r.succAbove := Fin.succAbove_right_injective
  obtain ⟨v, hv, hl⟩ := isFullyReversible_iff.mp h
  refine isFullyReversible_iff.mpr ⟨Function.extend r.succAbove v 0,
    ⟨funext fun a => (mulVec_extend hc id v a).symm.trans (congrFun hv.1 a), fun x hx => ?_⟩,
    by rwa [hc.extend_apply]⟩
  rcases Fin.eq_self_or_eq_succAbove r x with rfl | ⟨x, rfl⟩
  · exact extend_succAbove _ v
  · exact (hc.extend_apply ..).trans (hv.2 x (by simpa using hx))

/-- **Removing several fully reversible reactions.** For every `d` that is at most
`reversibleKernelDim S Irr`, one can delete `d` fully reversible reactions so that the couplings
between reactions that are not fully reversible stay the same. The remaining reactions are the range
of the injective map `c`.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Lemma 2. -/
theorem exists_delete_fullyReversible : ∀ {n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (d : ℕ), d ≤ reversibleKernelDim S Irr →
    ∃ (n' : ℕ) (c : Fin n' → Fin n), n' + d = n ∧ Function.Injective c ∧
      (∀ l ∉ Set.range c, IsFullyReversible S Irr l) ∧
      ∀ i j, ¬IsFullyReversible S Irr (c i) → ¬IsFullyReversible S Irr (c j) →
        SameCouplings S Irr (S.submatrix id c) (Finset.univ.filter fun l => c l ∈ Irr) c i j := by
  intro n S Irr d
  induction d generalizing n with
  | zero =>
    refine fun _ => ⟨n, id, rfl, Function.injective_id, by simp, fun i j _ _ => ?_⟩
    have hI : (Finset.univ.filter fun l => id l ∈ Irr) = Irr := by ext; simp
    rw [hI]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  | succ d ih =>
    intro hd
    obtain ⟨r, hr⟩ := reversibleKernelDim_pos_iff.mp (Nat.zero_lt_of_lt hd)
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (Fin.pos r).ne'
    obtain ⟨n', c, hn, hc, hdel, hsame⟩ := ih (S.submatrix id r.succAbove)
      (Finset.univ.filter fun l => r.succAbove l ∈ Irr)
      (by have := reversibleKernelDim_delete hr; omega)
    refine ⟨n', r.succAbove ∘ c, by omega, Fin.succAbove_right_injective.comp hc,
      fun l hl => ?_, fun i j hi hj => ?_⟩
    · rcases Fin.eq_self_or_eq_succAbove r l with rfl | ⟨l, rfl⟩
      · exact hr
      · exact isFullyReversible_of_delete (hdel l fun ⟨x, hx⟩ => hl ⟨x, by simp [hx]⟩)
    · have h1 := hsame i j (fun h => hi (isFullyReversible_of_delete h))
        fun h => hj (isFullyReversible_of_delete h)
      have h2 := sameCouplings_delete_fullyReversible hr hi hj
      simp only [Matrix.submatrix_submatrix, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
        h1.2.2.2.trans h2.2.2.2⟩

/-- **Linear programming tests and reduction rules for flux coupling.** Let `(S, Irr)` be a
metabolic network with flux cone `C = fluxCone S Irr` and classes
`R = reversibilityClasses m n S Irr`.

If no reaction is blocked and every reversible reaction has feasible fluxes of both signs, then:

* `R.irev` is the set of irreversible reactions. If `i` is directionally, partially or fully coupled
  to `j`, then `i` and `j` are both in `R.prev`, both in `R.frev`, or both in `R.irev`, or `i` is in
  `R.irev` and `j` in `R.prev`.
* If `i` and `j` are both in `R.prev` or both in `R.frev`, the three couplings are equivalent and
  depend only on `S`. They hold exactly if an optimal solution `v` of the problem to maximize `v j`
  subject to `S v = 0`, `v i = 0` and `0 ≤ v j ≤ 1` has `v j = 0`; optimal solutions exist.
* If `i` is in `R.irev` and `j` in `R.prev`, only directional coupling of `i` to `j` is possible. It
  holds exactly if the maximum and the minimum of `v j` over the `v ∈ C` with `v i = 0` and
  `|v j| ≤ 1`, which exist, are both `0`.
* If `i` and `j` are irreversible, let `a` be the minimum of `v i` over the `v ∈ C` with `v j = 1`
  and `b` the minimum of `v j` over the `v ∈ C` with `v i = 1`, which exist. Then `i` is
  directionally coupled to `j` exactly if `a ≠ 0`, `j` to `i` exactly if `b ≠ 0`, and they are fully
  coupled exactly if both are nonzero and `a * b = 1`.

For every network, blocked reactions or not:

* The reactions in which a dead-end metabolite (`IsDeadEnd`) occurs are blocked. Deleting blocked
  reactions, and metabolites that then occur in no remaining reaction, preserves the couplings of
  the remaining reactions.
* If a metabolite occurs in exactly two reactions, both are blocked, or neither is and they are
  fully coupled. If `v l = a * v k'` on `C` for two reactions `l ≠ k'` and `a > 0`, then replacing
  the two columns by the column of `k'` plus `a` times the column of `l`, irreversible if one of
  them is, preserves the couplings of the remaining reactions.
* If a metabolite occurs only in irreversible reactions and has a unique producer, that reaction is
  directionally coupled to every consumer; the same holds with producers and consumers exchanged.
* Every `v ∈ C` is an uncoupling witness for all `i` with `v i = 0` and `j` with `v j ≠ 0`.
* Removing a fully reversible reaction preserves the couplings between reactions that are not fully
  reversible, and lowers the dimension `reversibleKernelDim S Irr` of the kernel of the reversible
  columns by one. Fully reversible reactions exist exactly if this dimension is positive. For every
  `d` up to this dimension, `d` fully reversible reactions can be removed with the couplings between
  the reactions that are not fully reversible unchanged.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57,
https://doi.org/10.1186/1471-2105-13-57, Eqs. (2)–(5), Observations 1–7 and Lemma 2. -/
theorem fluxCoupling_tests (m n : ℕ) :
    (∀ (S : Matrix (Fin m) (Fin n) ℝ) (Irr : Finset (Fin n)),
      let C := fluxCone S Irr
      let R := reversibilityClasses m n S Irr
      ((∀ k, ¬IsBlocked S Irr k) → (∀ k ∉ Irr, (∃ v ∈ C, 0 < v k) ∧ ∃ v ∈ C, v k < 0) →
        R.irev = (Irr : Set (Fin n)) ∧
        (∀ i j, DirectionalCoupling S Irr i j ∨ PartialCoupling S Irr i j ∨ FullyCoupled S Irr i j →
          (i ∈ R.prev ∧ j ∈ R.prev) ∨ (i ∈ R.frev ∧ j ∈ R.frev) ∨ (i ∈ R.irev ∧ j ∈ R.prev) ∨
            (i ∈ R.irev ∧ j ∈ R.irev)) ∧
        (∀ i j, (i ∈ R.prev ∧ j ∈ R.prev) ∨ (i ∈ R.frev ∧ j ∈ R.frev) →
          (DirectionalCoupling S Irr i j ↔ PartialCoupling S Irr i j) ∧
          (DirectionalCoupling S Irr i j ↔ FullyCoupled S Irr i j) ∧
          (DirectionalCoupling S Irr i j ↔ ∀ v, S.mulVec v = 0 → v i = 0 → v j = 0) ∧
          let P := {v : Fin n → ℝ | S.mulVec v = 0 ∧ v i = 0 ∧ 0 ≤ v j ∧ v j ≤ 1}
          (∃ v ∈ P, IsMaxOn (fun w => w j) P v) ∧
            ∀ v ∈ P, IsMaxOn (fun w => w j) P v → (DirectionalCoupling S Irr i j ↔ v j = 0)) ∧
        (∀ i j, i ∈ R.irev → j ∈ R.prev →
          ¬DirectionalCoupling S Irr j i ∧ ¬PartialCoupling S Irr i j ∧ ¬FullyCoupled S Irr i j ∧
          let X := {x : ℝ | ∃ v ∈ C, v i = 0 ∧ |v j| ≤ 1 ∧ v j = x}
          ∃ a b, IsGreatest X a ∧ IsLeast X b ∧ (DirectionalCoupling S Irr i j ↔ a = 0 ∧ b = 0)) ∧
        ∀ i j, i ∈ R.irev → j ∈ R.irev →
          ∃ a b, IsLeast {x : ℝ | ∃ v ∈ C, v j = 1 ∧ v i = x} a ∧
            IsLeast {x : ℝ | ∃ v ∈ C, v i = 1 ∧ v j = x} b ∧
            (DirectionalCoupling S Irr i j ↔ a ≠ 0) ∧ (DirectionalCoupling S Irr j i ↔ b ≠ 0) ∧
            (FullyCoupled S Irr i j ↔ a ≠ 0 ∧ b ≠ 0 ∧ a * b = 1)) ∧
      (∀ k j, IsDeadEnd S Irr k → S k j ≠ 0 → IsBlocked S Irr j) ∧
      (∀ (m' n' : ℕ) (r : Fin m' → Fin m) (c : Fin n' → Fin n), Function.Injective c →
        (∀ l ∉ Set.range c, IsBlocked S Irr l) → (∀ k ∉ Set.range r, ∀ l, S k (c l) = 0) →
        ∀ i j, SameCouplings S Irr (S.submatrix r c)
          (Finset.univ.filter fun l => c l ∈ Irr) c i j) ∧
      (∀ k i j, i ≠ j → S k i ≠ 0 → S k j ≠ 0 → (∀ l, S k l ≠ 0 → l = i ∨ l = j) →
        (IsBlocked S Irr i ∧ IsBlocked S Irr j) ∨
          ¬IsBlocked S Irr i ∧ ¬IsBlocked S Irr j ∧ FullyCoupled S Irr i j) ∧
      (∀ k i, (∀ l, S k l ≠ 0 → l ∈ Irr) →
        ((∀ l, 0 < S k l ↔ l = i) → ∀ j, S k j < 0 → DirectionalCoupling S Irr i j) ∧
        ((∀ l, S k l < 0 ↔ l = i) → ∀ j, 0 < S k j → DirectionalCoupling S Irr i j)) ∧
      (∀ v ∈ C, ∀ i j, v i = 0 → v j ≠ 0 → UncouplingWitness S Irr i j) ∧
      (0 < reversibleKernelDim S Irr ↔ ∃ l, IsFullyReversible S Irr l) ∧
      ∀ d ≤ reversibleKernelDim S Irr, ∃ (n' : ℕ) (c : Fin n' → Fin n), n' + d = n ∧
        Function.Injective c ∧ (∀ l ∉ Set.range c, IsFullyReversible S Irr l) ∧
        ∀ i j, ¬IsFullyReversible S Irr (c i) → ¬IsFullyReversible S Irr (c j) →
          SameCouplings S Irr (S.submatrix id c) (Finset.univ.filter fun l => c l ∈ Irr) c i j) ∧
    ∀ (S : Matrix (Fin m) (Fin (n + 1)) ℝ) (Irr : Finset (Fin (n + 1))),
      (∀ (l : Fin (n + 1)) (k : Fin n) (a : ℝ), 0 < a →
        (∀ v ∈ fluxCone S Irr, v l = a * v (l.succAbove k)) →
        ∀ i j, SameCouplings S Irr
          (fun b x => S b (l.succAbove x) + if x = k then a * S b l else 0)
          (Finset.univ.filter fun x => l.succAbove x ∈ Irr ∨ x = k ∧ l ∈ Irr) l.succAbove i j) ∧
      ∀ r, IsFullyReversible S Irr r →
        let S' := S.submatrix id r.succAbove
        let Irr' := Finset.univ.filter fun l => r.succAbove l ∈ Irr
        reversibleKernelDim S' Irr' + 1 = reversibleKernelDim S Irr ∧
          ∀ i j, ¬IsFullyReversible S Irr (r.succAbove i) →
            ¬IsFullyReversible S Irr (r.succAbove j) →
              SameCouplings S Irr S' Irr' r.succAbove i j := by
  refine ⟨fun S Irr => ⟨fun hblk hsign => ?_, fun k j hk hj => isBlocked_of_isDeadEnd hk hj,
    fun m' n' r c hc hb hr => sameCouplings_delete_blocked r hc hb hr,
    fun k i j hij hi hj h => blocked_or_fullyCoupled hij hi hj h,
    fun k i hI => ⟨fun hi j => directional_of_unique_producer hI hi,
      fun hi j => directional_of_unique_consumer hI hi⟩,
    fun v hv i j hi hj => ⟨v, hv, hi, hj⟩, reversibleKernelDim_pos_iff,
    exists_delete_fullyReversible S Irr⟩,
    fun S Irr => ⟨fun l k a ha h => sameCouplings_merge ha h, fun r hr =>
      ⟨reversibleKernelDim_delete hr, fun i j => sameCouplings_delete_fullyReversible hr⟩⟩⟩
  refine ⟨irev_eq hblk hsign, fun i j => coupling_cases hblk hsign,
    fun i j => coupling_reversible hblk hsign, fun i j => coupling_mixed hblk hsign,
    fun i j hi hj => ?_⟩
  rw [irev_eq hblk hsign] at hi hj
  exact coupling_irreversible hi hj (hblk i) (hblk j)

end Domains.Biology.Dynamics.FluxCoupling
