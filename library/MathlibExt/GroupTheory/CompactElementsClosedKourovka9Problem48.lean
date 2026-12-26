/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# The set of compact elements of a totally disconnected locally compact group is closed

This module proves `compactElementsClosed_holds`: in a totally disconnected locally compact
Hausdorff group the set of compact elements is closed (Willis).

The proof uses the "tidy above" step of Willis's tidying procedure. For a compact open subgroup
`V`, the indices `[Vₙ : Vₙ₊₁]` of `Vₙ = V ∩ gVg⁻¹ ∩ ⋯ ∩ gⁿVg⁻ⁿ` decrease, so they stabilise. Then
`U = V_N` satisfies `(g * u) ^ n ∈ U * g ^ n * U` for all `u ∈ U`. A compact element in the
neighbourhood `g * U` of `g` therefore bounds all powers of `g` in a compact set.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 9.48 (I. V.
Protasov). UnsolvedMath record UM-00700581 (`KOU-9.48`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CompactElementsClosedKourovka9Problem48Wanted

/-- Kourovka 9.48 (I. V. Protasov): in a totally disconnected (null-dimensional) locally compact
Hausdorff group the set of compact elements, the `g` for which the closure of `⟨g⟩` is compact, is
closed. -/
def compactElementsClosed : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G],
    IsClosed {g : G | IsCompact (closure (Subgroup.zpowers g : Set G))}

section Helpers

open Topology Filter
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem exists_compact_open_subgroup [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] {W : Set G}
    (hW : W ∈ 𝓝 (1 : G)) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ IsCompact (U : Set G) ∧ (U : Set G) ⊆ W := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  have hO : interior K ∩ interior W ∈ 𝓝 (1 : G) :=
    inter_mem (interior_mem_nhds.2 hK1) (interior_mem_nhds.2 hW)
  obtain ⟨C, hC, hC1, hCO⟩ :=
    (isTopologicalBasis_isClopen (X := G)).mem_nhds_iff.1 hO
  have hCK : C ⊆ K := hCO.trans (Set.inter_subset_left.trans interior_subset)
  have hCc : IsCompact C := hK.of_isClosed_subset hC.isClosed hCK
  obtain ⟨V, hV, hCV⟩ := compact_open_separated_mul_right hCc hC.isOpen subset_rfl
  let U : Subgroup G :=
    { carrier := {x | ∀ c ∈ C, c * x ∈ C ∧ c * x⁻¹ ∈ C}
      mul_mem' := by
        intro x y hx hy c hc
        refine ⟨?_, ?_⟩
        · rw [← mul_assoc]
          exact (hy _ (hx c hc).1).1
        · rw [mul_inv_rev, ← mul_assoc]
          exact (hx _ (hy c hc).2).2
      one_mem' := by
        intro c hc
        simpa using hc
      inv_mem' := by
        intro x hx c hc
        simpa using (hx c hc).symm }
  have hVU : V ∩ V⁻¹ ⊆ U := by
    intro x hx c hc
    exact ⟨hCV (Set.mul_mem_mul hc hx.1), hCV (Set.mul_mem_mul hc hx.2)⟩
  have hUn : (U : Set G) ∈ 𝓝 (1 : G) :=
    mem_of_superset (inter_mem hV (inv_mem_nhds_one G hV)) hVU
  have hUo : IsOpen (U : Set G) := U.isOpen_of_mem_nhds hUn
  have hUC : (U : Set G) ⊆ C := fun x hx => by simpa using (hx 1 hC1).1
  exact ⟨U, hUo, hCc.of_isClosed_subset (U.isClosed_of_isOpen hUo) hUC,
    hUC.trans (hCO.trans (Set.inter_subset_right.trans interior_subset))⟩

/-- Conjugation of a subgroup by `g`: `x ∈ cj g H ↔ g⁻¹ * x * g ∈ H`. -/
private def cj (g : G) (H : Subgroup G) : Subgroup G :=
  H.comap (MulAut.conj g⁻¹).toMonoidHom

private theorem mem_cj {g x : G} {H : Subgroup G} : x ∈ cj g H ↔ g⁻¹ * x * g ∈ H := by
  simp [cj]

private theorem relIndex_cj (g : G) (A B : Subgroup G) :
    (cj g A).relIndex (cj g B) = A.relIndex B := by
  rw [cj, cj, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective]
  exact (MulAut.conj g⁻¹).surjective

/-- The subgroups `V ∩ gVg⁻¹ ∩ ⋯ ∩ gⁿVg⁻ⁿ`. -/
private def seqV (g : G) (V : Subgroup G) : ℕ → Subgroup G
  | 0 => V
  | n + 1 => V ⊓ cj g (seqV g V n)

private theorem seqV_succ_le (g : G) (V : Subgroup G) (n : ℕ) :
    seqV g V (n + 1) ≤ seqV g V n := by
  induction n with
  | zero => exact inf_le_left
  | succ n ih => exact inf_le_inf_left V (Subgroup.comap_mono ih)

private theorem seqV_antitone (g : G) (V : Subgroup G) : Antitone (seqV g V) :=
  antitone_nat_of_succ_le (seqV_succ_le g V)

private theorem conj_mem_seqV {g : G} {V : Subgroup G} {n : ℕ} {x : G}
    (hx : x ∈ seqV g V (n + 1)) : g⁻¹ * x * g ∈ seqV g V n :=
  mem_cj.1 (Subgroup.mem_inf.1 hx).2

private theorem conj_pow_mem_seqV {g : G} {V : Subgroup G} (m : ℕ) :
    ∀ (n : ℕ) {x : G}, x ∈ seqV g V (m + n) → (g ^ n)⁻¹ * x * g ^ n ∈ seqV g V m
  | 0, x, hx => by simpa using hx
  | n + 1, x, hx => by
    have h2 := conj_pow_mem_seqV m n (conj_mem_seqV (n := m + n) hx)
    convert h2 using 1
    rw [pow_succ', mul_inv_rev]
    simp only [mul_assoc]

private theorem relIndex_inf_inf {V A B : Subgroup G} :
    (V ⊓ B).relIndex (V ⊓ A) = B.relIndex (V ⊓ A) := by
  have h : (V ⊓ B) ⊓ (V ⊓ A) = B ⊓ (V ⊓ A) := by
    ext x
    simp only [Subgroup.mem_inf]
    tauto
  rw [← Subgroup.inf_relIndex_right, h, Subgroup.inf_relIndex_right]

private theorem exists_mul_of_relIndex_le {B K A : Subgroup G} (hKA : K ≤ A)
    (hne : B.relIndex A ≠ 0) (hle : B.relIndex A ≤ B.relIndex K) {a : G} (ha : a ∈ A) :
    ∃ k ∈ K, k⁻¹ * a ∈ B := by
  have : Finite (A ⧸ B.subgroupOf A) := Subgroup.index_ne_zero_iff_finite.1 hne
  have hbij := (Subgroup.quotientSubgroupOfEmbeddingOfLE B hKA).injective.bijective_of_nat_card_le
    hle
  obtain ⟨q, hq⟩ := hbij.2 (QuotientGroup.mk ⟨a, ha⟩)
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
  rw [Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk] at hq
  have hmem := QuotientGroup.eq.1 hq
  rw [Subgroup.mem_subgroupOf] at hmem
  exact ⟨k, k.2, by simpa using hmem⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

private theorem isOpen_cj (g : G) {H : Subgroup G} (hH : IsOpen (H : Set G)) :
    IsOpen (cj g H : Set G) := by
  have : (cj g H : Set G) = (fun x => g⁻¹ * x * g) ⁻¹' H := by
    ext x
    exact mem_cj
  rw [this]
  exact hH.preimage (by fun_prop)

private theorem isOpen_seqV (g : G) {V : Subgroup G} (hV : IsOpen (V : Set G)) :
    ∀ n, IsOpen (seqV g V n : Set G)
  | 0 => hV
  | n + 1 => by
    change IsOpen ((V ⊓ cj g (seqV g V n) : Subgroup G) : Set G)
    rw [Subgroup.coe_inf]
    exact hV.inter (isOpen_cj g (isOpen_seqV g hV n))

private theorem isCompact_seqV (g : G) {V : Subgroup G} (hVo : IsOpen (V : Set G))
    (hVc : IsCompact (V : Set G)) (n : ℕ) : IsCompact (seqV g V n : Set G) :=
  hVc.of_isClosed_subset ((seqV g V n).isClosed_of_isOpen (isOpen_seqV g hVo n))
    (seqV_antitone g V (Nat.zero_le n))

private theorem relIndex_ne_zero_of_isOpen {H K : Subgroup G} (hH : IsOpen (H : Set G))
    (hK : IsCompact (K : Set G)) : H.relIndex K ≠ 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hopen : IsOpen ((H.subgroupOf K : Subgroup K) : Set K) :=
    hH.preimage continuous_subtype_val
  have := Subgroup.quotient_finite_of_isOpen _ hopen
  exact Subgroup.index_ne_zero_of_finite

private theorem relIndex_seqV_ne_zero (g : G) {V : Subgroup G} (hVo : IsOpen (V : Set G))
    (hVc : IsCompact (V : Set G)) (n : ℕ) :
    (seqV g V (n + 1)).relIndex (seqV g V n) ≠ 0 :=
  relIndex_ne_zero_of_isOpen (isOpen_seqV g hVo _) (isCompact_seqV g hVo hVc n)

private theorem relIndex_seqV_succ_le (g : G) {V : Subgroup G} (hVo : IsOpen (V : Set G))
    (hVc : IsCompact (V : Set G)) (n : ℕ) :
    (seqV g V (n + 1 + 1)).relIndex (seqV g V (n + 1)) ≤
      (seqV g V (n + 1)).relIndex (seqV g V n) := by
  have hcj := relIndex_cj g (seqV g V (n + 1)) (seqV g V n)
  calc (seqV g V (n + 1 + 1)).relIndex (seqV g V (n + 1))
      = (cj g (seqV g V (n + 1))).relIndex (V ⊓ cj g (seqV g V n)) :=
        relIndex_inf_inf (V := V) (A := cj g (seqV g V n)) (B := cj g (seqV g V (n + 1)))
    _ ≤ (cj g (seqV g V (n + 1))).relIndex (cj g (seqV g V n)) :=
        Subgroup.relIndex_le_of_le_right inf_le_right (hcj ▸ relIndex_seqV_ne_zero g hVo hVc n)
    _ = _ := hcj

/-- Eventually the indices stabilise, which yields the tidy-above factorisation. -/
private theorem exists_stable (g : G) {V : Subgroup G} (hVo : IsOpen (V : Set G))
    (hVc : IsCompact (V : Set G)) : ∃ N : ℕ, ∀ n, N ≤ n → ∀ x ∈ seqV g V n,
      ∃ k ∈ seqV g V (n + 1), ∃ b ∈ seqV g V (n + 1), x = g⁻¹ * k * g * b := by
  set a : ℕ → ℕ := fun n => (seqV g V (n + 1)).relIndex (seqV g V n) with ha
  have hanti : Antitone a := antitone_nat_of_succ_le (relIndex_seqV_succ_le g hVo hVc)
  obtain ⟨_, ⟨N, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := ℕ)).has_min (Set.range a) ⟨a 0, 0, rfl⟩
  refine ⟨N, fun n hn x hx => ?_⟩
  have hle : a n ≤ a (n + 1) := (hanti hn).trans (not_lt.1 (hmin _ ⟨n + 1, rfl⟩))
  have hcj := relIndex_cj g (seqV g V (n + 1)) (seqV g V n)
  have hy : g * x * g⁻¹ ∈ cj g (seqV g V n) := mem_cj.2 (by simpa [mul_assoc] using hx)
  obtain ⟨k, hk, hkb⟩ := exists_mul_of_relIndex_le (B := cj g (seqV g V (n + 1)))
    (K := seqV g V (n + 1)) (A := cj g (seqV g V n)) inf_le_right
    (hcj ▸ relIndex_seqV_ne_zero g hVo hVc n)
    (by
      rw [hcj]
      have h2 := relIndex_inf_inf (V := V) (A := cj g (seqV g V n))
        (B := cj g (seqV g V (n + 1)))
      exact hle.trans_eq h2) hy
  refine ⟨k, hk, g⁻¹ * (k⁻¹ * (g * x * g⁻¹)) * g, mem_cj.1 hkb, ?_⟩
  group

private theorem exists_good (g : G) {V : Subgroup G} (hVo : IsOpen (V : Set G))
    (hVc : IsCompact (V : Set G)) : ∃ U : Subgroup G, IsOpen (U : Set G) ∧
      IsCompact (U : Set G) ∧
      ∀ u ∈ U, ∀ n : ℕ, ∃ p ∈ U, ∃ q ∈ U, (g * u) ^ (n + 1) = p * g ^ (n + 1) * q := by
  obtain ⟨N, hN⟩ := exists_stable g hVo hVc
  have key : ∀ j : ℕ, ∀ x ∈ seqV g V N, ∃ p ∈ seqV g V (N + (j + 1)),
      ∃ b ∈ seqV g V (N + 1), x = (g ^ (j + 1))⁻¹ * p * g ^ (j + 1) * b := by
    intro j
    induction j with
    | zero =>
      intro x hx
      obtain ⟨k, hk, b, hb, rfl⟩ := hN N le_rfl x hx
      exact ⟨k, hk, b, hb, by simp⟩
    | succ j ih =>
      intro x hx
      obtain ⟨p, hp, b, hb, rfl⟩ := ih x hx
      obtain ⟨k, hk, b', hb', rfl⟩ := hN (N + (j + 1)) (by omega) p hp
      have hb'' : b' ∈ seqV g V (N + 1 + (j + 1)) := by
        rwa [show N + 1 + (j + 1) = N + (j + 1) + 1 by omega]
      refine ⟨k, hk, (g ^ (j + 1))⁻¹ * b' * g ^ (j + 1) * b,
        mul_mem (conj_pow_mem_seqV (N + 1) (j + 1) hb'') hb, ?_⟩
      group
  have step : ∀ j : ℕ, ∀ w ∈ seqV g V N, ∃ p ∈ seqV g V N, ∃ q ∈ seqV g V N,
      g ^ (j + 1) * w * g = p * g ^ (j + 1 + 1) * q := by
    intro j w hw
    obtain ⟨p, hp, b, hb, rfl⟩ := key j w hw
    refine ⟨p, seqV_antitone g V (Nat.le_add_right N (j + 1)) hp, g⁻¹ * b * g,
      conj_mem_seqV hb, ?_⟩
    group
  refine ⟨seqV g V N, isOpen_seqV g hVo N, isCompact_seqV g hVo hVc N, fun u hu n => ?_⟩
  induction n with
  | zero => exact ⟨1, one_mem _, u, hu, by simp⟩
  | succ n ih =>
    obtain ⟨p, hp, q, hq, hpq⟩ := ih
    obtain ⟨p', hp', q', hq', hstep⟩ := step n q hq
    refine ⟨p * p', mul_mem hp hp', q' * u, mul_mem hq' hu, ?_⟩
    rw [pow_succ, hpq, show p * g ^ (n + 1) * q * (g * u) = p * (g ^ (n + 1) * q * g) * u by
      simp only [mul_assoc], hstep]
    simp only [mul_assoc]

private theorem isCompact_closure_zpowers_of_pow_mem [T2Space G] {g : G} {K : Set G}
    (hK : IsCompact K) (h : ∀ n : ℕ, g ^ n ∈ K) :
    IsCompact (closure (Subgroup.zpowers g : Set G)) := by
  have hsub : (Subgroup.zpowers g : Set G) ⊆ K ∪ K⁻¹ := by
    intro x hx
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
    · left
      simpa using h n
    · right
      simpa using h n
  have hc : IsCompact (K ∪ K⁻¹) := hK.union hK.inv
  exact hc.of_isClosed_subset isClosed_closure (closure_minimal hsub hc.isClosed)

private theorem isCompact_of_mem_closure [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] {g : G}
    (hg : g ∈ closure {x : G | IsCompact (closure (Subgroup.zpowers x : Set G))}) :
    IsCompact (closure (Subgroup.zpowers g : Set G)) := by
  obtain ⟨V, hVo, hVc, -⟩ :=
    exists_compact_open_subgroup (G := G) (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : G))
  obtain ⟨U, hUo, hUc, hgood⟩ := exists_good g hVo hVc
  obtain ⟨h, hhU, hh⟩ := mem_closure_iff.1 hg ((fun x => g⁻¹ * x) ⁻¹' U)
    (hUo.preimage (by fun_prop)) (by simp)
  have hhU' : g⁻¹ * h ∈ U := hhU
  have hgu : g * (g⁻¹ * h) = h := mul_inv_cancel_left g h
  refine isCompact_closure_zpowers_of_pow_mem ((hUc.mul hh).mul hUc) fun n => ?_
  cases n with
  | zero => exact ⟨1, ⟨1, one_mem U, 1, subset_closure (one_mem _), mul_one 1⟩, 1, one_mem U,
      by simp⟩
  | succ n =>
    obtain ⟨p, hp, q, hq, he⟩ := hgood _ hhU' n
    refine ⟨p⁻¹ * h ^ (n + 1), ⟨p⁻¹, inv_mem hp, h ^ (n + 1),
      subset_closure (pow_mem (Subgroup.mem_zpowers h) _), rfl⟩, q⁻¹, inv_mem hq, ?_⟩
    rw [← hgu, he]
    group

end Helpers

/--
Resolved true: Willis proves that the set of periodic (compact) elements of a totally disconnected
locally compact group is closed (Bull. Austral. Math. Soc. 51 (1995), Theorem 2, using the tidy
subgroups of Math. Ann. 300 (1994); Theorem 2.8 in Brehm-Gheysens-Le Boudec-Rollin,
arXiv:1511.09238); the Kourovka Archive answers 9.48 "Yes, it is". Source: E. I. Khukhro and V. D.
Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 9.48 (I. V. Protasov); resolution: G.
A. Willis, The structure of totally disconnected, locally compact groups, Math. Ann. 300 (1994),
341-363, G. A. Willis, Totally disconnected groups and proofs of conjectures of Hofmann and
Mukherjea, Bull. Austral. Math. Soc. 51 (1995), 489-494, Theorem 2 (the set P(G) of periodic
elements, those g with the closure of ⟨g⟩ compact, of a totally disconnected locally compact group G
is closed), proved with the tidy subgroups and scale function of the 1994 paper; restated as Theorem
2.8 in A. Brehm, M. Gheysens, A. Le Boudec and R. Rollin, The scale function and tidy subgroups,
arXiv:1511.09238; Kourovka Archive of Solved Problems, Problem 9.48: Yes, it is,
https://doi.org/10.1007/BF01450491.
-/
public theorem compactElementsClosed_holds : compactElementsClosed
    := by
  intro G _ _ _ _ _ _
  exact isClosed_of_closure_subset fun _ hg => isCompact_of_mem_closure hg

end MathlibExt.GroupTheory.CompactElementsClosedKourovka9Problem48Wanted
