/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Logic.Relation
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Balls

/-!
# Fixed elements reached through chains of bounded defect

Let `φ` be an endomorphism of a free group of finite rank. Suppose a fixed element `w` is reached
from `1` by a chain of elements whose consecutive quotients have length at most `S` and whose
defects `p⁻¹ φ(p)` have length at most `D`. Then `w` is a product of fixed elements of length at
most `(2 N + 1) S`, where `N = (2n + 1)^D` bounds the number of possible defects.
-/

namespace MetaMathlibExt.FreeGroupFixedChain.Internal

open FreeGroup

variable {n : ℕ}

-- The defect of an element.
private def dft (φ : FreeGroup (Fin n) →* FreeGroup (Fin n)) (p : FreeGroup (Fin n)) :
    FreeGroup (Fin n) :=
  p⁻¹ * φ p

-- The elements reached from `1` by `k` steps of length at most `S` with defects at most `D`.
private inductive ReachIn (φ : FreeGroup (Fin n) →* FreeGroup (Fin n)) (S D : ℕ) :
    ℕ → FreeGroup (Fin n) → Prop
  | zero : ReachIn φ S D 0 1
  | step {k : ℕ} {p q : FreeGroup (Fin n)} : ReachIn φ S D k p → (p⁻¹ * q).norm ≤ S →
      (dft φ q).norm ≤ D → ReachIn φ S D (k + 1) q

variable {φ : FreeGroup (Fin n) →* FreeGroup (Fin n)} {S D : ℕ}

private theorem norm_dft_le {k : ℕ} {p : FreeGroup (Fin n)} (h : ReachIn φ S D k p) :
    (dft φ p).norm ≤ D := by
  cases h with
  | zero => simp [dft]
  | step _ _ hd => exact hd

private theorem norm_le {k : ℕ} {p : FreeGroup (Fin n)} (h : ReachIn φ S D k p) :
    p.norm ≤ k * S := by
  induction h with
  | zero => simp
  | @step k p q _ hs _ ih =>
    have : q = p * (p⁻¹ * q) := by group
    rw [this]
    calc (p * (p⁻¹ * q)).norm ≤ p.norm + (p⁻¹ * q).norm := norm_mul_le _ _
      _ ≤ k * S + S := Nat.add_le_add ih hs
      _ = (k + 1) * S := by ring

private theorem reachIn_succ {k : ℕ} {p : FreeGroup (Fin n)} (h : ReachIn φ S D k p) :
    ReachIn φ S D (k + 1) p :=
  ReachIn.step h (by simp) (norm_dft_le h)

private theorem reachIn_mono {k k' : ℕ} (hk : k ≤ k') {p : FreeGroup (Fin n)}
    (h : ReachIn φ S D k p) : ReachIn φ S D k' p := by
  induction hk with
  | refl => exact h
  | step _ ih => exact reachIn_succ ih

-- If `p` and `q` have the same defect, then `q * p⁻¹` is fixed.
private theorem fixed_of_dft_eq {p q : FreeGroup (Fin n)} (h : dft φ p = dft φ q) :
    φ (q * p⁻¹) = q * p⁻¹ := by
  unfold dft at h
  rw [_root_.map_mul, _root_.map_inv]
  have hq : φ q = q * (p⁻¹ * φ p) := by rw [h]; group
  rw [hq]
  group

-- A step from `p` can be moved to any reachable element with the same defect as `p`.
private theorem transport {k' : ℕ} {p p' q : FreeGroup (Fin n)} (hp' : ReachIn φ S D k' p')
    (hd : dft φ p' = dft φ p) (hs : (p⁻¹ * q).norm ≤ S) (hq : (dft φ q).norm ≤ D) :
    ReachIn φ S D (k' + 1) (p' * p⁻¹ * q) ∧ dft φ (p' * p⁻¹ * q) = dft φ q := by
  have hdq : dft φ (p' * p⁻¹ * q) = dft φ q := by
    unfold dft at hd ⊢
    rw [_root_.map_mul, _root_.map_mul, _root_.map_inv]
    have hφp' : φ p' = p' * (p⁻¹ * φ p) := by rw [← hd]; group
    rw [hφp']
    group
  refine ⟨ReachIn.step hp' (by simpa [mul_assoc] using hs) (by rw [hdq]; exact hq), hdq⟩

-- The defects realised within `k` steps.
private def defects (φ : FreeGroup (Fin n) →* FreeGroup (Fin n)) (S D k : ℕ) :
    Set (FreeGroup (Fin n)) :=
  {d | ∃ p, ReachIn φ S D k p ∧ dft φ p = d}

private theorem defects_mono {k k' : ℕ} (hk : k ≤ k') : defects φ S D k ⊆ defects φ S D k' := by
  rintro d ⟨p, hp, rfl⟩
  exact ⟨p, reachIn_mono hk hp, rfl⟩

private theorem defects_subset (k : ℕ) : defects φ S D k ⊆ {g | g.norm ≤ D} := by
  rintro d ⟨p, hp, rfl⟩
  exact norm_dft_le hp

-- Every reachable defect is reached within `(2 * n + 1) ^ D` steps.
private theorem exists_reachIn_le {k : ℕ} {p : FreeGroup (Fin n)} (h : ReachIn φ S D k p) :
    ∃ p', ReachIn φ S D ((2 * n + 1) ^ D) p' ∧ dft φ p' = dft φ p := by
  classical
  set N := (2 * n + 1) ^ D
  have hB := MetaMathlibExt.FreeGroupBall.Internal.ball_finite n D
  have hNB := MetaMathlibExt.FreeGroupBall.Internal.ncard_norm_le n D
  -- the sets of defects stabilise within `N` steps
  have hstab : ∃ k ≤ N, defects φ S D (k + 1) ⊆ defects φ S D k := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    have hgrow : ∀ k ≤ N + 1, k + 1 ≤ (defects φ S D k).ncard := by
      intro k hk
      induction k with
      | zero =>
        have : (1 : FreeGroup (Fin n)) ∈ defects φ S D 0 := ⟨1, ReachIn.zero, by simp [dft]⟩
        have hfin : (defects φ S D 0).Finite := hB.subset (defects_subset 0)
        have h1 := (Set.ncard_pos hfin).mpr ⟨_, this⟩
        omega
      | succ k ih =>
        have h1 := ih (by omega)
        have hsub : defects φ S D k ⊂ defects φ S D (k + 1) :=
          Set.ssubset_iff_subset_ne.mpr ⟨defects_mono (by omega), fun h => hcon k (by omega)
            (h ▸ le_refl _)⟩
        have h2 := Set.ncard_lt_ncard hsub (hB.subset (defects_subset _))
        omega
    have h1 := hgrow (N + 1) le_rfl
    have h2 := Set.ncard_le_ncard (defects_subset (φ := φ) (S := S) (N + 1)) hB
    omega
  obtain ⟨k₀, hkN, hk⟩ := hstab
  have hall : ∀ j, defects φ S D (k₀ + j) ⊆ defects φ S D k₀ := by
    intro j
    induction j with
    | zero => exact le_refl _
    | succ j ih =>
      rintro d ⟨q, hq, rfl⟩
      cases hq with
      | step hp hs hqd =>
        obtain ⟨p'', hp'', hd''⟩ := ih ⟨_, hp, rfl⟩
        obtain ⟨hreach, hdq⟩ := transport hp'' hd'' hs hqd
        exact hk ⟨_, hreach, hdq⟩
  rcases le_or_gt k N with hle | hgt
  · exact ⟨p, reachIn_mono hle h, rfl⟩
  · have hmem : dft φ p ∈ defects φ S D (k₀ + (k - k₀)) := ⟨p, by
      rw [show k₀ + (k - k₀) = k by omega]; exact h, rfl⟩
    obtain ⟨p'', hp'', hd⟩ := hall _ hmem
    exact ⟨p'', reachIn_mono hkN hp'', hd⟩

private theorem mem_closure_of_reachIn {k : ℕ} {w : FreeGroup (Fin n)} (hw : φ w = w)
    (h : ReachIn φ S D k w) :
    w ∈ Subgroup.closure {g | φ g = g ∧ g.norm ≤ (2 * (2 * n + 1) ^ D + 1) * S} := by
  classical
  set N := (2 * n + 1) ^ D
  set H := Subgroup.closure {g : FreeGroup (Fin n) | φ g = g ∧ g.norm ≤ (2 * N + 1) * S}
  -- a short representative for each reachable defect
  have ht : ∀ {j : ℕ} {p : FreeGroup (Fin n)}, ReachIn φ S D j p →
      ∃ t, ReachIn φ S D N t ∧ dft φ t = dft φ p := fun hp => exists_reachIn_le hp
  have key : ∀ {j : ℕ} {p : FreeGroup (Fin n)}, ReachIn φ S D j p →
      ∀ t, ReachIn φ S D N t → dft φ t = dft φ p → p * t⁻¹ ∈ H := by
    intro j p hp
    induction hp with
    | zero =>
      intro t htN hdt
      have hfix : φ t = t := by
        have := fixed_of_dft_eq (φ := φ) hdt.symm
        simpa using this
      rw [one_mul]
      refine H.inv_mem (Subgroup.subset_closure ⟨hfix, ?_⟩)
      have := norm_le htN
      nlinarith
    | @step j p q hp hs hq ih =>
      intro t htN hdt
      obtain ⟨t', ht'N, hdt'⟩ := ht hp
      have h1 := ih t' ht'N hdt'
      obtain ⟨-, hd⟩ := transport ht'N hdt' hs hq
      have hg : φ (t' * p⁻¹ * q * t⁻¹) = t' * p⁻¹ * q * t⁻¹ := by
        have := fixed_of_dft_eq (φ := φ) (hd.trans hdt.symm).symm
        simpa [mul_assoc] using this
      have hgnorm : (t' * p⁻¹ * q * t⁻¹).norm ≤ (2 * N + 1) * S := by
        have e1 := norm_le ht'N
        have e2 := norm_le htN
        have e : t' * p⁻¹ * q * t⁻¹ = (t' * (p⁻¹ * q)) * t⁻¹ := by group
        rw [e]
        calc ((t' * (p⁻¹ * q)) * t⁻¹).norm ≤ (t' * (p⁻¹ * q)).norm + t⁻¹.norm := norm_mul_le _ _
          _ ≤ t'.norm + (p⁻¹ * q).norm + t.norm := by
              rw [norm_inv_eq]
              have := norm_mul_le t' (p⁻¹ * q)
              omega
          _ ≤ N * S + S + N * S := by omega
          _ = (2 * N + 1) * S := by ring
      have h2 : t' * p⁻¹ * q * t⁻¹ ∈ H := Subgroup.subset_closure ⟨hg, hgnorm⟩
      have : q * t⁻¹ = (p * t'⁻¹) * (t' * p⁻¹ * q * t⁻¹) := by group
      rw [this]
      exact H.mul_mem h1 h2
  obtain ⟨t, htN, hdt⟩ := ht h
  have h1 := key h t htN hdt
  have hfix : φ t = t := by
    have hdw : dft φ w = 1 := by simp [dft, hw]
    have := fixed_of_dft_eq (φ := φ) (p := w) (q := t) (by rw [hdt])
    rw [_root_.map_mul, _root_.map_inv, hw] at this
    have : φ t = t := by
      have h3 : φ t * w⁻¹ = t * w⁻¹ := this
      simpa using h3
    exact this
  have h2 : t ∈ H := Subgroup.subset_closure ⟨hfix, by
    have := norm_le htN
    nlinarith⟩
  have : w = (w * t⁻¹) * t := by group
  rw [this]
  exact H.mul_mem h1 h2

private theorem exists_reachIn {w : FreeGroup (Fin n)}
    (h : Relation.ReflTransGen (fun p q => (p⁻¹ * q).norm ≤ S ∧ (q⁻¹ * φ q).norm ≤ D) 1 w) :
    ∃ k, ReachIn φ S D k w := by
  induction h with
  | refl => exact ⟨0, .zero⟩
  | tail _ h ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, .step hk h.1 h.2⟩

-- A fixed element reached from `1` by steps of length at most `S` through elements with defects of
-- length at most `D` is a product of fixed elements of length at most
-- `(2 * (2 * n + 1) ^ D + 1) * S`.
public theorem mem_closure_of_chain {w : FreeGroup (Fin n)} (hw : φ w = w)
    (h : Relation.ReflTransGen (fun p q => (p⁻¹ * q).norm ≤ S ∧ (q⁻¹ * φ q).norm ≤ D) 1 w) :
    w ∈ Subgroup.closure {g | φ g = g ∧ g.norm ≤ (2 * (2 * n + 1) ^ D + 1) * S} :=
  let ⟨_, hk⟩ := exists_reachIn h
  mem_closure_of_reachIn hw hk

end MetaMathlibExt.FreeGroupFixedChain.Internal
