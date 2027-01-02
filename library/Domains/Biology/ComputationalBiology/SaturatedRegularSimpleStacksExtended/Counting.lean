/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Signature

/-!
# Counting saturated extended stacks by primary component type

On an interval of length at least `6` the nine types are pairwise disjoint because each is
recognized by the degrees of the two terminal vertices and the presence of the arc joining them, so
the number of saturated extended stacks is the sum of the nine numbers, and the three reflected
types have the same counts as the types they reflect.

## Main results

* `cnt_esatC_eq`: for `a + 6 ≤ b`, `cnt ESatC a b k` is
  `2 * (cnt FamA1 + cnt FamA2 + cnt FamA3) + cnt FamA4 + cnt FamA5 + cnt FamA6` at `a`, `b`, `k`.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

open Classical in
/-- **Counting a union of two classes disjoint on the interval.** -/
private theorem cnt_or_of {P Q : Cls} {a b : ℕ} (h : ∀ D, D ⊆ box a b → P a b D → Q a b D → False)
    (k : ℕ) : cnt (Or P Q) a b k = cnt P a b k + cnt Q a b k := by
  unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext D
    simp only [Finset.mem_union, Finset.mem_filter]
    simp only [Or]
    tauto
  · rw [Finset.disjoint_left]
    intro D h1 h2
    simp only [Finset.mem_filter, Finset.mem_powerset] at h1 h2
    exact h D h1.1 h1.2.1 h2.2.1

open Classical in
/-- **Classes with the same sets on an interval have the same count there.** -/
private theorem cnt_congr_of {P Q : Cls} {a b : ℕ} (h : ∀ D, D ⊆ box a b → (P a b D ↔ Q a b D))
    (k : ℕ) :
    cnt P a b k = cnt Q a b k := by
  unfold cnt
  congr 1
  refine Finset.filter_congr fun D hD => ?_
  rw [h D (Finset.mem_powerset.mp hD)]

/-- The signature of a type: the degrees at the two terminals and the joining arc. -/
private def Sig (a b : ℕ) (D : Finset (ℕ × ℕ)) (x y : ℕ) (z : Prop) : Prop :=
  degree D a = x ∧ degree D (b - 1) = y ∧ z

private theorem sig_refl {P : Cls} {a b x y : ℕ} {z : Prop} {D : Finset (ℕ × ℕ)} (hab : a < b)
    (hD : D ⊆ box a b) (hP : Refl P a b D)
    (hsig : ∀ E, P a b E → degree E a = x ∧ degree E (b - 1) = y ∧ ((a, b - 1) ∈ E ↔ z)) :
    degree D a = y ∧ degree D (b - 1) = x ∧ ((a, b - 1) ∈ D ↔ z) := by
  obtain ⟨h1, h2, h3⟩ := hsig _ hP
  rw [reflect_degree_left hD hab] at h1
  rw [reflect_degree_right hD hab] at h2
  rw [reflect_span hD (by omega)] at h3
  exact ⟨h2, h1, h3⟩

private theorem sig_span_clash {D : Finset (ℕ × ℕ)} {p : ℕ × ℕ} (h1 : p ∈ D ↔ True)
    (h2 : p ∈ D ↔ False) : False := h2.mp (h1.mpr trivial)

/-! ### The nine counts -/

open Classical in
/-- **The number of saturated extended stacks by type.**

Source: derived here. -/
theorem cnt_esatC_eq {a b : ℕ} (hab : a + 6 ≤ b) (k : ℕ) :
    cnt ESatC a b k = 2 * (cnt FamA1 a b k + cnt FamA2 a b k + cnt FamA3 a b k) +
      cnt FamA4 a b k + cnt FamA5 a b k + cnt FamA6 a b k := by
  -- the signatures of the nine types
  have s1 : ∀ D, D ⊆ box a b → FamA1 a b D →
      degree D a = 2 ∧ degree D (b - 1) = 0 ∧ ((a, b - 1) ∈ D ↔ False) := by
    intro D hD h
    obtain ⟨h1, h2, h3⟩ := famA1_sig hab h
    exact ⟨h1, h2, ⟨fun hm => h3 hm, fun hf => hf.elim⟩⟩
  have s2 : ∀ D, D ⊆ box a b → FamA2 a b D →
      degree D a = 2 ∧ degree D (b - 1) = 1 ∧ ((a, b - 1) ∈ D ↔ True) := by
    intro D hD h
    obtain ⟨h1, h2, h3⟩ := famA2_sig hab h
    exact ⟨h1, h2, ⟨fun _ => trivial, fun _ => h3⟩⟩
  have s3 : ∀ D, D ⊆ box a b → FamA3 a b D →
      degree D a = 2 ∧ degree D (b - 1) = 1 ∧ ((a, b - 1) ∈ D ↔ False) := by
    intro D hD h
    obtain ⟨h1, h2, h3⟩ := famA3_sig hab h
    exact ⟨h1, h2, ⟨fun hm => h3 hm, fun hf => hf.elim⟩⟩
  have s4 : ∀ D, D ⊆ box a b → FamA4 a b D →
      degree D a = 1 ∧ degree D (b - 1) = 1 ∧ ((a, b - 1) ∈ D ↔ True) := by
    intro D hD h
    obtain ⟨h1, h2, h3⟩ := famA4_sig hab h
    exact ⟨h1, h2, ⟨fun _ => trivial, fun _ => h3⟩⟩
  have s5 : ∀ D, D ⊆ box a b → FamA5 a b D →
      degree D a = 2 ∧ degree D (b - 1) = 2 ∧ ((a, b - 1) ∈ D ↔ True) := by
    intro D hD h
    obtain ⟨h1, h2, h3⟩ := famA5_sig hab h
    exact ⟨h1, h2, ⟨fun _ => trivial, fun _ => h3⟩⟩
  have s6 : ∀ D, D ⊆ box a b → FamA6 a b D →
      degree D a = 2 ∧ degree D (b - 1) = 2 ∧ ((a, b - 1) ∈ D ↔ False) := by
    intro D hD h
    obtain ⟨h1, h2, h3⟩ := famA6_sig hab h
    exact ⟨h1, h2, ⟨fun hm => h3 hm, fun hf => hf.elim⟩⟩
  have r1 : ∀ D, D ⊆ box a b → Refl FamA1 a b D →
      degree D a = 0 ∧ degree D (b - 1) = 2 ∧ ((a, b - 1) ∈ D ↔ False) := by
    intro D hD h
    refine sig_refl (by omega) hD h fun E hE => ?_
    obtain ⟨h1, h2, h3⟩ := famA1_sig hab hE
    exact ⟨h1, h2, ⟨fun hm => h3 hm, fun hf => hf.elim⟩⟩
  have r2 : ∀ D, D ⊆ box a b → Refl FamA2 a b D →
      degree D a = 1 ∧ degree D (b - 1) = 2 ∧ ((a, b - 1) ∈ D ↔ True) := by
    intro D hD h
    refine sig_refl (by omega) hD h fun E hE => ?_
    obtain ⟨h1, h2, h3⟩ := famA2_sig hab hE
    exact ⟨h1, h2, ⟨fun _ => trivial, fun _ => h3⟩⟩
  have r3 : ∀ D, D ⊆ box a b → Refl FamA3 a b D →
      degree D a = 1 ∧ degree D (b - 1) = 2 ∧ ((a, b - 1) ∈ D ↔ False) := by
    intro D hD h
    refine sig_refl (by omega) hD h fun E hE => ?_
    obtain ⟨h1, h2, h3⟩ := famA3_sig hab hE
    exact ⟨h1, h2, ⟨fun hm => h3 hm, fun hf => hf.elim⟩⟩
  -- the classification as a chain of unions
  have hiff : ∀ D, D ⊆ box a b → (ESatC a b D ↔
      Or FamA1 (Or (Refl FamA1) (Or FamA2 (Or (Refl FamA2) (Or FamA3 (Or (Refl FamA3)
        (Or FamA4 (Or FamA5 FamA6))))))) a b D) := by
    intro D hD
    rw [esatC_iff hab hD]
    rfl
  rw [cnt_congr_of hiff k]
  rw [cnt_or_of (fun D hD h1 h2 => ?_) k]
  rotate_left
  · obtain ⟨p1, p2, p3⟩ := s1 D hD h1
    have h2' : Refl FamA1 a b D ∨ FamA2 a b D ∨ Refl FamA2 a b D ∨ FamA3 a b D ∨
      Refl FamA3 a b D ∨ FamA4 a b D ∨ FamA5 a b D ∨ FamA6 a b D := h2
    rcases h2' with h | h | h | h | h | h | h | h
    · obtain ⟨q1, q2, q3⟩ := r1 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s2 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := r2 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s3 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := r3 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s4 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s5 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s6 D hD h
      omega
  rw [cnt_or_of (fun D hD h1 h2 => ?_) k]
  rotate_left
  · obtain ⟨p1, p2, p3⟩ := r1 D hD h1
    have h2' : FamA2 a b D ∨ Refl FamA2 a b D ∨ FamA3 a b D ∨
      Refl FamA3 a b D ∨ FamA4 a b D ∨ FamA5 a b D ∨ FamA6 a b D := h2
    rcases h2' with h | h | h | h | h | h | h
    · obtain ⟨q1, q2, q3⟩ := s2 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := r2 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s3 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := r3 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s4 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s5 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s6 D hD h
      omega
  rw [cnt_or_of (fun D hD h1 h2 => ?_) k]
  rotate_left
  · obtain ⟨p1, p2, p3⟩ := s2 D hD h1
    have h2' : Refl FamA2 a b D ∨ FamA3 a b D ∨
      Refl FamA3 a b D ∨ FamA4 a b D ∨ FamA5 a b D ∨ FamA6 a b D := h2
    rcases h2' with h | h | h | h | h | h
    · obtain ⟨q1, q2, q3⟩ := r2 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s3 D hD h
      exact sig_span_clash p3 q3
    · obtain ⟨q1, q2, q3⟩ := r3 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s4 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s5 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s6 D hD h
      omega
  rw [cnt_or_of (fun D hD h1 h2 => ?_) k]
  rotate_left
  · obtain ⟨p1, p2, p3⟩ := r2 D hD h1
    have h2' : FamA3 a b D ∨ Refl FamA3 a b D ∨ FamA4 a b D ∨ FamA5 a b D ∨ FamA6 a b D := h2
    rcases h2' with h | h | h | h | h
    · obtain ⟨q1, q2, q3⟩ := s3 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := r3 D hD h
      exact sig_span_clash p3 q3
    · obtain ⟨q1, q2, q3⟩ := s4 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s5 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s6 D hD h
      omega
  rw [cnt_or_of (fun D hD h1 h2 => ?_) k]
  rotate_left
  · obtain ⟨p1, p2, p3⟩ := s3 D hD h1
    have h2' : Refl FamA3 a b D ∨ FamA4 a b D ∨ FamA5 a b D ∨ FamA6 a b D := h2
    rcases h2' with h | h | h | h
    · obtain ⟨q1, q2, q3⟩ := r3 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s4 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s5 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s6 D hD h
      omega
  rw [cnt_or_of (fun D hD h1 h2 => ?_) k]
  rotate_left
  · obtain ⟨p1, p2, p3⟩ := r3 D hD h1
    have h2' : FamA4 a b D ∨ FamA5 a b D ∨ FamA6 a b D := h2
    rcases h2' with h | h | h
    · obtain ⟨q1, q2, q3⟩ := s4 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s5 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s6 D hD h
      omega
  rw [cnt_or_of (fun D hD h1 h2 => ?_) k]
  rotate_left
  · obtain ⟨p1, p2, p3⟩ := s4 D hD h1
    have h2' : FamA5 a b D ∨ FamA6 a b D := h2
    rcases h2' with h | h
    · obtain ⟨q1, q2, q3⟩ := s5 D hD h
      omega
    · obtain ⟨q1, q2, q3⟩ := s6 D hD h
      omega
  rw [cnt_or_of (fun D hD h1 h2 => ?_) k]
  rotate_left
  · obtain ⟨p1, p2, p3⟩ := s5 D hD h1
    obtain ⟨q1, q2, q3⟩ := s6 D hD h2
    exact sig_span_clash p3 q3
  rw [cnt_refl, cnt_refl, cnt_refl]
  ring

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
