/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Pins
import CSLibExt.Complexity.KeyTheorems.Fagin.Arith

/-!
# The pinned instance is well formed
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition
open MetaMathlibExt.Complexity.KeyTheorems.Fagin.Arith (mul_add_uniq)

private theorem hostIdx_ne (k : ℕ) : hostIdx k false ≠ hostIdx k true := by
  intro h
  have := lidx_inj (k := k) (v := .host false) (v' := .host true) trivial trivial h
  simp at this

/- **The pinned instance is well formed.** -/
theorem wellFormed_pins (k : ℕ) {I : BkVPGInstance} (hI : WellFormed I) : WellFormed
    (pins k I) := by
  have hP := pinSize_pos k
  have hle : ∀ e ∈ localEdges k, e.1 < pinSize k ∧ e.2 < pinSize k ∧ e.1 < e.2 := by
    rintro ⟨a, b⟩ h
    have := mem_localEdges.mp h; simp only; omega
  have h0 := hostIdx_lt k false
  have h1 := hostIdx_lt k true
  have hne := hostIdx_ne k
  refine ⟨?_, fun e he => ?_⟩
  · simp only [pins]
    refine List.Nodup.append ?_ ?_ ?_
    · rw [List.nodup_flatMap]
      refine ⟨fun x _ => (nodup_localEdges k).map ?_, ?_⟩
      · rintro ⟨a, b⟩ ⟨a', b'⟩ h
        simp only [Prod.mk.injEq] at h ⊢; omega
      · refine (List.nodup_dedup _).pairwise_of_forall_ne fun x _ x' _ hxx' => ?_
        simp only [Function.onFun, List.disjoint_left, List.mem_map]
        rintro ⟨g, g'⟩ ⟨⟨a, b⟩, hab, he1⟩ ⟨⟨a', b'⟩, hab', he2⟩
        simp only [Prod.mk.injEq] at he1 he2
        have := hle _ hab; have := hle _ hab'
        simp only at *
        exact hxx' (mul_add_uniq (by omega) (by omega) (he1.1.trans he2.1.symm)).1
    · rw [List.nodup_flatMap]
      refine ⟨fun e _ => ?_, ?_⟩
      · simp only [crossEdges, List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
          or_false, List.nodup_nil, and_true, not_or]
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
          (try simp only [true_and, not_false_eq_true, and_true]) <;>
          intro h <;> (try have := h.1) <;> (try have := h.2) <;> omega
      · refine hI.1.pairwise_of_forall_ne fun e _ e' _ hee' => ?_
        simp only [Function.onFun, List.disjoint_left]
        intro g hg hg'
        simp only [crossEdges, List.mem_cons, List.not_mem_nil, or_false] at hg hg'
        apply hee'
        rcases hg with rfl | rfl | rfl | rfl <;> rcases hg' with h | h | h | h <;>
          simp only [Prod.mk.injEq] at h <;>
          exact Prod.ext (mul_add_uniq (by omega) (by omega) h.1).1
            (mul_add_uniq (by omega) (by omega) h.2).1
    · intro g hg hg'
      rw [List.mem_flatMap] at hg hg'
      obtain ⟨x, -, hx⟩ := hg
      obtain ⟨e, he, he'⟩ := hg'
      rw [List.mem_map] at hx
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
      have := hle _ hab
      have hd := (hI.2 e he).2.2.1
      simp only [crossEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he' this
      rcases he' with h | h | h | h <;>
        exact hd ((mul_add_uniq (by omega) (by omega) h.1).1.symm.trans
          (mul_add_uniq (by omega) (by omega) h.2).1)
  · obtain ⟨g, g'⟩ := e
    rcases mem_pins.mp he with ⟨x, hxV, a, b, hab, rfl, rfl⟩ | ⟨e, he1, s, s', rfl, rfl⟩
    · have := mem_localEdges.mp hab
      have hx : x < I.1 := by
        obtain ⟨e, he, h | h⟩ := mem_pinVerts.mp hxV
        · rw [← h]; exact (hI.2 e he).1
        · rw [← h]; exact (hI.2 e he).2.1
      refine ⟨?_, ?_, by simp only; omega, fun hrev => ?_⟩
      · simp only [pins]
        calc x * pinSize k + a < (x + 1) * pinSize k := by rw [add_mul]; omega
          _ ≤ I.1 * pinSize k := Nat.mul_le_mul_right _ hx
      · simp only [pins]
        calc x * pinSize k + b < (x + 1) * pinSize k := by rw [add_mul]; omega
          _ ≤ I.1 * pinSize k := Nat.mul_le_mul_right _ hx
      · rcases mem_pins.mp hrev with ⟨x', -, a', b', hab', h1, h2⟩ | ⟨e', he', t, t', h1, h2⟩
        · have := mem_localEdges.mp hab'
          obtain ⟨-, h3⟩ := mul_add_uniq (by omega) (by omega) h1
          obtain ⟨-, h4⟩ := mul_add_uniq (by omega) (by omega) h2
          omega
        · have hb1 := (mul_add_uniq (by omega) (hostIdx_lt k t) h1).1
          have hb2 := (mul_add_uniq (by omega) (hostIdx_lt k t') h2).1
          exact (hI.2 e' he').2.2.1 (hb1.symm.trans hb2)
    · have hb := hI.2 e he1
      have hs := hostIdx_lt k s
      have hs' := hostIdx_lt k s'
      refine ⟨?_, ?_, fun h => hb.2.2.1 (mul_add_uniq hs hs' h).1, fun hrev => ?_⟩
      · simp only [pins]
        calc e.1 * pinSize k + hostIdx k s < (e.1 + 1) * pinSize k := by rw [add_mul]; omega
          _ ≤ I.1 * pinSize k := Nat.mul_le_mul_right _ hb.1
      · simp only [pins]
        calc e.2 * pinSize k + hostIdx k s' < (e.2 + 1) * pinSize k := by rw [add_mul]; omega
          _ ≤ I.1 * pinSize k := Nat.mul_le_mul_right _ hb.2.1
      · rcases mem_pins.mp hrev with ⟨x', -, a', b', hab', h1, h2⟩ | ⟨e', he', t, t', h1, h2⟩
        · have := mem_localEdges.mp hab'
          have hb1 := (mul_add_uniq hs' (by omega) h1).1
          have hb2 := (mul_add_uniq hs (by omega) h2).1
          exact hb.2.2.1 (hb2.trans hb1.symm)
        · have hb1 := (mul_add_uniq hs' (hostIdx_lt k t) h1).1
          have hb2 := (mul_add_uniq hs (hostIdx_lt k t') h2).1
          apply hb.2.2.2
          have : e' = (e.2, e.1) := Prod.ext hb1.symm hb2.symm
          rw [← this]; exact he'

private theorem cross_mem {k : ℕ} {I : BkVPGInstance} {e : ℕ × ℕ} (he : e ∈ I.2) :
    (e.1 * pinSize k + hostIdx k false, e.2 * pinSize k + hostIdx k false) ∈ (pins k I).2 :=
  mem_pins.mpr (.inr ⟨e, he, false, false, rfl, rfl⟩)

/- A well-formed pinned instance comes from a well-formed instance. -/
theorem wellFormed_of_pins (k : ℕ) {I : BkVPGInstance}
    (h : WellFormed (pins k I)) : WellFormed I := by
  have hP := pinSize_pos k
  have h0 := hostIdx_lt k false
  refine ⟨?_, fun e he => ?_⟩
  · have hB : (I.2.flatMap (crossEdges k)).Nodup := by
      have := h.1; simp only [pins] at this; exact this.of_append_right
    rw [List.nodup_flatMap] at hB
    refine hB.2.imp fun {a b} hab hEq => ?_
    subst hEq
    have : (a.1 * pinSize k + hostIdx k false, a.2 * pinSize k + hostIdx k false) ∈
      crossEdges k a := by
      simp [crossEdges]
    exact hab this this
  · have hc := h.2 _ (cross_mem (k := k) he)
    obtain ⟨c1, c2, c3, c4⟩ := hc
    have c1' : e.1 * pinSize k + hostIdx k false < I.1 * pinSize k := c1
    have c2' : e.2 * pinSize k + hostIdx k false < I.1 * pinSize k := c2
    refine ⟨?_, ?_, fun e' => c3 (by rw [e']),
      fun hrev => c4 (cross_mem (k := k) (e := (e.2, e.1)) hrev)⟩
    · by_contra hlt
      have : I.1 * pinSize k ≤ e.1 * pinSize k := Nat.mul_le_mul_right _ (by omega)
      omega
    · by_contra hlt
      have : I.1 * pinSize k ≤ e.2 * pinSize k := Nat.mul_le_mul_right _ (by omega)
      omega

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
