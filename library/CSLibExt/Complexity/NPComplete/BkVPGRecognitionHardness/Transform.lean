/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Double
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Parity

/-!
# Transforming a model

Doubling a model and moving it away from the axes keeps paths, bends and meetings; afterwards no
point has two odd coordinates, all coordinates are at least two, and disjoint paths have no
neighbouring points.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

/- Translation of a path. -/
def shiftP (a b : ℕ) (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := P.map fun c => (c.1 + a, c.2 + b)

private theorem shift_inj (a b : ℕ) : Function.Injective (fun c : ℕ × ℕ => (c.1 + a, c.2 + b)) := by
  intro c d h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)

private theorem mem_shiftP {a b : ℕ} {P : List (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ shiftP a b P ↔ ∃ d ∈ P, c = (d.1 + a, d.2 + b) := by
  simp only [shiftP, List.mem_map]
  exact ⟨fun ⟨d, hd, h⟩ => ⟨d, hd, h.symm⟩, fun ⟨d, hd, h⟩ => ⟨d, hd, h.symm⟩⟩

theorem bends_shiftP (a b : ℕ) : ∀ P : List (ℕ × ℕ), bends (shiftP a b P) = bends P
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | p :: q :: r :: ps => by
    have ih := bends_shiftP a b (q :: r :: ps)
    simp only [shiftP, List.map_cons] at ih ⊢
    rw [bends_cons_cons_cons, bends_cons_cons_cons, ih]
    simp only
    have e1 : (p.2 + b = q.2 + b) ↔ p.2 = q.2 := by omega
    have e2 : (q.2 + b = r.2 + b) ↔ q.2 = r.2 := by omega
    simp only [e1, e2, ne_eq]

theorem isGridPath_shiftP (a b : ℕ) {P : List (ℕ × ℕ)} (h : IsGridPath P) :
    IsGridPath (shiftP a b P) := by
  refine ⟨by simpa [shiftP] using h.1, List.Nodup.map (shift_inj a b) h.2.1, ?_⟩
  simp only [shiftP]
  rw [List.isChain_map]
  exact h.2.2.imp fun c d hcd => by simp only [GridAdj] at hcd ⊢; omega

private theorem meet_shiftP (a b : ℕ) {P Q : List (ℕ × ℕ)} :
    (∃ c ∈ shiftP a b P, c ∈ shiftP a b Q) ↔ ∃ c ∈ P, c ∈ Q := by
  constructor
  · rintro ⟨c, hc1, hc2⟩
    obtain ⟨d, hd, rfl⟩ := mem_shiftP.mp hc1
    obtain ⟨d', hd', he⟩ := mem_shiftP.mp hc2
    have := shift_inj a b he
    exact ⟨d, hd, this ▸ hd'⟩
  · rintro ⟨c, hc1, hc2⟩
    exact ⟨_, mem_shiftP.mpr ⟨c, hc1, rfl⟩, mem_shiftP.mpr ⟨c, hc2, rfl⟩⟩

/- The transform of a model: doubled, then moved two steps away from the axes. -/
def tf (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := shiftP 2 2 (dbl P)

theorem isGridPath_tf {P : List (ℕ × ℕ)} (h : IsGridPath P) : IsGridPath (tf P) :=
  isGridPath_shiftP 2 2 (isGridPath_dbl h)

theorem bends_tf (P : List (ℕ × ℕ)) : bends (tf P) = bends P := by
  rw [tf, bends_shiftP, bends_dbl]

theorem meet_tf {P Q : List (ℕ × ℕ)} (hP : P.IsChain GridAdj) (hQ : Q.IsChain GridAdj) :
    (∃ c ∈ tf P, c ∈ tf Q) ↔ ∃ c ∈ P, c ∈ Q := by
  rw [tf, tf, meet_shiftP, dbl_meet hP hQ]

theorem coords_tf {P : List (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∈ tf P) : 2 ≤ c.1 ∧ 2 ≤ c.2 := by
  obtain ⟨d, -, rfl⟩ := mem_shiftP.mp hc; simp

theorem par_tf {P : List (ℕ × ℕ)} (hP : P.IsChain GridAdj) {c : ℕ × ℕ} (hc : c ∈ tf P) :
    ¬ OddOdd c := by
  obtain ⟨d, hd, rfl⟩ := mem_shiftP.mp hc
  rcases (mem_dbl P d).mp hd with ⟨p, -, rfl⟩ | ⟨p, q, hpq, rfl⟩
  · simp [OddOdd, twice]
  · have := adj_of_zip_tail hP hpq
    simp only [OddOdd, midp, GridAdj] at this ⊢; omega

theorem apart_tf {P Q : List (ℕ × ℕ)} (hP : P.IsChain GridAdj) (hQ : Q.IsChain GridAdj)
    (hdisj : ∀ c ∈ P, c ∉ Q) : ∀ c ∈ tf P, ∀ d ∈ tf Q, ¬ GridAdj c d := by
  intro c hc d hd hcd
  obtain ⟨c', hc', rfl⟩ := mem_shiftP.mp hc
  obtain ⟨d', hd', rfl⟩ := mem_shiftP.mp hd
  exact dbl_apart hP hQ hdisj hc' hd' (by simp only [GridAdj] at hcd ⊢; omega)

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
