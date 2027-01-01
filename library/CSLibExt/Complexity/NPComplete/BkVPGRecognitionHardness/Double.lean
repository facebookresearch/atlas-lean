/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Straight

/-!
# Doubling a grid model

Scaling by two and inserting the midpoint of every step keeps grid paths, their bends and which
paths meet; after doubling, points of two disjoint paths are never neighbours.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

/- A grid point at double scale. -/
def twice (p : ℕ × ℕ) : ℕ × ℕ := (2 * p.1, 2 * p.2)

/- The midpoint of a grid step, at double scale. -/
def midp (p q : ℕ × ℕ) : ℕ × ℕ := (p.1 + q.1, p.2 + q.2)

/- A path at double scale, with the midpoint of every step inserted. -/
def dbl : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | [p] => [twice p]
  | p :: q :: rest => twice p :: midp p q :: dbl (q :: rest)

theorem mem_dbl : ∀ (P : List (ℕ × ℕ)) (c : ℕ × ℕ), c ∈ dbl P ↔
    (∃ p ∈ P, c = twice p) ∨ (∃ p q, (p, q) ∈ P.zip P.tail ∧ c = midp p q)
  | [], c => by simp [dbl]
  | [p], c => by simp [dbl]
  | p :: q :: rest, c => by
    have ih := mem_dbl (q :: rest) c
    simp only [dbl, List.mem_cons, ih, List.tail_cons, List.zip_cons_cons]
    constructor
    · rintro (h | h | (⟨p', hp', h⟩ | ⟨p', q', hpq, h⟩))
      · exact .inl ⟨p, .inl rfl, h⟩
      · exact .inr ⟨p, q, .inl rfl, h⟩
      · exact .inl ⟨p', .inr hp', h⟩
      · exact .inr ⟨p', q', .inr hpq, h⟩
    · rintro (⟨p', hp' | hp', h⟩ | ⟨p', q', hpq | hpq, h⟩)
      · subst hp'; exact .inl h
      · exact .inr (.inr (.inl ⟨p', hp', h⟩))
      · simp only [Prod.mk.injEq] at hpq; obtain ⟨rfl, rfl⟩ := hpq; exact .inr (.inl h)
      · exact .inr (.inr (.inr ⟨p', q', hpq, h⟩))

private theorem twice_inj {p q : ℕ × ℕ} (h : twice p = twice q) : p = q := by
  simp only [twice, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

/- A doubled point is not the midpoint of a grid step. -/
private theorem twice_ne_midp {p a b : ℕ × ℕ} (hab : GridAdj a b) : twice p ≠ midp a b := by
  simp only [twice, midp, ne_eq, Prod.mk.injEq]
  simp only [GridAdj] at hab
  omega

/- A midpoint determines its step, up to the direction. -/
private theorem midp_inj {a b c d : ℕ × ℕ} (hab : GridAdj a b) (hcd : GridAdj c d)
    (h : midp a b = midp c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  simp only [midp, Prod.mk.injEq] at h
  simp only [GridAdj] at hab hcd
  simp only [Prod.mk.injEq]
  omega

private theorem mem_zip_tail {P : List (ℕ × ℕ)} {p q : ℕ × ℕ} (h : (p, q) ∈ P.zip P.tail) :
    p ∈ P ∧ q ∈ P :=
  ⟨(List.of_mem_zip h).1, List.mem_of_mem_tail (List.of_mem_zip h).2⟩

theorem adj_of_zip_tail {P : List (ℕ × ℕ)} (hP : P.IsChain GridAdj) {p q : ℕ × ℕ}
    (h : (p, q) ∈ P.zip P.tail) : GridAdj p q := by
  induction P with
  | nil => simp at h
  | cons a P ih =>
    rcases P with _ | ⟨b, P⟩
    · simp at h
    · obtain ⟨hab, hP'⟩ := List.isChain_cons_cons.mp hP
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact hab
      · exact ih hP' h

/- **Doubling keeps meetings.** Two doubled paths meet exactly when the paths meet. -/
theorem dbl_meet {P Q : List (ℕ × ℕ)} (hP : P.IsChain GridAdj) (hQ : Q.IsChain GridAdj) :
    (∃ c ∈ dbl P, c ∈ dbl Q) ↔ ∃ c ∈ P, c ∈ Q := by
  constructor
  · rintro ⟨c, hcP, hcQ⟩
    rw [mem_dbl] at hcP hcQ
    rcases hcP with ⟨p, hp, rfl⟩ | ⟨a, b, hab, rfl⟩ <;> rcases hcQ with ⟨q, hq, h⟩ | ⟨c', d, hcd, h⟩
    · exact ⟨p, hp, twice_inj h ▸ hq⟩
    · exact absurd h (twice_ne_midp (adj_of_zip_tail hQ hcd))
    · exact absurd h.symm (twice_ne_midp (adj_of_zip_tail hP hab))
    · rcases midp_inj (adj_of_zip_tail hP hab) (adj_of_zip_tail hQ hcd) h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨a, (mem_zip_tail hab).1, (mem_zip_tail hcd).1⟩
      · exact ⟨a, (mem_zip_tail hab).1, (mem_zip_tail hcd).2⟩
  · rintro ⟨c, hcP, hcQ⟩
    exact ⟨twice c, (mem_dbl P _).mpr (.inl ⟨c, hcP, rfl⟩), (mem_dbl Q _).mpr (.inl ⟨c, hcQ, rfl⟩)⟩

/- **Doubling separates.** Points of two disjoint doubled paths are never neighbours. -/
theorem dbl_apart {P Q : List (ℕ × ℕ)} (hP : P.IsChain GridAdj) (hQ : Q.IsChain GridAdj)
    (hdisj : ∀ c ∈ P, c ∉ Q) {x y : ℕ × ℕ} (hx : x ∈ dbl P) (hy : y ∈ dbl Q) : ¬ GridAdj x y := by
  intro hxy
  rw [mem_dbl] at hx hy
  rcases hx with ⟨p, hp, rfl⟩ | ⟨a, b, hab, rfl⟩ <;> rcases hy with ⟨q, hq, rfl⟩ | ⟨c, d, hcd, rfl⟩
  · simp only [twice, GridAdj] at hxy; omega
  · have h1 := adj_of_zip_tail hQ hcd
    obtain ⟨hc, hd⟩ := mem_zip_tail hcd
    obtain ⟨p1, p2⟩ := p; obtain ⟨c1, c2⟩ := c; obtain ⟨d1, d2⟩ := d
    simp only [twice, midp, GridAdj] at hxy h1
    rcases (show (c1, c2) = (p1, p2) ∨ (d1, d2) = (p1, p2) by simp only [Prod.mk.injEq]; omega)
      with e | e
    · exact hdisj _ hp (e ▸ hc)
    · exact hdisj _ hp (e ▸ hd)
  · have h1 := adj_of_zip_tail hP hab
    obtain ⟨ha, hb⟩ := mem_zip_tail hab
    obtain ⟨q1, q2⟩ := q; obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    simp only [twice, midp, GridAdj] at hxy h1
    rcases (show (a1, a2) = (q1, q2) ∨ (b1, b2) = (q1, q2) by simp only [Prod.mk.injEq]; omega)
      with e | e
    · exact hdisj _ (e ▸ ha) hq
    · exact hdisj _ (e ▸ hb) hq
  · have h1 := adj_of_zip_tail hP hab
    have h2 := adj_of_zip_tail hQ hcd
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c; obtain ⟨d1, d2⟩ := d
    simp only [midp, GridAdj] at hxy h1 h2
    omega

private theorem dbl_cons_cons (p q : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    dbl (p :: q :: rest) = twice p :: midp p q :: dbl (q :: rest) := rfl

private theorem dbl_ne_nil {P : List (ℕ × ℕ)} (h : P ≠ []) : dbl P ≠ [] := by
  rcases P with _ | ⟨p, _ | ⟨q, rest⟩⟩ <;> simp_all [dbl]

theorem bends_dbl : ∀ (P : List (ℕ × ℕ)), bends (dbl P) = bends P
  | [] => rfl
  | [p] => rfl
  | [p, q] => by
    simp only [dbl, bends_cons_cons_cons, bends_pair, twice, midp]
    split_ifs <;> omega
  | p :: q :: r :: rest => by
    have ih := bends_dbl (q :: r :: rest)
    rw [dbl_cons_cons, dbl_cons_cons, bends_cons_cons_cons, bends_cons_cons_cons,
      ← dbl_cons_cons, ih, bends_cons_cons_cons p q r rest]
    simp only [twice, midp]
    have c1 : (2 * p.2 = p.2 + q.2) ↔ p.2 = q.2 := by omega
    have c2 : (p.2 + q.2 = 2 * q.2) ↔ p.2 = q.2 := by omega
    have c3 : (2 * q.2 = q.2 + r.2) ↔ q.2 = r.2 := by omega
    simp only [c1, c2, c3]
    split_ifs <;> omega

theorem isGridPath_dbl {P : List (ℕ × ℕ)} (hP : IsGridPath P) : IsGridPath (dbl P) := by
  obtain ⟨hne, hnd, hc⟩ := hP
  refine ⟨dbl_ne_nil hne, ?_, ?_⟩
  · induction P with
    | nil => simp [dbl]
    | cons p P ih =>
      rcases P with _ | ⟨q, rest⟩
      · simp [dbl]
      · obtain ⟨hpq, hc'⟩ := List.isChain_cons_cons.mp hc
        rw [dbl_cons_cons, List.nodup_cons, List.nodup_cons]
        have hp : p ∉ q :: rest := (List.nodup_cons.mp hnd).1
        refine ⟨?_, ?_, ih (by simp) hnd.of_cons hc'⟩
        · simp only [List.mem_cons, not_or]
          refine ⟨twice_ne_midp hpq, fun hm => ?_⟩
          rcases (mem_dbl _ _).mp hm with ⟨r, hr, e⟩ | ⟨a, b, hab, e⟩
          · exact hp (twice_inj e ▸ hr)
          · exact twice_ne_midp (adj_of_zip_tail hc' hab) e
        · intro hm
          rcases (mem_dbl _ _).mp hm with ⟨r, hr, e⟩ | ⟨a, b, hab, e⟩
          · exact twice_ne_midp hpq e.symm
          · rcases midp_inj hpq (adj_of_zip_tail hc' hab) e with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · exact hp (mem_zip_tail hab).1
            · exact hp (mem_zip_tail hab).2
  · induction P with
    | nil => simp [dbl]
    | cons p P ih =>
      rcases P with _ | ⟨q, rest⟩
      · simp [dbl]
      · obtain ⟨hpq, hc'⟩ := List.isChain_cons_cons.mp hc
        rw [dbl_cons_cons]
        refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩
        · obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
          simp only [twice, midp, GridAdj] at hpq ⊢; omega
        · have := ih (by simp) hnd.of_cons hc'
          rcases rest with _ | ⟨r, rest⟩
          · obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
            simp only [dbl, List.isChain_cons_cons, List.isChain_singleton, and_true]
            simp only [twice, midp, GridAdj] at hpq ⊢; omega
          · rw [dbl_cons_cons] at this ⊢
            refine List.isChain_cons_cons.mpr ⟨?_, this⟩
            obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
            simp only [twice, midp, GridAdj] at hpq ⊢; omega

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
