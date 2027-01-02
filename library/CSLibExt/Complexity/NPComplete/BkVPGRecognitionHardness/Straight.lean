/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionDefs

/-!
# Straight grid paths

A grid path without bends is a straight segment of the grid: its points are the grid points of a
horizontal or vertical segment, and every such segment is the point set of a grid path without
bends. Two segments meet exactly when a linear condition on their coordinates holds. A path and its
reverse have as many bends.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

/- A segment of the grid: horizontal at height `c` from `a` to `b` when `horiz`, vertical at
abscissa `c` from `a` to `b` otherwise. -/
structure Seg where
  horiz : Bool
  c : ℕ
  a : ℕ
  b : ℕ

/- The grid points of a segment. -/
def Seg.Mem (s : Seg) (p : ℕ × ℕ) : Prop :=
  if s.horiz then p.2 = s.c ∧ s.a ≤ p.1 ∧ p.1 ≤ s.b else p.1 = s.c ∧ s.a ≤ p.2 ∧ p.2 ≤ s.b

/- Two segments meet, as a linear condition on their coordinates. -/
def Seg.Meets (s t : Seg) : Prop :=
  if s.horiz = t.horiz then s.c = t.c ∧ s.a ≤ t.b ∧ t.a ≤ s.b
  else s.a ≤ t.c ∧ t.c ≤ s.b ∧ t.a ≤ s.c ∧ s.c ≤ t.b

theorem Seg.meets_iff {s t : Seg} (hs : s.a ≤ s.b) (ht : t.a ≤ t.b) :
    (∃ p, s.Mem p ∧ t.Mem p) ↔ s.Meets t := by
  obtain ⟨hs', c, a, b⟩ := s
  obtain ⟨ht', c', a', b'⟩ := t
  simp only at hs ht
  constructor
  · rintro ⟨p, h₁, h₂⟩
    cases hs' <;> cases ht' <;> simp [Seg.Mem, Seg.Meets] at h₁ h₂ ⊢ <;> omega
  · intro h
    cases hs' <;> cases ht' <;> simp [Seg.Meets] at h
    · exact ⟨(c, max a a'), by simp [Seg.Mem]; omega, by simp [Seg.Mem]; omega⟩
    · exact ⟨(c, c'), by simp [Seg.Mem]; omega, by simp [Seg.Mem]; omega⟩
    · exact ⟨(c', c), by simp [Seg.Mem]; omega, by simp [Seg.Mem]; omega⟩
    · exact ⟨(max a a', c), by simp [Seg.Mem]; omega, by simp [Seg.Mem]; omega⟩

theorem bends_cons_cons_cons (p q r : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    bends (p :: q :: r :: ps) =
      (if (p.2 = q.2 ∧ q.2 ≠ r.2) ∨ (p.2 ≠ q.2 ∧ q.2 = r.2) then 1 else 0) +
        bends (q :: r :: ps) := by
  simp only [bends, List.tail_cons, List.zip_cons_cons, List.countP_cons]
  split_ifs <;> simp_all
  omega

theorem bends_nil : bends [] = 0 := rfl

theorem bends_singleton (p : ℕ × ℕ) : bends [p] = 0 := rfl

theorem bends_pair (p q : ℕ × ℕ) : bends [p, q] = 0 := rfl

/- Without bends, all steps of a grid path lie on the axis of its first step. -/
private theorem axis_of_bends_zero : ∀ (ps : List (ℕ × ℕ)) (p q : ℕ × ℕ),
    (p :: q :: ps).IsChain GridAdj → bends (p :: q :: ps) = 0 →
    (p.2 = q.2 → ∀ r ∈ p :: q :: ps, r.2 = p.2) ∧ (p.2 ≠ q.2 → ∀ r ∈ p :: q :: ps, r.1 = p.1)
  | [], p, q, hc, _ => by
    have h := List.isChain_cons_cons.mp hc
    simp only [GridAdj] at h
    constructor <;> intro e r hr <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
      rcases hr with rfl | rfl <;> omega
  | r :: ps, p, q, hc, hb => by
    obtain ⟨hpq, hc'⟩ := List.isChain_cons_cons.mp hc
    have hqr := (List.isChain_cons_cons.mp hc').1
    rw [bends_cons_cons_cons] at hb
    split_ifs at hb with hturn
    · omega
    rw [zero_add] at hb
    obtain ⟨ih₁, ih₂⟩ := axis_of_bends_zero ps q r hc' hb
    simp only [GridAdj] at hpq hqr
    constructor
    · intro e s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · rfl
      · rw [ih₁ (by omega) s hs]; exact e.symm
    · intro e s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · rfl
      · rw [ih₂ (by omega) s hs]; omega

/- A coordinate that changes by at most one per step takes every value between two of its
values along a list. -/
private theorem intermediate (f : ℕ × ℕ → ℕ) : ∀ (ps : List (ℕ × ℕ)),
    ps.IsChain (fun x y => f y ≤ f x + 1 ∧ f x ≤ f y + 1) → ∀ v,
    (∃ p ∈ ps, f p ≤ v) → (∃ q ∈ ps, v ≤ f q) → ∃ r ∈ ps, f r = v
  | [], _, _, ⟨_, h, _⟩, _ => by simp at h
  | x :: rest, hc, v, ⟨p, hp, hpv⟩, ⟨q, hq, hqv⟩ => by
    by_cases hx : f x = v
    · exact ⟨x, List.mem_cons_self, hx⟩
    rcases rest with _ | ⟨y, rest⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
      subst hp; subst hq; omega
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.mp hc
    have ih := intermediate f (y :: rest) hc' v
    rcases Nat.lt_or_gt_of_ne hx with hlt | hgt
    · have hq' : q ∈ y :: rest := by
        rcases List.mem_cons.mp hq with rfl | h
        · omega
        · exact h
      obtain ⟨r, hr, e⟩ := ih ⟨y, List.mem_cons_self, by omega⟩ ⟨q, hq', hqv⟩
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩
    · have hp' : p ∈ y :: rest := by
        rcases List.mem_cons.mp hp with rfl | h
        · omega
        · exact h
      obtain ⟨r, hr, e⟩ := ih ⟨p, hp', hpv⟩ ⟨y, List.mem_cons_self, by omega⟩
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

private theorem chain_fst {ps : List (ℕ × ℕ)} (h : ps.IsChain GridAdj) :
    ps.IsChain (fun x y => y.1 ≤ x.1 + 1 ∧ x.1 ≤ y.1 + 1) :=
  h.imp fun x y hxy => by simp only [GridAdj] at hxy; omega

private theorem chain_snd {ps : List (ℕ × ℕ)} (h : ps.IsChain GridAdj) :
    ps.IsChain (fun x y => y.2 ≤ x.2 + 1 ∧ x.2 ≤ y.2 + 1) :=
  h.imp fun x y hxy => by simp only [GridAdj] at hxy; omega

/- The points of a nonempty list on one horizontal line whose abscissas change by at most one per
step form a segment. -/
private theorem seg_of_line {ps : List (ℕ × ℕ)} (hne : ps ≠ [])
    (hc : ps.IsChain (fun x y => y.1 ≤ x.1 + 1 ∧ x.1 ≤ y.1 + 1)) {y : ℕ}
    (hy : ∀ r ∈ ps, r.2 = y) :
    ∃ a b, a ≤ b ∧ ∀ p, p ∈ ps ↔ p.2 = y ∧ a ≤ p.1 ∧ p.1 ≤ b := by
  classical
  have hS : ((ps.map Prod.fst).toFinset).Nonempty := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil ps hne
    exact ⟨x.1, List.mem_toFinset.mpr (List.mem_map_of_mem hx)⟩
  refine ⟨_, _, Finset.min'_le_max' _ hS, fun p => ⟨fun hp => ⟨hy p hp, ?_, ?_⟩, ?_⟩⟩
  · exact Finset.min'_le _ _ (List.mem_toFinset.mpr (List.mem_map_of_mem hp))
  · exact Finset.le_max' _ _ (List.mem_toFinset.mpr (List.mem_map_of_mem hp))
  · rintro ⟨hp2, ha, hb⟩
    obtain ⟨u, hu, eu⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.min'_mem _ hS))
    obtain ⟨w, hw, ew⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.max'_mem _ hS))
    obtain ⟨r, hr, e⟩ := intermediate Prod.fst ps hc p.1 ⟨u, hu, by rw [eu]; exact ha⟩
      ⟨w, hw, by rw [ew]; exact hb⟩
    have : r = p := Prod.ext e (by rw [hy r hr, hp2])
    exact this ▸ hr

private theorem seg_of_column {ps : List (ℕ × ℕ)} (hne : ps ≠ [])
    (hc : ps.IsChain (fun x y => y.2 ≤ x.2 + 1 ∧ x.2 ≤ y.2 + 1)) {x : ℕ}
    (hx : ∀ r ∈ ps, r.1 = x) :
    ∃ a b, a ≤ b ∧ ∀ p, p ∈ ps ↔ p.1 = x ∧ a ≤ p.2 ∧ p.2 ≤ b := by
  have h := seg_of_line (ps := ps.map Prod.swap) (by simpa using hne)
    (by rw [List.isChain_map]; exact hc) (y := x)
    (fun r hr => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr; exact hx q hq)
  obtain ⟨a, b, hab, h⟩ := h
  refine ⟨a, b, hab, fun p => ?_⟩
  have := h p.swap
  simp only [List.mem_map, Prod.swap_inj, exists_eq_right, Prod.fst_swap, Prod.snd_swap] at this
  exact this

/- A grid path without bends is a segment. -/
theorem seg_of_path {ps : List (ℕ × ℕ)} (hp : IsGridPath ps) (hb : bends ps = 0) :
    ∃ s : Seg, s.a ≤ s.b ∧ ∀ p, p ∈ ps ↔ s.Mem p := by
  obtain ⟨hne, -, hc⟩ := hp
  rcases ps with _ | ⟨p, _ | ⟨q, rest⟩⟩
  · exact absurd rfl hne
  · exact ⟨⟨true, p.2, p.1, p.1⟩, le_rfl, fun r => by
      simp only [List.mem_singleton, Seg.Mem, ite_true]
      constructor
      · rintro rfl; omega
      · rintro ⟨h₁, h₂, h₃⟩; exact Prod.ext (by omega) h₁⟩
  · obtain ⟨h₁, h₂⟩ := axis_of_bends_zero rest p q hc hb
    by_cases e : p.2 = q.2
    · obtain ⟨a, b, hab, h⟩ := seg_of_line (by simp) (chain_fst hc) (h₁ e)
      exact ⟨⟨true, p.2, a, b⟩, hab, fun r => by simpa [Seg.Mem] using h r⟩
    · obtain ⟨a, b, hab, h⟩ := seg_of_column (by simp) (chain_snd hc) (h₂ e)
      exact ⟨⟨false, p.1, a, b⟩, hab, fun r => by simpa [Seg.Mem] using h r⟩

/- The grid points of a segment, in order. -/
def Seg.points (s : Seg) : List (ℕ × ℕ) :=
  (List.range (s.b + 1 - s.a)).map fun i => if s.horiz then (s.a + i, s.c) else (s.c, s.a + i)

theorem Seg.mem_points {s : Seg} {p : ℕ × ℕ} : p ∈ s.points ↔ s.Mem p := by
  obtain ⟨h, c, a, b⟩ := s
  cases h <;> simp only [Seg.points, Seg.Mem, List.mem_map, List.mem_range, Bool.false_eq_true,
    ite_true, ite_false] <;> constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨p.2 - a, by omega, Prod.ext h₁.symm (by simp only; omega)⟩
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨p.1 - a, by omega, Prod.ext (by simp only; omega) h₁.symm⟩

private theorem bends_eq_zero_of_horiz : ∀ (ps : List (ℕ × ℕ)) (c : ℕ),
    (∀ p ∈ ps, p.2 = c) → bends ps = 0
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | [_, _], _, _ => rfl
  | p :: q :: r :: ps, c, h => by
    rw [bends_cons_cons_cons, bends_eq_zero_of_horiz (q :: r :: ps) c
      (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have hp := h p (by simp)
    have hq := h q (by simp)
    have hr := h r (by simp)
    split_ifs <;> omega

private theorem bends_eq_zero_of_vert : ∀ (ps : List (ℕ × ℕ)),
    ps.IsChain (fun x y => y.2 = x.2 + 1) → bends ps = 0
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | p :: q :: r :: ps, h => by
    obtain ⟨hpq, h'⟩ := List.isChain_cons_cons.mp h
    rw [bends_cons_cons_cons, bends_eq_zero_of_vert (q :: r :: ps) h']
    have hqr := (List.isChain_cons_cons.mp h').1
    split_ifs <;> omega

private theorem chain_range_map {f : ℕ → ℕ × ℕ} {R : ℕ × ℕ → ℕ × ℕ → Prop}
    (h : ∀ i, R (f i) (f (i + 1))) : ∀ n, ((List.range n).map f).IsChain R := by
  intro n
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.getElem_map, List.getElem_range]
  exact h i

/- Every segment with `a ≤ b` is the point set of a grid path without bends. -/
theorem Seg.isGridPath_points {s : Seg} (hs : s.a ≤ s.b) :
    IsGridPath s.points ∧ bends s.points = 0 := by
  obtain ⟨h, c, a, b⟩ := s
  simp only at hs
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [Seg.points, List.range_eq_nil]; omega
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro i _ j _ e
    cases h <;> simp at e <;> omega
  · cases h <;> exact chain_range_map (fun i => by simp [GridAdj]; omega) _
  · cases h
    · exact bends_eq_zero_of_vert _ (chain_range_map (fun i => by simp; omega) _)
    · exact bends_eq_zero_of_horiz _ c (by simp [Seg.points])

/-! ### Reversed paths -/

/- Whether a path turns at `q` between `p` and `r`. -/
def bendAt (p q r : ℕ × ℕ) : ℕ := if (p.2 = q.2 ∧ q.2 ≠ r.2) ∨ (p.2 ≠ q.2 ∧ q.2 = r.2) then 1 else 0

private theorem bendAt_symm (p q r : ℕ × ℕ) : bendAt p q r = bendAt r q p := by
  unfold bendAt
  by_cases h1 : p.2 = q.2 <;> by_cases h2 : q.2 = r.2 <;> simp_all [eq_comm]

private theorem bends_snoc (a b c : ℕ × ℕ) : ∀ (l : List (ℕ × ℕ)),
    bends (l ++ [a, b, c]) = bends (l ++ [a, b]) + bendAt a b c
  | [] => by
    simp only [List.nil_append, bends_cons_cons_cons, bends_pair, bendAt]; omega
  | [x] => by
    simp only [List.cons_append, List.nil_append, bends_cons_cons_cons, bends_pair, bendAt]; omega
  | x :: y :: l => by
    have ih := bends_snoc a b c (y :: l)
    obtain ⟨z, rest, rest', hz, hz'⟩ : ∃ z rest rest', l ++ [a, b, c] = z :: rest ∧
        l ++ [a, b] = z :: rest' := by
      rcases l with _ | ⟨w, l⟩
      · exact ⟨a, [b, c], [b], rfl, rfl⟩
      · exact ⟨w, l ++ [a, b, c], l ++ [a, b], rfl, rfl⟩
    simp only [List.cons_append] at ih ⊢
    rw [hz] at ih ⊢
    rw [hz'] at ih ⊢
    rw [bends_cons_cons_cons, bends_cons_cons_cons x y z rest', ih]
    omega

theorem bends_reverse : ∀ (P : List (ℕ × ℕ)), bends P.reverse = bends P
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | p :: q :: r :: ps => by
    have ih := bends_reverse (q :: r :: ps)
    have e : (p :: q :: r :: ps).reverse = ps.reverse ++ [r, q, p] := by simp
    have e' : (q :: r :: ps).reverse = ps.reverse ++ [r, q] := by simp
    rw [e, bends_snoc, ← e', ih, bends_cons_cons_cons, bendAt_symm]
    unfold bendAt; omega

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
