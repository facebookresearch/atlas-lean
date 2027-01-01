/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumTSpanner.Potential

/-!
# Charging for a prescribed edge

For stretch `s + 2`, add a detour of length `s + 2` with fresh internal vertices.
A spanner pays at least `s + 2` edges on this cycle: losing two detour edges isolates
part of the path, and losing one together with the original edge stretches the missing
step too far. Conversely, retaining all but the final detour edge costs exactly that much.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner.Reduction

/-- Write one block per list entry in reverse order, indexed from zero at the last entry. -/
def blocks {α : Type} (f : ℕ → α → Edges) : List α → Edges
  | [] => []
  | a :: l => blocks f l ++ f l.length a

/-- The `i`th step of the path from `a` through consecutive fresh vertices starting at `n`. -/
def link (a n i : ℕ) : ℕ × ℕ := (if i = 0 then a else n + i - 1, n + i)

/-- A path with `m` fresh vertices and `m` edges. -/
def chain (a n m : ℕ) : Edges := (List.range m).map (link a n)

/-- A direct edge and its detour, with `s + 1` internal vertices starting at `n`. -/
def cycle (s n : ℕ) (e : ℕ × ℕ) : Edges :=
  e :: (chain e.1 n (s + 1) ++ [(e.2, n + s)])

/-- The cycles charging for all prescribed edges. -/
def cycles (s n : ℕ) (F : Edges) : Edges :=
  blocks (fun i => cycle s (n + (s + 1) * i)) F

variable {s n a b m k : ℕ} {d : ℕ → ℕ} {E R P : Edges}

theorem mem_chain {e : ℕ × ℕ} : e ∈ chain a n m ↔ ∃ i < m, link a n i = e := by
  simp [chain]

theorem nodup_chain (a n m : ℕ) : (chain a n m).Nodup :=
  List.nodup_range.map (by intro i j he; simpa [link] using congrArg Prod.snd he)

theorem chain_dist (hd : Lip 1 d (chain a n (m + 1))) : Close (m + 1) (d a) (d (n + m)) := by
  induction m with
  | zero => simpa [link] using hd _ (mem_chain.mpr ⟨0, Nat.zero_lt_succ _, rfl⟩)
  | succ m ih =>
    have h₁ := ih fun e he => by
      obtain ⟨i, hi, rfl⟩ := mem_chain.mp he
      exact hd _ (mem_chain.mpr ⟨i, by omega, rfl⟩)
    have h₂ := hd _ (mem_chain.mpr ⟨m + 1, Nat.lt_succ_self _, rfl⟩)
    simp only [link, Nat.succ_ne_zero, ↓reduceIte, ← Nat.add_assoc, Nat.add_sub_cancel] at h₂
    unfold Close at *
    rw [← Nat.add_assoc n m 1]
    omega

private theorem cycle_shape (ha : a < b) (hb : b < n) :
    (cycle s n (a, b)).Nodup ∧
    ∀ e ∈ cycle s n (a, b), e.1 < e.2 ∧ e.2 < n + (s + 1) ∧ (e = (a, b) ∨ n ≤ e.2) := by
  constructor
  · rw [cycle, List.nodup_cons, List.nodup_append]
    refine ⟨?_, nodup_chain _ _ _, by simp, ?_⟩
    · simp only [List.mem_append, mem_chain, link, List.mem_singleton, Prod.mk.injEq]
      omega
    · intro e he f hf heq
      obtain ⟨i, hi, rfl⟩ := mem_chain.mp he
      obtain rfl := List.mem_singleton.mp hf
      simp only [link, Prod.mk.injEq] at heq
      split at heq <;> omega
  · intro e he
    simp only [cycle, List.mem_cons, List.mem_append, mem_chain, List.not_mem_nil, or_false] at he
    rcases he with rfl | ⟨i, hi, rfl⟩ | rfl
    · exact ⟨ha, by omega, Or.inl rfl⟩
    · simp only [link]; split <;> omega
    · exact ⟨by omega, by omega, Or.inr (Nat.le_add_right _ _)⟩

private theorem attach_valid (h : Valid n ((a, b) :: E)) :
    Valid (n + (s + 1)) (E ++ cycle s n (a, b)) := by
  obtain ⟨ha, hb⟩ : a < b ∧ b < n := h.ends (a, b) (by simp)
  obtain ⟨hne, hnd⟩ := List.nodup_cons.mp h.nodup
  obtain ⟨hn, he⟩ := cycle_shape (s := s) ha hb
  have sub : ((a, b) :: E) ⊆ E ++ cycle s n (a, b) := by
    intro e hm; rcases List.mem_cons.mp hm with rfl | hm <;> simp [cycle, *]
  refine ⟨by omega, List.nodup_append.mpr ⟨hnd, hn, ?_⟩, ?_, ?_⟩
  · intro e hm f hf heq
    subst f
    have hl := (h.ends _ (List.mem_cons_of_mem _ hm)).2
    exact (he _ hf).2.2.elim (fun eq => hne (eq ▸ hm)) hl.not_ge
  · intro e hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨hlt, hu⟩ := h.ends _ (List.mem_cons_of_mem _ hm)
      exact ⟨hlt, by omega⟩
    · exact ⟨(he _ hm).1, (he _ hm).2.1⟩
  · intro j hj hu
    by_cases hj' : j < n
    · obtain ⟨i, hi⟩ := h.pred j hj hj'; exact ⟨i, sub hi⟩
    · refine ⟨(link a n (j - n)).1, List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (mem_chain.mpr ⟨j - n, by omega, ?_⟩)))⟩
      exact Prod.ext rfl (by simp only [link]; omega)

-- Index the detour steps in path order, including the backwards final edge.
private def step (s n a b i : ℕ) : ℕ × ℕ :=
  if i = s + 1 then (b, n + s) else link a n i

private theorem cycle_mem {e : ℕ × ℕ} :
    e ∈ cycle s n (a, b) ↔ e = (a, b) ∨ ∃ i < s + 2, step s n a b i = e := by
  simp only [cycle, List.mem_cons, List.mem_append, mem_chain, List.not_mem_nil, or_false]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by omega, by simp [step, hi.ne]⟩
    · exact ⟨s + 1, by omega, by simp [step]⟩
  · rintro ⟨i, hi, rfl⟩
    unfold step; split
    · exact Or.inr rfl
    · exact Or.inl ⟨i, by omega, rfl⟩

private def Legal (n a b : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ x y, x < y → y < n → (x, y) ≠ (a, b) → Close 1 (d x) (d y)

private theorem full_path {B : Edges} (ha : a < b) (hb : b < n)
    (hs : B ⊆ cycle s n (a, b))
    (h : ∀ d, Legal n a b d → Lip 1 d B → Lip (s + 2) d (cycle s n (a, b)))
    (hne : (a, b) ∉ B) (i : ℕ) (hi : i < s + 2) : step s n a b i ∈ B := by
  by_contra hm
  -- Old vertices have values s+1, s+2, s+3, with the two extremes at a and b.
  -- Walk down on the left of the gap and up from the right endpoint on its right.
  let d (x : ℕ) := if x < n then (if x = a then s + 1 else if x = b then s + 3 else s + 2)
    else if x < n + i then s - (x - n) else s + 4 + (n + s - x)
  have hl : Legal n a b d := by
    intro x y hxy hy hne'
    simp only [d, hy, hxy.trans hy, ↓reduceIte, Close, ne_eq, Prod.mk.injEq] at hne' ⊢
    split_ifs <;> omega
  have ht (j : ℕ) (hj : j < s + 2) (hji : j ≠ i) :
      Close 1 (d (step s n a b j).1) (d (step s n a b j).2) := by
    unfold step; split
    · simp only [Close, d]; split_ifs <;> omega
    · unfold link; split <;> simp only [Close, d] <;> split_ifs <;> omega
  have hB : Lip 1 d B := by
    intro e he
    rcases cycle_mem.mp (hs he) with rfl | ⟨j, hj, rfl⟩
    · exact (hne he).elim
    exact ht j hj (by rintro rfl; exact hm he)
  have bad := h d hl hB _ (cycle_mem.mpr (Or.inr ⟨i, hi, rfl⟩))
  unfold step at bad; split at bad
  · simp only [Close, d] at bad; split_ifs at bad <;> omega
  · unfold link at bad; split at bad <;> simp only [Close, d] at bad <;>
      split_ifs at bad <;> omega

private theorem gap {B : Edges} (ha : a < b) (hb : b < n)
    (hs : B ⊆ cycle s n (a, b))
    (h : ∀ d, Legal n a b d → Lip 1 d B → Lip (s + 2) d (cycle s n (a, b)))
    {i j : ℕ} (hi : i < j) (hj : j < s + 2) (h₁ : step s n a b i ∉ B) (h₂ : step s n a b j ∉ B) :
    False := by
  let d (x : ℕ) := if n + i ≤ x ∧ x < n + j then s + 3 else 0
  have hl : Legal n a b d := by
    intro x y hxy hy _; simp only [d, Close]; split_ifs <;> omega
  have hB : Lip 1 d B := by
    intro e he
    rcases cycle_mem.mp (hs he) with rfl | ⟨l, hl, rfl⟩
    · simp only [d, Close]; split_ifs <;> omega
    have hli : l ≠ i := by rintro rfl; exact h₁ he
    have hlj : l ≠ j := by rintro rfl; exact h₂ he
    unfold step; split
    · simp only [d, Close]; split_ifs <;> omega
    · unfold link; split <;> simp only [d, Close] <;> split_ifs <;> omega
  have bad := h d hl hB _ (cycle_mem.mpr (Or.inr ⟨i, by omega, rfl⟩))
  simp only [step, show i ≠ s + 1 by omega, ↓reduceIte] at bad
  unfold link at bad; split at bad <;> simp only [Close, d] at bad <;> split_ifs at bad <;> omega

private theorem charge {B : Edges} (ha : a < b) (hb : b < n)
    (hs : B ⊆ cycle s n (a, b))
    (h : ∀ d, Legal n a b d → Lip 1 d B → Lip (s + 2) d (cycle s n (a, b))) :
    s + 2 ≤ B.length := by
  let C := cycle s n (a, b)
  have hu : (C.toFinset \ B.toFinset).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    simp only [Finset.mem_sdiff, List.mem_toFinset, C, cycle_mem] at he hf
    rcases he with ⟨rfl | ⟨i, hi, rfl⟩, he⟩ <;> rcases hf with ⟨rfl | ⟨j, hj, rfl⟩, hf⟩
    · rfl
    · exact (hf (full_path ha hb hs h he j hj)).elim
    · exact (he (full_path ha hb hs h hf i hi)).elim
    · rcases lt_trichotomy i j with hij | rfl | hij
      · exact (gap ha hb hs h hij hj he hf).elim
      · rfl
      · exact (gap ha hb hs h hij hi hf he).elim
  have hc : C.toFinset.card = s + 3 := by
    rw [List.toFinset_card_of_nodup (cycle_shape ha hb).1]
    simp [cycle, chain]
  have := Finset.le_card_sdiff B.toFinset C.toFinset
  have := B.toFinset_card_le
  omega

private theorem attach_sol (h : Valid n ((a, b) :: (R ++ P))) :
    Sol (s + 2) (k + (s + 2)) R (P ++ cycle s n (a, b)) ↔ Sol (s + 2) k ((a, b) :: R) P := by
  obtain ⟨ha, hb⟩ : a < b ∧ b < n := h.ends (a, b) (by simp)
  have bound {e} (he : e ∈ R ++ P) := h.ends _ (List.mem_cons_of_mem _ he)
  constructor
  · rintro ⟨S, hS, hk, hsp⟩
    obtain ⟨A, B, rfl, hA, hB⟩ := List.sublist_append_iff.mp hS
    have hc : s + 2 ≤ B.length := by
      refine charge ha hb hB.subset fun d hl hd => ?_
      have hr : Lip 1 d (R ++ P) := by
        intro e he
        exact hl _ _ (bound he).1 (bound he).2 fun heq =>
          (List.nodup_cons.mp h.nodup).1 (heq ▸ he)
      obtain ⟨hr, hp⟩ := lip_append.mp hr
      exact (lip_append.mp (hsp d hr (lip_append.mpr ⟨fun _ hm => hp _ (hA.subset hm), hd⟩))).2
    rw [List.length_append] at hk
    refine ⟨A, hA, by omega, fun d hr hd e he => ?_⟩
    let f (x : ℕ) := if x < n then d x else d a
    have old (x : ℕ) (hx : x < n) : f x = d x := by simp [f, hx]
    have copy (p : ℕ × ℕ) (hp : p ∈ R ++ P) :
        Close 1 (d p.1) (d p.2) → Close 1 (f p.1) (f p.2) := by
      obtain ⟨h₁, h₂⟩ := bound hp
      rw [old _ (h₁.trans h₂), old _ h₂]; exact id
    have hab : Close 1 (d a) (d b) := hr (a, b) (by simp)
    have hf : Lip 1 f B := by
      intro p hp
      have hm := hB.subset hp
      simp only [cycle, List.mem_cons, List.mem_append, mem_chain, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | ⟨i, hi, rfl⟩ | rfl
      · simpa only [old _ (ha.trans hb), old _ hb] using hab
      · simp only [link, Close, f]; split_ifs <;> omega
      · simp only [f, hb, ↓reduceIte, Close] at *; split <;> omega
    have hfR : Lip 1 f R := fun p hp => copy p (List.mem_append_left _ hp)
      (hr p (List.mem_cons_of_mem _ hp))
    have hfA : Lip 1 f A := fun p hp => copy p (List.mem_append_right _ (hA.subset hp)) (hd p hp)
    have hu := (lip_append.mp (hsp f hfR (lip_append.mpr ⟨hfA, hf⟩))).1 e he
    obtain ⟨h₁, h₂⟩ := bound (List.mem_append_right R he)
    rwa [old _ (h₁.trans h₂), old _ h₂] at hu
  · rintro ⟨A, hA, hk, hsp⟩
    refine ⟨A ++ ((a, b) :: chain a n (s + 1)),
      hA.append ((List.sublist_append_left _ _).cons_cons _), ?_, fun d hr hd => ?_⟩
    · simp only [List.length_append, List.length_cons, chain, List.length_map, List.length_range]
      omega
    obtain ⟨hd, hc⟩ := lip_append.mp hd
    have hab : Close 1 (d a) (d b) := hc (a, b) (by simp)
    have hl : Lip 1 d (chain a n (s + 1)) := fun _ hm => hc _ (List.mem_cons_of_mem _ hm)
    refine lip_append.mpr ⟨hsp d (by simpa [Lip] using And.intro hab hr) hd, ?_⟩
    intro e he
    simp only [cycle, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
    rcases he with rfl | he | rfl
    · change Close _ (d a) (d b); unfold Close at *; omega
    · have := hl e he; unfold Close at *; omega
    · have := chain_dist hl
      change Close _ (d b) (d (n + s)); unfold Close at *; omega

private theorem expand_aux (F : Edges) (h : Valid n ((F.reverse ++ R) ++ P)) :
    Valid (n + (s + 1) * F.length) (R ++ (P ++ cycles s n F)) ∧
    (Sol (s + 2) (k + (s + 2) * F.length) R (P ++ cycles s n F) ↔
      Sol (s + 2) k (F.reverse ++ R) P) := by
  induction F generalizing R with
  | nil => simpa [cycles, blocks] using h
  | cons e F ih =>
    obtain ⟨a, b⟩ := e
    rw [List.reverse_cons, List.append_assoc F.reverse [(a, b)] R, List.singleton_append] at h ⊢
    obtain ⟨hv, hs⟩ := ih h
    rw [List.cons_append] at hv
    have he : cycles s n ((a, b) :: F) =
        cycles s n F ++ cycle s (n + (s + 1) * F.length) (a, b) := rfl
    rw [he, List.length_cons, Nat.mul_succ, Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc k,
      ← List.append_assoc P]
    refine ⟨?_, (attach_sol hv).trans hs⟩
    rw [← List.append_assoc R]; exact attach_valid hv

/-- Replacing prescribed edges by cycles preserves validity and exactly accounts for their
cost. The order of the prescribed list is immaterial to the potential test. -/
theorem expand_iff (F : Edges) (h : Valid n (F ++ P)) :
    Valid (n + (s + 1) * F.length) (P ++ cycles s n F) ∧
    (Sol (s + 2) (k + (s + 2) * F.length) [] (P ++ cycles s n F) ↔ Sol (s + 2) k F P) := by
  have hv : Valid n ((F.reverse ++ []) ++ P) := by
    refine ⟨h.pos, ?_, ?_, ?_⟩
    · simpa [List.nodup_append, List.disjoint_iff_ne] using h.nodup
    · simpa [List.mem_append] using h.ends
    · simpa [List.mem_append] using h.pred
  have hr (d : ℕ → ℕ) : Lip 1 d F.reverse ↔ Lip 1 d F := by simp [Lip]
  simpa only [List.nil_append, List.append_nil, Sol, hr] using expand_aux (k := k) (s := s) F hv

end MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner.Reduction
