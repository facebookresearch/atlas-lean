/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumTSpanner.Cycles

/-!
# From vertex covers to spanners

Vertex `0` is the root and `1` its neighbour. Each input vertex `v` gives a choice edge
from the root to `v + 2`, bypassed in two steps via `1`. Each input edge gets a fresh
path of length `s`, with its start joined to both choices and its end joined to the root.
The latter edge is a demand: a selected incident choice gives a route of length `s + 2`.
Conversely, a demand without either incident choice has to be selected itself, and can be
charged to its first endpoint. All edges except choices and demands are paid for by cycles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner.Reduction

/-- A star centred at `r`, with leaves labelled `2` through `n + 1`. -/
def star (r n : ℕ) : Edges := (List.range n).map fun i => (r, i + 2)

/-- Start of the path reserved for the `i`th input edge in reverse order. -/
def start (s n i : ℕ) := n + 2 + (s + 1) * i

/-- The two incidences of an edge, followed by the path to its terminal. -/
def branch (s p : ℕ) (e : ℕ × ℕ) : Edges :=
  (e.1 + 2, p) :: (e.2 + 2, p) :: chain p (p + 1) s

/-- The edges whose cost is fixed, before adding their detours. -/
def fixed (s n : ℕ) (E : Edges) : Edges :=
  ((0, 1) :: star 1 n) ++ blocks (fun i => branch s (start s n i)) E

/-- The choice edges followed by the demands. -/
def optional (s n : ℕ) (E : Edges) : Edges :=
  star 0 n ++ blocks (fun i _ => [(0, start s n i + s)]) E

/-- The output on an ascending edge list `E` with vertex count `n`, cover budget `k` and
stretch `s + 2`. There are `s + 1` extra vertices and `s + 2` budget units per fixed edge. -/
def target (s n k : ℕ) (E : Edges) : MinimumTSpannerInstance :=
  let F := fixed s n E
  let m := start s n E.length
  (m + (s + 1) * F.length, optional s n E ++ cycles s m F, k + (s + 2) * F.length)

/-- A vertex cover of size at most `k` in the natural-number edge list. -/
def Covered (n k : ℕ) (E : Edges) : Prop :=
  ∃ S : Finset ℕ, (∀ v ∈ S, v < n) ∧ S.card ≤ k ∧ ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S

variable {n s k p i j : ℕ} {E : Edges} {e q : ℕ × ℕ}

private theorem mem_star {r : ℕ} : e ∈ star r n ↔ ∃ i < n, (r, i + 2) = e := by simp [star]

private theorem mem_blocks {f : ℕ → ℕ × ℕ → Edges} :
    q ∈ blocks f E ↔ ∃ i e, E.reverse[i]? = some e ∧ q ∈ f i e := by
  induction E with
  | nil => simp [blocks]
  | cons a l ih =>
    rw [blocks, List.mem_append, ih, List.reverse_cons]
    constructor
    · rintro (⟨i, e, he, hq⟩ | hq)
      · obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp he
        exact ⟨i, e, by rwa [List.getElem?_append_left hi], hq⟩
      · exact ⟨l.length, a, by simp, hq⟩
    · rintro ⟨i, e, he, hq⟩
      by_cases hi : i < l.reverse.length
      · exact Or.inl ⟨i, e, by rwa [List.getElem?_append_left hi] at he, hq⟩
      · obtain ⟨hb, _⟩ := List.getElem?_eq_some_iff.mp he
        simp only [List.length_reverse, List.length_append, List.length_cons, List.length_nil]
          at hb hi
        obtain rfl : i = l.length := by omega
        have he' : a = e := by simpa using he
        exact Or.inr (he' ▸ hq)

private theorem start_le : n + 2 ≤ start s n i := Nat.le_add_right _ _

private theorem separate (h : i < j) : start s n i + s < start s n j := by
  have ht := Nat.mul_le_mul_left (s + 1) h
  rw [Nat.mul_succ] at ht
  unfold start; omega

private theorem basic_valid (n : ℕ) : Valid (n + 2) (((0, 1) :: star 1 n) ++ star 0 n) := by
  have nd (r : ℕ) : (star r n).Nodup := List.nodup_range.map (by
    intro a b he; simpa using congrArg Prod.snd he)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [List.cons_append, List.nodup_cons, List.nodup_append]
    refine ⟨by simp [mem_star], nd _, nd _, ?_⟩
    intro e he f hf h
    obtain ⟨i, _, rfl⟩ := mem_star.mp he
    obtain ⟨j, _, rfl⟩ := mem_star.mp hf
    simp at h
  · intro e he
    simp only [List.mem_append, List.mem_cons, mem_star] at he
    rcases he with (rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ <;> dsimp <;> omega
  · intro j hj hb
    by_cases h : j = 1
    · exact ⟨0, by simp [h]⟩
    exact ⟨0, List.mem_append_right _ (mem_star.mpr ⟨j - 2, by omega, by simp; omega⟩)⟩

private theorem branch_valid (hv : Valid p E) (ha : e.1 < e.2) (hb : e.2 + 2 < p) :
    Valid (p + (s + 1)) (E ++ (branch s p e ++ [(0, p + s)])) := by
  have shape {a : ℕ × ℕ} (hm : a ∈ branch s p e ++ [(0, p + s)]) :
      a.1 < a.2 ∧ p ≤ a.2 ∧ a.2 < p + (s + 1) := by
    simp only [branch, List.mem_append, List.mem_cons, mem_chain, List.not_mem_nil, or_false] at hm
    rcases hm with (rfl | rfl | ⟨i, hi, rfl⟩) | rfl <;> simp only [link] <;>
      first | omega | split <;> omega
  refine ⟨by omega, List.nodup_append.mpr ⟨hv.nodup, ?_, ?_⟩, ?_, ?_⟩
  · rw [branch, List.nodup_append, List.nodup_cons, List.nodup_cons]
    refine ⟨⟨?_, ?_, nodup_chain _ _ _⟩, by simp, ?_⟩
    · simp only [List.mem_cons, Prod.mk.injEq, mem_chain, link]; omega
    · simp only [mem_chain, link, Prod.mk.injEq]; omega
    · intro a hm b hn hab
      obtain rfl := List.mem_singleton.mp hn
      simp only [List.mem_cons, mem_chain] at hm
      rcases hm with rfl | rfl | ⟨i, hi, rfl⟩ <;> simp only [link, Prod.mk.injEq] at hab <;>
        first | omega | split at hab <;> omega
  · intro a hm b hn hab; subst b; exact (hv.ends _ hm).2.not_ge (shape hn).2.1
  · intro a hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨h₁, h₂⟩ := hv.ends _ hm; exact ⟨h₁, by omega⟩
    · exact ⟨(shape hm).1, (shape hm).2.2⟩
  · intro j hj hu
    rcases lt_trichotomy j p with h | rfl | h
    · obtain ⟨i, hi⟩ := hv.pred j hj h; exact ⟨i, List.mem_append_left _ hi⟩
    · exact ⟨e.1 + 2, List.mem_append_right _ (List.mem_append_left _ (by simp [branch]))⟩
    · let i := j - (p + 1)
      refine ⟨(link p (p + 1) i).1, List.mem_append_right _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_chain.mpr ⟨i, by omega, ?_⟩))))⟩
      exact Prod.ext rfl (by simp only [link]; omega)

private theorem skeleton_valid (h : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    Valid (start s n E.length) (fixed s n E ++ optional s n E) := by
  induction E with
  | nil => simpa [fixed, optional, blocks, start] using basic_valid n
  | cons e E ih =>
    have hv := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    obtain ⟨ha, hb⟩ := h e (by simp)
    have hm : e.2 + 2 < start s n E.length := by have := @start_le n s E.length; omega
    have ht := branch_valid (s := s) hv ha hm
    have hf : fixed s n (e :: E) = fixed s n E ++ branch s (start s n E.length) e := by
      simp [fixed, blocks]
    have ho : optional s n (e :: E) = optional s n E ++ [(0, start s n E.length + s)] := by
      simp [optional, blocks]
    have he : start s n (e :: E).length = start s n E.length + (s + 1) := by
      simp [start, Nat.mul_succ, Nat.add_assoc]
    rw [hf, ho, he]
    refine ⟨ht.pos, ?_, ?_, ?_⟩
    · rw [← List.append_assoc, List.append_assoc (fixed _ _ _)]
      have hp := ((List.perm_append_comm (l₁ := optional s n E)
        (l₂ := branch s (start s n E.length) e)).append_left (fixed s n E)).append_right
          [(0, start s n E.length + s)]
      apply hp.nodup_iff.mp
      simpa only [List.append_assoc] using ht.nodup
    · simpa only [List.mem_append, or_assoc, or_left_comm, or_comm] using ht.ends
    · simpa only [List.mem_append, or_assoc, or_left_comm, or_comm] using ht.pred

private theorem choose_edges (h : Covered n k E) :
    Sol (s + 2) k (fixed s n E) (optional s n E) := by
  obtain ⟨S, hS, hk, hc⟩ := h
  let U := (List.range n).filter fun v => decide (v ∈ S)
  have hu : U.toFinset = S := by
    ext v; simp only [U, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact and_iff_right_of_imp (hS v)
  let B := U.map fun v => (0, v + 2)
  have sub : B.Sublist (star 0 n) := List.filter_sublist.map _
  refine ⟨B, sub.trans (List.sublist_append_left _ _), ?_, fun d hd hb => ?_⟩
  · rw [show B.length = U.length by simp [B], ← List.toFinset_card_of_nodup
      (show U.Nodup from List.nodup_range.filter _), hu]; exact hk
  obtain ⟨hbase, ht⟩ := lip_append.mp hd
  have hit (v : ℕ) (hv : v ∈ S) : Close 1 (d 0) (d (v + 2)) :=
    hb (0, v + 2) (List.mem_map_of_mem (List.mem_toFinset.mp (hu.symm ▸ hv)))
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨v, hv, rfl⟩ := mem_star.mp hq
    have h₁ := hbase (0, 1) (by simp)
    have h₂ := hbase _ (List.mem_cons_of_mem _ (mem_star.mpr ⟨v, hv, rfl⟩))
    simp only [Close] at *; omega
  · obtain ⟨i, e, he, hq⟩ := mem_blocks.mp hq
    obtain rfl := List.mem_singleton.mp hq
    let p := start s n i
    have hl : Lip 1 d (branch s p e) := fun a ha => ht a (mem_blocks.mpr ⟨i, e, he, ha⟩)
    have hv := hc e (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨i, he⟩))
    have h₀ : Close 2 (d 0) (d p) := by
      have h₁ := hl (e.1 + 2, p) (by simp [branch])
      have h₂ := hl (e.2 + 2, p) (by simp [branch])
      rcases hv with hv | hv <;> have := hit _ hv <;> simp only [Close] at * <;> omega
    have walk (m : ℕ) (hm : m ≤ s) : Close (m + 2) (d 0) (d (p + m)) := by
      cases m with
      | zero => exact h₀
      | succ m =>
        have hm' : Lip 1 d (chain p (p + 1) (m + 1)) := by
          intro a ha
          obtain ⟨j, hj, rfl⟩ := mem_chain.mp ha
          exact hl _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (mem_chain.mpr ⟨j, by omega, rfl⟩)))
        have hh := chain_dist hm'
        rw [show p + (m + 1) = p + 1 + m by omega]; unfold Close at *; omega
    exact walk s le_rfl

-- A selected demand buys the first endpoint; a choice buys the vertex it represents.
private def project (s n : ℕ) (E : Edges) (q : ℕ × ℕ) :=
  if q.2 < n + 2 then q.2 - 2 else
    (E.reverse[(q.2 - (n + 2)) / (s + 1)]?.getD (0, 0)).1

private theorem project_end (he : E.reverse[i]? = some e) :
    project s n E (0, start s n i + s) = e.1 := by
  have h : (start s n i + s - (n + 2)) / (s + 1) = i := by
    rw [start, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_add_div (by omega : 0 < s + 1),
      Nat.div_eq_of_lt (Nat.lt_succ_self _), Nat.add_zero]
  simp [project, h, not_lt.mpr (start_le.trans (Nat.le_add_right _ s)), he]

private theorem extract_cover (h : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n)
    (hs : Sol (s + 2) k (fixed s n E) (optional s n E)) : Covered n k E := by
  obtain ⟨B, hB, hk, hp⟩ := hs
  let S := B.toFinset.image (project s n E)
  refine ⟨S, ?_, Finset.card_image_le.trans (B.toFinset_card_le.trans hk), ?_⟩
  · intro v hv
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    rcases List.mem_append.mp (hB.subset (List.mem_toFinset.mp hq)) with hc | hc
    · obtain ⟨u, hu, rfl⟩ := mem_star.mp hc
      simpa only [project, show u + 2 < n + 2 by omega, ↓reduceIte, Nat.add_sub_cancel] using hu
    · obtain ⟨i, e, he, hc⟩ := mem_blocks.mp hc
      obtain rfl := List.mem_singleton.mp hc
      rw [project_end he]
      obtain ⟨ha, hb⟩ := h e (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨i, he⟩))
      exact ha.trans hb
  · intro e he
    by_contra! miss
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr he)
    let p := start s n i
    have hn : n + 2 ≤ p := start_le
    obtain ⟨ha, hb⟩ := h e he
    -- The unhit path rises from 3 to s+3. Other branches are flat at 1.
    let d (x : ℕ) := if x = 0 then 0 else if x = e.1 + 2 ∨ x = e.2 + 2 then 2 else
      if p ≤ x ∧ x ≤ p + s then x - p + 3 else 1
    have h₀ : d 0 = 0 := by simp [d]
    have low (v : ℕ) (hv : v < n) : d (v + 2) = 1 ∨ d (v + 2) = 2 := by
      have hlt : ¬p ≤ v + 2 := by omega
      by_cases h' : v + 2 = e.1 + 2 ∨ v + 2 = e.2 + 2
      · right; simp only [d, h', show v + 2 ≠ 0 by omega, ↓reduceIte]
      · left; simp only [d, h', hlt, show v + 2 ≠ 0 by omega, false_and, ↓reduceIte]
    have atP (j : ℕ) (hj : j ≤ s) : d (p + j) = j + 3 := by
      simp only [d]; split_ifs <;> omega
    have other (j : ℕ) (hj : j ≠ i) (l : ℕ) (hl : l ≤ s) : d (start s n j + l) = 1 := by
      have hn' : n + 2 ≤ start s n j := start_le
      have : start s n j + s < p ∨ p + s < start s n j :=
        (lt_or_gt_of_ne hj).imp separate separate
      simp only [d]; split_ifs <;> omega
    have hd : Lip 1 d (fixed s n E) := by
      have h₁ : d 1 = 1 := by simp only [d]; split_ifs <;> omega
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_cons.mp hq with rfl | hq
        · simp [Close, h₀, h₁]
        obtain ⟨v, hv, rfl⟩ := mem_star.mp hq
        have := low v hv; simp only [Close]; omega
      obtain ⟨j, f, hf, hq⟩ := mem_blocks.mp hq
      obtain ⟨hu, hv⟩ := h f (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨j, hf⟩))
      have line (l : ℕ) (hl : l ≤ s) :
          d (start s n j + l) = if j = i then l + 3 else 1 := by
        split
        · subst j; exact atP l hl
        · exact other _ ‹_› _ hl
      have inc (v : ℕ) (hve : v = f.1 ∨ v = f.2) : Close 1 (d (v + 2)) (d (start s n j)) := by
        have hv' := low v (by omega)
        have hu' := line 0 (Nat.zero_le _)
        by_cases hj : j = i
        · subst j
          obtain rfl := Option.some.inj (hf.symm.trans hi)
          have : d (v + 2) = 2 := by simp only [d]; split_ifs <;> omega
          simp [Close, this, show d (start s n i) = 3 by simpa using hu']
        · simp only [hj, ↓reduceIte, Nat.add_zero] at hu'; unfold Close; omega
      simp only [branch, List.mem_cons, mem_chain] at hq
      rcases hq with rfl | rfl | ⟨l, hl, rfl⟩
      · exact inc _ (.inl rfl)
      · exact inc _ (.inr rfl)
      · have h₁' := line l hl.le
        have h₂' := line (l + 1) hl
        have heq : link (start s n j) (start s n j + 1) l =
            (start s n j + l, start s n j + (l + 1)) := by
          unfold link; split <;> simp only [Prod.mk.injEq] <;> omega
        rw [heq]; simp only [Close, h₁', h₂']; split <;> omega
    have hh : Lip 1 d B := by
      intro q hq
      have hq' : project s n E q ∈ S := Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hq)
      rcases List.mem_append.mp (hB.subset hq) with hu | hu
      · obtain ⟨v, hv, rfl⟩ := mem_star.mp hu
        have hmem : v ∈ S := by simpa [project, hv] using hq'
        have hne : v ≠ e.1 ∧ v ≠ e.2 := ⟨fun h => miss.1 (h ▸ hmem), fun h => miss.2 (h ▸ hmem)⟩
        simp only [Close, h₀, d]; split_ifs <;> omega
      · obtain ⟨j, f, hf, hu⟩ := mem_blocks.mp hu
        obtain rfl := List.mem_singleton.mp hu
        have hj : j ≠ i := by rintro rfl; rw [project_end hi] at hq'; exact miss.1 hq'
        simp [Close, h₀, other j hj s le_rfl]
    have bad := hp d hd hh (0, p + s) (List.mem_append_right _ (mem_blocks.mpr
      ⟨i, e, hi, List.mem_singleton.mpr rfl⟩))
    simp only [Close, h₀, atP s le_rfl] at bad; omega

/-- On any list with `u < v < n` for each entry `(u,v)`, the constructed instance is
accepted exactly when the list admits a vertex cover of size at most `k`. -/
theorem target_iff (s n k : ℕ) (E : Edges) (h : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    WellFormed (target s n k E) ∧ MinimumTSpannerFeasible (s + 2) (target s n k E) ↔
      Covered n k E := by
  obtain ⟨hv, hs⟩ := expand_iff (s := s) (k := k) _ (skeleton_valid (s := s) h)
  have hk : 0 < k + (s + 2) * (fixed s n E).length := by
    have hl : 0 < (fixed s n E).length := by simp [fixed]
    exact Nat.add_pos_right k (Nat.mul_pos (by omega) hl)
  exact (valid_iff hv hk).trans (hs.trans ⟨extract_cover h, choose_edges⟩)

end MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner.Reduction
