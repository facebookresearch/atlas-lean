/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Chunks

/-!
# Packing a substitution at exposed cuts

While a side is scanned, keep the explicit pieces since the previous variable together.
A surviving variable is a nonempty middle whose two cuts separate chunks. This permits
packing before substitution, even when an arbitrary number of other variables disappear.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.WordCompression

variable {A B V P : Type}

namespace Packing

variable (p : Packing A B)

/-- No related adjacency crosses from `u` to `v`. -/
def Cut (u v : Word A) := ∀ a ∈ u.getLast?, ∀ b ∈ v.head?, p.rel a b = false

/-- Inverse reversal takes a cut to a cut in the opposite order. -/
theorem inverse_cut {u v : Word A} (h : p.Cut u v) :
    p.Cut (FreeGroup.invRev v) (FreeGroup.invRev u) := by
  unfold Cut FreeGroup.invRev
  rw [List.getLast?_reverse, List.head?_reverse, List.head?_map, List.getLast?_map]
  intro a ha b hb
  obtain ⟨y, hy, rfl⟩ := Option.mem_map.mp ha
  obtain ⟨x, hx, rfl⟩ := Option.mem_map.mp hb
  exact (p.symm x y).trans (h x hx y hy)

/-- The middle is nonempty, and both ends prevent a chunk from crossing into the middle
from any left or right context. -/
def Protected (u m v : Word A) :=
  m ≠ [] ∧ (∀ l, p.Cut (l ++ u) m) ∧ (∀ r, p.Cut m (v ++ r))

/-- Reversing and inverting the three factors preserves protection of the middle. -/
theorem inverse_protected {u m v : Word A} (h : p.Protected u m v) :
    p.Protected (FreeGroup.invRev v) (FreeGroup.invRev m) (FreeGroup.invRev u) := by
  refine ⟨by simp [FreeGroup.invRev, h.1], fun l => ?_, fun r => ?_⟩
  · simpa only [FreeGroup.invRev_append, FreeGroup.invRev_invRev] using
      p.inverse_cut (h.2.2 (FreeGroup.invRev l))
  · simpa only [FreeGroup.invRev_append, FreeGroup.invRev_invRev] using
      p.inverse_cut (h.2.1 (FreeGroup.invRev r))

private lemma pack_append {u v : Word A} (h : p.Cut u v) :
    p.pack (u ++ v) = p.pack u ++ p.pack v := by
  rw [pack, List.splitBy_append h, List.map_append]
  rfl

private lemma pack_three {u m v : Word A} (ne : m ≠ []) (hu : p.Cut u m) (hv : p.Cut m v) :
    p.pack (u ++ (m ++ v)) = p.pack u ++ (p.pack m ++ p.pack v) := by
  have h : p.Cut u (m ++ v) := by
    unfold Cut
    rw [List.head?_append_of_ne_nil _ ne]
    exact hu
  rw [p.pack_append h, p.pack_append hv]

private def signed (z : V → Word A) (v : V × Bool) :=
  if v.2 then z v.1 else FreeGroup.invRev (z v.1)

private def separated (d : P → Word A) (z : V → Word A) : Word A → Side P V → Prop
  | _, [] => True
  | u, .inl w :: s => separated d z (u ++ w.flatMap d) s
  | u, .inr v :: s => signed z v ≠ [] ∧ p.Cut u (signed z v) ∧
      p.Cut (signed z v) (interpret (fun w => w.flatMap d) z s) ∧ separated d z [] s

private lemma attach_empty (d : P → Word A) (z : V → Word B) (s : Side P V) :
    interpret (fun w => p.pack (w.flatMap d)) z (attach [] s) =
      interpret (fun w => p.pack (w.flatMap d)) z s := by
  cases s with
  | nil => rfl
  | cons a s => cases a <;> rfl

private lemma commute (d : P → Word A) (z : V → Word A)
    (hz : ∀ v, FreeGroup.IsReduced (z v)) (s : Side P V) (w : List P)
    (sep : p.separated d z (w.flatMap d) s) :
    interpret (fun u => p.pack (u.flatMap d)) (p.pack ∘ z) (attach w (coalesce s)) =
      p.pack (w.flatMap d ++ interpret (fun u => u.flatMap d) z s) := by
  induction s generalizing w with
  | nil =>
    rw [show interpret (fun u => u.flatMap d) z ([] : Side P V) = [] from rfl, List.append_nil]
    simp [coalesce, attach, interpret]
  | cons a s ih =>
    cases a with
    | inl u =>
      have he : attach w (attach u (coalesce s)) = attach (w ++ u) (coalesce s) := by
        cases coalesce s with
        | nil => rfl
        | cons a s => cases a <;> simp [attach, List.append_assoc]
      rw [coalesce, he]
      rw [separated] at sep
      specialize ih (w ++ u) (by rw [List.flatMap_append]; exact sep)
      rw [ih, List.flatMap_append, List.append_assoc]
      rfl
    | inr v =>
      rw [separated] at sep
      obtain ⟨ne, hu, hv, hs⟩ := sep
      specialize ih [] hs
      rw [p.attach_empty, List.flatMap_nil, List.nil_append] at ih
      have hsign : signed (p.pack ∘ z) v = p.pack (signed z v) := by
        unfold signed
        split
        · rfl
        · exact (p.pack_inverse (hz _)).symm
      change p.pack (w.flatMap d) ++
        (signed (p.pack ∘ z) v ++ interpret _ (p.pack ∘ z) (coalesce s)) =
          p.pack (w.flatMap d ++ (signed z v ++ interpret (fun u => u.flatMap d) z s))
      rw [ih, hsign, p.pack_three ne hu hv]

/-- Every variable that remains has a middle protected by its two popped ends, with
multiplicities given by `x`. -/
def Exposed (e : Ends A V) (x : Index V → ℕ) (z : V → Word A) :=
  ∀ v, e.keep v = true → p.Protected ((e.boundary v true true).flatMap (expand x))
    (z v) ((e.boundary v false true).flatMap (expand x))

private lemma sep_emit (e : Ends A V) (x : Index V → ℕ) (z : V → Word A)
    (h : p.Exposed e x z) (v : V × Bool) (s : Side (Piece A (Index V)) V)
    (ih : ∀ u, p.separated (expand x) z u s) (u : Word A) :
    p.separated (expand x) z u (e.emit v ++ s) := by
  by_cases hk : e.keep v.1 = true
  · have hu : p.Protected ((e.boundary v.1 v.2 v.2).flatMap (expand x)) (signed z v)
        ((e.boundary v.1 (!v.2) v.2).flatMap (expand x)) := by
      obtain ⟨v, b⟩ := v
      cases b
      · simp only [e.boundary_inv]
        exact p.inverse_protected (h v hk)
      · exact h v hk
    simp only [Ends.emit, hk, ↓reduceIte, List.cons_append, List.nil_append, separated]
    exact ⟨hu.1, hu.2.1 u, hu.2.2 (interpret (fun w => w.flatMap (expand x)) z s), ih _⟩
  · simp only [Ends.emit, hk, List.cons_append, separated]
    exact ih _

/-- If all retained middles are protected, all middle images are reduced, and constants
have length one, packing the wrapped evaluation agrees with evaluating the popped side
with packed explicit stretches and packed middles. -/
theorem pack_pop (e : Ends A V) (x : Index V → ℕ) (hx : x none = 1) (z : V → Word A)
    (h : p.Exposed e x z) (hz : ∀ v, FreeGroup.IsReduced (z v)) (s : Side (A × Bool) V) :
    interpret (fun w => p.pack (w.flatMap (expand x))) (p.pack ∘ z) (e.pop s) =
      p.pack (interpret id (e.wrap x z) s) := by
  let raw (t : Side (A × Bool) V) :=
    t.flatMap (Sum.elim (fun w => [.inl (w.map fun a => (a, none))]) e.emit)
  have sep (t : Side (A × Bool) V) (u : Word A) :
      p.separated (expand x) z u (raw t) := by
    induction t generalizing u with
    | nil => trivial
    | cons a t ih =>
      cases a with
      | inl w =>
        simp only [raw, List.flatMap_cons, Sum.elim_inl, List.cons_append, List.nil_append,
          separated]
        exact ih _
      | inr v => exact p.sep_emit e x z h v (raw t) ih u
  have hc := p.commute (expand x) z hz (raw s) [] (sep s [])
  rw [p.attach_empty, List.flatMap_nil, List.nil_append, ← interpret_coalesce] at hc
  rw [← e.interpret_pop x hx]
  exact hc

end Packing

/-- Packing commutes with substitution for exposed runs with positive multiplicities,
a unit parameter for constants and reduced middles. -/
theorem forwardRuns [DecidableEq A] [Inhabited A] (e : Ends A V) (x : Index V → ℕ)
    (hx : x none = 1) (pos : ∀ i, 0 < x i) (z : V → Word A)
    (h : (runPacking A).Exposed e x z) (hz : ∀ v, FreeGroup.IsReduced (z v))
    (s : Side (A × Bool) V) :
    interpret id ((runPacking A).pack ∘ z) (mapSide (packRuns x) (e.pop s)) =
      (runPacking A).pack (interpret id (e.wrap x z) s) := by
  rw [interpret_mapSide, ← (runPacking A).pack_pop e x hx z h hz]
  have he : (packRuns x : List (Piece A (Index V)) → _) =
      fun w => (runPacking A).pack (w.flatMap (expand x)) :=
    funext fun w => packRuns_expand x w (fun _ _ => pos _)
  rw [he]

/-- Packing with an injective key commutes with substitution for protected reduced
middles and unit ends. -/
theorem forwardPairs (e : Ends A V) (c : A → Bool) (key : Word A → ℕ)
    (hk : Function.Injective key) (z : V → Word A)
    (h : (pairPacking c key hk).Exposed e (fun _ => 1) z)
    (hz : ∀ v, FreeGroup.IsReduced (z v)) (s : Side (A × Bool) V) :
    interpret id (packPairs key c ∘ z) (mapSide (pairStretch key c) (e.pop s)) =
      packPairs key c (interpret id (e.wrap (fun _ => 1) z) s) := by
  rw [interpret_mapSide]
  have he : (pairStretch key c : List (Piece A (Index V)) → _) =
      fun w => (pairPacking c key hk).pack (w.flatMap (expand (fun _ => 1))) := by
    funext w
    rw [pairStretch, List.map_eq_flatMap]
    rfl
  rw [he]
  exact (pairPacking c key hk).pack_pop e _ rfl z h hz s

section Factor

private lemma end_run {w : Word A} (h : w.IsChain (· = ·)) :
    w.head?.toList.flatMap (fun a => List.replicate (max 1 w.length) a) = w := by
  cases w with
  | nil => rfl
  | cons a w =>
    have he := List.isChain_cons_eq_iff_eq_replicate.mp h
    simp [List.replicate_succ, he.symm]

private lemma end_pair {w : Word A} (h : w.length ≤ 1) :
    w.head?.toList.flatMap (fun a => List.replicate 1 a) = w := by
  match w with
  | [] | [_] => rfl
  | _ :: _ :: _ => simp at h

private lemma assemble (p : Packing A B) (z u m v : V → Word A)
    (x : Index V → ℕ) (he : ∀ i, z i = u i ++ m i ++ v i)
    (hl : ∀ i, (u i).head?.toList.flatMap (fun a => List.replicate (x (some (i, true))) a) = u i)
    (hr : ∀ i, (v i).head?.toList.flatMap (fun a => List.replicate (x (some (i, false))) a) = v i)
    (hp : ∀ i, m i ≠ [] → p.Protected (u i) (m i) (v i)) :
    ∃ e : Ends A V, e.wrap x m = z ∧ p.Exposed e x m := by
  classical
  let e : Ends A V := ⟨fun i b => if b then (u i).head? else (v i).head?,
    fun i => decide (m i ≠ [])⟩
  have leftEnd (i) : (e.boundary i true true).flatMap (expand x) = u i := by
    simpa [Ends.boundary, e, List.flatMap_map, expand] using hl i
  have rightEnd (i) : (e.boundary i false true).flatMap (expand x) = v i := by
    simpa [Ends.boundary, e, List.flatMap_map, expand] using hr i
  refine ⟨e, ?_, ?_⟩
  · funext i
    rw [Ends.wrap, leftEnd, rightEnd, he]
    by_cases hm : m i = [] <;> simp [e, hm]
  · intro i hi
    rw [leftEnd, rightEnd]
    exact hp i (of_decide_eq_true hi)

private lemma factor_runs [DecidableEq A] [Inhabited A] (w : Word A) :
    ∃ u m v : Word A, w = u ++ m ++ v ∧ u.IsChain (· = ·) ∧ v.IsChain (· = ·) ∧
      (m ≠ [] → (runPacking A).Protected u m v) ∧
      (w ≠ [] → m.length < w.length) := by
  let r := (runPacking A).rel
  have chain (a) (ha : a ∈ w.splitBy r) : a.IsChain (· = ·) :=
    (List.isChain_of_mem_splitBy ha).imp fun _ _ h => of_decide_eq_true h
  have split := List.flatten_splitBy r w
  have sep := List.isChain_getLast_head_splitBy r w
  cases h : w.splitBy r with
  | nil =>
    rw [List.splitBy_eq_nil] at h
    exact ⟨[], [], [], by simp [h]⟩
  | cons u us =>
    have hu := chain u (by rw [h]; simp)
    have ne := List.ne_nil_of_mem_splitBy (show u ∈ w.splitBy r by rw [h]; simp)
    rw [h] at split sep
    induction us using List.reverseRecOn with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at split
      exact ⟨u, [], [], by simp [← split, hu, List.length_pos_of_ne_nil ne]⟩
    | append_singleton us v _ =>
      have hv := chain v (by rw [h]; simp)
      simp only [List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil,
        ← List.append_assoc] at split
      refine ⟨u, us.flatten, v, split.symm, hu, hv, ?_, ?_⟩
      · intro hm
        have hn : us ≠ [] := fun he => hm (by rw [he]; rfl)
        have front := (List.isChain_append.mp
          (show (u :: us ++ [v]).IsChain _ from sep)).1
        have back := (List.isChain_append.mp sep.tail).2.2
        obtain ⟨ha, hb, hl⟩ := (List.isChain_cons.mp front).1 _ (List.head_mem_head? hn)
        obtain ⟨hc, hd, hr⟩ := back _ (List.getLast_mem_getLast? hn) v (by simp)
        refine ⟨hm, fun l => ?_, fun t => ?_⟩
        · unfold Packing.Cut
          rw [List.getLast?_append_of_ne_nil _ ha, List.getLast?_eq_some_getLast ha,
            List.head?_eq_some_head hm, List.head_flatten_eq_head_head hm hb]
          simpa using hl
        · unfold Packing.Cut
          rw [List.head?_append_of_ne_nil _ hd, List.head?_eq_some_head hd,
            List.getLast?_eq_some_getLast hm, List.getLast_flatten_eq_getLast_getLast hm hc]
          simpa using hr
      · intro _
        rw [← split, List.length_append, List.length_append]
        have := List.length_pos_of_ne_nil ne
        omega

/-- Over an inhabited alphabet with decidable equality, reduced images of length at most
`k + 1` have a decomposition with positive run lengths and unit constant length. The
middles are reduced, have length at most `k` and are protected whenever retained.
Restoring the ends recovers the original images. -/
theorem popRuns [DecidableEq A] [Inhabited A] (z : V → Word A) {k : ℕ}
    (hlen : ∀ i, (z i).length ≤ k + 1) (hred : ∀ i, FreeGroup.IsReduced (z i)) :
    ∃ (e : Ends A V) (x : Index V → ℕ) (m : V → Word A), x none = 1 ∧ (∀ j, 0 < x j) ∧
      e.wrap x m = z ∧ (runPacking A).Exposed e x m ∧ (∀ i, (m i).length ≤ k) ∧
      ∀ i, FreeGroup.IsReduced (m i) := by
  choose u m v he hu hv hp hs using fun i => factor_runs (z i)
  let x : Index V → ℕ
    | none => 1
    | some (i, b) => max 1 (if b then (u i).length else (v i).length)
  obtain ⟨e, hw, hex⟩ := assemble (runPacking A) z u m v x he
    (fun i => end_run (hu i)) (fun i => end_run (hv i)) hp
  refine ⟨e, x, m, rfl, ?_, hw, hex, ?_, ?_⟩
  · rintro (_ | ⟨i, b⟩) <;> simp [x]
  · intro i
    by_cases h : z i = []
    · have hh := he i
      rw [h, eq_comm, List.append_eq_nil_iff, List.append_eq_nil_iff] at hh
      simp [hh.1.2]
    · have := hs i h
      have := hlen i
      omega
  · intro i
    apply (hred i).infix
    rw [he]
    exact List.infix_append _ _ _

private lemma factor_pairs (c : A → Bool) (key : Word A → ℕ) (hk : Function.Injective key)
    (w : Word A) :
    ∃ u m v : Word A, w = u ++ m ++ v ∧ u.length ≤ 1 ∧ v.length ≤ 1 ∧
      (m ≠ [] → (pairPacking c key hk).Protected u m v) := by
  cases w with
  | nil => exact ⟨[], [], [], by simp⟩
  | cons a w =>
    induction w using List.reverseRecOn with
    | nil =>
      cases left c a
      · exact ⟨[a], [], [], by simp⟩
      · exact ⟨[], [], [a], by simp⟩
    | append_singleton w b _ =>
      cases ha : left c a <;> cases hb : left c b
      · refine ⟨[a], w ++ [b], [], by simp, le_rfl, by simp, fun h => ⟨h, ?_, ?_⟩⟩
        · simp [Packing.Cut, pairPacking, select, ha]
        · simp [Packing.Cut, pairPacking, select, hb]
      · refine ⟨[a], w, [b], by simp, le_rfl, le_rfl, fun h => ⟨h, ?_, ?_⟩⟩
        · simp [Packing.Cut, pairPacking, select, ha]
        · simp [Packing.Cut, pairPacking, select, hb]
      · refine ⟨[], (a :: w) ++ [b], [], by simp, by simp, by simp,
          fun h => ⟨h, ?_, ?_⟩⟩
        · simp [Packing.Cut, pairPacking, select, ha]
        · intro r
          unfold Packing.Cut
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b [])]
          simp [pairPacking, select, hb]
      · refine ⟨[], a :: w, [b], by simp, by simp, le_rfl, fun h => ⟨h, ?_, ?_⟩⟩
        · simp [Packing.Cut, pairPacking, select, ha]
        · simp [Packing.Cut, pairPacking, select, hb]

/-- For an orientation and an injective key, reduced images of length at most `k` have
protected unit-end decompositions. The middles are reduced and still have length at most
`k`, and restoring the ends recovers the original images. -/
theorem popPairs (c : A → Bool) (key : Word A → ℕ) (hk : Function.Injective key)
    (z : V → Word A) {k : ℕ} (hlen : ∀ i, (z i).length ≤ k)
    (hred : ∀ i, FreeGroup.IsReduced (z i)) :
    ∃ (e : Ends A V) (m : V → Word A), e.wrap (fun _ => 1) m = z ∧
      (pairPacking c key hk).Exposed e (fun _ => 1) m ∧ (∀ i, (m i).length ≤ k) ∧
      ∀ i, FreeGroup.IsReduced (m i) := by
  choose u m v he hu hv hp using fun i => factor_pairs c key hk (z i)
  obtain ⟨e, hw, hex⟩ := assemble (pairPacking c key hk) z u m v (fun _ => 1) he
    (fun i => end_pair (hu i)) (fun i => end_pair (hv i)) hp
  refine ⟨e, m, hw, hex, ?_, ?_⟩
  · intro i
    have h := hlen i
    rw [he, List.length_append, List.length_append] at h
    omega
  · intro i
    apply (hred i).infix
    rw [he]
    exact List.infix_append _ _ _

end Factor

end MathlibExt.GroupTheory.WordCompression
