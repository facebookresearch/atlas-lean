/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoringCircleGraphMemNP
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PermutationGenerationHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to GRAPH K-COLORABILITY of circle graphs

Use PERMUTATION GENERATION. Each stage has one chord per lane, forming a clique.
Between successive stages, join the lanes outside the specified subset by single
bridge chords. An extra set of chords joins the final stage to the initial one
according to the target permutation. A local clique around each end of each stage
chord forces its color to agree with that of the incident bridge, if present.

For the underlying NP-hardness result: Garey, Johnson, Miller and Papadimitriou (1980).
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringCircleGraph

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open DominatingSetCircleGraph (circleGraph)
open PermutationGeneration (PermutationGenerationInstance PermutationGenerationFeasible
  permutationGenerationDec satDec_polyManyOneRed_permutationGeneration)

private structure Board where
  n : ℕ
  m : ℕ
  σ : ℕ → ℕ
  free : ℕ → ℕ → Bool

private structure Good (b : Board) : Prop where
  pos : 0 < b.n
  bound : ∀ j, j < b.n → b.σ j < b.n
  inj : ∀ j k, j < b.n → k < b.n → b.σ j = b.σ k → j = k

private inductive Rod
  | span (t j : ℕ)
  | back (j : ℕ)
  | fence (t j i : ℕ)

open Rod

-- Rows are numbered from 0 to 2m+1. Even rows begin stages; odd rows end them.
private def rods (b : Board) : List Rod :=
  (List.range b.n).map back ++
  ((List.range (b.m + 1)).flatMap fun k => (List.range b.n).map (span (2 * k))) ++
  ((List.range b.m).flatMap fun k =>
    ((List.range b.n).filter fun j => !b.free k j).map (span (2 * k + 1))) ++
  ((List.range (2 * b.m + 2)).flatMap fun t => (List.range b.n).flatMap fun j =>
    (List.range (b.n - 1)).map (fence t j))

private def pos (b : Board) (t j q : ℕ) := (t * b.n + j) * (2 * b.n + 2) + q

private def chord (b : Board) : Rod → ℕ × ℕ
  | span t j => (pos b t j (b.n + 1), pos b (t + 1) j b.n)
  | back j => (pos b 0 j b.n, pos b (2 * b.m + 1) (b.σ j) (b.n + 1))
  | fence t j i => (pos b t j i, pos b t j (b.n + 2 + i))

private def diagram (b : Board) : GraphColoringCircleGraphInstance :=
  ((rods b).map (chord b), b.n)

private def Realizable (b : Board) : Prop :=
  ∃ c : ℕ → Equiv.Perm (Fin b.n),
    (∀ k < b.m, ∀ j : Fin b.n, b.free k j = false → c k j = c (k + 1) j) ∧
    ∀ j y : Fin b.n, b.σ j = y → c 0 j = c b.m y

private abbrev board (a : PermutationGenerationInstance) : Board where
  n := a.1.length
  m := a.2.length
  σ j := a.1.getD j 0
  free k j := decide (j ∈ a.2.getD k [])

private theorem good_board {a : PermutationGenerationInstance}
    (ha : PermutationGeneration.WellFormed a) : Good (board a) := by
  refine ⟨ha.1, ?_, ?_⟩
  · change ∀ j, j < a.1.length → a.1.getD j 0 < a.1.length
    intro j hj
    rw [List.getD_eq_getElem _ _ hj]
    exact List.mem_range.mp (ha.2.1.mem_iff.mp (List.getElem_mem hj))
  · change ∀ j k, j < a.1.length → k < a.1.length → a.1.getD j 0 = a.1.getD k 0 → j = k
    intro j k hj hk h
    have nd := ha.2.1.nodup_iff.mpr List.nodup_range
    rw [List.getD_eq_get _ _ ⟨j, hj⟩, List.getD_eq_get _ _ ⟨k, hk⟩] at h
    exact congrArg Fin.val (nd.get_inj_iff.mp h)

private def run {n m : ℕ} (τ : Fin m → Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n) :=
  ((List.ofFn τ).take k).foldl (fun y s => s y) x

private theorem run_next {n m : ℕ} (τ : Fin m → Equiv.Perm (Fin n)) (k : Fin m) (x : Fin n) :
    run τ (k + 1) x = τ k (run τ k x) := by
  unfold run
  rw [List.take_succ_eq_append_getElem (by simp), List.foldl_append]
  simp

private theorem run_all {n m : ℕ} (τ : Fin m → Equiv.Perm (Fin n)) (x : Fin n) :
    run τ m x = (List.ofFn τ).foldl (fun y s => s y) x := by
  unfold run
  rw [List.take_of_length_le (by simp)]

private theorem run_injective {n m : ℕ} (τ : Fin m → Equiv.Perm (Fin n)) (k : ℕ) :
    Function.Injective (run τ k) := by
  unfold run
  generalize (List.ofFn τ).take k = l
  induction l with
  | nil => exact Function.injective_id
  | cons a l ih => exact ih.comp a.injective

private theorem realizable_iff {a : PermutationGenerationInstance}
    (ha : PermutationGeneration.WellFormed a) :
    Realizable (board a) ↔ PermutationGenerationFeasible a := by
  classical
  constructor
  · rintro ⟨c, hc, hb⟩
    let τ : Fin a.2.length → Equiv.Perm (Fin a.1.length) := fun k =>
      (c k).trans (c (k + 1)).symm
    refine ⟨τ, ?_, ?_⟩
    · intro k j hj
      have hf : (board a).free k j = false := by
        change decide (j.val ∈ a.2.getD k []) = false
        rw [List.getD_eq_get, decide_eq_false_iff_not]
        exact hj
      change (c (k + 1)).symm (c k j) = j
      rw [hc k k.isLt j hf, Equiv.symm_apply_apply]
    · intro x
      have step (k : ℕ) (h : k ≤ a.2.length) : c k (run τ k x) = c 0 x := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [run_next τ ⟨k, h⟩, ← ih (by omega)]
          exact (c (k + 1)).apply_symm_apply _
      let y : Fin a.1.length := ⟨(board a).σ x, (good_board ha).bound _ x.isLt⟩
      have he := (c a.2.length).injective ((step _ le_rfl).trans (hb x y rfl))
      rw [run_all] at he
      exact congrArg Fin.val he
  · rintro ⟨τ, ht, he⟩
    let p k := Equiv.ofBijective (run τ k)
      ⟨run_injective τ k, Finite.surjective_of_injective (run_injective τ k)⟩
    refine ⟨fun k => (p k).symm, ?_, ?_⟩
    · intro k hk j hj
      have hfix : τ ⟨k, hk⟩ j = j := by
        apply ht
        change decide (j.val ∈ a.2.getD k []) = false at hj
        rw [List.getD_eq_get _ _ ⟨k, hk⟩, decide_eq_false_iff_not] at hj
        exact hj
      apply (p (k + 1)).injective
      rw [Equiv.apply_symm_apply]
      change run τ (k + 1) ((p k).symm j) = j
      rw [run_next τ ⟨k, hk⟩]
      exact (congrArg (τ ⟨k, hk⟩) ((p k).apply_symm_apply j)).trans hfix
    · intro j y hj
      have hzero : (p 0).symm j = j := (p 0).apply_symm_apply j
      rw [hzero]
      apply (p a.2.length).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      change (run τ a.2.length j).val = y.val
      rw [run_all]
      exact (he j).trans hj

/-! ### Geometry of the chord list -/

variable {b : Board} {t u j y i l : ℕ}

private theorem span_mem : span t j ∈ rods b ↔ j < b.n ∧
    ((∃ k, k ≤ b.m ∧ t = 2 * k) ∨ (∃ k, k < b.m ∧ t = 2 * k + 1 ∧ b.free k j = false)) := by
  simp only [rods, List.append_assoc, List.mem_append, List.mem_map, List.mem_range,
    reduceCtorEq, and_false, exists_const, List.mem_flatMap, Order.lt_add_one_iff, span.injEq,
    exists_eq_right_right, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, or_false,
    false_or]
  constructor
  · rintro (⟨k, hk, hj, rfl⟩ | ⟨k, hk, ⟨hj, hf⟩, rfl⟩)
    · exact ⟨hj, .inl ⟨k, hk, rfl⟩⟩
    · exact ⟨hj, .inr ⟨k, hk, rfl, hf⟩⟩
  · rintro ⟨hj, (⟨k, hk, rfl⟩ | ⟨k, hk, rfl, hf⟩)⟩
    · exact .inl ⟨k, hk, hj, rfl⟩
    · exact .inr ⟨k, hk, ⟨hj, hf⟩, rfl⟩

private theorem span_bounds (h : span t j ∈ rods b) : j < b.n ∧ t ≤ 2 * b.m := by
  obtain ⟨hj, (⟨k, hk, rfl⟩ | ⟨k, hk, rfl, _⟩)⟩ := span_mem.mp h <;> omega

private theorem back_mem : back j ∈ rods b ↔ j < b.n := by simp [rods]

private theorem fence_mem : fence t j i ∈ rods b ↔ t ≤ 2 * b.m + 1 ∧ j < b.n ∧ i < b.n - 1 := by
  simp [rods]
  omega

private theorem nodup_blocks {α : Type} {n : ℕ} {f : ℕ → List α}
    (h : ∀ k, (f k).Nodup) (sep : ∀ k l a, a ∈ f k → a ∈ f l → k = l) :
    ((List.range n).flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun k _ => h k, List.nodup_range.pairwise_of_forall_ne ?_⟩
  exact fun k _ l _ hkl => List.disjoint_left.mpr fun {a} hk hl => hkl (sep k l a hk hl)

private theorem rods_nodup (b : Board) : (rods b).Nodup := by
  unfold rods
  simp only [List.nodup_append]
  refine ⟨⟨⟨List.nodup_range.map (by intro j k h; simpa using h), ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · apply nodup_blocks
    · intro k; exact List.nodup_range.map (by intro j l h; simpa using h)
    · simp; grind
  · simp; grind
  · apply nodup_blocks
    · intro k; exact (List.nodup_range.filter _).map (by intro j l h; simpa using h)
    · simp; grind
  · simp; grind
  · apply nodup_blocks
    · intro t
      apply nodup_blocks
      · intro j; exact List.nodup_range.map (by intro i l h; simpa using h)
      · simp; grind
    · simp; grind
  · simp; grind

private theorem digit_lt {x y j k d : ℕ} (hj : j < d) (hk : k < d) :
    x * d + j < y * d + k ↔ x < y ∨ x = y ∧ j < k := by
  rcases lt_trichotomy x y with h | rfl | h
  · have := Nat.mul_le_mul_right d h
    rw [Nat.succ_mul] at this
    omega
  · omega
  · have := Nat.mul_le_mul_right d h
    rw [Nat.succ_mul] at this
    omega

private theorem pos_lt {q r : ℕ} (hj : j < b.n) (hy : y < b.n)
    (hq : q < 2 * b.n + 2) (hr : r < 2 * b.n + 2) :
    pos b t j q < pos b u y r ↔ t < u ∨ t = u ∧ (j < y ∨ j = y ∧ q < r) := by
  unfold pos
  rw [digit_lt hq hr, digit_lt hj hy]
  have he : t * b.n + j = u * b.n + y ↔ t = u ∧ j = y := by
    have := digit_lt (x := t) (y := u) hj hy
    have := digit_lt (x := u) (y := t) hy hj
    omega
  rw [he]; tauto

private theorem pos_eq {q r : ℕ} (hj : j < b.n) (hy : y < b.n)
    (hq : q < 2 * b.n + 2) (hr : r < 2 * b.n + 2) :
    pos b t j q = pos b u y r ↔ t = u ∧ j = y ∧ q = r := by
  have := pos_lt (t := t) (u := u) hj hy hq hr
  have := pos_lt (t := u) (u := t) hy hj hr hq
  omega

private theorem chord_ordered (hb : Good b) {v : Rod} (h : v ∈ rods b) :
    (chord b v).1 < (chord b v).2 := by
  cases v with
  | span t j =>
    have := span_bounds h
    simp (disch := omega) only [chord, pos_lt]; omega
  | back j =>
    have hj := back_mem.mp h
    have := hb.bound _ hj
    simp (disch := omega) only [chord, pos_lt]; omega
  | fence t j i =>
    exact Nat.add_lt_add_left (by omega : i < b.n + 2 + i) _

private theorem ends_unique (hb : Good b) {v w : Rod} (hv : v ∈ rods b) (hw : w ∈ rods b)
    {z : ℕ} (h : z ∈ [(chord b v).1, (chord b v).2])
    (h' : z ∈ [(chord b w).1, (chord b w).2]) : v = w := by
  cases v <;> cases w <;>
    first | replace hv := span_bounds hv | replace hv := back_mem.mp hv
          | replace hv := fence_mem.mp hv
  all_goals
    first | replace hw := span_bounds hw | replace hw := back_mem.mp hw
          | replace hw := fence_mem.mp hw
  all_goals
    try have hx := hb.bound _ hv
    try have hy := hb.bound _ hw
    simp only [chord, List.mem_cons, List.not_mem_nil, or_false] at h h'
    rcases h with rfl | rfl <;> simp (disch := omega) only [pos_eq] at h' <;>
      first | omega | (congr 1 <;> first | omega | apply hb.inj <;> omega)

private theorem diagram_wf (hb : Good b) :
    (∀ c ∈ (diagram b).1, c.1 < c.2) ∧ ((diagram b).1.flatMap fun c => [c.1, c.2]).Nodup ∧
      0 < (diagram b).2 ∧ (diagram b).2 ≤ (diagram b).1.length := by
  refine ⟨?_, ?_, hb.pos, ?_⟩
  · intro c hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    exact chord_ordered hb hv
  · simp only [diagram, List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun v hv => by simp [(chord_ordered hb hv).ne],
      (rods_nodup b).pairwise_of_forall_ne ?_⟩
    intro v hv w hw hne
    exact List.disjoint_left.mpr fun {_} h h' => hne (ends_unique hb hv hw h h')
  · simp only [diagram, rods, List.length_map, List.length_append, List.length_range]
    omega

private def Alternates (x y : ℕ × ℕ) : Prop := x.1 < y.1 ∧ y.1 < x.2 ∧ x.2 < y.2

private def Cross (b : Board) (v w : Rod) : Prop :=
  Alternates (chord b v) (chord b w) ∨ Alternates (chord b w) (chord b v)

private theorem Cross.symm {v w : Rod} (h : Cross b v w) : Cross b w v := Or.symm h

private def Proper (b : Board) (f : Rod → Fin b.n) : Prop :=
  ∀ v ∈ rods b, ∀ w ∈ rods b, Cross b v w → f v ≠ f w

private theorem feasible_iff (hb : Good b) :
    (circleGraph (diagram b).1).Colorable (diagram b).2 ↔ ∃ f, Proper b f := by
  classical
  let C := (rods b).map (chord b)
  let get (i : Fin C.length) := (rods b)[i.val]'(by simpa [C] using i.isLt)
  have hg (i : Fin C.length) : get i ∈ rods b := List.getElem_mem _
  have hadj (i j : Fin C.length) : (circleGraph C).Adj i j ↔ Cross b (get i) (get j) := by
    rw [circleGraph, SimpleGraph.fromRel_adj]
    have h (i : Fin C.length) : C[i] = chord b (get i) := List.getElem_map _
    rw [h, h]
    refine and_iff_right_of_imp ?_
    rintro h' rfl
    exact h'.elim (fun hh => (lt_irrefl _) hh.1) (fun hh => (lt_irrefl _) hh.1)
  change (circleGraph C).Colorable b.n ↔ _
  constructor
  · rintro ⟨c⟩
    have hi (v : Rod) (hv : v ∈ rods b) : ∃ i, get i = v := by
      obtain ⟨i, rfl⟩ := List.get_of_mem hv
      exact ⟨⟨i, by simp [C]⟩, rfl⟩
    refine ⟨fun v => if hv : v ∈ rods b then c (hi v hv).choose else ⟨0, hb.pos⟩, ?_⟩
    intro v hv w hw hc
    simp only [dite_eq_left hv, dite_eq_left hw]
    apply c.valid
    rw [hadj, (hi v hv).choose_spec, (hi w hw).choose_spec]
    exact hc
  · rintro ⟨f, hf⟩
    exact ⟨SimpleGraph.Coloring.mk (fun i => f (get i)) fun {i j} h =>
      hf _ (hg i) _ (hg j) ((hadj _ _).mp h)⟩

private theorem fence_span (hj : j < b.n) (hy : y < b.n) (hi : i < b.n - 1) :
    Cross b (fence t j i) (span u y) ↔ j = y ∧ (t = u ∨ t = u + 1) := by
  simp (disch := omega) only [Cross, Alternates, chord, pos_lt]
  omega

private theorem fence_back (hb : Good b) (hj : j < b.n) (hy : y < b.n) (hi : i < b.n - 1) :
    Cross b (fence t j i) (back y) ↔
      t = 0 ∧ j = y ∨ t = 2 * b.m + 1 ∧ j = b.σ y := by
  have := hb.bound _ hy
  simp (disch := omega) only [Cross, Alternates, chord, pos_lt]
  omega

private theorem fence_fence (hj : j < b.n) (hy : y < b.n) (hi : i < b.n - 1) (hl : l < b.n - 1) :
    Cross b (fence t j i) (fence u y l) ↔ t = u ∧ j = y ∧ i ≠ l := by
  simp (disch := omega) only [Cross, Alternates, chord, pos_lt]
  omega

private theorem span_span (hj : j < b.n) (hy : y < b.n) :
    Cross b (span t j) (span u y) → (t = u ∨ t + 1 = u ∨ u + 1 = t) ∧ j ≠ y := by
  simp (disch := omega) only [Cross, Alternates, chord, pos_lt]
  omega

private theorem span_back (hb : Good b) (hj : j < b.n) (hy : y < b.n) (ht : t ≤ 2 * b.m) :
    Cross b (span t j) (back y) → t = 0 ∧ j ≠ y ∨ t = 2 * b.m ∧ j ≠ b.σ y := by
  have := hb.bound _ hy
  simp (disch := omega) only [Cross, Alternates, chord, pos_lt]
  omega

private theorem forced {f : Rod → Fin b.n} (hf : Proper b f) (ht : t ≤ 2 * b.m + 1)
    (hj : j < b.n) {v w : Rod} (hv : v ∈ rods b) (hw : w ∈ rods b)
    (hc : ∀ i < b.n - 1, Cross b (fence t j i) v ∧ Cross b (fence t j i) w) : f v = f w := by
  let g (x : Fin b.n) := if x.val < b.n - 1 then f (fence t j x) else f v
  have hm (i : ℕ) (hi : i < b.n - 1) := (fence_mem (b := b) (t := t) (j := j)).mpr ⟨ht, hj, hi⟩
  have hinj : Function.Injective g := by
    intro x y
    unfold g
    split_ifs with hx hy hy
    · intro he
      by_contra hne
      exact hf _ (hm _ hx) _ (hm _ hy) ((fence_fence hj hj hx hy).mpr
        ⟨rfl, rfl, fun e => hne (Fin.ext e)⟩) he
    · exact fun he => (hf _ (hm _ hx) _ hv (hc _ hx).1 he).elim
    · exact fun he => (hf _ (hm _ hy) _ hv (hc _ hy).1 he.symm).elim
    · intro; exact Fin.ext (by omega)
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj (f w)
  unfold g at hx
  split at hx
  · rename_i hi; exact (hf _ (hm _ hi) _ hw (hc _ hi).2 hx).elim
  · exact hx

private theorem realizable_of_proper (hb : Good b) {f : Rod → Fin b.n} (hf : Proper b f) :
    Realizable b := by
  let g (k : ℕ) (j : Fin b.n) := f (span (2 * min k b.m) j)
  have hm (k : ℕ) (hk : k ≤ b.m) (j : Fin b.n) : span (2 * k) j ∈ rods b :=
    span_mem.mpr ⟨j.isLt, .inl ⟨k, hk, rfl⟩⟩
  have hinj (k : ℕ) : Function.Injective (g k) := by
    intro x y he
    by_contra h
    apply hf _ (hm _ (min_le_right k b.m) x) _ (hm _ (min_le_right k b.m) y) _ he
    have clique {j y : ℕ} (hj : j < b.n) (hy : y < b.n) (hne : j ≠ y) (t : ℕ) :
        Cross b (span t j) (span t y) := by
      simp (disch := omega) only [Cross, Alternates, chord, pos_lt, true_and]
      omega
    exact clique x.isLt y.isLt (fun e => h (Fin.ext e)) _
  refine ⟨fun k => Equiv.ofBijective (g k)
    ⟨hinj k, Finite.surjective_of_injective (hinj k)⟩, ?_, ?_⟩
  · intro k hk j hfix
    change g k j = g (k + 1) j
    simp only [g, min_eq_left hk.le, min_eq_left (show k + 1 ≤ b.m from hk)]
    have hlink := (span_mem (b := b) (t := 2 * k + 1)).mpr
      ⟨j.isLt, .inr ⟨k, hk, rfl, hfix⟩⟩
    refine (forced hf (t := 2 * k + 1) (by omega) j.isLt (hm _ hk.le j) hlink ?_).trans
      (forced hf (t := 2 * k + 2) (by omega) j.isLt hlink (hm _ hk j) ?_)
    all_goals
      intro i hi
      rw [fence_span j.isLt j.isLt hi, fence_span j.isLt j.isLt hi]
      omega
  · intro j y he
    change g 0 j = g b.m y
    simp only [g, min_self, Nat.zero_min, Nat.mul_zero]
    have hback := (back_mem (b := b)).mpr j.isLt
    refine (forced hf (t := 0) (by omega) j.isLt (hm _ (Nat.zero_le _) j) hback ?_).trans
      (forced hf (t := 2 * b.m + 1) le_rfl y.isLt hback (hm _ le_rfl y) ?_)
    · intro i hi
      rw [fence_span j.isLt j.isLt hi, fence_back hb j.isLt j.isLt hi]
      omega
    · intro i hi
      rw [fence_back hb y.isLt j.isLt hi, fence_span y.isLt y.isLt hi]
      omega

-- Enumerate the other colors in increasing order.
private def skipColor {n : ℕ} (c : Fin n) (i : ℕ) : Fin n :=
  if h : i < n - 1 then ⟨if i < c.val then i else i + 1, by split <;> omega⟩ else c

private theorem skip_ne {n : ℕ} (c : Fin n) (hi : i < n - 1) : skipColor c i ≠ c := by
  intro h
  have := congrArg Fin.val h
  simp only [skipColor, dite_eq_left hi] at this
  split at this <;> omega

private theorem skip_inj {n : ℕ} (c : Fin n) (hi : i < n - 1) (hl : l < n - 1)
    (he : skipColor c i = skipColor c l) : i = l := by
  have := congrArg Fin.val he
  simp only [skipColor, dite_eq_left hi, dite_eq_left hl] at this
  split_ifs at this <;> omega

private theorem proper_of_realizable (hb : Good b) (h : Realizable b) : ∃ f, Proper b f := by
  obtain ⟨c, hc, he⟩ := h
  let p (t j : ℕ) : Fin b.n := if h : j < b.n then c (t / 2) ⟨j, h⟩ else ⟨0, hb.pos⟩
  have inj (t : ℕ) {j y : ℕ} (hj : j < b.n) (hy : y < b.n) (h : p t j = p t y) : j = y := by
    simp only [p, dite_eq_left hj, dite_eq_left hy] at h
    exact congrArg Fin.val ((c _).injective h)
  have hs {t j : ℕ} (h : span t j ∈ rods b) : p t j = p (t + 1) j := by
    obtain ⟨hj, (⟨k, _, rfl⟩ | ⟨k, hk, rfl, hf⟩)⟩ := span_mem.mp h
    · simp only [p, dite_eq_left hj, show 2 * k / 2 = k by omega,
        show (2 * k + 1) / 2 = k by omega]
    · simp only [p, dite_eq_left hj, show (2 * k + 1) / 2 = k by omega,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega]
      exact hc _ hk ⟨j, hj⟩ hf
  have hw {j : ℕ} (hj : j < b.n) : p 0 j = p (2 * b.m + 1) (b.σ j) := by
    simp only [p, dite_eq_left hj, dite_eq_left (hb.bound _ hj),
      show (2 * b.m + 1) / 2 = b.m by omega]
    exact he ⟨j, hj⟩ ⟨_, hb.bound _ hj⟩ rfl
  let f : Rod → Fin b.n
    | span t j => p t j
    | back j => p 0 j
    | fence t j i => skipColor (p t j) i
  have hfs {t j i u y : ℕ} (hf : fence t j i ∈ rods b) (hu : span u y ∈ rods b)
      (hx : Cross b (fence t j i) (span u y)) : f (fence t j i) ≠ f (span u y) := by
    obtain ⟨_, hj, hi⟩ := fence_mem.mp hf
    obtain ⟨rfl, rfl | rfl⟩ := (fence_span hj (span_bounds hu).1 hi).mp hx
    · exact skip_ne _ hi
    · exact (skip_ne _ hi).trans_eq (hs hu).symm
  have hfb {t j i y : ℕ} (hf : fence t j i ∈ rods b) (hy : back y ∈ rods b)
      (hx : Cross b (fence t j i) (back y)) : f (fence t j i) ≠ f (back y) := by
    obtain ⟨_, hj, hi⟩ := fence_mem.mp hf
    have hy' := back_mem.mp hy
    rcases (fence_back hb hj hy' hi).mp hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact skip_ne _ hi
    · exact (skip_ne _ hi).trans_eq (hw hy').symm
  have hsb {t j y : ℕ} (hs' : span t j ∈ rods b) (hy : back y ∈ rods b)
      (hx : Cross b (span t j) (back y)) : f (span t j) ≠ f (back y) := by
    obtain ⟨hj, ht⟩ := span_bounds hs'
    have hy' := back_mem.mp hy
    intro eq
    change p t j = p 0 y at eq
    rcases span_back hb hj hy' ht hx with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
    · exact hne (inj _ hj hy' eq)
    · exact hne (inj _ hj (hb.bound _ hy') ((hs hs').symm.trans (eq.trans (hw hy'))))
  refine ⟨f, ?_⟩
  intro v hv w hw' hx
  cases v <;> cases w
  · rename_i t j u y
    obtain ⟨hj, _⟩ := span_bounds hv
    obtain ⟨hy, _⟩ := span_bounds hw'
    intro eq
    change p t j = p u y at eq
    obtain ⟨hrow, hne⟩ := span_span hj hy hx
    rcases hrow with rfl | rfl | rfl
    · exact hne (inj _ hj hy eq)
    · exact hne (inj _ hj hy ((hs hv).symm.trans eq))
    · exact hne (inj _ hj hy (eq.trans (hs hw')))
  · exact hsb hv hw' hx
  · exact (hfs hw' hv hx.symm).symm
  · exact (hsb hw' hv hx.symm).symm
  · intro eq
    have h := inj 0 (back_mem.mp hv) (back_mem.mp hw') eq
    subst_vars
    simp [Cross, Alternates] at hx
  · exact (hfb hw' hv hx.symm).symm
  · exact hfs hv hw' hx
  · exact hfb hv hw' hx
  · obtain ⟨_, hj, hi⟩ := fence_mem.mp hv
    obtain ⟨_, hy, hl⟩ := fence_mem.mp hw'
    obtain ⟨rfl, rfl, hne⟩ := (fence_fence hj hy hi hl).mp hx
    exact fun h => hne (skip_inj _ hi hl h)

private theorem diagram_iff (hb : Good b) :
    (circleGraph (diagram b).1).Colorable (diagram b).2 ↔ Realizable b := by
  rw [feasible_iff hb]
  exact ⟨fun ⟨_, hf⟩ => realizable_of_proper hb hf, proper_of_realizable hb⟩

/-! ### Polynomial time on canonical encodings -/

open PolyRaw (natAdd natMul natSub)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private def checkInput (a : PermutationGenerationInstance) : Bool :=
  decide (0 < a.1.length) &&
    (List.range a.1.length).all (fun j => decide (j ∈ a.1)) &&
    decide (0 < a.2.length) && a.2.all fun s => s.all fun j => decide (j < a.1.length)

private theorem checkInput_iff (a : PermutationGenerationInstance) :
    checkInput a ↔ PermutationGeneration.WellFormed a := by
  have hp : (∀ j ∈ List.range a.1.length, j ∈ a.1) ↔ a.1.Perm (List.range a.1.length) := by
    constructor
    · intro h
      exact ((List.nodup_range.subperm (fun {j} hj => h j hj)).perm_of_length_le (by simp)).symm
    · exact fun h _ hj => h.symm.subset hj
  simp only [checkInput, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hp,
    PermutationGeneration.WellFormed, and_assoc]

private abbrev Input := PermutationGenerationInstance

private theorem rawN : PolyRaw (fun a : Input => a.1.length) := PolyRaw.fst.comp PolyRaw.length

private theorem rawM : PolyRaw (fun a : Input => a.2.length) := PolyRaw.snd.comp PolyRaw.length

private theorem rawCheck : PolyRaw checkInput := by
  have hperm : PolyRaw (fun a : Input => (List.range a.1.length).all (fun j => decide (j ∈ a.1))) :=
    PolyRaw.all_comp (p := fun a j => decide (j ∈ a.1)) (PolyRaw.fst.comp PolyRaw.rangeLength)
      (PolyRaw.decide_mem PolyRaw.snd (PolyRaw.fst.comp PolyRaw.fst))
  have hsub : PolyRaw (fun a : Input => a.2.all fun s => s.all fun j => decide (j < a.1.length)) :=
    PolyRaw.all_comp (p := fun (a : Input) (s : List ℕ) => s.all fun j => decide (j < a.1.length))
      PolyRaw.snd (PolyRaw.all_comp (p := fun (a : Input × List ℕ) j => decide (j < a.1.1.length))
        PolyRaw.snd
        ((PolyRaw.snd.pair (PolyRaw.fst.comp (PolyRaw.fst.comp rawN))).comp PolyRaw.natLt))
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (((PolyRaw.const 0).pair rawN).comp PolyRaw.natLt) hperm)
    (((PolyRaw.const 0).pair rawM).comp PolyRaw.natLt)) hsub

private theorem rawPos {a : α → Input} {t j q : α → ℕ} (ha : PolyRaw a)
    (ht : PolyRaw t) (hj : PolyRaw j) (hq : PolyRaw q) :
    PolyRaw fun x => pos (board (a x)) (t x) (j x) (q x) := by
  have hn := ha.comp rawN
  exact natAdd (natMul (natAdd (natMul ht hn) hj)
    (natAdd (natMul (PolyRaw.const 2) hn) (PolyRaw.const 2))) hq

private theorem rawSpan {a : α → Input} {t j : α → ℕ} (ha : PolyRaw a)
    (ht : PolyRaw t) (hj : PolyRaw j) :
    PolyRaw fun x => chord (board (a x)) (span (t x) (j x)) :=
  (rawPos ha ht hj ((ha.comp rawN).comp PolyRaw.succ)).pair
    (rawPos ha (ht.comp PolyRaw.succ) hj (ha.comp rawN))

private theorem rawBack : PolyRaw (fun x : Input × ℕ => chord (board x.1) (back x.2)) := by
  have ha : PolyRaw (fun x : Input × ℕ => x.1) := PolyRaw.fst
  have hj : PolyRaw (fun x : Input × ℕ => x.2) := PolyRaw.snd
  have hσ := PolyRaw.getD_comp (ha.comp PolyRaw.fst) hj (0 : ℕ)
  exact (rawPos ha (PolyRaw.const 0) hj (ha.comp rawN)).pair
    (rawPos ha ((natMul (PolyRaw.const 2) (ha.comp rawM)).comp PolyRaw.succ)
      hσ ((ha.comp rawN).comp PolyRaw.succ))

private theorem rawFence : PolyRaw (fun x : ((Input × ℕ) × ℕ) × ℕ =>
    chord (board x.1.1.1) (fence x.1.1.2 x.1.2 x.2)) := by
  have ha : PolyRaw (fun x : ((Input × ℕ) × ℕ) × ℕ => x.1.1.1) :=
    PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)
  have ht : PolyRaw (fun x : ((Input × ℕ) × ℕ) × ℕ => x.1.1.2) :=
    PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd)
  have hj : PolyRaw (fun x : ((Input × ℕ) × ℕ) × ℕ => x.1.2) := PolyRaw.fst.comp PolyRaw.snd
  exact (rawPos ha ht hj PolyRaw.snd).pair
    (rawPos ha ht hj (natAdd (natAdd (ha.comp rawN) (PolyRaw.const 2)) PolyRaw.snd))

private theorem rawFixed : PolyRaw (fun x : Input × ℕ =>
    (List.range x.1.1.length).filter fun j => !(board x.1).free x.2 j) := by
  have hs : PolyRaw (fun x : Input × ℕ => x.1.2.getD x.2 []) :=
    PolyRaw.getD_comp (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd ([] : List ℕ)
  exact PolyRaw.filter_comp (p := fun x j => !(board x.1).free x.2 j)
    (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.rangeLength))
    (PolyRaw.not_comp (PolyRaw.decide_mem PolyRaw.snd (PolyRaw.fst.comp hs)))

private theorem rawLanes : PolyRaw (fun a : Input => List.range a.1.length) :=
  PolyRaw.fst.comp PolyRaw.rangeLength

private theorem rawStages : PolyRaw (fun a : Input => (List.range (a.2.length + 1)).flatMap
    fun k => (List.range a.1.length).map fun j => chord (board a) (span (2 * k) j)) := by
  have hst : PolyRaw (fun a : Input => List.range (a.2.length + 1)) := by
    apply PolyRaw.range (rawM.comp PolyRaw.succ) (Polynomial.X + 1)
    intro a
    simpa using decoded_snd_list_length_le (bitDecode_bitEncode (a.1, a.2))
  have hs : PolyRaw (fun x : (Input × ℕ) × ℕ => chord (board x.1.1) (span (2 * x.1.2) x.2)) :=
    rawSpan (PolyRaw.fst.comp PolyRaw.fst)
      (natMul (PolyRaw.const 2) (PolyRaw.fst.comp PolyRaw.snd)) PolyRaw.snd
  have hl : PolyRaw (fun x : Input × ℕ => List.range x.1.1.length) := PolyRaw.fst.comp rawLanes
  have hm := hl.listMap (f := fun (x : Input × ℕ) j => chord (board x.1) (span (2 * x.2) j)) hs
  exact hst.listFlatMap (f := fun a k => (List.range a.1.length).map
    fun j => chord (board a) (span (2 * k) j)) hm

private theorem rawBridges : PolyRaw (fun a : Input => (List.range a.2.length).flatMap
    fun k => ((List.range a.1.length).filter fun j => !(board a).free k j).map
      fun j => chord (board a) (span (2 * k + 1) j)) := by
  have hk : PolyRaw (fun a : Input => List.range a.2.length) :=
    PolyRaw.snd.comp PolyRaw.rangeLength
  have hs : PolyRaw (fun x : (Input × ℕ) × ℕ =>
      chord (board x.1.1) (span (2 * x.1.2 + 1) x.2)) :=
    rawSpan (PolyRaw.fst.comp PolyRaw.fst)
      ((natMul (PolyRaw.const 2) (PolyRaw.fst.comp PolyRaw.snd)).comp PolyRaw.succ) PolyRaw.snd
  have hm := rawFixed.listMap (f := fun (x : Input × ℕ) j =>
    chord (board x.1) (span (2 * x.2 + 1) j)) hs
  exact hk.listFlatMap (f := fun a k =>
    ((List.range a.1.length).filter fun j => !(board a).free k j).map
      fun j => chord (board a) (span (2 * k + 1) j)) hm

private theorem rawFences : PolyRaw (fun a : Input => (List.range (2 * a.2.length + 2)).flatMap
    fun t => (List.range a.1.length).flatMap fun j => (List.range (a.1.length - 1)).map
      fun i => chord (board a) (fence t j i)) := by
  have hrows : PolyRaw (fun a : Input => List.range (2 * a.2.length + 2)) := by
    apply PolyRaw.range (natAdd (natMul (PolyRaw.const 2) rawM) (PolyRaw.const 2))
      (2 * Polynomial.X + 2)
    intro a
    have h := decoded_snd_list_length_le (bitDecode_bitEncode (a.1, a.2))
    simp; omega
  have hfn : PolyRaw (fun a : Input => List.range (a.1.length - 1)) := by
    apply PolyRaw.range (natSub rawN (PolyRaw.const 1)) Polynomial.X
    intro a
    rw [Polynomial.eval_X]
    exact le_trans (Nat.sub_le _ _) (decoded_fst_list_length_le (bitDecode_bitEncode (a.1, a.2)))
  have ha : PolyRaw (fun x : (Input × ℕ) × ℕ => x.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hl : PolyRaw (fun x : Input × ℕ => List.range x.1.1.length) := PolyRaw.fst.comp rawLanes
  have hm := (ha.comp hfn).listMap (f := fun (x : (Input × ℕ) × ℕ) i =>
    chord (board x.1.1) (fence x.1.2 x.2 i)) rawFence
  have hf := hl.listFlatMap (f := fun (x : Input × ℕ) j => (List.range (x.1.1.length - 1)).map
    fun i => chord (board x.1) (fence x.2 j i)) hm
  exact hrows.listFlatMap (f := fun a t => (List.range a.1.length).flatMap fun j =>
    (List.range (a.1.length - 1)).map fun i => chord (board a) (fence t j i)) hf

private theorem rawDiagram : PolyRaw (fun a : Input => diagram (board a)) := by
  have h := rawLanes.listMap (f := fun a j => chord (board a) (back j)) rawBack
  refine ((((h.append rawStages).append rawBridges).append rawFences).pair rawN).congr ?_
  intro a
  simp only [diagram, rods, List.map_append, List.map_flatMap, List.map_map, Function.comp_def]

private abbrev Bits := List Bool

private noncomputable def emit (x : Bits) : Bits := by
  classical
  exact match bitDecode (α := PermutationGenerationInstance) x with
    | some a => if PermutationGeneration.WellFormed a then bitEncode (diagram (board a)) else []
    | none => []

private theorem poly_emit : IsPolyTime emit := by
  have hg : PolyRaw (fun a : Input => bitEncode (diagram (board a))) := by
    obtain ⟨F, hF, he⟩ := rawDiagram
    exact ⟨bitEncode ∘ F, IsPolyTime.comp hF
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun a => by simp [he]⟩
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  have h := PolyRaw.decodeElim (polyCanonical_prod hc (polyCanonical_list hc))
    (polyDecodable_prod hd (polyDecodable_list hd)) (rawCheck.ite hg PolyRaw.nil) []
  convert h using 1
  funext x
  unfold emit
  cases bitDecode (α := Input) x with
  | none => rfl
  | some a =>
    by_cases h : checkInput a = true
    · simp [h, (checkInput_iff a).mp h]
    · simp [h, mt (checkInput_iff a).mpr h]

private theorem permutationGeneration_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed permutationGenerationDec graphColoringCircleGraphDec := by
  classical
  refine ⟨emit, poly_emit, fun x => ?_⟩
  have no : graphColoringCircleGraphDec [] = false := by
    have h0 : bitDecode (α := GraphColoringCircleGraphInstance) [] = none := rfl
    rw [Bool.eq_false_iff, ne_eq, graphColoringCircleGraphDec_iff]
    rintro ⟨i, hi, -⟩
    simp [h0] at hi
  unfold permutationGenerationDec emit
  cases bitDecode (α := PermutationGenerationInstance) x with
  | none => exact no.symm
  | some a =>
    by_cases ha : PermutationGeneration.WellFormed a
    · have key : graphColoringCircleGraphDec (bitEncode (diagram (board a))) = true ↔
          PermutationGenerationFeasible a := by
        rw [graphColoringCircleGraphDec_iff]
        constructor
        · rintro ⟨i, hi, -, -, -, -, h⟩
          rw [bitDecode_bitEncode] at hi
          cases hi
          exact (realizable_iff ha).mp ((diagram_iff (good_board ha)).mp h)
        · intro h
          obtain ⟨w₁, w₂, w₃, w₄⟩ := diagram_wf (good_board ha)
          exact ⟨_, bitDecode_bitEncode _, w₁, w₂, w₃, w₄,
            (diagram_iff (good_board ha)).mpr ((realizable_iff ha).mpr h)⟩
      simp only [ha, true_and, ↓reduceIte]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, key]
    · simp [ha, no]

/-- **SAT reduces to GRAPH K-COLORABILITY of circle graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4], comment; Garey, Johnson,
Miller and Papadimitriou (1980). -/
public theorem satDec_polyManyOneRed_graphColoringCircleGraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphColoringCircleGraphDec :=
  Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_permutationGeneration
    permutationGeneration_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.GraphColoringCircleGraph
