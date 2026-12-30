/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumTestSetSizeTwoDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Hardness of minimum test set with tests of size at most two

SAT has a polynomial-time many-one reduction to the problem on the canonical bit encoding. We
reduce via EXACT COVER BY 3-SETS, using a path on three new elements per set.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTestSetSizeTwo

open BitstringEncoding ComplexityTheory MinimumTestSet
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Tests := List (List ℕ)

private def row (t : Triple) : List ℕ := [t.1, t.2.1, t.2.2]

/-! ### Covers by at most q triples -/

private def Covers (q : ℕ) (ts : List Triple) (M : Finset (Fin ts.length)) :=
  ∀ x < 3 * q, ∃ i ∈ M, x ∈ row (ts.get i)

private theorem covers_surjOn {q : ℕ} {ts : List Triple} {M : Finset (Fin ts.length)}
    (hc : Covers q ts M) :
    Set.SurjOn (fun p : Fin ts.length × Fin 3 => (row (ts.get p.1)).get p.2)
      (M ×ˢ Finset.univ : Finset (Fin ts.length × Fin 3)) (Finset.range (3 * q)) := by
  intro x hx
  obtain ⟨i, hi, hm⟩ := hc x (Finset.mem_range.mp hx)
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hm
  exact ⟨(i, k), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, hk⟩

private theorem le_card_of_covers {q : ℕ} {ts : List Triple} {M : Finset (Fin ts.length)}
    (hc : Covers q ts M) : q ≤ M.card := by
  have := Finset.card_le_card_of_surjOn _ (covers_surjOn hc)
  simp at this
  omega

-- A triple has three elements, so at most q of them cover all 3q elements only without overlaps.
private theorem exactCover_iff {q : ℕ} {ts : List Triple}
    (hw : ExactCoverBy3Sets.WellFormed (q, ts.map row)) :
    ExactCoverBy3SetsFeasible (q, ts.map row) ↔
      ∃ M : Finset (Fin ts.length), M.card ≤ q ∧ Covers q ts M := by
  constructor
  · rintro ⟨sub, hsub, hu⟩
    change ∀ x < 3 * q, _ at hu
    have hs (s : List ℕ) (h : s ∈ sub.toFinset) := hw s (hsub.subset (List.mem_toFinset.mp h))
    have hd : (sub.toFinset : Set (List ℕ)).PairwiseDisjoint List.toFinset := by
      intro s h t h' hne
      refine Finset.disjoint_left.mpr fun x hx hx' => hne ?_
      simp only [Finset.mem_coe, List.mem_toFinset] at h h' hx hx'
      exact (hu x ((hs s (by simpa using h)).2.2 x hx)).unique ⟨h, hx⟩ ⟨h', hx'⟩
    have hcard : sub.toFinset.card * 3 ≤ 3 * q := by
      rw [← Finset.sum_const_nat fun s h =>
          (List.toFinset_card_of_nodup (hs s h).2.1).trans (hs s h).1,
        ← Finset.card_biUnion hd, ← Finset.card_range (3 * q)]
      refine Finset.card_le_card (Finset.biUnion_subset.mpr fun s h x hx => ?_)
      exact Finset.mem_range.mpr ((hs s h).2.2 x (List.mem_toFinset.mp hx))
    have hi (s : List ℕ) (h : s ∈ sub.toFinset) : ∃ i : Fin ts.length, row (ts.get i) = s := by
      obtain ⟨t, ht, he⟩ := List.mem_map.mp (hsub.subset (List.mem_toFinset.mp h))
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
      exact ⟨i, he⟩
    choose f hf using hi
    refine ⟨sub.toFinset.attach.image fun s => f s.1 s.2, ?_, fun x hx => ?_⟩
    · exact Finset.card_image_le.trans (by rw [Finset.card_attach]; omega)
    · obtain ⟨s, ⟨h, hm⟩, _⟩ := hu x hx
      have h' := List.mem_toFinset.mpr h
      exact ⟨f s h', Finset.mem_image.mpr ⟨⟨s, h'⟩, Finset.mem_attach _ _, rfl⟩, by rwa [hf]⟩
  · rintro ⟨M, hM, hc⟩
    have inj := Finset.injOn_of_surjOn_of_card_le _ (fun p _ => Finset.mem_range.mpr
      ((hw _ (List.mem_map_of_mem (List.get_mem ts p.1))).2.2 _ (List.get_mem (row _) p.2)))
      (covers_surjOn hc) (by simp; omega)
    refine ⟨((List.finRange ts.length).filter fun i => decide (i ∈ M)).map fun i => row (ts.get i),
      ?_, fun x hx => ?_⟩
    · have he : (List.finRange ts.length).map (fun i => row (ts.get i)) = ts.map row := by
        conv_rhs => rw [← List.map_get_finRange ts, List.map_map]
        rfl
      exact he ▸ List.filter_sublist.map _
    · obtain ⟨i, hi, hm⟩ := hc x hx
      refine ⟨row (ts.get i), ⟨List.mem_map.mpr ⟨i, by simpa using hi, rfl⟩, hm⟩, ?_⟩
      rintro _ ⟨h, hm'⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hm
      obtain ⟨l, hl⟩ := List.mem_iff_get.mp hm'
      have hj' : j ∈ M := by simpa using hj
      have he := @inj (j, l) (Finset.mem_product.mpr ⟨hj', Finset.mem_univ _⟩) (i, k)
        (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩) (hl.trans hk.symm)
      rw [(Prod.mk.inj he).1]

/-! ### The tests of a list of triples -/

-- Each of the 3q elements has a private leaf. Each triple gets a private path,
-- with one possible connection from each of its three vertices to an element.
private def leaves (q : ℕ) : Tests :=
  (List.range (3 * q)).map fun x => [x, 3 * q + x]

private def base (q i : ℕ) := 6 * q + 3 * i

private def ports (b : ℕ) (t : Triple) : Tests := [[t.1, b], [t.2.1, b + 1], [t.2.2, b + 2]]

private def path (b : ℕ) : Tests := [[b, b + 1], [b + 1, b + 2]]

private def block (b : ℕ) (t : Triple) := ports b t ++ path b

private def tests (q : ℕ) (ts : List Triple) : Tests :=
  leaves q ++ (List.finRange ts.length).flatMap fun i : Fin ts.length =>
    block (base q i) (ts.get i)

-- The last element is isolated, so every other element must be covered.
private def target (q : ℕ) (ts : List Triple) : MinimumTestSetInstance :=
  (base q ts.length + 1, tests q ts, 4 * q + 2 * ts.length)

private def Sep (T : Tests) (a b : ℕ) :=
  ∃ s ∈ T, (a ∈ s ∧ b ∉ s) ∨ (a ∉ s ∧ b ∈ s)

private def Fits (q : ℕ) (t : Triple) := t.1 < 3 * q ∧ t.2.1 < 3 * q ∧ t.2.2 < 3 * q

private theorem leaf_mem {q : ℕ} {s : List ℕ} :
    s ∈ leaves q ↔ ∃ x < 3 * q, [x, 3 * q + x] = s := by
  simp [leaves]

private theorem block_shape {q b : ℕ} {t : Triple} (ht : Fits q t) (hb : 6 * q ≤ b)
    {s : List ℕ} (hs : s ∈ block b t) :
    ∃ x y, s = [x, y] ∧ x < y ∧ (x < 3 * q ∨ b ≤ x) ∧ b ≤ y ∧ y < b + 3 := by
  unfold Fits at ht
  simp only [block, ports, path, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hs
  rcases hs with (rfl | rfl | rfl) | rfl | rfl <;> exact ⟨_, _, rfl, by omega⟩

private theorem block_nodup {q b : ℕ} {t : Triple} (ht : Fits q t) (hb : 6 * q ≤ b) :
    (block b t).Nodup := by
  unfold Fits at ht
  simp [block, ports, path]
  omega

private theorem tests_nodup {q : ℕ} {ts : List Triple}
    (hw : ∀ i : Fin ts.length, Fits q (ts.get i)) : (tests q ts).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_range.map (fun a b h => (List.cons.inj h).1),
    List.nodup_flatMap.mpr ⟨fun i _ => block_nodup (hw i) (by unfold base; omega), ?_⟩, ?_⟩
  · apply (List.nodup_finRange ts.length).imp
    intro i j hij s hi hj
    obtain ⟨x, y, rfl, _, _, h₁, h₂⟩ := block_shape (hw i) (by unfold base; omega) hi
    obtain ⟨x', y', he, _, _, h₃, h₄⟩ := block_shape (hw j) (by unfold base; omega) hj
    simp only [List.cons.injEq] at he
    unfold base at *
    omega
  · intro s hs t ht he
    obtain ⟨x, hx, rfl⟩ := leaf_mem.mp hs
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht
    obtain ⟨_, _, rfl, _, _, hy, _⟩ := block_shape (hw i) (by unfold base; omega) hi
    simp only [List.cons.injEq] at he
    unfold base at hy
    omega

private theorem tests_shape {q : ℕ} {ts : List Triple}
    (hw : ∀ i : Fin ts.length, Fits q (ts.get i)) {s : List ℕ} (hs : s ∈ tests q ts) :
    ∃ x y, s = [x, y] ∧ x < y ∧ y < base q ts.length := by
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨x, hx, rfl⟩ := leaf_mem.mp h
    exact ⟨_, _, rfl, by unfold base; omega⟩
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨x, y, rfl, hxy, _, _, hy⟩ := block_shape (hw i) (by unfold base; omega) hi
    unfold base at *
    exact ⟨x, y, rfl, hxy, by omega⟩

private theorem cost (q : ℕ) {n : ℕ} (f : Fin n → Tests) :
    (leaves q ++ (List.finRange n).flatMap f).length = 3 * q + ∑ i, (f i).length := by
  rw [List.length_append, List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange n),
    List.toFinset_finRange]
  simp [leaves]

private theorem target_wf {q : ℕ} {ts : List Triple} (hq : 0 < q) (hn : q ≤ ts.length)
    (hw : ∀ i : Fin ts.length, Fits q (ts.get i)) : WellFormed (target q ts) := by
  refine ⟨?_, ?_, tests_nodup hw, by dsimp [target]; omega, ?_⟩
  · intro s hs
    obtain ⟨x, y, rfl, hxy, hy⟩ := tests_shape hw hs
    simp [target, hxy.ne]
    omega
  · intro s hs
    obtain ⟨x, y, rfl, hxy, _⟩ := tests_shape hw hs
    simp [hxy]
  · dsimp only [target]
    rw [tests, cost]
    simp [block, ports, path]
    omega

private theorem sep_symm {T : Tests} {a b : ℕ} : Sep T a b → Sep T b a :=
  fun ⟨s, hs, h⟩ => ⟨s, hs, h.symm.imp And.symm And.symm⟩

private def chosen (q : ℕ) (ts : List Triple) (M : Finset (Fin ts.length))
    (i : Fin ts.length) :=
  if i ∈ M then ports (base q i) (ts.get i) else path (base q i)

private def solution (q : ℕ) (ts : List Triple) (M : Finset (Fin ts.length)) :=
  leaves q ++ (List.finRange ts.length).flatMap (chosen q ts M)

private theorem solution_sublist (q : ℕ) (ts : List Triple) (M : Finset (Fin ts.length)) :
    (solution q ts M).Sublist (tests q ts) := by
  apply List.Sublist.append (.refl _)
  induction List.finRange ts.length with
  | nil => exact .refl _
  | cons i l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    apply List.Sublist.append _ ih
    unfold chosen block
    split
    · exact List.sublist_append_left _ _
    · exact List.sublist_append_right _ _

private theorem solution_length (q : ℕ) (ts : List Triple) (M : Finset (Fin ts.length)) :
    (solution q ts M).length = 3 * q + 2 * ts.length + M.card := by
  have hc (i : Fin ts.length) : (chosen q ts M i).length = 2 + if i ∈ M then 1 else 0 := by
    unfold chosen
    split <;> rfl
  rw [solution, cost]
  simp_rw [hc]
  rw [Finset.sum_add_distrib, Finset.sum_boole]
  simp
  omega

private theorem solution_row {q : ℕ} {ts : List Triple} {M : Finset (Fin ts.length)}
    (i : Fin ts.length) : chosen q ts M i ⊆ solution q ts M := fun _ hs =>
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, hs⟩))

private theorem sep_low {T : Tests} {q a b : ℕ} (ha : a < 6 * q) (hne : a ≠ b)
    (hl : leaves q ⊆ T) (hp : ∀ x < 3 * q, ∃ y, 6 * q ≤ y ∧ [x, y] ∈ T) : Sep T a b := by
  obtain ⟨x, hx, he⟩ : ∃ x < 3 * q, a = x ∨ a = 3 * q + x := by
    by_cases h : a < 3 * q
    · exact ⟨a, h, .inl rfl⟩
    · exact ⟨a - 3 * q, by omega, .inr (by omega)⟩
  by_cases h : b = x ∨ b = 3 * q + x
  · obtain ⟨y, hy, hm⟩ := hp x hx
    exact ⟨_, hm, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega⟩
  · exact ⟨_, hl (leaf_mem.mpr ⟨x, hx, rfl⟩), .inl (by simp [he, h])⟩

private theorem sep_high {q : ℕ} {ts : List Triple} {M : Finset (Fin ts.length)}
    (hw : ∀ i : Fin ts.length, Fits q (ts.get i)) {a b : ℕ} (ha : 6 * q ≤ a)
    (hab : a < b) (hb : b ≤ base q ts.length) : Sep (solution q ts M) a b := by
  let i : Fin ts.length := ⟨(a - 6 * q) / 3, by unfold base at hb; omega⟩
  have hr : base q i ≤ a ∧ a < base q i + 3 := by simp only [base, i]; omega
  have ht := hw i
  have hs : Sep (chosen q ts M i) a b := by
    unfold Fits at ht
    unfold chosen Sep
    split
    · rcases (show a = base q i ∨ a = base q i + 1 ∨ a = base q i + 2 by omega) with h | h | h
      · exact ⟨_, .head _, .inl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)⟩
      · refine ⟨_, .tail _ (.head _), .inl ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      · refine ⟨_, .tail _ (.tail _ (.head _)), .inl ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · by_cases h : a = base q i + 2 ∨ (a = base q i ∧ b = base q i + 1)
      · refine ⟨_, .tail _ (.head _), ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      · exact ⟨_, .head _, .inl (by simp; omega)⟩
  obtain ⟨s, hm, hd⟩ := hs
  exact ⟨s, solution_row i hm, hd⟩

private theorem feasible_of_covers {q : ℕ} {ts : List Triple}
    (hw : ∀ i : Fin ts.length, Fits q (ts.get i)) {M : Finset (Fin ts.length)}
    (hM : M.card ≤ q) (hc : Covers q ts M) : MinimumTestSetFeasible (target q ts) := by
  have hl : leaves q ⊆ solution q ts M := fun _ h => List.mem_append.mpr (.inl h)
  have cover (x : ℕ) (h : x < 3 * q) : ∃ y, 6 * q ≤ y ∧ [x, y] ∈ solution q ts M := by
    obtain ⟨i, hi, hx⟩ := hc x h
    have hp : ports (base q i) (ts.get i) ⊆ solution q ts M := by
      simpa only [chosen, hi, ↓reduceIte] using solution_row (q := q) (M := M) i
    simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨base q i, by unfold base; omega, hp (.head _)⟩
    · exact ⟨base q i + 1, by unfold base; omega, hp (.tail _ (.head _))⟩
    · exact ⟨base q i + 2, by unfold base; omega, hp (.tail _ (.tail _ (.head _)))⟩
  refine ⟨_, solution_sublist q ts M, ?_, ?_⟩
  · have := solution_length q ts M
    dsimp only [target]
    omega
  intro a ha b hb hne
  change a < base q ts.length + 1 at ha
  change b < base q ts.length + 1 at hb
  rcases lt_or_ge a (6 * q) with h | h
  · exact sep_low h hne hl cover
  rcases lt_or_ge b (6 * q) with h' | h'
  · exact sep_symm (sep_low h' hne.symm hl cover)
  rcases hne.lt_or_gt with hab | hab
  · exact sep_high hw h hab (by omega)
  · exact sep_symm (sep_high hw h' hab (by omega))

-- With only two tests, the three path vertices must have the three different
-- nonempty signatures. Both tests must therefore be internal to the path.
private theorem price_bits : ∀ x y z l r : Bool,
    (x ∨ l) → (y ∨ l ∨ r) → (z ∨ r) → (x ∨ y ∨ r) → (y ∨ z ∨ l) →
    let k := 0 + (if r then 1 else 0) + (if l then 1 else 0) + (if z then 1 else 0) +
      (if y then 1 else 0) + (if x then 1 else 0)
    2 ≤ k ∧ ((x ∨ y ∨ z) → 3 ≤ k) := by decide

private def paid (T : Tests) (b : ℕ) (t : Triple) :=
  (block b t).filter fun s => decide (s ∈ T)

private theorem price {T : Tests} {q b : ℕ} {t : Triple} (ht : Fits q t) (hb : 6 * q ≤ b)
    (hc : ∀ a, b ≤ a → a < b + 3 → ∃ s ∈ T, s ∈ block b t ∧ a ∈ s)
    (hd : ∀ a, b ≤ a → a < b + 2 → ∃ s ∈ T, s ∈ block b t ∧
      ((a ∈ s ∧ a + 1 ∉ s) ∨ (a ∉ s ∧ a + 1 ∈ s))) :
    2 ≤ (paid T b t).length ∧ (∀ s ∈ ports b t, s ∈ T → 3 ≤ (paid T b t).length) := by
  have h := price_bits (decide ([t.1, b] ∈ T)) (decide ([t.2.1, b + 1] ∈ T))
    (decide ([t.2.2, b + 2] ∈ T)) (decide ([b, b + 1] ∈ T)) (decide ([b + 1, b + 2] ∈ T))
  simp only [decide_eq_true_eq] at h
  suffices bounds : 2 ≤ (paid T b t).length ∧
      (([t.1, b] ∈ T ∨ [t.2.1, b + 1] ∈ T ∨ [t.2.2, b + 2] ∈ T) → 3 ≤ (paid T b t).length) by
    refine ⟨bounds.1, fun s hs hmem => bounds.2 ?_⟩
    simp only [ports, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact .inl hmem
    · exact .inr (.inl hmem)
    · exact .inr (.inr hmem)
  simp only [paid, block, ports, path, List.cons_append, List.nil_append,
    ← List.countP_eq_length_filter, List.countP_cons, List.countP_nil, decide_eq_true_eq]
  unfold Fits at ht
  have h₁ := hc b (by omega) (by omega)
  have h₂ := hc (b + 1) (by omega) (by omega)
  have h₃ := hc (b + 2) (by omega) (by omega)
  have h₄ := hd b (by omega) (by omega)
  have h₅ := hd (b + 1) (by omega) (by omega)
  clear hc hd
  simp only [block, ports, path, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at h₁ h₂ h₃ h₄ h₅
  refine h ?cx ?cy ?cz ?sl ?sr
  case' cx => obtain ⟨s, hs, hmem, ha⟩ := h₁
  case' cy => obtain ⟨s, hs, hmem, ha⟩ := h₂
  case' cz => obtain ⟨s, hs, hmem, ha⟩ := h₃
  case' sl => obtain ⟨s, hs, hmem, ha⟩ := h₄
  case' sr => obtain ⟨s, hs, hmem, ha⟩ := h₅
  all_goals
    clear * - hs hmem ha ht hb
    rcases hmem with (rfl | rfl | rfl) | rfl | rfl <;>
      first | exact .inl hs | exact .inr hs | exact .inr (.inl hs) | exact .inr (.inr hs)
            | (simp at ha; done) | (simp at ha; omega)

private theorem local_test {q : ℕ} {ts : List Triple}
    (hw : ∀ i : Fin ts.length, Fits q (ts.get i)) (i : Fin ts.length)
    {a : ℕ} (ha : base q i ≤ a) (ha' : a < base q i + 3)
    {s : List ℕ} (hs : s ∈ tests q ts) (hm : a ∈ s) : s ∈ block (base q i) (ts.get i) := by
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨x, hx, rfl⟩ := leaf_mem.mp h
    simp at hm
    unfold base at ha
    omega
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h
    obtain ⟨x, y, rfl, hxy, h₁, h₂, h₃⟩ := block_shape (hw j) (by unfold base; omega) hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    have : i = j := by unfold base at *; omega
    exact this.symm ▸ hj

private theorem forced_leaves {q : ℕ} {ts : List Triple} {T : Tests}
    (hw : ∀ i : Fin ts.length, Fits q (ts.get i)) (hsub : T ⊆ tests q ts)
    (hc : ∀ a < base q ts.length, ∃ s ∈ T, a ∈ s) : leaves q ⊆ T := by
  intro s hs
  obtain ⟨x, hx, rfl⟩ := leaf_mem.mp hs
  obtain ⟨s, hm, ha⟩ := hc (3 * q + x) (by unfold base; omega)
  rcases List.mem_append.mp (hsub hm) with h | h
  · obtain ⟨y, hy, rfl⟩ := leaf_mem.mp h
    simp at ha
    rwa [show x = y by omega]
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, rfl, _, h₁, h₂, _⟩ := block_shape (hw i) (by unfold base; omega) hi
    simp at ha
    unfold base at h₁ h₂
    omega

private theorem covers_of_feasible {q : ℕ} {ts : List Triple}
    (hw : ∀ i : Fin ts.length, Fits q (ts.get i)) (h : MinimumTestSetFeasible (target q ts)) :
    ∃ M : Finset (Fin ts.length), M.card ≤ q ∧ Covers q ts M := by
  obtain ⟨T, hsub, hlen, hd⟩ := h
  change T.Sublist (tests q ts) at hsub
  change T.length ≤ 4 * q + 2 * ts.length at hlen
  change ∀ a < base q ts.length + 1, ∀ b < base q ts.length + 1, a ≠ b → Sep T a b at hd
  have hc (a : ℕ) (ha : a < base q ts.length) : ∃ s ∈ T, a ∈ s := by
    obtain ⟨s, hs, h⟩ := hd a (by omega) (base q ts.length) (by omega) ha.ne
    obtain ⟨x, y, rfl, hxy, hy⟩ := tests_shape hw (hsub.subset hs)
    exact ⟨_, hs, h.elim And.left (fun h' => by have := h'.2; simp at this; omega)⟩
  let rows := fun i : Fin ts.length => paid T (base q i) (ts.get i)
  let M := Finset.univ.filter fun i => 3 ≤ (rows i).length
  have hp (i : Fin ts.length) : 2 ≤ (rows i).length ∧
      ∀ s ∈ ports (base q i) (ts.get i), s ∈ T → 3 ≤ (rows i).length := by
    have hi : base q i + 3 ≤ base q ts.length := by unfold base; omega
    apply price (hw i) (by unfold base; omega)
    · intro a ha ha'
      obtain ⟨s, hs, hm⟩ := hc a (by omega)
      exact ⟨s, hs, local_test hw i ha ha' (hsub.subset hs) hm, hm⟩
    · intro a ha ha'
      obtain ⟨s, hs, hm⟩ := hd a (by omega) (a + 1) (by omega) (by omega)
      refine ⟨s, hs, ?_, hm⟩
      rcases hm with h | h
      · exact local_test hw i ha (by omega) (hsub.subset hs) h.1
      · exact local_test hw i (by omega) (by omega) (hsub.subset hs) h.2
  refine ⟨M, ?_, fun a ha => ?_⟩
  · let p := fun s => decide (s ∈ T)
    have hp' : ((tests q ts).filter p).length ≤ T.length :=
      (List.Nodup.filter p (tests_nodup hw)).length_le_of_subset fun _ hs =>
        of_decide_eq_true (List.mem_filter.mp hs).2
    have hl : (leaves q).filter p = leaves q := List.filter_eq_self.mpr fun _ hs =>
      decide_eq_true (forced_leaves hw hsub.subset hc hs)
    rw [tests, List.filter_append, hl, List.filter_flatMap, cost] at hp'
    change 3 * q + ∑ i, (rows i).length ≤ T.length at hp'
    have hs : (∑ i, (2 + if i ∈ M then 1 else 0)) ≤ ∑ i, (rows i).length := by
      refine Finset.sum_le_sum fun i _ => ?_
      split
      · rename_i hi
        exact (Finset.mem_filter.mp hi).2
      · exact (hp i).1
    rw [Finset.sum_add_distrib, Finset.sum_boole] at hs
    simp at hs
    omega
  · obtain ⟨s, hs, hm⟩ := hd a (by unfold base; omega) (3 * q + a)
      (by unfold base; omega) (by omega)
    rcases List.mem_append.mp (hsub.subset hs) with h | h
    · obtain ⟨x, hx, rfl⟩ := leaf_mem.mp h
      simp at hm
      omega
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
      have hb : 6 * q ≤ base q i := by unfold base; omega
      rcases List.mem_append.mp hi with hport | hpath
      · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp i).2 s hport hs⟩, ?_⟩
        have hfit := hw i
        unfold Fits at hfit
        simp only [ports, List.mem_cons, List.not_mem_nil, or_false] at hport
        simp only [row, List.mem_cons, List.not_mem_nil, or_false]
        rcases hport with rfl | rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;> omega
      · simp only [path, List.mem_cons, List.not_mem_nil, or_false] at hpath
        rcases hpath with rfl | rfl <;> simp at hm <;> omega

/-! ### From exact cover instances to test set instances -/

private def entries (s : List ℕ) : Triple := (s.headD 0, s.tail.headD 0, s.tail.tail.headD 0)

private def good (q : ℕ) (s : List ℕ) : Bool :=
  let (x, y, z) := entries s
  (decide (s.length = 3) && (decide (x < 3 * q) && (decide (y < 3 * q) && decide (z < 3 * q)))) &&
    !(decide (x = y) || (decide (x = z) || decide (y = z)))

private theorem good_iff (q : ℕ) (s : List ℕ) :
    good q s = true ↔ s.length = 3 ∧ s.Nodup ∧ ∀ x ∈ s, x < 3 * q := by
  match s with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [good]
  | [x, y, z] =>
    simp [good, entries]
    tauto

-- Zero exactly when there are at least q lists, each of three distinct elements below 3q.
private def faults (q : ℕ) (C : List (List ℕ)) : ℕ :=
  (q - C.length) + (C.flatMap fun s => if good q s then [] else [0]).length

private theorem faults_eq_zero {q : ℕ} {C : List (List ℕ)} :
    faults q C = 0 ↔ q ≤ C.length ∧ ExactCoverBy3Sets.WellFormed (q, C) := by
  simp only [faults, Nat.add_eq_zero_iff, Nat.sub_eq_zero_iff_le, List.length_eq_zero_iff,
    List.flatMap_eq_nil_iff, ExactCoverBy3Sets.WellFormed, ← good_iff]
  simp

-- The number q is written in binary. Cap it by the number of sets to keep the output short.
private def size (i : ExactCoverBy3SetsInstance) := min i.1 i.2.length

-- An empty universe gives a yes-instance, but the bound of its target would be zero.
private def convert (i : ExactCoverBy3SetsInstance) : MinimumTestSetInstance :=
  if faults i.1 i.2 = 0 then
    if i.1 = 0 then (0, [[]], 1) else target (size i) (i.2.map entries)
  else (0, [], 0)

private theorem convert_iff (i : ExactCoverBy3SetsInstance) :
    ExactCoverBy3Sets.WellFormed i ∧ ExactCoverBy3SetsFeasible i ↔
      WellFormed (convert i) ∧ MinimumTestSetFeasible (convert i) := by
  obtain ⟨q, C⟩ := i
  by_cases hw : ExactCoverBy3Sets.WellFormed (q, C)
  swap
  · have h : faults q C ≠ 0 := fun h => hw (faults_eq_zero.mp h).2
    simp [convert, h, hw, WellFormed]
  obtain ⟨ts, rfl⟩ : ∃ ts : List Triple, ts.map row = C := by
    refine ⟨C.map entries, ?_⟩
    rw [List.map_map]
    refine (List.map_congr_left fun s hs => ?_).trans (List.map_id C)
    obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp (hw s hs).1
    rfl
  rw [and_iff_right hw, exactCover_iff hw]
  by_cases hn : q ≤ ts.length
  swap
  · have h : faults q (ts.map row) ≠ 0 := fun h => hn (by simpa using (faults_eq_zero.mp h).1)
    simp only [convert, h, ↓reduceIte, WellFormed]
    refine iff_of_false ?_ (by simp)
    rintro ⟨M, _, hc⟩
    have := (le_card_of_covers hc).trans M.card_le_univ
    rw [Fintype.card_fin] at this
    exact hn this
  have h : faults q (ts.map row) = 0 := faults_eq_zero.mpr ⟨by simpa using hn, hw⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [convert, h, ↓reduceIte]
    refine iff_of_true ⟨∅, le_rfl, fun x hx => absurd hx (by simp)⟩ ⟨?_, [], ?_⟩
    · simp [WellFormed, MinimumTestSet.WellFormed]
    · simp
  · have hf (i : Fin ts.length) : Fits q (ts.get i) := by
      have := (hw _ (List.mem_map_of_mem (List.get_mem ts i))).2.2
      simpa [row, Fits] using this
    have he : (ts.map row).map entries = ts := by
      rw [List.map_map]
      exact List.map_id ts
    simp only [convert, h, hq.ne', he, size, List.length_map, min_eq_left hn, ↓reduceIte]
    rw [and_iff_right (target_wf hq hn hf)]
    exact ⟨fun ⟨_, hM, hc⟩ => feasible_of_covers hf hM hc, covers_of_feasible hf⟩

/-! ### Polynomial time -/

private theorem poly_entries : PolyRaw entries := by
  have head : PolyRaw fun s : List ℕ => s.headD 0 := ⟨firstFrame, polyFirstFrame, fun s => by
    cases s with
    | nil => rfl
    | cons x s => exact firstFrame_delimit _ _⟩
  have tail : PolyRaw fun s : List ℕ => s.tail := ⟨afterFrame, polyAfterFrame, fun s => by
    cases s with
    | nil => rfl
    | cons x s => exact afterFrame_delimit _ _⟩
  exact head.pair ((tail.comp head).pair ((tail.comp tail).comp head))

private theorem poly_good : PolyRaw fun p : ℕ × List ℕ => good p.1 p.2 := by
  have t : PolyRaw fun p : ℕ × List ℕ => entries p.2 := PolyRaw.snd.comp poly_entries
  have x := t.comp PolyRaw.fst
  have y := t.comp PolyRaw.snd_fst
  have z := t.comp PolyRaw.snd_snd
  have lt {f : ℕ × List ℕ → ℕ} (hf : PolyRaw f) :=
    (hf.pair ((PolyRaw.const 3).natMul PolyRaw.fst)).comp PolyRaw.natLt
  have eq {f g : ℕ × List ℕ → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :=
    (hf.pair hg).comp PolyRaw.natEq
  exact PolyRaw.boolOp (fun a b => a && !b)
    ((eq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.const 3)).boolOp Bool.and
      ((lt x).boolOp Bool.and ((lt y).boolOp Bool.and (lt z))))
    ((eq x y).boolOp Bool.or ((eq x z).boolOp Bool.or (eq y z)))

private theorem poly_faults :
    PolyRaw fun i : ExactCoverBy3SetsInstance => faults i.1 i.2 := by
  have h := PolyRaw.listFlatMap
    (f := fun (i : ExactCoverBy3SetsInstance) s => if good i.1 s then [] else [0])
    PolyRaw.snd ((((PolyRaw.fst.comp PolyRaw.fst).pair PolyRaw.snd).comp poly_good).ite
      PolyRaw.nil (PolyRaw.const [0]))
  exact (PolyRaw.fst.natSub (PolyRaw.snd.comp PolyRaw.length)).natAdd (h.comp PolyRaw.length)

private theorem poly_size : PolyRaw size :=
  (PolyRaw.fst.natSub (PolyRaw.fst.natSub (PolyRaw.snd.comp PolyRaw.length))).congr fun i => by
    unfold size
    omega

private theorem poly_leaves : PolyRaw fun i => leaves (size i) := by
  have hr : PolyRaw fun i => List.range (3 * size i) := by
    refine ((PolyRaw.const 3).natMul poly_size).range (Polynomial.C 3 * Polynomial.X) fun i => ?_
    have := PolyRaw.length_le_encode_list i.2
    simp only [size, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      PolyRaw.encode_prod i, List.length_append]
    omega
  exact PolyRaw.listMap (f := fun i x => [x, 3 * size i + x]) hr
    (PolyRaw.snd.cons (((PolyRaw.const 3).natMul (PolyRaw.fst.comp poly_size)).natAdd
      PolyRaw.snd).singleton)

private theorem poly_block :
    PolyRaw fun p : ExactCoverBy3SetsInstance × Triple × ℕ =>
      block (base (size p.1) p.2.2) p.2.1 := by
  have t : PolyRaw fun p : ExactCoverBy3SetsInstance × Triple × ℕ => p.2.1 := PolyRaw.snd_fst
  have b := ((PolyRaw.const 6).natMul (PolyRaw.fst.comp poly_size)).natAdd
    ((PolyRaw.const 3).natMul (PolyRaw.snd_snd (β := ExactCoverBy3SetsInstance) (γ := Triple)))
  have b₁ := b.natAdd (PolyRaw.const 1)
  have b₂ := b.natAdd (PolyRaw.const 2)
  have x := (t.comp PolyRaw.fst).cons b.singleton
  have y := (t.comp PolyRaw.snd_fst).cons b₁.singleton
  have z := (t.comp PolyRaw.snd_snd).cons b₂.singleton
  exact (x.cons (y.cons z.singleton)).append
    ((b.cons b₁.singleton).cons (b₁.cons b₂.singleton).singleton)

private theorem blocks_eq (q : ℕ) (ts : List Triple) :
    ts.zipIdx.flatMap (fun p => block (base q p.2) p.1) =
      (List.finRange ts.length).flatMap fun i : Fin ts.length => block (base q i) (ts.get i) := by
  have he : ts.zipIdx = (List.finRange ts.length).map (fun i => (ts.get i, i.val)) := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [List.getElem_zipIdx, List.getElem_finRange]
  rw [he, List.flatMap_map]

private theorem poly_target :
    PolyRaw fun i : ExactCoverBy3SetsInstance => target (size i) (i.2.map entries) := by
  have ts : PolyRaw fun i : ExactCoverBy3SetsInstance => i.2.map entries :=
    PolyRaw.listMap (f := fun _ => entries) PolyRaw.snd (PolyRaw.snd.comp poly_entries)
  have ht : PolyRaw fun i : ExactCoverBy3SetsInstance => tests (size i) (i.2.map entries) := by
    have hb := PolyRaw.listFlatMapIdx (f := fun (i : ExactCoverBy3SetsInstance) (p : Triple × ℕ) =>
      block (base (size i) p.2) p.1) ts poly_block
    exact (poly_leaves.append hb).congr fun i => by simp only [blocks_eq, tests]
  have n := ts.comp PolyRaw.length
  have last := ((PolyRaw.const 6).natMul poly_size).natAdd ((PolyRaw.const 3).natMul n)
  have bound := ((PolyRaw.const 4).natMul poly_size).natAdd ((PolyRaw.const 2).natMul n)
  exact (last.natAdd (PolyRaw.const 1)).pair (ht.pair bound)

private theorem poly_convert : PolyRaw convert := by
  have zero {f : ExactCoverBy3SetsInstance → ℕ} (hf : PolyRaw f) :=
    (hf.pair (PolyRaw.const 0)).comp PolyRaw.natEq
  exact ((zero poly_faults).ite ((zero PolyRaw.fst).ite (PolyRaw.const (0, [[]], 1)) poly_target)
    (PolyRaw.const (0, [], 0))).congr fun i => by simp [convert]

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode x).elim (0, [], 0) convert)

private theorem reduce_correct (x : List Bool) :
    exactCoverBy3SetsDec x = minimumTestSetSizeTwoDec (reduce x) := by
  rw [exactCoverBy3SetsDec, minimumTestSetSizeTwoDec, reduce, bitDecode_bitEncode]
  cases bitDecode (α := ExactCoverBy3SetsInstance) x with
  | none => simp [WellFormed]
  | some i => exact decide_eq_decide.mpr (convert_iff i)

/-- **SAT reduces to MINIMUM TEST SET with tests of size at most 2.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SP6]; De Bontridder,
Halldórsson, Halldórsson, Hurkens, Lenstra, Ravi and Stougie (2003). -/
public theorem satDec_polyManyOneRed_minimumTestSetSizeTwo :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumTestSetSizeTwoDec := by
  have hc := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have h := poly_convert.decodeElim (polyCanonical_prod polyCanonical_nat hc)
    (polyDecodable_prod polyDecodable_nat hd) (0, [], 0)
  exact ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets.trans
    ⟨reduce, h.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumTestSetSizeTwo
