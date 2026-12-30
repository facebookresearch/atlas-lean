/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.DirectedConfiguration.Dynamics
public import MathlibExt.Probability.DirectedConfiguration.Matching
public import MathlibExt.Probability.DirectedConfiguration.Meeting.CoalescingWalks
public import MathlibExt.Probability.DirectedConfiguration.Scale
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.ToLin
import MathlibExt.Probability.FiniteMarkovChainConvergence
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The walk on a uniform stub matching

For prescribed degrees with out-degrees at least two and all degrees bounded, `exists_isMeanField`
states that the walks on the uniform stub matchings form a mean-field family on the time scale of
the prescribed degrees, with probability tending to one.
-/

@[expose] public section

namespace DirectedConfiguration

/-!
## Revealing a uniform matching edge by edge

For a finite set `H` of matched pairs, `condMean H G` is the mean of `G` over the bijections
extending `H`. Revealing the image of a new point `e` averages over the images which are not
yet used (`condMean_reveal`).
-/

section Exploration

open Finset

variable {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

-- The bijections containing the matched pairs `H`.
private def extensions (H : Finset (E × F)) : Finset (E ≃ F) :=
  univ.filter fun w => ∀ q ∈ H, w q.1 = q.2

private theorem mem_extensions {H : Finset (E × F)} {w : E ≃ F} :
    w ∈ extensions H ↔ ∀ q ∈ H, w q.1 = q.2 := by simp [extensions]

-- The mean over the bijections containing `H`.
private noncomputable def condMean (H : Finset (E × F)) (G : (E ≃ F) → ℝ) : ℝ :=
  (∑ w ∈ extensions H, G w) / (extensions H).card

-- The used images.
private def used (H : Finset (E × F)) : Finset F := H.image Prod.snd

private theorem extensions_insert_card_eq {H : Finset (E × F)} {e : E} {f f' : F} (hf : f ∉ used H)
    (hf' : f' ∉ used H) :
    (extensions (insert (e, f) H)).card = (extensions (insert (e, f') H)).card := by
  -- swapping the two images is a bijection between the two sets of extensions
  refine card_bij' (fun w _ => w.trans (Equiv.swap f f')) (fun w _ => w.trans (Equiv.swap f f'))
    ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_extensions] at hw ⊢
    intro q hq
    rcases mem_insert.1 hq with rfl | hq
    · have := hw (e, f) (mem_insert_self _ _)
      simp only at this
      simp [this]
    · have h1 := hw q (mem_insert_of_mem hq)
      have h2 : q.2 ≠ f := fun h => hf (mem_image.2 ⟨q, hq, h⟩)
      have h3 : q.2 ≠ f' := fun h => hf' (mem_image.2 ⟨q, hq, h⟩)
      rw [Equiv.trans_apply, h1, Equiv.swap_apply_of_ne_of_ne h2 h3]
  · intro w hw
    rw [mem_extensions] at hw ⊢
    intro q hq
    rcases mem_insert.1 hq with rfl | hq
    · have := hw (e, f') (mem_insert_self _ _)
      simp only at this
      simp [this]
    · have h1 := hw q (mem_insert_of_mem hq)
      have h2 : q.2 ≠ f := fun h => hf (mem_image.2 ⟨q, hq, h⟩)
      have h3 : q.2 ≠ f' := fun h => hf' (mem_image.2 ⟨q, hq, h⟩)
      rw [Equiv.trans_apply, h1, Equiv.swap_apply_of_ne_of_ne h2 h3]
  · intro w _; ext x; simp
  · intro w _; ext x; simp

-- The extensions of `H` split according to the image of a new point.
private theorem sum_extensions_eq {H : Finset (E × F)} {e : E} (he : e ∉ H.image Prod.fst)
    (G : (E ≃ F) → ℝ) :
    ∑ w ∈ extensions H, G w =
      ∑ f ∈ univ \ used H, ∑ w ∈ extensions (insert (e, f) H), G w := by
  rw [← sum_fiberwise_of_maps_to (s := extensions H) (t := univ \ used H) (g := fun w => w e)]
  · refine sum_congr rfl fun f _ => sum_congr ?_ fun _ _ => rfl
    ext w
    simp only [mem_filter, mem_extensions, mem_insert, forall_eq_or_imp]
    exact and_comm
  · intro w hw
    rw [mem_extensions] at hw
    refine mem_sdiff.2 ⟨mem_univ _, fun h => ?_⟩
    obtain ⟨q, hq, hq2⟩ := mem_image.1 h
    have h1 := hw q hq
    have h2 : q.1 = e := w.injective (h1.trans hq2)
    exact he (mem_image.2 ⟨q, hq, h2⟩)

-- **Deferred decisions**: the image of a new point is uniform over the unused images.
private theorem condMean_reveal {H : Finset (E × F)} {e : E} (he : e ∉ H.image Prod.fst)
    (hH : (extensions H).Nonempty) (G : (E ≃ F) → ℝ) :
    condMean H G =
      (∑ f ∈ univ \ used H, condMean (insert (e, f) H) G) / (univ \ used H).card := by
  obtain ⟨w₀, hw₀⟩ := hH
  have hmem : w₀ e ∈ univ \ used H := by
    refine mem_sdiff.2 ⟨mem_univ _, fun h => ?_⟩
    obtain ⟨q, hq, hq2⟩ := mem_image.1 h
    have h1 := mem_extensions.1 hw₀ q hq
    exact he (mem_image.2 ⟨q, hq, w₀.injective (h1.trans hq2)⟩)
  set c := (extensions (insert (e, w₀ e) H)).card
  have hc (f) (hf : f ∈ univ \ used H) : (extensions (insert (e, f) H)).card = c :=
    extensions_insert_card_eq (mem_sdiff.1 hf).2 (mem_sdiff.1 hmem).2
  have hcpos : 0 < c := card_pos.2 ⟨w₀, mem_extensions.2 fun q hq => by
    rcases mem_insert.1 hq with rfl | hq
    · rfl
    · exact mem_extensions.1 hw₀ q hq⟩
  have h1 := sum_extensions_eq he G
  have h2 := sum_extensions_eq he fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at h2
  have h3 : ((extensions H).card : ℝ) = (univ \ used H).card * c := by
    rw [h2, sum_congr rfl fun f hf => by rw [hc f hf], sum_const, nsmul_eq_mul]
  have h4 : ∑ f ∈ univ \ used H, condMean (insert (e, f) H) G =
      (∑ f ∈ univ \ used H, ∑ w ∈ extensions (insert (e, f) H), G w) / c := by
    rw [sum_div]
    exact sum_congr rfl fun f hf => by rw [condMean, hc f hf]
  rw [condMean, h1, h4, h3, div_div, mul_comm (c : ℝ)]

private theorem extensions_insert_nonempty {H : Finset (E × F)} {e : E} (he : e ∉ H.image Prod.fst)
    (hH : (extensions H).Nonempty) {f : F} (hf : f ∉ used H) :
    (extensions (insert (e, f) H)).Nonempty := by
  obtain ⟨w₀, hw₀⟩ := hH
  have hmem : w₀ e ∉ used H := fun h => by
    obtain ⟨q, hq, hq2⟩ := mem_image.1 h
    have h1 := mem_extensions.1 hw₀ q hq
    exact he (mem_image.2 ⟨q, hq, w₀.injective (h1.trans hq2)⟩)
  rw [← card_pos, extensions_insert_card_eq hf hmem]
  exact card_pos.2 ⟨w₀, mem_extensions.2 fun q hq => by
    rcases mem_insert.1 hq with rfl | hq
    · rfl
    · exact mem_extensions.1 hw₀ q hq⟩

private theorem condMean_nonneg (H : Finset (E × F)) {G : (E ≃ F) → ℝ} (hG : ∀ w, 0 ≤ G w) :
    0 ≤ condMean H G := div_nonneg (sum_nonneg fun w _ => hG w) (Nat.cast_nonneg _)

private theorem condMean_mono (H : Finset (E × F)) {G G' : (E ≃ F) → ℝ}
    (hG : ∀ w ∈ extensions H, G w ≤ G' w) : condMean H G ≤ condMean H G' :=
  div_le_div_of_nonneg_right (sum_le_sum hG) (Nat.cast_nonneg _)

private theorem condMean_congr (H : Finset (E × F)) {G G' : (E ≃ F) → ℝ}
    (hG : ∀ w ∈ extensions H, G w = G' w) : condMean H G = condMean H G' := by
  rw [condMean, condMean, sum_congr rfl hG]

private theorem condMean_const {H : Finset (E × F)} (hH : (extensions H).Nonempty) (c : ℝ) :
    condMean H (fun _ => c) = c := by
  rw [condMean, sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (card_pos.2 hH).ne')]

private theorem condMean_add (H : Finset (E × F)) (G G' : (E ≃ F) → ℝ) :
    condMean H (fun w => G w + G' w) = condMean H G + condMean H G' := by
  simp only [condMean, sum_add_distrib, add_div]

private theorem condMean_const_mul (H : Finset (E × F)) (c : ℝ) (G : (E ≃ F) → ℝ) :
    condMean H (fun w => c * G w) = c * condMean H G := by
  simp only [condMean, ← mul_sum, mul_div_assoc]

private theorem condMean_sum {ι : Type*} (s : Finset ι) (H : Finset (E × F)) (G : ι → (E ≃ F) → ℝ) :
    condMean H (fun w => ∑ i ∈ s, G i w) = ∑ i ∈ s, condMean H (G i) := by
  simp only [condMean, sum_comm (s := extensions H), sum_div]

private theorem card_unused {H : Finset (E × F)} (hH : (extensions H).Nonempty) :
    ((univ \ used H).card : ℝ) = Fintype.card F - H.card := by
  obtain ⟨w, hw⟩ := hH
  have h1 : (used H).card = H.card := by
    refine card_image_of_injOn fun q hq q' hq' h => ?_
    have e1 := mem_extensions.1 hw q hq
    have e2 := mem_extensions.1 hw q' hq'
    exact Prod.ext (w.injective (e1.trans (h.trans e2.symm))) h
  rw [card_sdiff_of_subset (subset_univ _), card_univ, h1, Nat.cast_sub]
  rw [← h1]; exact card_le_univ _

end Exploration

/-!
## Two walkers exploring a uniform matching

`pairMean w r φ u v` is the mean of `φ` at the positions after `r` simultaneous steps of two
independent walkers on the matching `w`. Its mean over the matchings extending an explored part
`H` is computed by revealing the edges used by the walkers. A *collision* is a newly revealed
edge which ends at a vertex already seen; it has probability `O(|H| / m)`.
-/

section TwoWalkers

open Finset

variable {n : ℕ} (d : Degrees n)

private abbrev OutStub := Σ x, Fin (d.outDeg x)
private abbrev InStub := Σ y, Fin (d.inDeg y)

-- The explored part of the graph.
private abbrev Explored := Finset (OutStub d × InStub d)

variable {d}

-- The mean over the out-stubs of `v`.
private noncomputable def stubMean (d : Degrees n) (v : Fin n) (g : Fin (d.outDeg v) → ℝ) : ℝ :=
  (∑ i, g i) / d.outDeg v

private theorem stubMean_const (v : Fin n) (c : ℝ) : stubMean d v (fun _ => c) = c := by
  have : (d.outDeg v : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (d.out_pos v).ne'
  simp [stubMean, this]

private theorem stubMean_mono (v : Fin n) {g g' : Fin (d.outDeg v) → ℝ} (h : ∀ i, g i ≤ g' i) :
    stubMean d v g ≤ stubMean d v g' :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

private theorem stubMean_nonneg (v : Fin n) {g : Fin (d.outDeg v) → ℝ} (h : ∀ i, 0 ≤ g i) :
    0 ≤ stubMean d v g := div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

private theorem stubMean_add (v : Fin n) (g g' : Fin (d.outDeg v) → ℝ) :
    stubMean d v (fun i => g i + g' i) = stubMean d v g + stubMean d v g' := by
  simp only [stubMean, sum_add_distrib, add_div]

private theorem abs_stubMean_sub_stubMean_le (v : Fin n) {a b c : Fin (d.outDeg v) → ℝ}
    (h : ∀ i, |a i - b i| ≤ c i) : |stubMean d v a - stubMean d v b| ≤ stubMean d v c := by
  rw [stubMean, stubMean, ← sub_div, ← sum_sub_distrib, abs_div,
    abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ d.outDeg v)]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i)) (Nat.cast_nonneg _)

private theorem abs_stubMean_sub_le (v : Fin n) {a : Fin (d.outDeg v) → ℝ} {b c : ℝ}
    (h : ∀ i, |a i - b| ≤ c) : |stubMean d v a - b| ≤ c := by
  have := abs_stubMean_sub_stubMean_le v (b := fun _ => b) (c := fun _ => c) h
  rwa [stubMean_const, stubMean_const] at this

private theorem condMean_stubMean (H : Explored d) (v : Fin n)
    (G : Fin (d.outDeg v) → d.Matching → ℝ) :
    condMean H (fun w => stubMean d v fun i => G i w) = stubMean d v fun i => condMean H (G i) := by
  have h1 : (fun w : d.Matching => stubMean d v fun i => G i w) =
      fun w => (d.outDeg v : ℝ)⁻¹ * ∑ i, G i w := by
    funext w; rw [stubMean, div_eq_inv_mul]
  rw [h1, condMean_const_mul, condMean_sum, stubMean, div_eq_inv_mul]

-- One step of the walk is the mean over the heads of the out-stubs.
private theorem sum_jump_mul (w : d.Matching) (v : Fin n) (g : Fin n → ℝ) :
    ∑ y, d.jump w v y * g y = stubMean d v fun i => g (w ⟨v, i⟩).1 := by
  simp only [Degrees.jump, Degrees.adjacency, stubMean, Nat.cast_sum, div_mul_eq_mul_div, sum_mul,
    ← sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp

-- Two independent walkers, each making `r` steps.
private noncomputable def pairMean (w : d.Matching) : ℕ → (Fin n → Fin n → ℝ) → Fin n → Fin n → ℝ
  | 0, φ, u, v => φ u v
  | r + 1, φ, u, v => stubMean d u fun i => stubMean d v fun j =>
      pairMean w r φ (w ⟨u, i⟩).1 (w ⟨v, j⟩).1

private theorem pairMean_nonneg (w : d.Matching) (r : ℕ) {φ : Fin n → Fin n → ℝ}
    (h : ∀ x y, 0 ≤ φ x y)
    (u v : Fin n) : 0 ≤ pairMean w r φ u v := by
  induction r generalizing u v with
  | zero => exact h u v
  | succ r ih => exact stubMean_nonneg _ fun i => stubMean_nonneg _ fun j => ih _ _

private theorem pairMean_mono (w : d.Matching) (r : ℕ) {φ φ' : Fin n → Fin n → ℝ}
    (h : ∀ x y, φ x y ≤ φ' x y) (u v : Fin n) : pairMean w r φ u v ≤ pairMean w r φ' u v := by
  induction r generalizing u v with
  | zero => exact h u v
  | succ r ih => exact stubMean_mono _ fun i => stubMean_mono _ fun j => ih _ _

private theorem pairMean_const (w : d.Matching) (r : ℕ) (c : ℝ) (u v : Fin n) :
    pairMean w r (fun _ _ => c) u v = c := by
  induction r generalizing u v with
  | zero => rfl
  | succ r ih => simp only [pairMean, ih, stubMean_const]

/-! ### Seen vertices and collisions -/

-- The vertices touched by the explored edges.
private def seen (H : Explored d) : Finset (Fin n) :=
  H.image (fun q => q.1.1) ∪ H.image fun q => q.2.1

private theorem card_seen_le (H : Explored d) : (seen H).card ≤ 2 * H.card :=
  (card_union_le _ _).trans (by
    have h1 : (H.image fun q => q.1.1).card ≤ H.card := card_image_le
    have h2 : (H.image fun q => q.2.1).card ≤ H.card := card_image_le
    omega)

-- The in-stubs of the vertices in a set.
private def stubsOf (A : Finset (Fin n)) : Finset (InStub d) := A.sigma fun _ => univ

private theorem mem_stubsOf {A : Finset (Fin n)} {f : InStub d} : f ∈ stubsOf A ↔ f.1 ∈ A := by
  simp [stubsOf]

private theorem card_stubsOf_le {C : ℕ} (hC : ∀ x, d.inDeg x ≤ C) (A : Finset (Fin n)) :
    (stubsOf (d := d) A).card ≤ C * A.card := by
  rw [stubsOf, card_sigma, mul_comm, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x _ => by simpa using hC x

-- The out-stub `e` has been explored.
private def IsTail (H : Explored d) (e : OutStub d) : Prop := e ∈ H.image Prod.fst

private theorem isTail_insert {H : Explored d} {e e' : OutStub d} {f : InStub d} :
    IsTail (insert (e, f) H) e' ↔ e' = e ∨ IsTail H e' := by
  simp [IsTail, image_insert]

-- An upper bound for the probability that a new edge ends in a set of size at most `2 h + 2`.
private noncomputable def collisionBound (d : Degrees n) (C h : ℕ) : ℝ :=
  C * (2 * h + 2) / ((∑ x, d.outDeg x : ℕ) - h)

private theorem card_inStub : Fintype.card (InStub d) = ∑ x, d.outDeg x := by
  rw [d.balance, Fintype.card_sigma]; simp

private theorem collisionBound_nonneg {C h : ℕ} (hh : h < ∑ x, d.outDeg x) :
    0 ≤ collisionBound d C h := by
  have : (h : ℝ) < (∑ x, d.outDeg x : ℕ) := by exact_mod_cast hh
  exact div_nonneg (by positivity) (by linarith)

private theorem extensions_empty_nonempty : (extensions (∅ : Explored d)).Nonempty :=
  ⟨Classical.arbitrary _, by simp [extensions]⟩

-- Revealing one edge with a bound `B` on the collision contributions.
private theorem condMean_reveal_le_of_bound {C h : ℕ} (hC : ∀ x, d.inDeg x ≤ C)
    (hh : h < ∑ x, d.outDeg x)
    {H : Explored d} (hH : (extensions H).Nonempty) (hcard : H.card ≤ h) {e : OutStub d}
    (he : ¬ IsTail H e) {A : Finset (Fin n)} (hA : A.card ≤ 2 * h + 2)
    {G : d.Matching → ℝ} {b B : ℝ} (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hGB : ∀ f, f ∉ used H → condMean (insert (e, f) H) G ≤ B)
    (hgood : ∀ f, f ∉ used H → f.1 ∉ A → condMean (insert (e, f) H) G ≤ b) :
    condMean H G ≤ b + B * collisionBound d C h := by
  have hm : (h : ℝ) < (∑ x, d.outDeg x : ℕ) := by exact_mod_cast hh
  have hcu := card_unused hH
  rw [card_inStub] at hcu
  have hHc : (H.card : ℝ) ≤ h := by exact_mod_cast hcard
  set N : ℝ := ((univ \ used H).card : ℝ)
  have hN : (∑ x, d.outDeg x : ℕ) - (h : ℝ) ≤ N := by rw [hcu]; linarith
  have hN0 : 0 < N := by linarith
  rw [condMean_reveal he hH, div_le_iff₀ hN0]
  have h1 : ∑ f ∈ univ \ used H, condMean (insert (e, f) H) G ≤
      ∑ f ∈ univ \ used H, (b + if f ∈ stubsOf A then B else 0) := by
    refine sum_le_sum fun f hf => ?_
    have hf' := (mem_sdiff.1 hf).2
    by_cases hfA : f.1 ∈ A
    · rw [ite_eq_left (mem_stubsOf.2 hfA)]; linarith [hGB f hf']
    · rw [ite_eq_right (fun h => hfA (mem_stubsOf.1 h)), add_zero]
      exact hgood f hf' hfA
  refine h1.trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul,
    add_mul, mul_comm b N]
  refine add_le_add le_rfl ?_
  have h2 : (((univ \ used H).filter fun f => f ∈ stubsOf A).card : ℝ) ≤ C * (2 * h + 2) := by
    have h3 : ((univ \ used H).filter fun f => f ∈ stubsOf A).card ≤ C * (2 * h + 2) :=
      (card_le_card (fun f hf => (mem_filter.1 hf).2)).trans
        ((card_stubsOf_le hC A).trans (Nat.mul_le_mul_left C hA))
    exact_mod_cast h3
  have h3 : collisionBound d C h * ((∑ x, d.outDeg x : ℕ) - (h : ℝ)) = C * (2 * h + 2) := by
    rw [collisionBound, div_mul_cancel₀]; linarith
  calc _ ≤ (C : ℝ) * (2 * h + 2) * B := mul_le_mul_of_nonneg_right h2 hB
    _ = B * (collisionBound d C h * ((∑ x, d.outDeg x : ℕ) - (h : ℝ))) := by rw [h3]; ring
    _ ≤ B * (collisionBound d C h * N) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hN (collisionBound_nonneg hh)) hB
    _ = _ := by ring

-- Revealing one edge: collisions cost at most their probability.
private theorem condMean_reveal_le {C h : ℕ} (hC : ∀ x, d.inDeg x ≤ C) (hh : h < ∑ x, d.outDeg x)
    {H : Explored d} (hH : (extensions H).Nonempty) (hcard : H.card ≤ h) {e : OutStub d}
    (he : ¬ IsTail H e) {A : Finset (Fin n)} (hA : A.card ≤ 2 * h + 2)
    {G : d.Matching → ℝ} (hG1 : ∀ w, G w ≤ 1) {b : ℝ} (hb : 0 ≤ b)
    (hgood : ∀ f, f ∉ used H → f.1 ∉ A → condMean (insert (e, f) H) G ≤ b) :
    condMean H G ≤ b + collisionBound d C h := by
  have h1 := condMean_reveal_le_of_bound hC hh hH hcard he hA hb zero_le_one
    (fun f hf => (condMean_mono _ fun w _ => hG1 w).trans
      (condMean_const (extensions_insert_nonempty he hH hf) 1).le) hgood
  rwa [one_mul] at h1

-- A property of the explored part and the two positions which keeps the walkers apart unless a
-- collision occurs. `I₂` describes the state in which only the first walker has moved.
private structure Separating (I₁ I₂ : Explored d → Fin n → Fin n → Prop) : Prop where
  ne : ∀ {H u v}, I₁ H u v → u ≠ v
  old₁ : ∀ {H u v}, I₁ H u v → ∀ i f, (⟨u, i⟩, f) ∈ H → I₂ H f.1 v
  new₁ : ∀ {H u v}, I₁ H u v → ∀ i f, ¬ IsTail H ⟨u, i⟩ → f.1 ∉ insert u (insert v (seen H)) →
    I₂ (insert (⟨u, i⟩, f) H) f.1 v
  old₂ : ∀ {H u v}, I₂ H u v → ∀ j f, (⟨v, j⟩, f) ∈ H → I₁ H u f.1
  new₂ : ∀ {H u v}, I₂ H u v → ∀ j f, ¬ IsTail H ⟨v, j⟩ → f.1 ∉ insert u (insert v (seen H)) →
    I₁ (insert (⟨v, j⟩, f) H) u f.1

-- Separated walkers coincide after `r` steps only through a collision.
private theorem Separating.condMean_pairMean_le {I₁ I₂ : Explored d → Fin n → Fin n → Prop}
    (hI : Separating I₁ I₂) {C h : ℕ} (hC : ∀ x, d.inDeg x ≤ C) (hh : h < ∑ x, d.outDeg x)
    {φ : d.Matching → Fin n → Fin n → ℝ} (hφ1 : ∀ w x y, φ w x y ≤ 1)
    (hφ : ∀ w x y, x ≠ y → φ w x y = 0) (r : ℕ) {H : Explored d}
    (hH : (extensions H).Nonempty) (hcard : H.card + 2 * r ≤ h) {u v : Fin n} (hs : I₁ H u v) :
    condMean H (fun w => pairMean w r (φ w) u v) ≤ 2 * r * collisionBound d C h := by
  set κ := collisionBound d C h
  have hκ : 0 ≤ κ := collisionBound_nonneg hh
  have hle1 (r : ℕ) (w : d.Matching) (x y : Fin n) : pairMean w r (φ w) x y ≤ 1 :=
    (pairMean_mono w r (hφ1 w) x y).trans (pairMean_const w r 1 x y).le
  induction r generalizing H u v with
  | zero =>
    simp only [pairMean, hφ _ _ _ (hI.ne hs), Nat.cast_zero, mul_zero, zero_mul]
    exact (condMean_const hH 0).le
  | succ r ih =>
    -- the second walker moves
    have step₂ {H : Explored d} (hH : (extensions H).Nonempty) (hcard : H.card + (2 * r + 1) ≤ h)
        {x v : Fin n} (hs : I₂ H x v) (j : Fin (d.outDeg v)) :
        condMean H (fun w => pairMean w r (φ w) x (w ⟨v, j⟩).1) ≤ 2 * r * κ + κ := by
      by_cases he : IsTail H ⟨v, j⟩
      · obtain ⟨⟨e, f⟩, hq, hqe⟩ := mem_image.1 he
        simp only at hqe
        subst hqe
        have h1 : condMean H (fun w => pairMean w r (φ w) x (w ⟨v, j⟩).1) =
            condMean H fun w => pairMean w r (φ w) x f.1 :=
          condMean_congr H fun w hw => by rw [mem_extensions.1 hw _ hq]
        rw [h1]
        exact (ih hH (by omega) (hI.old₂ hs j f hq)).trans (by linarith)
      · refine condMean_reveal_le hC hh hH (by omega) he
          (A := insert x (insert v (seen H))) ?_ (fun w => hle1 r w _ _) (by positivity) ?_
        · have h1 := card_seen_le H
          have h2 := card_insert_le x (insert v (seen H))
          have h3 := card_insert_le v (seen H)
          omega
        · intro f hf hfA
          have h1 : condMean (insert (⟨v, j⟩, f) H) (fun w => pairMean w r (φ w) x (w ⟨v, j⟩).1) =
              condMean (insert (⟨v, j⟩, f) H) fun w => pairMean w r (φ w) x f.1 :=
            condMean_congr _ fun w hw => by
              rw [mem_extensions.1 hw (⟨v, j⟩, f) (mem_insert_self _ _)]
          rw [h1]
          refine ih (extensions_insert_nonempty he hH hf) ?_ (hI.new₂ hs j f he hfA)
          have := card_insert_le (⟨v, j⟩, f) H
          omega
    have step₂' {H : Explored d} (hH : (extensions H).Nonempty) (hcard : H.card + (2 * r + 1) ≤ h)
        {x v : Fin n} (hs : I₂ H x v) :
        condMean H (fun w => stubMean d v fun j => pairMean w r (φ w) x (w ⟨v, j⟩).1) ≤
          2 * r * κ + κ := by
      rw [condMean_stubMean]
      exact (stubMean_mono v fun j => step₂ hH hcard hs j).trans (stubMean_const v _).le
    -- the first walker moves
    have step₁ (i : Fin (d.outDeg u)) :
        condMean H (fun w => stubMean d v fun j =>
          pairMean w r (φ w) (w ⟨u, i⟩).1 (w ⟨v, j⟩).1) ≤ 2 * r * κ + κ + κ := by
      by_cases he : IsTail H ⟨u, i⟩
      · obtain ⟨⟨e, f⟩, hq, hqe⟩ := mem_image.1 he
        simp only at hqe
        subst hqe
        have h1 : condMean H (fun w => stubMean d v fun j =>
            pairMean w r (φ w) (w ⟨u, i⟩).1 (w ⟨v, j⟩).1) =
            condMean H fun w => stubMean d v fun j => pairMean w r (φ w) f.1 (w ⟨v, j⟩).1 :=
          condMean_congr H fun w hw => by rw [mem_extensions.1 hw _ hq]
        rw [h1]
        exact (step₂' hH (by omega) (hI.old₁ hs i f hq)).trans (by linarith)
      · refine condMean_reveal_le hC hh hH (by omega) he
          (A := insert u (insert v (seen H))) ?_ (fun w => ?_) (by positivity) ?_
        · have h1 := card_seen_le H
          have h2 := card_insert_le u (insert v (seen H))
          have h3 := card_insert_le v (seen H)
          omega
        · exact (stubMean_mono v fun j => hle1 r w _ _).trans (stubMean_const v 1).le
        · intro f hf hfA
          have h1 : condMean (insert (⟨u, i⟩, f) H) (fun w => stubMean d v fun j =>
              pairMean w r (φ w) (w ⟨u, i⟩).1 (w ⟨v, j⟩).1) =
              condMean (insert (⟨u, i⟩, f) H) fun w => stubMean d v fun j =>
                pairMean w r (φ w) f.1 (w ⟨v, j⟩).1 :=
            condMean_congr _ fun w hw => by
              rw [mem_extensions.1 hw (⟨u, i⟩, f) (mem_insert_self _ _)]
          rw [h1]
          refine step₂' (extensions_insert_nonempty he hH hf) ?_ (hI.new₁ hs i f he hfA)
          have := card_insert_le (⟨u, i⟩, f) H
          omega
    simp only [pairMean]
    rw [condMean_stubMean]
    refine (stubMean_mono u step₁).trans ((stubMean_const u _).trans_le ?_)
    push_cast; linarith

end TwoWalkers

/-!
## The probability that two walkers on a uniform matching coincide

Up to errors of second order in the collision probability, two walkers started from distinct
unexplored vertices coincide after `r` steps because of one simultaneous arrival at a common
vertex, after which they follow the same out-stubs.
-/

section PairAsymptotics

open Finset

variable {n : ℕ} {d : Degrees n}

-- No out-stub of `x` has been explored.
private def IsTip (H : Explored d) (x : Fin n) : Prop := ∀ i, ¬ IsTail H ⟨x, i⟩

private theorem isTip_of_notMem_seen {H : Explored d} {x : Fin n} (h : x ∉ seen H) : IsTip H x := by
  intro i hi
  obtain ⟨q, hq, hqe⟩ := mem_image.1 hi
  exact h (mem_union_left _ (mem_image.2 ⟨q, hq, by rw [hqe]⟩))

private theorem IsTip.insert {H : Explored d} {x : Fin n} (h : IsTip H x) {e : OutStub d}
    (he : e.1 ≠ x)
    (f : InStub d) : IsTip (insert (e, f) H) x := by
  intro i hi
  rcases isTail_insert.1 hi with h1 | h1
  · exact he (by rw [← h1])
  · exact h i h1

-- A walker at an unexplored vertex only moves to new vertices, unless there is a collision.
private theorem separating_tip : Separating (d := d) (fun H u v => u ≠ v ∧ IsTip H v)
    (fun H _ v => IsTip H v) where
  ne h := h.1
  old₁ h _ _ _ := h.2
  new₁ h _ f _ _ := h.2.insert h.1 f
  old₂ h j f hf := absurd (mem_image.2 ⟨_, hf, rfl⟩) (h j)
  new₂ {H u v} h j f hj hf := by
    simp only [mem_insert, not_or] at hf
    exact ⟨Ne.symm hf.1, (isTip_of_notMem_seen hf.2.2).insert (Ne.symm hf.2.1) f⟩

private theorem pairMean_comm (w : d.Matching) (r : ℕ) {φ : Fin n → Fin n → ℝ}
    (hφ : ∀ x y, φ x y = φ y x) (u v : Fin n) : pairMean w r φ u v = pairMean w r φ v u := by
  induction r generalizing u v with
  | zero => exact hφ u v
  | succ r ih =>
    simp only [pairMean, stubMean, sum_div]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [ih]; ring

-- The terminal observable `g` at a common position.
private def diag (g : Fin n → ℝ) (x y : Fin n) : ℝ := if x = y then g x else 0

private theorem diag_comm (g : Fin n → ℝ) (x y : Fin n) : diag g x y = diag g y x := by
  unfold diag
  by_cases h : x = y
  · simp [h]
  · simp [h, Ne.symm h]

-- The mean of `s` over the vertex of a uniform in-stub.
private noncomputable def inMean (d : Degrees n) (s : Fin n → ℝ) : ℝ :=
  (∑ f : InStub d, s f.1) / (∑ x, d.outDeg x : ℕ)

-- The standing assumptions on sizes and on the terminal observable.
private structure PairSetup (d : Degrees n) (C h : ℕ) (g : d.Matching → Fin n → ℝ) (Γ : Fin n → ℝ)
    (η : ℝ) : Prop where
  inDeg_le : ∀ x, d.inDeg x ≤ C
  one_le : 1 ≤ C
  size : h < ∑ x, d.outDeg x
  nonneg : ∀ w x, 0 ≤ g w x
  le_one : ∀ w x, g w x ≤ 1
  limit_nonneg : ∀ x, 0 ≤ Γ x
  limit_le_one : ∀ x, Γ x ≤ 1
  err_nonneg : 0 ≤ η
  approx : ∀ (H : Explored d) (x : Fin n), (extensions H).Nonempty → H.card ≤ h → IsTip H x →
    |condMean H (fun w => g w x) - Γ x| ≤ η

variable {C h : ℕ} {g : d.Matching → Fin n → ℝ} {Γ : Fin n → ℝ} {η : ℝ}

private theorem PairSetup.edges_pos (hs : PairSetup d C h g Γ η) :
    (0 : ℝ) < (∑ x, d.outDeg x : ℕ) := by
  have := hs.size
  exact_mod_cast (Nat.zero_le h).trans_lt this

-- Averaging over the image of a new out-stub.
private theorem PairSetup.abs_condMean_sub_le (hs : PairSetup d C h g Γ η) {H : Explored d}
    (hH : (extensions H).Nonempty) (hcard : H.card ≤ h) {e : OutStub d} (he : ¬ IsTail H e)
    {A : Finset (Fin n)} (hA : A.card ≤ 2 * h + 2) {G : d.Matching → ℝ} {t : InStub d → ℝ}
    {B δ : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (ht0 : ∀ f, 0 ≤ t f) (htB : ∀ f, t f ≤ B)
    (hG0 : ∀ f, f ∉ used H → 0 ≤ condMean (insert (e, f) H) G)
    (hGB : ∀ f, f ∉ used H → condMean (insert (e, f) H) G ≤ B)
    (hgood : ∀ f, f ∉ used H → f.1 ∉ A → |condMean (insert (e, f) H) G - t f| ≤ δ) :
    |condMean H G - (∑ f, t f) / (∑ x, d.outDeg x : ℕ)| ≤ δ + 2 * B * collisionBound d C h := by
  have hm := hs.edges_pos
  have hsize : (h : ℝ) < (∑ x, d.outDeg x : ℕ) := by exact_mod_cast hs.size
  have hcu := card_unused hH
  rw [card_inStub] at hcu
  have hHc : (H.card : ℝ) ≤ h := by exact_mod_cast hcard
  set m : ℝ := ((∑ x, d.outDeg x : ℕ) : ℝ)
  set N : ℝ := ((univ \ used H).card : ℝ)
  set κ := collisionBound d C h
  have hκ : 0 ≤ κ := collisionBound_nonneg hs.size
  have hN : m - h ≤ N := by rw [hcu]; linarith
  have hN0 : 0 < N := by linarith
  have hκm : κ * (m - h) = C * (2 * h + 2) := by
    rw [show κ = C * (2 * h + 2) / (m - h) from rfl, div_mul_cancel₀]; linarith
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hs.one_le
  rw [condMean_reveal he hH]
  -- the unused in-stubs at collision vertices
  have h1 : |∑ f ∈ univ \ used H, condMean (insert (e, f) H) G - ∑ f ∈ univ \ used H, t f| ≤
      N * δ + B * (C * (2 * h + 2)) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ f ∈ univ \ used H, (δ + if f ∈ stubsOf A then B else 0) := by
          refine sum_le_sum fun f hf => ?_
          have hf' := (mem_sdiff.1 hf).2
          by_cases hfA : f.1 ∈ A
          · rw [ite_eq_left (mem_stubsOf.2 hfA)]
            have a1 := hG0 f hf'
            have a2 := hGB f hf'
            rw [abs_le]; constructor <;> linarith [ht0 f, htB f]
          · rw [ite_eq_right (fun h => hfA (mem_stubsOf.1 h)), add_zero]
            exact hgood f hf' hfA
      _ = N * δ + (((univ \ used H).filter fun f => f ∈ stubsOf A).card : ℝ) * B := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have h3 : ((univ \ used H).filter fun f => f ∈ stubsOf A).card ≤ C * (2 * h + 2) :=
            (card_le_card (fun f hf => (mem_filter.1 hf).2)).trans
              ((card_stubsOf_le hs.inDeg_le A).trans (Nat.mul_le_mul_left C hA))
          have h4 : (((univ \ used H).filter fun f => f ∈ stubsOf A).card : ℝ) ≤
              C * (2 * h + 2) := by exact_mod_cast h3
          have := mul_le_mul_of_nonneg_right h4 hB
          linarith
  -- the mean over unused and over all in-stubs
  have h2 : |(∑ f ∈ univ \ used H, t f) / N - (∑ f, t f) / m| ≤ B * (H.card / m) := by
    have e1 : ∑ f, t f = ∑ f ∈ univ \ used H, t f + ∑ f ∈ used H, t f :=
      (sum_sdiff (subset_univ _)).symm
    set a := ∑ f ∈ univ \ used H, t f
    set b := ∑ f ∈ used H, t f
    have ha0 : 0 ≤ a := sum_nonneg fun f _ => ht0 f
    have haB : a ≤ N * B := by
      have := sum_le_card_nsmul (univ \ used H) t B fun f _ => htB f
      rwa [nsmul_eq_mul] at this
    have hb0 : 0 ≤ b := sum_nonneg fun f _ => ht0 f
    have hbB : b ≤ H.card * B := by
      have h3 := sum_le_card_nsmul (used H) t B fun f _ => htB f
      rw [nsmul_eq_mul] at h3
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ hB)
      exact_mod_cast card_image_le
    have e2 : a / N - (a + b) / m = (a * (H.card : ℝ) - N * b) / (N * m) := by
      rw [div_sub_div _ _ hN0.ne' hm.ne']
      congr 1
      have : m = N + H.card := by rw [hcu]; ring
      rw [this]; ring
    have e3 : B * ((H.card : ℝ) / m) = N * (H.card * B) / (N * m) := by field_simp
    rw [e1, e2, e3, abs_div, abs_of_pos (mul_pos hN0 hm)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have q1 := mul_le_mul_of_nonneg_right haB (Nat.cast_nonneg H.card : (0 : ℝ) ≤ H.card)
    have q2 := mul_le_mul_of_nonneg_left hbB hN0.le
    have q3 := mul_nonneg ha0 (Nat.cast_nonneg H.card : (0 : ℝ) ≤ H.card)
    have q4 := mul_nonneg hN0.le hb0
    rw [abs_le]; constructor <;> linarith
  have h3 : (H.card : ℝ) / m ≤ κ := by
    rw [div_le_iff₀ hm]
    have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have : κ * (m - h) ≤ κ * m := mul_le_mul_of_nonneg_left (by linarith) hκ
    nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have h4 : B * (C * (2 * h + 2)) / N ≤ B * κ := by
    rw [div_le_iff₀ hN0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hB
    rw [← hκm]; exact mul_le_mul_of_nonneg_left hN hκ
  calc _ = |(∑ f ∈ univ \ used H, condMean (insert (e, f) H) G - ∑ f ∈ univ \ used H, t f) / N +
        ((∑ f ∈ univ \ used H, t f) / N - (∑ f, t f) / m)| := by congr 1; ring
    _ ≤ (N * δ + B * (C * (2 * h + 2))) / N + B * (H.card / m) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ h2)
        rw [abs_div, abs_of_pos hN0]
        exact div_le_div_of_nonneg_right h1 hN0.le
    _ = δ + B * (C * (2 * h + 2)) / N + B * (H.card / m) := by
        rw [add_div, mul_div_cancel_left₀ _ hN0.ne']
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left h3 hB
        linarith

private theorem condMean_le_of_reveal {H : Explored d} (hH : (extensions H).Nonempty)
    {e : OutStub d}
    (he : ¬ IsTail H e) {G : d.Matching → ℝ} {b : ℝ}
    (hG : ∀ f, f ∉ used H → condMean (insert (e, f) H) G ≤ b) : condMean H G ≤ b := by
  obtain ⟨w, hw⟩ := hH
  have hmem : w e ∈ univ \ used H := by
    refine mem_sdiff.2 ⟨mem_univ _, fun h => ?_⟩
    obtain ⟨q, hq, hq2⟩ := mem_image.1 h
    exact he (mem_image.2 ⟨q, hq, w.injective ((mem_extensions.1 hw q hq).trans hq2)⟩)
  have hN : (0 : ℝ) < (univ \ used H).card := by exact_mod_cast card_pos.2 ⟨_, hmem⟩
  rw [condMean_reveal he ⟨w, hw⟩, div_le_iff₀ hN]
  have := sum_le_card_nsmul (univ \ used H) (fun f => condMean (insert (e, f) H) G) b
    fun f hf => hG f (mem_sdiff.1 hf).2
  rw [nsmul_eq_mul] at this
  linarith

-- Two walkers together at an unexplored vertex, making `r` more steps.
private noncomputable def together (d : Degrees n) (Γ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0, x => Γ x
  | r + 1, x => inMean d (together d Γ r) / d.outDeg x

-- Two walkers at distinct unexplored vertices, making `r` more steps.
private noncomputable def coincide (d : Degrees n) (Γ : Fin n → ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => coincide d Γ r + (∑ f : InStub d, ((d.inDeg f.1 : ℝ) - 1) * together d Γ r f.1) /
      ((∑ x, d.outDeg x : ℕ) : ℝ) ^ 2

private theorem inMean_nonneg {s : Fin n → ℝ} (hs : ∀ x, 0 ≤ s x) : 0 ≤ inMean d s :=
  div_nonneg (sum_nonneg fun f _ => hs f.1) (Nat.cast_nonneg _)

private theorem inMean_le {s : Fin n → ℝ} {b : ℝ} (hs : ∀ x, s x ≤ b)
    (hm : (0 : ℝ) < (∑ x, d.outDeg x : ℕ)) : inMean d s ≤ b := by
  rw [inMean, div_le_iff₀ hm]
  have := sum_le_card_nsmul (univ : Finset (InStub d)) (fun f => s f.1) b fun f _ => hs f.1
  rw [nsmul_eq_mul, card_univ, card_inStub] at this
  linarith

private theorem PairSetup.together_bounds (hs : PairSetup d C h g Γ η) (r : ℕ) (x : Fin n) :
    0 ≤ together d Γ r x ∧ together d Γ r x ≤ 1 := by
  induction r generalizing x with
  | zero => exact ⟨hs.limit_nonneg x, hs.limit_le_one x⟩
  | succ r ih =>
    have h1 : (1 : ℝ) ≤ d.outDeg x := by exact_mod_cast d.out_pos x
    have h2 := inMean_nonneg (d := d) fun x => (ih x).1
    have h3 := inMean_le (d := d) (fun x => (ih x).2) hs.edges_pos
    exact ⟨div_nonneg h2 (by linarith), (div_le_one (by linarith)).2 (h3.trans h1)⟩

private theorem PairSetup.bounds (hs : PairSetup d C h g Γ η) :
    0 ≤ collisionBound d C h ∧ (h : ℝ) < (∑ x, d.outDeg x : ℕ) ∧
      (C : ℝ) / ((∑ x, d.outDeg x : ℕ) - h) * (2 * h + 2) = collisionBound d C h := by
  refine ⟨collisionBound_nonneg hs.size, by exact_mod_cast hs.size, ?_⟩
  rw [collisionBound]; ring

private theorem PairSetup.pair_nonneg (hs : PairSetup d C h g Γ η) (w : d.Matching) (r : ℕ)
    (u v : Fin n) : 0 ≤ pairMean w r (diag (g w)) u v :=
  pairMean_nonneg w r (fun x y => by unfold diag; split; exacts [hs.nonneg w x, le_rfl]) u v

private theorem PairSetup.pair_le_one (hs : PairSetup d C h g Γ η) (w : d.Matching) (r : ℕ)
    (u v : Fin n) : pairMean w r (diag (g w)) u v ≤ 1 :=
  (pairMean_mono w r (fun x y => by
    unfold diag; split; exacts [hs.le_one w x, zero_le_one]) u v).trans
      (pairMean_const w r 1 u v).le

-- Distinct positions of which one is unexplored.
private theorem PairSetup.condMean_pair_le (hs : PairSetup d C h g Γ η) (r : ℕ) {H : Explored d}
    (hH : (extensions H).Nonempty) (hcard : H.card + 2 * r ≤ h) {u v : Fin n} (huv : u ≠ v)
    (ht : IsTip H u ∨ IsTip H v) :
    condMean H (fun w => pairMean w r (diag (g w)) u v) ≤ 2 * r * collisionBound d C h := by
  have key {u v : Fin n} (huv : u ≠ v) (ht : IsTip H v) :
      condMean H (fun w => pairMean w r (diag (g w)) u v) ≤ 2 * r * collisionBound d C h :=
    separating_tip.condMean_pairMean_le hs.inDeg_le hs.size
      (φ := fun w => diag (g w))
      (fun w x y => by unfold diag; split; exacts [hs.le_one w x, zero_le_one])
      (fun w x y hxy => by simp [diag, hxy]) r hH hcard ⟨huv, ht⟩
  rcases ht with ht | ht
  · have e : (fun w : d.Matching => pairMean w r (diag (g w)) u v) =
        fun w => pairMean w r (diag (g w)) v u := by
      funext w; exact pairMean_comm w r (diag_comm _) u v
    rw [e]; exact key (Ne.symm huv) ht
  · exact key huv ht

-- The first walker has moved to `x`; the second one uses the unexplored out-stub `e`.
private theorem PairSetup.condMean_half_le (hs : PairSetup d C h g Γ η) (r : ℕ) {H : Explored d}
    (hH : (extensions H).Nonempty) (hcard : H.card + (2 * r + 1) ≤ h) (x : Fin n)
    {e : OutStub d} (he : ¬ IsTail H e) :
    condMean H (fun w => pairMean w r (diag (g w)) x (w e).1) ≤
      2 * r * collisionBound d C h + collisionBound d C h := by
  have hκ := hs.bounds.1
  refine condMean_reveal_le hs.inDeg_le hs.size hH (by omega) he
    (A := insert x (insert e.1 (seen H))) ?_ (fun w => hs.pair_le_one w r _ _) (by positivity) ?_
  · have h1 := card_seen_le H
    have h2 := card_insert_le x (insert e.1 (seen H))
    have h3 := card_insert_le e.1 (seen H)
    omega
  · intro f hf hfA
    simp only [mem_insert, not_or] at hfA
    have h1 : condMean (insert (e, f) H) (fun w => pairMean w r (diag (g w)) x (w e).1) =
        condMean (insert (e, f) H) fun w => pairMean w r (diag (g w)) x f.1 :=
      condMean_congr _ fun w hw => by rw [mem_extensions.1 hw (e, f) (mem_insert_self _ _)]
    rw [h1]
    refine hs.condMean_pair_le r (extensions_insert_nonempty he hH hf) ?_ (Ne.symm hfA.1)
      (Or.inr ((isTip_of_notMem_seen hfA.2.2).insert (Ne.symm hfA.2.1) f))
    have := card_insert_le (e, f) H
    omega

-- Two walkers at the same unexplored vertex.
private theorem PairSetup.abs_condMean_together_le (hs : PairSetup d C h g Γ η) (r : ℕ)
    {H : Explored d}
    (hH : (extensions H).Nonempty) (hcard : H.card + 2 * r ≤ h) {x : Fin n} (hx : IsTip H x) :
    |condMean H (fun w => pairMean w r (diag (g w)) x x) - together d Γ r x| ≤
      η + r * (2 * r + 3) * collisionBound d C h := by
  set κ := collisionBound d C h
  have hκ : 0 ≤ κ := hs.bounds.1
  induction r generalizing H x with
  | zero =>
    have e : (fun w : d.Matching => pairMean w 0 (diag (g w)) x x) = fun w => g w x := by
      funext w; simp [pairMean, diag]
    rw [e, Nat.cast_zero, zero_mul, zero_mul, add_zero]
    exact hs.approx H x hH (by omega) hx
  | succ r ih =>
    have hdeg : (0 : ℝ) < d.outDeg x := by exact_mod_cast d.out_pos x
    have hdeg1 : (1 : ℝ) ≤ d.outDeg x := by exact_mod_cast d.out_pos x
    set μ := inMean d (together d Γ r)
    set c₁ := η + r * (2 * r + 3) * κ + 2 * 1 * κ
    set c₂ := 2 * r * κ + κ
    have hη := hs.err_nonneg
    have hc₂ : 0 ≤ c₂ := by positivity
    let F (i j : Fin (d.outDeg x)) (w : d.Matching) : ℝ :=
      pairMean w r (diag (g w)) (w ⟨x, i⟩).1 (w ⟨x, j⟩).1
    have hF0 (i j) : 0 ≤ condMean H (F i j) :=
      condMean_nonneg _ fun w => hs.pair_nonneg w r _ _
    have hdiag (i) : |condMean H (F i i) - μ| ≤ c₁ := by
      refine hs.abs_condMean_sub_le hH (by omega) (hx i) (A := insert x (seen H)) ?_
        (G := F i i) (t := fun f => together d Γ r f.1) (by positivity) zero_le_one
        (fun f => (hs.together_bounds r _).1) (fun f => (hs.together_bounds r _).2)
        (fun f _ => condMean_nonneg _ fun w => hs.pair_nonneg w r _ _) (fun f hf => ?_)
        fun f hf hfA => ?_
      · have h1 := card_seen_le H
        have h2 := card_insert_le x (seen H)
        omega
      · exact (condMean_mono _ fun w _ => hs.pair_le_one w r _ _).trans
          (condMean_const (extensions_insert_nonempty (hx i) hH hf) 1).le
      · simp only [mem_insert, not_or] at hfA
        have h1 : condMean (insert (⟨x, i⟩, f) H) (F i i) =
            condMean (insert (⟨x, i⟩, f) H) fun w => pairMean w r (diag (g w)) f.1 f.1 :=
          condMean_congr _ fun w hw => by
            simp only [F]
            rw [mem_extensions.1 hw (⟨x, i⟩, f) (mem_insert_self _ _)]
        rw [h1]
        refine ih (extensions_insert_nonempty (hx i) hH hf) ?_
          ((isTip_of_notMem_seen hfA.2).insert (Ne.symm hfA.1) f)
        have := card_insert_le ((⟨x, i⟩ : OutStub d), f) H
        omega
    have hoff (i j) (hij : i ≠ j) : condMean H (F i j) ≤ c₂ := by
      refine condMean_le_of_reveal hH (hx i) fun f hf => ?_
      have h1 : condMean (insert (⟨x, i⟩, f) H) (F i j) =
          condMean (insert (⟨x, i⟩, f) H) fun w => pairMean w r (diag (g w)) f.1 (w ⟨x, j⟩).1 :=
        condMean_congr _ fun w hw => by
          simp only [F]
          rw [mem_extensions.1 hw (⟨x, i⟩, f) (mem_insert_self _ _)]
      rw [h1]
      refine hs.condMean_half_le r (extensions_insert_nonempty (hx i) hH hf) ?_ _ fun ht => ?_
      · have := card_insert_le ((⟨x, i⟩ : OutStub d), f) H
        omega
      · rcases isTail_insert.1 ht with h2 | h2
        · exact hij (by simpa using h2.symm)
        · exact hx j h2
    have hrow (i : Fin (d.outDeg x)) :
        |∑ j, condMean H (F i j) - μ| ≤ c₁ + d.outDeg x * c₂ := by
      rw [← add_sum_erase _ _ (mem_univ i)]
      have h1 : ∑ j ∈ univ.erase i, condMean H (F i j) ≤ d.outDeg x * c₂ := by
        have h2 := sum_le_card_nsmul (univ.erase i) (fun j => condMean H (F i j)) c₂
          fun j hj => hoff i j (ne_of_mem_erase hj).symm
        rw [nsmul_eq_mul] at h2
        refine h2.trans (mul_le_mul_of_nonneg_right ?_ hc₂)
        rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
        exact_mod_cast Nat.sub_le _ _
      have h3 : 0 ≤ ∑ j ∈ univ.erase i, condMean H (F i j) := sum_nonneg fun j _ => hF0 i j
      have h4 := abs_le.1 (hdiag i)
      have : 0 ≤ (d.outDeg x : ℝ) * c₂ := by positivity
      rw [abs_le]; constructor <;> linarith [h4.1, h4.2]
    have hmain : condMean H (fun w => pairMean w (r + 1) (diag (g w)) x x) =
        (∑ i, ∑ j, condMean H (F i j)) / ((d.outDeg x : ℝ) * d.outDeg x) := by
      have e1 (i) : condMean H (fun w => stubMean d x fun j => F i j w) =
          stubMean d x fun j => condMean H (F i j) := condMean_stubMean H x (F i)
      calc _ = stubMean d x fun i => condMean H fun w => stubMean d x fun j => F i j w :=
            condMean_stubMean H x fun i w => stubMean d x fun j => F i j w
        _ = stubMean d x fun i => stubMean d x fun j => condMean H (F i j) := by simp only [e1]
        _ = _ := by simp only [stubMean, ← sum_div]; rw [div_div]
    have htarget : together d Γ (r + 1) x =
        (∑ _i : Fin (d.outDeg x), μ) / ((d.outDeg x : ℝ) * d.outDeg x) := by
      rw [together, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      rfl
    rw [hmain, htarget, ← sub_div, ← sum_sub_distrib, abs_div,
      abs_of_pos (mul_pos hdeg hdeg), div_le_iff₀ (mul_pos hdeg hdeg)]
    have h5 : |∑ i, (∑ j, condMean H (F i j) - μ)| ≤ d.outDeg x * (c₁ + d.outDeg x * c₂) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have := sum_le_card_nsmul (univ : Finset (Fin (d.outDeg x)))
        (fun i => |∑ j, condMean H (F i j) - μ|) _ fun i _ => hrow i
      rwa [nsmul_eq_mul, card_univ, Fintype.card_fin] at this
    refine h5.trans ?_
    have hc₁ : 0 ≤ c₁ := by positivity
    have h6 : (d.outDeg x : ℝ) * (c₁ + d.outDeg x * c₂) ≤
        d.outDeg x * (d.outDeg x * (c₁ + c₂)) := by
      refine mul_le_mul_of_nonneg_left ?_ hdeg.le
      nlinarith [mul_nonneg (sub_nonneg.2 hdeg1) hc₁]
    refine h6.trans (le_of_eq_of_le (by ring : _ = (c₁ + c₂) * (d.outDeg x * d.outDeg x)) ?_)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [c₁, c₂]
    push_cast
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [hκ, hr0, mul_nonneg hr0 hκ]

private theorem PairSetup.coincide_succ_sub_le_of_together (hs : PairSetup d C h g Γ η) (r : ℕ)
    {c : ℝ}
    (hc : ∀ x, together d Γ r x ≤ c) :
    coincide d Γ (r + 1) - coincide d Γ r ≤ c * collisionBound d C h := by
  have hm := hs.edges_pos
  obtain ⟨hκ, hsize, hκ2⟩ := hs.bounds
  set m : ℝ := ((∑ x, d.outDeg x : ℕ) : ℝ)
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hc0 : 0 ≤ c ∨ IsEmpty (Fin n) := by
    by_cases he : Nonempty (Fin n)
    · exact Or.inl ((hs.together_bounds r he.some).1.trans (hc _))
    · exact Or.inr (not_nonempty_iff.1 he)
  rw [coincide, add_sub_cancel_left]
  rcases hc0 with hc0 | he
  · have h1 : ∑ f : InStub d, ((d.inDeg f.1 : ℝ) - 1) * together d Γ r f.1 ≤ m * (C * c) := by
      have := sum_le_card_nsmul (univ : Finset (InStub d))
        (fun f => ((d.inDeg f.1 : ℝ) - 1) * together d Γ r f.1) (C * c) fun f _ => by
          have e1 := (hs.together_bounds r f.1).1
          have e3 : (d.inDeg f.1 : ℝ) ≤ C := by exact_mod_cast hs.inDeg_le f.1
          exact mul_le_mul (by linarith) (hc f.1) e1 hC0
      rwa [nsmul_eq_mul, card_univ, card_inStub] at this
    calc _ ≤ m * (C * c) / m ^ 2 := div_le_div_of_nonneg_right h1 (sq_nonneg _)
      _ = c * (C / m) := by field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hc0
        calc C / m ≤ C / (m - h) := div_le_div_of_nonneg_left hC0 (by linarith) (by linarith)
          _ ≤ C / (m - h) * (2 * h + 2) := le_mul_of_one_le_right
              (div_nonneg hC0 (by linarith)) (by linarith)
          _ = _ := hκ2
  · have : m = 0 := by simp [m]
    exact absurd this hm.ne'

private theorem PairSetup.coincide_succ_sub (hs : PairSetup d C h g Γ η) (r : ℕ) :
    0 ≤ coincide d Γ (r + 1) - coincide d Γ r ∧
      coincide d Γ (r + 1) - coincide d Γ r ≤ collisionBound d C h := by
  constructor
  · rw [coincide, add_sub_cancel_left]
    exact div_nonneg (sum_nonneg fun f _ => mul_nonneg
      (sub_nonneg.2 (by exact_mod_cast (Nat.zero_le _).trans_lt f.2.2))
      (hs.together_bounds r _).1) (sq_nonneg _)
  · simpa using hs.coincide_succ_sub_le_of_together r fun x => (hs.together_bounds r x).2

private theorem PairSetup.coincide_bounds (hs : PairSetup d C h g Γ η) (r : ℕ) :
    0 ≤ coincide d Γ r ∧ coincide d Γ r ≤ r * collisionBound d C h := by
  induction r with
  | zero => simp [coincide]
  | succ r ih =>
    have := hs.coincide_succ_sub r
    push_cast
    constructor <;> linarith [this.1, this.2, ih.1, ih.2]

-- The second walker arrives at the vertex `x` just reached by the first one.
private theorem PairSetup.abs_condMean_arrive_le (hs : PairSetup d C h g Γ η) (r : ℕ)
    {H : Explored d}
    (hH : (extensions H).Nonempty) (hcard : H.card + (2 * r + 1) ≤ h) {x : Fin n}
    (hx : IsTip H x) {e : OutStub d} (he : ¬ IsTail H e) (hex : e.1 ≠ x) {f : InStub d}
    (hused : ∀ f' : InStub d, f'.1 = x → (f' ∈ used H ↔ f' = f)) (hfx : f.1 = x) :
    |condMean H (fun w => if (w e).1 = x then pairMean w r (diag (g w)) x (w e).1 else 0) -
      ((d.inDeg x : ℝ) - 1) * together d Γ r x / ((∑ x, d.outDeg x : ℕ) : ℝ)| ≤
      collisionBound d C h * (η + r * (2 * r + 3) * collisionBound d C h) +
        collisionBound d C h ^ 2 := by
  obtain ⟨hκ, hsize, hκ2⟩ := hs.bounds
  have hm := hs.edges_pos
  have hη := hs.err_nonneg
  set κ := collisionBound d C h
  set m : ℝ := ((∑ x, d.outDeg x : ℕ) : ℝ)
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hC1 : C / (m - h) ≤ κ := by
    rw [← hκ2]
    exact le_mul_of_one_le_right (div_nonneg hC0 (by linarith)) (by linarith)
  set eS := η + r * (2 * r + 3) * κ
  have heS : 0 ≤ eS := by positivity
  have hτ := hs.together_bounds r x
  set τ := together d Γ r x
  have hin : 1 ≤ d.inDeg x := by
    have := (Nat.zero_le _).trans_lt f.2.2
    rwa [hfx] at this
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (d.inDeg x : ℝ) - 1 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    have : (1 : ℝ) ≤ d.inDeg x := by exact_mod_cast hin
    linarith
  have hDC : D ≤ C := by
    have : (d.inDeg x : ℝ) ≤ C := by exact_mod_cast hs.inDeg_le x
    linarith
  rw [← hD]
  have hcu := card_unused hH
  rw [card_inStub] at hcu
  have hHh : (H.card : ℝ) ≤ h := by exact_mod_cast (by omega : H.card ≤ h)
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ((univ \ used H).card : ℝ) := ⟨_, rfl⟩
  rw [← hNdef] at hcu
  have hN : m - h ≤ N := by rw [hcu]; linarith
  have hN0 : 0 < N := by linarith
  let S : Finset (InStub d) := (univ \ used H).filter fun f' => f'.1 = x
  have hS : S = (stubsOf ({x} : Finset (Fin n))).erase f := by
    ext f'
    simp only [S, mem_filter, mem_sdiff, mem_univ, true_and, mem_erase, mem_stubsOf, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 ((hused f' h2).2 h), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 ((hused f' h2).1 h), h2⟩
  have hScard : (S.card : ℝ) = D := by
    have h1 : f ∈ stubsOf ({x} : Finset (Fin n)) := mem_stubsOf.2 (mem_singleton.2 hfx)
    have h2 : (stubsOf (d := d) ({x} : Finset (Fin n))).card = d.inDeg x := by
      rw [stubsOf, card_sigma]; simp
    rw [hS, card_erase_of_mem h1, h2, Nat.cast_sub hin, Nat.cast_one, hD]
  have hcard2 (f' : InStub d) : (insert (e, f') H).card ≤ H.card + 1 := card_insert_le _ _
  have e0 : condMean H (fun w => if (w e).1 = x then pairMean w r (diag (g w)) x (w e).1 else 0) =
      (∑ f' ∈ S, condMean (insert (e, f') H) fun w => pairMean w r (diag (g w)) x x) / N := by
    rw [condMean_reveal he hH, ← hNdef]
    congr 1
    rw [sum_filter]
    refine sum_congr rfl fun f' hf' => ?_
    have h1 : condMean (insert (e, f') H)
        (fun w => if (w e).1 = x then pairMean w r (diag (g w)) x (w e).1 else 0) =
        condMean (insert (e, f') H)
          fun w => if f'.1 = x then pairMean w r (diag (g w)) x f'.1 else 0 :=
      condMean_congr _ fun w hw => by rw [mem_extensions.1 hw (e, f') (mem_insert_self _ _)]
    rw [h1]
    by_cases hy : f'.1 = x
    · simp only [hy, ite_true]
    · simp only [hy, ite_false]
      exact condMean_const (extensions_insert_nonempty he hH (mem_sdiff.1 hf').2) 0
  set W := ∑ f' ∈ S, condMean (insert (e, f') H) fun w => pairMean w r (diag (g w)) x x
  have e1 : |W - D * τ| ≤ D * eS := by
    have e2 : D * τ = ∑ _f' ∈ S, τ := by rw [sum_const, nsmul_eq_mul, hScard]
    rw [e2, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have e3 := sum_le_card_nsmul S (fun f' => |condMean (insert (e, f') H)
      (fun w => pairMean w r (diag (g w)) x x) - τ|) eS fun f' hf' =>
        hs.abs_condMean_together_le r (extensions_insert_nonempty he hH
          (mem_sdiff.1 (mem_filter.1 hf').1).2)
          (Nat.le_trans (Nat.add_le_add_right (hcard2 f') _) (by omega)) (hx.insert hex f')
    rwa [nsmul_eq_mul, hScard] at e3
  have hCN : C / N ≤ κ := (div_le_div_of_nonneg_left hC0 (by linarith) hN).trans hC1
  have hHm : (H.card : ℝ) / m ≤ κ := by
    rw [div_le_iff₀ hm]
    have e4 : κ * (m - h) = C * (2 * h + 2) := by
      have : m - h ≠ 0 := by linarith
      rw [← hκ2]; field_simp
    have e5 : κ * (m - h) ≤ κ * m := mul_le_mul_of_nonneg_left (by linarith) hκ
    have e6 : (1 : ℝ) ≤ C := by exact_mod_cast hs.one_le
    nlinarith
  have e7 : W / N - D * τ / m = (W - D * τ) / N + D * τ / N * (H.card / m) := by
    have h1 : m = N + H.card := by rw [hcu]; ring
    have h2 : N + (H.card : ℝ) ≠ 0 := by rw [← h1]; exact hm.ne'
    rw [h1]; field_simp; ring
  rw [e0, e7]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
    refine e1.trans ?_
    have e8 : D ≤ κ * N := by
      have := (div_le_iff₀ hN0).1 hCN; linarith
    calc D * eS ≤ κ * N * eS := mul_le_mul_of_nonneg_right e8 heS
      _ = _ := by ring
  · have e9 : D * τ / N ≤ κ := by
      refine (div_le_div_of_nonneg_right ?_ hN0.le).trans hCN
      exact (mul_le_of_le_one_right hD0 hτ.2).trans hDC
    have e10 : 0 ≤ D * τ / N := div_nonneg (mul_nonneg hD0 hτ.1) hN0.le
    have e11 : 0 ≤ (H.card : ℝ) / m := by positivity
    rw [abs_of_nonneg (mul_nonneg e10 e11), sq]
    exact mul_le_mul e9 hHm e11 hκ

-- Two walkers leaving through two distinct unexplored out-stubs, given the bound for walkers at
-- distinct unexplored vertices.
private theorem PairSetup.abs_condMean_stubs_aux (hs : PairSetup d C h g Γ η) {R : ℕ} (r : ℕ)
    (hr : r + 1 ≤ R)
    (ih : ∀ {H : Explored d}, (extensions H).Nonempty → H.card + 2 * r ≤ h → ∀ {u v : Fin n},
      u ≠ v → IsTip H u → IsTip H v →
        |condMean H (fun w => pairMean w r (diag (g w)) u v) - coincide d Γ r| ≤
          r * (collisionBound d C h *
            (η + (2 * R ^ 2 + 11 * R + 8) * collisionBound d C h)))
    {H : Explored d} (hH : (extensions H).Nonempty) (hcard : H.card + 2 * (r + 1) ≤ h)
    {u v : Fin n} {i : Fin (d.outDeg u)} {j : Fin (d.outDeg v)}
    (hne : (⟨v, j⟩ : OutStub d) ≠ ⟨u, i⟩) (hu : ¬ IsTail H ⟨u, i⟩) (hv : ¬ IsTail H ⟨v, j⟩) :
    |condMean H (fun w => pairMean w r (diag (g w)) (w ⟨u, i⟩).1 (w ⟨v, j⟩).1) -
      coincide d Γ (r + 1)| ≤ ((r + 1 : ℕ) : ℝ) * (collisionBound d C h *
        (η + (2 * R ^ 2 + 11 * R + 8) * collisionBound d C h)) := by
  obtain ⟨hκ, hsize, hκ2⟩ := hs.bounds
  have hm := hs.edges_pos
  have hη := hs.err_nonneg
  set κ := collisionBound d C h
  set m : ℝ := ((∑ x, d.outDeg x : ℕ) : ℝ)
  set c := κ * (η + (2 * R ^ 2 + 11 * R + 8) * κ)
  have hc : 0 ≤ c := by positivity
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hC1 : C / (m - h) ≤ κ := by
    rw [← hκ2]
    exact le_mul_of_one_le_right (div_nonneg hC0 (by linarith)) (by linarith)
  have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hq := hs.coincide_bounds r
  set q := coincide d Γ r
  set eS := η + r * (2 * r + 3) * κ
  have heS : 0 ≤ eS := by positivity
  set εin := r * c + 4 * r * κ ^ 2 + κ * eS + κ ^ 2
  have hεin : 0 ≤ εin := by positivity
  set B := 2 * r * κ + κ
  have hB : 0 ≤ B := by positivity
  have hin (f : InStub d) : (1 : ℝ) ≤ d.inDeg f.1 := by
    exact_mod_cast (Nat.zero_le _).trans_lt f.2.2
  let t (f : InStub d) : ℝ := q + ((d.inDeg f.1 : ℝ) - 1) * together d Γ r f.1 / m
  have ht0 (f) : 0 ≤ t f := add_nonneg hq.1 (div_nonneg (mul_nonneg (sub_nonneg.2 (hin f))
    (hs.together_bounds r _).1) hm.le)
  have htB (f) : t f ≤ B := by
    have e1 := hs.together_bounds r f.1
    have e2 : (d.inDeg f.1 : ℝ) ≤ C := by exact_mod_cast hs.inDeg_le f.1
    have e3 := hin f
    have e4 : ((d.inDeg f.1 : ℝ) - 1) * together d Γ r f.1 / m ≤ κ := by
      calc _ ≤ C / m := div_le_div_of_nonneg_right
            (by nlinarith [mul_nonneg (sub_nonneg.2 e3) (sub_nonneg.2 e1.2)]) hm.le
        _ ≤ C / (m - h) := div_le_div_of_nonneg_left hC0 (by linarith) (by linarith)
        _ ≤ κ := hC1
    have e5 : 0 ≤ r * κ := by positivity
    simp only [t, B]; linarith [hq.2]
  have htsum : (∑ f, t f) / m = coincide d Γ (r + 1) := by
    rw [coincide, sum_add_distrib, sum_const, card_univ, card_inStub, nsmul_eq_mul, add_div,
      mul_div_cancel_left₀ _ hm.ne', ← sum_div, div_div, ← sq]
  -- the two chosen out-stubs
  have key : |condMean H (fun w => pairMean w r (diag (g w)) (w ⟨u, i⟩).1 (w ⟨v, j⟩).1) -
      coincide d Γ (r + 1)| ≤ εin + 2 * B * κ := by
    rw [← htsum]
    have hrew (f : InStub d) : condMean (insert (⟨u, i⟩, f) H)
        (fun w => pairMean w r (diag (g w)) (w ⟨u, i⟩).1 (w ⟨v, j⟩).1) =
        condMean (insert (⟨u, i⟩, f) H)
          fun w => pairMean w r (diag (g w)) f.1 (w ⟨v, j⟩).1 :=
      condMean_congr _ fun w hw => by
        rw [mem_extensions.1 hw (⟨u, i⟩, f) (mem_insert_self _ _)]
    have hcard' (f : InStub d) : (insert ((⟨u, i⟩ : OutStub d), f) H).card ≤ H.card + 1 :=
      card_insert_le _ _
    have htail (f : InStub d) : ¬ IsTail (insert ((⟨u, i⟩ : OutStub d), f) H) ⟨v, j⟩ := fun ht =>
      (isTail_insert.1 ht).elim hne hv
    refine hs.abs_condMean_sub_le hH (by omega) hu
      (A := insert u (insert v (seen H))) ?_ (t := t) hεin hB ht0 htB
      (fun f _ => condMean_nonneg _ fun w => hs.pair_nonneg w r _ _) (fun f hf => ?_)
      fun f hf hfA => ?_
    · have h1 := card_seen_le H
      have h2 := card_insert_le u (insert v (seen H))
      have h3 := card_insert_le v (seen H)
      omega
    · rw [hrew]
      exact hs.condMean_half_le r (extensions_insert_nonempty hu hH hf)
        (by have := hcard' f; omega) _ (htail f)
    · -- the first walker moves to a new vertex `x`
      simp only [mem_insert, not_or] at hfA
      rw [hrew]
      set x := f.1 with hx
      set H' : Explored d := insert (⟨u, i⟩, f) H with hH'
      have hH'n : (extensions H').Nonempty := extensions_insert_nonempty hu hH hf
      have hc' : H'.card ≤ H.card + 1 := hcard' f
      have hxt : IsTip H' x := (isTip_of_notMem_seen hfA.2.2).insert (Ne.symm hfA.1) f
      have hcu := card_unused hH'n
      rw [card_inStub] at hcu
      have hH'h : (H'.card : ℝ) ≤ h := by exact_mod_cast (by omega : H'.card ≤ h)
      set N : ℝ := ((univ \ used H').card : ℝ)
      have hN : m - h ≤ N := by rw [hcu]; linarith
      have hN0 : 0 < N := by linarith
      have hrew2 (f' : InStub d) (G : d.Matching → Fin n → ℝ) :
          condMean (insert (⟨v, j⟩, f') H') (fun w => G w (w ⟨v, j⟩).1) =
            condMean (insert (⟨v, j⟩, f') H') fun w => G w f'.1 :=
        condMean_congr _ fun w hw => by
          rw [mem_extensions.1 hw (⟨v, j⟩, f') (mem_insert_self _ _)]
      have hcard2 (f' : InStub d) : (insert ((⟨v, j⟩ : OutStub d), f') H').card ≤ H.card + 2 :=
        (card_insert_le _ _).trans (by omega)
      -- split according to whether the second walker also arrives at `x`
      let G₁ (w : d.Matching) (y : Fin n) : ℝ :=
        if y = x then pairMean w r (diag (g w)) x y else 0
      let G₂ (w : d.Matching) (y : Fin n) : ℝ :=
        if y = x then 0 else pairMean w r (diag (g w)) x y
      have hsplit : condMean H' (fun w => pairMean w r (diag (g w)) x (w ⟨v, j⟩).1) =
          condMean H' (fun w => G₁ w (w ⟨v, j⟩).1) +
            condMean H' fun w => G₂ w (w ⟨v, j⟩).1 := by
        rw [← condMean_add]
        refine condMean_congr _ fun w _ => ?_
        simp only [G₁, G₂]; split <;> simp
      have hsecond : |condMean H' (fun w => G₂ w (w ⟨v, j⟩).1) - q| ≤
          r * c + 2 * (2 * r * κ) * κ := by
        have e0 : q = (∑ _f : InStub d, q) / m := by
          rw [sum_const, card_univ, card_inStub, nsmul_eq_mul, mul_div_cancel_left₀ _ hm.ne']
        rw [e0]
        refine hs.abs_condMean_sub_le hH'n (by omega) (htail f)
          (A := insert x (insert v (seen H'))) ?_ (t := fun _ => q) (by positivity)
          (by positivity) (fun _ => hq.1) (fun _ => ?_) (fun f' _ => ?_) (fun f' hf' => ?_)
          fun f' hf' hfA' => ?_
        · have h1 := card_seen_le H'
          have h2 := card_insert_le x (insert v (seen H'))
          have h3 := card_insert_le v (seen H')
          omega
        · have : 0 ≤ r * κ := by positivity
          linarith [hq.2]
        · refine condMean_nonneg _ fun w => ?_
          simp only [G₂]; split; exacts [le_rfl, hs.pair_nonneg w r _ _]
        · rw [hrew2]
          simp only [G₂]
          by_cases hy : f'.1 = x
          · simp only [hy, ite_true]
            rw [condMean_const (extensions_insert_nonempty (htail f) hH'n hf')]
            positivity
          · simp only [hy, ite_false]
            exact hs.condMean_pair_le r (extensions_insert_nonempty (htail f) hH'n hf')
              (Nat.le_trans (Nat.add_le_add_right (hcard2 f') _) (by omega)) (Ne.symm hy)
              (Or.inl (hxt.insert (Ne.symm hfA.2.1) f'))
        · rw [hrew2]
          simp only [mem_insert, not_or] at hfA'
          simp only [G₂, hfA'.1, ite_false]
          exact ih (extensions_insert_nonempty (htail f) hH'n hf')
            (Nat.le_trans (Nat.add_le_add_right (hcard2 f') _) (by omega)) (Ne.symm hfA'.1)
            (hxt.insert (Ne.symm hfA.2.1) f')
            ((isTip_of_notMem_seen hfA'.2.2).insert (Ne.symm hfA'.2.1) f')
      have hfirst : |condMean H' (fun w => G₁ w (w ⟨v, j⟩).1) -
          ((d.inDeg x : ℝ) - 1) * together d Γ r x / m| ≤ κ * eS + κ ^ 2 := by
        have h1 := hs.abs_condMean_arrive_le r hH'n (by omega) hxt (htail f)
          (Ne.symm hfA.2.1) (f := f) (fun f' hf' => ?_) hx.symm
        · refine le_trans (le_of_eq ?_) h1
          congr 2
        · constructor
          · intro h
            obtain ⟨q', hq', hq2⟩ := mem_image.1 h
            rcases mem_insert.1 hq' with h3 | h3
            · rw [← hq2, h3]
            · exact absurd (mem_union_right _ (mem_image.2 ⟨q', h3, by rw [hq2, hf']⟩)) hfA.2.2
          · rintro rfl
            exact mem_image.2 ⟨_, mem_insert_self _ _, rfl⟩
      rw [hsplit]
      have e1 := abs_le.1 hfirst
      have e2 := abs_le.1 hsecond
      simp only [t, εin]
      rw [abs_le]; constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2]
  have hfin : εin + 2 * B * κ ≤ ((r + 1 : ℕ) : ℝ) * c := by
    have e1 : εin + 2 * B * κ = r * c + κ * (η + (r * (2 * r + 3) + 8 * r + 3) * κ) := by
      simp only [εin, B, eS]; ring
    rw [e1]
    push_cast
    have e2 : (r : ℝ) * (2 * r + 3) + 8 * r + 3 ≤ 2 * R ^ 2 + 11 * R + 8 := by nlinarith
    have e3 : κ * (η + (r * (2 * r + 3) + 8 * r + 3) * κ) ≤ c := by
      refine mul_le_mul_of_nonneg_left ?_ hκ
      have := mul_le_mul_of_nonneg_right e2 hκ
      linarith
    linarith
  exact key.trans hfin

-- Two walkers at distinct unexplored vertices.
private theorem PairSetup.abs_condMean_coincide_le (hs : PairSetup d C h g Γ η) {R : ℕ} (r : ℕ)
    (hr : r ≤ R) {H : Explored d} (hH : (extensions H).Nonempty) (hcard : H.card + 2 * r ≤ h)
    {u v : Fin n} (huv : u ≠ v) (hu : IsTip H u) (hv : IsTip H v) :
    |condMean H (fun w => pairMean w r (diag (g w)) u v) - coincide d Γ r| ≤
      r * (collisionBound d C h * (η + (2 * R ^ 2 + 11 * R + 8) * collisionBound d C h)) := by
  have hκ := hs.bounds.1
  set κ := collisionBound d C h
  set c := κ * (η + (2 * R ^ 2 + 11 * R + 8) * κ)
  induction r generalizing H u v with
  | zero =>
    have e : (fun w : d.Matching => pairMean w 0 (diag (g w)) u v) = fun _ => 0 := by
      funext w; simp [pairMean, diag, huv]
    rw [e, condMean_const hH]; simp [coincide]
  | succ r ih =>
    have key (i : Fin (d.outDeg u)) (j : Fin (d.outDeg v)) :
        |condMean H (fun w => pairMean w r (diag (g w)) (w ⟨u, i⟩).1 (w ⟨v, j⟩).1) -
          coincide d Γ (r + 1)| ≤ ((r + 1 : ℕ) : ℝ) * c :=
      hs.abs_condMean_stubs_aux r hr
        (fun hH hcard _ _ huv hu hv => ih (by omega) hH hcard huv hu hv) hH hcard
        (fun h => huv (congrArg Sigma.fst h).symm) (hu i) (hv j)
    have hmain : condMean H (fun w => pairMean w (r + 1) (diag (g w)) u v) =
        stubMean d u fun i => stubMean d v fun j =>
          condMean H fun w => pairMean w r (diag (g w)) (w ⟨u, i⟩).1 (w ⟨v, j⟩).1 := by
      have e1 (i) := condMean_stubMean H v fun j w =>
        pairMean w r (diag (g w)) (w ⟨u, i⟩).1 (w ⟨v, j⟩).1
      calc _ = stubMean d u fun i => condMean H fun w => stubMean d v fun j =>
              pairMean w r (diag (g w)) (w ⟨u, i⟩).1 (w ⟨v, j⟩).1 :=
            condMean_stubMean H u fun i w => stubMean d v fun j =>
              pairMean w r (diag (g w)) (w ⟨u, i⟩).1 (w ⟨v, j⟩).1
        _ = _ := by simp only [e1]
    rw [hmain]
    exact abs_stubMean_sub_le u fun i => abs_stubMean_sub_le v fun j => key i j

-- Two walkers leaving through two distinct unexplored out-stubs, possibly of the same vertex.
private theorem PairSetup.abs_condMean_stubs_le (hs : PairSetup d C h g Γ η) {R : ℕ} (r : ℕ)
    (hr : r + 1 ≤ R) {H : Explored d} (hH : (extensions H).Nonempty)
    (hcard : H.card + 2 * (r + 1) ≤ h) {e e' : OutStub d} (hne : e' ≠ e) (hu : ¬ IsTail H e)
    (hv : ¬ IsTail H e') :
    |condMean H (fun w => pairMean w r (diag (g w)) (w e).1 (w e').1) - coincide d Γ (r + 1)| ≤
      ((r + 1 : ℕ) : ℝ) * (collisionBound d C h *
        (η + (2 * R ^ 2 + 11 * R + 8) * collisionBound d C h)) :=
  hs.abs_condMean_stubs_aux r hr (fun hH hcard _ _ huv hu hv =>
    hs.abs_condMean_coincide_le r (by omega) hH hcard huv hu hv) hH hcard hne hu hv

end PairAsymptotics

/-!
## Two walkers with a common starting vertex

If every out-degree is at least two, walkers with a common start separate geometrically fast and
then coincide with nearly the same probability as walkers from distinct vertices.
-/

section SameStart

open Finset

variable {n : ℕ} {d : Degrees n} {C h : ℕ} {g : d.Matching → Fin n → ℝ} {Γ : Fin n → ℝ} {η : ℝ}

-- Every vertex has at most one explored out-stub.
private def IsPath (H : Explored d) : Prop :=
  ∀ e e', IsTail H e → IsTail H e' → e.1 = e'.1 → e = e'

private theorem isPath_empty : IsPath (∅ : Explored d) := by
  intro e e' h; simp [IsTail] at h

private theorem IsTip.not_isTail {H : Explored d} {x : Fin n} (h : IsTip H x) {e : OutStub d}
    (he : e.1 = x) : ¬ IsTail H e := by
  obtain ⟨y, i⟩ := e
  subst he
  exact h i

private theorem IsPath.insert {H : Explored d} (h : IsPath H) {e : OutStub d} (he : IsTip H e.1)
    (f : InStub d) : IsPath (insert (e, f) H) := by
  intro e₁ e₂ h₁ h₂ h12
  rcases isTail_insert.1 h₁ with q₁ | q₁ <;> rcases isTail_insert.1 h₂ with q₂ | q₂
  · exact q₁.trans q₂.symm
  · exact absurd q₂ (he.not_isTail (h12.symm.trans (congrArg Sigma.fst q₁)))
  · exact absurd q₁ (he.not_isTail (h12.trans (congrArg Sigma.fst q₂)))
  · exact h e₁ e₂ q₁ q₂ h12

-- One step of two walkers with a common position, split into equal and different choices.
private theorem condMean_same_step (hd : ∀ x, 2 ≤ d.outDeg x) (r : ℕ)
    (H : Explored d) (x : Fin n) {A B : ℝ}
    (hdiag : ∀ i, condMean H (fun w =>
      pairMean w r (diag (g w)) (w ⟨x, i⟩).1 (w ⟨x, i⟩).1) ≤ A)
    (hoff : ∀ i j, i ≠ j → condMean H (fun w =>
      pairMean w r (diag (g w)) (w ⟨x, i⟩).1 (w ⟨x, j⟩).1) ≤ B) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 / 2 ∧
      condMean H (fun w => pairMean w (r + 1) (diag (g w)) x x) ≤ q * A + (1 - q) * B := by
  have hdeg2 : (2 : ℝ) ≤ d.outDeg x := by exact_mod_cast hd x
  have hdeg : (0 : ℝ) < d.outDeg x := by linarith
  let F (i j : Fin (d.outDeg x)) (w : d.Matching) : ℝ :=
    pairMean w r (diag (g w)) (w ⟨x, i⟩).1 (w ⟨x, j⟩).1
  refine ⟨1 / d.outDeg x, by positivity, one_div_le_one_div_of_le (by norm_num) hdeg2, ?_⟩
  have e1 (i) : condMean H (fun w => stubMean d x fun j => F i j w) =
      stubMean d x fun j => condMean H (F i j) := condMean_stubMean H x (F i)
  have hmain : condMean H (fun w => pairMean w (r + 1) (diag (g w)) x x) =
      stubMean d x fun i => stubMean d x fun j => condMean H (F i j) := by
    calc _ = stubMean d x fun i => condMean H fun w => stubMean d x fun j => F i j w :=
          condMean_stubMean H x fun i w => stubMean d x fun j => F i j w
      _ = _ := by simp only [e1]
  have hrow (i) : stubMean d x (fun j => condMean H (F i j)) ≤
      1 / d.outDeg x * A + (1 - 1 / d.outDeg x) * B := by
    have h1 : ∑ j, condMean H (F i j) ≤ A + (d.outDeg x - 1) * B := by
      rw [← add_sum_erase _ _ (mem_univ i)]
      refine add_le_add (hdiag i) ?_
      have h2 := sum_le_card_nsmul (univ.erase i) (fun j => condMean H (F i j)) B
        fun j hj => hoff i j (ne_of_mem_erase hj).symm
      rw [nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        Nat.cast_pred (d.out_pos x)] at h2
      exact h2
    calc _ ≤ (A + (d.outDeg x - 1) * B) / d.outDeg x := div_le_div_of_nonneg_right h1 hdeg.le
      _ = _ := by field_simp
  rw [hmain]
  exact (stubMean_mono x hrow).trans (stubMean_const x _).le

private theorem PairSetup.together_le_pow (hs : PairSetup d C h g Γ η) (hd : ∀ x, 2 ≤ d.outDeg x)
    (r : ℕ) (x : Fin n) : together d Γ r x ≤ (1 / 2) ^ r := by
  induction r generalizing x with
  | zero => simpa [together] using hs.limit_le_one x
  | succ r ih =>
    have h1 := inMean_le (d := d) ih hs.edges_pos
    have hdeg2 : (2 : ℝ) ≤ d.outDeg x := by exact_mod_cast hd x
    rw [together, pow_succ, div_le_iff₀ (by linarith)]
    have : (0 : ℝ) ≤ (1 / 2) ^ r := by positivity
    nlinarith

-- Walkers at a common position on an explored path separate or coincide through a collision.
private theorem PairSetup.condMean_path_le (hs : PairSetup d C h g Γ η) (hd : ∀ x, 2 ≤ d.outDeg x)
    {R : ℕ} (r : ℕ) (hr : r ≤ R) {H : Explored d} (hH : (extensions H).Nonempty)
    (hcard : H.card + 2 * r ≤ h) (hp : IsPath H) (x : Fin n) :
    condMean H (fun w => pairMean w r (diag (g w)) x x) ≤
      (1 / 2) ^ r + 2 * (η + (2 * R ^ 2 + 5 * R + 2) * collisionBound d C h) := by
  have hκ := hs.bounds.1
  have hη := hs.err_nonneg
  set κ := collisionBound d C h
  set β := 2 * (η + (2 * R ^ 2 + 5 * R + 2) * κ)
  have hβ : 0 ≤ β := by positivity
  induction r generalizing H x with
  | zero =>
    refine (condMean_mono H fun w _ => hs.pair_le_one w 0 x x).trans
      ((condMean_const hH 1).trans_le ?_)
    simpa using hβ
  | succ r ih =>
    have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hpow : (0 : ℝ) ≤ (1 / 2) ^ r := by positivity
    have hcard' (e : OutStub d) (f : InStub d) : (insert (e, f) H).card ≤ H.card + 1 :=
      card_insert_le _ _
    have hdiag (i) : condMean H (fun w =>
        pairMean w r (diag (g w)) (w ⟨x, i⟩).1 (w ⟨x, i⟩).1) ≤ (1 / 2) ^ r + β := by
      by_cases he : IsTail H ⟨x, i⟩
      · obtain ⟨⟨e, f⟩, hq, hqe⟩ := mem_image.1 he
        simp only at hqe
        subst hqe
        have h1 : condMean H (fun w => pairMean w r (diag (g w)) (w ⟨x, i⟩).1 (w ⟨x, i⟩).1) =
            condMean H fun w => pairMean w r (diag (g w)) f.1 f.1 :=
          condMean_congr H fun w hw => by rw [mem_extensions.1 hw _ hq]
        rw [h1]
        exact ih (by omega) hH (by omega) hp f.1
      · refine (condMean_reveal_le hs.inDeg_le hs.size hH (by omega) he
          (A := insert x (seen H)) ?_ (fun w => hs.pair_le_one w r _ _)
          (b := (1 / 2) ^ r + (η + r * (2 * r + 3) * κ)) (by positivity)
          fun f hf hfA => ?_).trans ?_
        · have h1 := card_seen_le H
          have h2 := card_insert_le x (seen H)
          omega
        · simp only [mem_insert, not_or] at hfA
          have h1 : condMean (insert (⟨x, i⟩, f) H)
              (fun w => pairMean w r (diag (g w)) (w ⟨x, i⟩).1 (w ⟨x, i⟩).1) =
              condMean (insert (⟨x, i⟩, f) H) fun w => pairMean w r (diag (g w)) f.1 f.1 :=
            condMean_congr _ fun w hw => by
              rw [mem_extensions.1 hw (⟨x, i⟩, f) (mem_insert_self _ _)]
          rw [h1]
          have h2 := (abs_le.1 (hs.abs_condMean_together_le r
            (extensions_insert_nonempty he hH hf)
            (Nat.le_trans (Nat.add_le_add_right (hcard' _ f) _) (by omega))
            ((isTip_of_notMem_seen hfA.2).insert (Ne.symm hfA.1) f))).2
          linarith [hs.together_le_pow hd r f.1]
        · have : (r : ℝ) * (2 * r + 3) + 1 ≤ 2 * R ^ 2 + 5 * R + 2 := by nlinarith
          have := mul_le_mul_of_nonneg_right this hκ
          have : 0 ≤ (2 * (R : ℝ) ^ 2 + 5 * R + 2) * κ := by positivity
          simp only [β]; linarith
    have hoff (i j) (hij : i ≠ j) : condMean H (fun w =>
        pairMean w r (diag (g w)) (w ⟨x, i⟩).1 (w ⟨x, j⟩).1) ≤ 2 * r * κ + κ := by
      have key (i j) (hij : i ≠ j) (hj : ¬ IsTail H ⟨x, j⟩) : condMean H (fun w =>
          pairMean w r (diag (g w)) (w ⟨x, i⟩).1 (w ⟨x, j⟩).1) ≤ 2 * r * κ + κ := by
        by_cases he : IsTail H ⟨x, i⟩
        · obtain ⟨⟨e, f⟩, hq, hqe⟩ := mem_image.1 he
          simp only at hqe
          subst hqe
          have h1 : condMean H (fun w => pairMean w r (diag (g w)) (w ⟨x, i⟩).1 (w ⟨x, j⟩).1) =
              condMean H fun w => pairMean w r (diag (g w)) f.1 (w ⟨x, j⟩).1 :=
            condMean_congr H fun w hw => by rw [mem_extensions.1 hw _ hq]
          rw [h1]
          exact hs.condMean_half_le r hH (by omega) f.1 hj
        · refine condMean_le_of_reveal hH he fun f hf => ?_
          have h1 : condMean (insert (⟨x, i⟩, f) H)
              (fun w => pairMean w r (diag (g w)) (w ⟨x, i⟩).1 (w ⟨x, j⟩).1) =
              condMean (insert (⟨x, i⟩, f) H)
                fun w => pairMean w r (diag (g w)) f.1 (w ⟨x, j⟩).1 :=
            condMean_congr _ fun w hw => by
              rw [mem_extensions.1 hw (⟨x, i⟩, f) (mem_insert_self _ _)]
          rw [h1]
          refine hs.condMean_half_le r (extensions_insert_nonempty he hH hf)
            (Nat.le_trans (Nat.add_le_add_right (hcard' _ f) _) (by omega)) _ fun ht => ?_
          rcases isTail_insert.1 ht with h2 | h2
          · exact hij (by simpa using h2.symm)
          · exact hj h2
      by_cases hj : IsTail H ⟨x, j⟩
      · have hi : ¬ IsTail H ⟨x, i⟩ := fun hi => hij (by simpa using hp _ _ hi hj rfl)
        have e : (fun w : d.Matching => pairMean w r (diag (g w)) (w ⟨x, i⟩).1 (w ⟨x, j⟩).1) =
            fun w => pairMean w r (diag (g w)) (w ⟨x, j⟩).1 (w ⟨x, i⟩).1 := by
          funext w; exact pairMean_comm w r (diag_comm _) _ _
        rw [e]; exact key j i (Ne.symm hij) hi
      · exact key i j hij hj
    obtain ⟨q, hq0, hq1, hq⟩ := condMean_same_step hd r H x hdiag hoff
    refine hq.trans ?_
    have e1 : q * ((1 / 2) ^ r + β) ≤ 1 / 2 * ((1 / 2) ^ r + β) :=
      mul_le_mul_of_nonneg_right hq1 (by positivity)
    have e2 : (1 - q) * (2 * r * κ + κ) ≤ 2 * r * κ + κ :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    have e3 : 2 * r * κ + κ ≤ β / 2 := by
      have : 2 * (r : ℝ) + 1 ≤ 2 * R ^ 2 + 5 * R + 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right this hκ
      simp only [β]; linarith
    rw [pow_succ]; linarith

-- Walkers with a common start coincide with nearly the same probability as walkers with
-- distinct starts.
private theorem PairSetup.condMean_same_le (hs : PairSetup d C h g Γ η) (hd : ∀ x, 2 ≤ d.outDeg x)
    {R : ℕ} (r : ℕ) (hr : r ≤ R) {H : Explored d} (hH : (extensions H).Nonempty)
    (hcard : H.card + 2 * r ≤ h) (hp : IsPath H) {x : Fin n} (hx : IsTip H x) :
    condMean H (fun w => pairMean w r (diag (g w)) x x) ≤
      coincide d Γ r + (1 / 2) ^ r * (1 + r * collisionBound d C h) +
        (collisionBound d C h * (2 * (η + (2 * R ^ 2 + 5 * R + 2) * collisionBound d C h)) +
          2 * (R * (collisionBound d C h *
            (η + (2 * R ^ 2 + 11 * R + 8) * collisionBound d C h)))) := by
  have hκ := hs.bounds.1
  have hη := hs.err_nonneg
  set κ := collisionBound d C h
  set β := 2 * (η + (2 * R ^ 2 + 5 * R + 2) * κ)
  set ε₂ := R * (κ * (η + (2 * R ^ 2 + 11 * R + 8) * κ))
  have hβ : 0 ≤ β := by positivity
  have hε₂ : 0 ≤ ε₂ := by positivity
  induction r generalizing H x with
  | zero =>
    refine (condMean_mono H fun w _ => hs.pair_le_one w 0 x x).trans
      ((condMean_const hH 1).trans_le ?_)
    have : 0 ≤ κ * β + 2 * ε₂ := by positivity
    simp only [coincide, pow_zero, Nat.cast_zero, zero_mul, add_zero, mul_one, zero_add]
    linarith
  | succ r ih =>
    have hrR : ((r + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast hr
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hpow : (0 : ℝ) ≤ (1 / 2) ^ r := by positivity
    have hq := hs.coincide_bounds r
    have hq' := hs.coincide_succ_sub r
    set a := (1 / 2 : ℝ) ^ r * (1 + r * κ) + (κ * β + 2 * ε₂)
    have ha : 0 ≤ a := by positivity
    have hcard' (e : OutStub d) (f : InStub d) : (insert (e, f) H).card ≤ H.card + 1 :=
      card_insert_le _ _
    have hdiag (i) : condMean H (fun w =>
        pairMean w r (diag (g w)) (w ⟨x, i⟩).1 (w ⟨x, i⟩).1) ≤
          coincide d Γ r + a + ((1 / 2) ^ r + β) * κ := by
      have hrew (f : InStub d) : condMean (insert (⟨x, i⟩, f) H)
          (fun w => pairMean w r (diag (g w)) (w ⟨x, i⟩).1 (w ⟨x, i⟩).1) =
          condMean (insert (⟨x, i⟩, f) H) fun w => pairMean w r (diag (g w)) f.1 f.1 :=
        condMean_congr _ fun w hw => by
          rw [mem_extensions.1 hw (⟨x, i⟩, f) (mem_insert_self _ _)]
      refine condMean_reveal_le_of_bound hs.inDeg_le hs.size hH (by omega) (hx i)
        (A := insert x (seen H)) ?_ (add_nonneg hq.1 ha) (by positivity) (fun f hf => ?_)
        fun f hf hfA => ?_
      · have h1 := card_seen_le H
        have h2 := card_insert_le x (seen H)
        omega
      · rw [hrew]
        exact hs.condMean_path_le hd r (by omega) (extensions_insert_nonempty (hx i) hH hf)
          (Nat.le_trans (Nat.add_le_add_right (hcard' _ f) _) (by omega)) (hp.insert hx f) f.1
      · simp only [mem_insert, not_or] at hfA
        rw [hrew]
        have := ih (by omega) (extensions_insert_nonempty (hx i) hH hf)
          (Nat.le_trans (Nat.add_le_add_right (hcard' _ f) _) (by omega)) (hp.insert hx f)
          ((isTip_of_notMem_seen hfA.2).insert (Ne.symm hfA.1) f)
        simp only [a]; linarith
    have hoff (i j) (hij : i ≠ j) : condMean H (fun w =>
        pairMean w r (diag (g w)) (w ⟨x, i⟩).1 (w ⟨x, j⟩).1) ≤ coincide d Γ (r + 1) + ε₂ := by
      have h1 := (abs_le.1 (hs.abs_condMean_stubs_le r hr hH hcard
        (e := ⟨x, i⟩) (e' := ⟨x, j⟩) (fun h => hij (by simpa using h.symm)) (hx i) (hx j))).2
      have h2 : ((r + 1 : ℕ) : ℝ) * (κ * (η + (2 * R ^ 2 + 11 * R + 8) * κ)) ≤ ε₂ :=
        mul_le_mul_of_nonneg_right hrR (by positivity)
      linarith
    obtain ⟨q, hq0, hq1, hqle⟩ := condMean_same_step hd r H x hdiag hoff
    refine hqle.trans ?_
    have e1 : q * (coincide d Γ r + a + ((1 / 2) ^ r + β) * κ) + (1 - q) *
        (coincide d Γ (r + 1) + ε₂) ≤ coincide d Γ (r + 1) +
          1 / 2 * (a + ((1 / 2) ^ r + β) * κ) + ε₂ := by
      have f1 : q * coincide d Γ r ≤ q * coincide d Γ (r + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [hq'.1]) hq0
      have f2 : q * (a + ((1 / 2) ^ r + β) * κ) ≤ 1 / 2 * (a + ((1 / 2) ^ r + β) * κ) :=
        mul_le_mul_of_nonneg_right hq1 (by positivity)
      have f3 : 0 ≤ q * ε₂ := mul_nonneg hq0 hε₂
      nlinarith
    refine e1.trans ?_
    simp only [a]
    rw [pow_succ]; push_cast
    nlinarith

end SameStart

/-!
## Two walkers making different numbers of steps

The first walker makes `s` additional steps before both walkers make `r` common steps.
-/

section Delayed

open Finset

variable {n : ℕ} {d : Degrees n} {C h : ℕ} {g : d.Matching → Fin n → ℝ} {Γ : Fin n → ℝ} {η : ℝ}

-- One walker making `r` steps.
private noncomputable def walkMean (w : d.Matching) : ℕ → (Fin n → ℝ) → Fin n → ℝ
  | 0, f, u => f u
  | r + 1, f, u => stubMean d u fun i => walkMean w r f (w ⟨u, i⟩).1

private theorem walkMean_nonneg (w : d.Matching) (r : ℕ) {f : Fin n → ℝ} (h : ∀ x, 0 ≤ f x)
    (u : Fin n) :
    0 ≤ walkMean w r f u := by
  induction r generalizing u with
  | zero => exact h u
  | succ r ih => exact stubMean_nonneg _ fun i => ih _

private theorem walkMean_mono (w : d.Matching) (r : ℕ) {f f' : Fin n → ℝ} (h : ∀ x, f x ≤ f' x)
    (u : Fin n) : walkMean w r f u ≤ walkMean w r f' u := by
  induction r generalizing u with
  | zero => exact h u
  | succ r ih => exact stubMean_mono _ fun i => ih _

private theorem walkMean_const (w : d.Matching) (r : ℕ) (c : ℝ) (u : Fin n) :
    walkMean w r (fun _ => c) u = c := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih => simp only [walkMean, ih, stubMean_const]

private theorem PairSetup.delayed_nonneg (hs : PairSetup d C h g Γ η) (w : d.Matching) (s r : ℕ)
    (u v : Fin n) : 0 ≤ walkMean w s (fun x => pairMean w r (diag (g w)) x v) u :=
  walkMean_nonneg w s (fun x => hs.pair_nonneg w r x v) u

private theorem PairSetup.delayed_le_one (hs : PairSetup d C h g Γ η) (w : d.Matching) (s r : ℕ)
    (u v : Fin n) : walkMean w s (fun x => pairMean w r (diag (g w)) x v) u ≤ 1 :=
  (walkMean_mono w s (fun x => hs.pair_le_one w r x v) u).trans (walkMean_const w s 1 u).le

private theorem condMean_walkMean_succ (H : Explored d) (s : ℕ) (f : d.Matching → Fin n → ℝ)
    (u : Fin n) : condMean H (fun w => walkMean w (s + 1) (f w) u) =
      stubMean d u fun i => condMean H fun w => walkMean w s (f w) (w ⟨u, i⟩).1 :=
  condMean_stubMean H u fun i w => walkMean w s (f w) (w ⟨u, i⟩).1

-- From any position the delayed walker rarely coincides with a walker at an unexplored vertex.
private theorem PairSetup.condMean_delayed_le (hs : PairSetup d C h g Γ η)
    (hd : ∀ x, 2 ≤ d.outDeg x)
    (s r : ℕ) {H : Explored d} (hH : (extensions H).Nonempty) (hcard : H.card + (s + 2 * r) ≤ h)
    {u v : Fin n} (ht : IsTip H u ∨ IsTip H v) :
    condMean H (fun w => walkMean w s (fun x => pairMean w r (diag (g w)) x v) u) ≤
      (1 / 2) ^ r + η + (r * (2 * r + 5) + s) * collisionBound d C h := by
  have hκ := hs.bounds.1
  have hη := hs.err_nonneg
  set κ := collisionBound d C h
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hpow : (0 : ℝ) ≤ (1 / 2) ^ r := by positivity
  induction s generalizing H u with
  | zero =>
    simp only [walkMean, Nat.cast_zero, add_zero]
    by_cases huv : u = v
    · subst huv
      have h1 := (abs_le.1 (hs.abs_condMean_together_le r hH (by omega) (or_self_iff.1 ht))).2
      have h2 := hs.together_le_pow hd r u
      have : 0 ≤ r * κ := by positivity
      nlinarith
    · have h1 := hs.condMean_pair_le r hH (by omega) huv ht
      have : 0 ≤ r * κ := by positivity
      have : 0 ≤ r * (2 * r + 3) * κ := by positivity
      nlinarith
  | succ s ih =>
    rw [condMean_walkMean_succ]
    refine (stubMean_mono u fun i => ?_).trans (stubMean_const u _).le
    set b := (1 / 2 : ℝ) ^ r + η + (r * (2 * r + 5) + s) * κ
    have hb : 0 ≤ b := by positivity
    have hgoal : (1 / 2 : ℝ) ^ r + η + (r * (2 * r + 5) + ((s + 1 : ℕ) : ℝ)) * κ = b + κ := by
      push_cast; ring
    rw [hgoal]
    by_cases he : IsTail H ⟨u, i⟩
    · -- an explored edge: then `v` is unexplored
      have hv : IsTip H v := ht.resolve_left fun h => h i he
      obtain ⟨⟨e, f⟩, hq, hqe⟩ := mem_image.1 he
      simp only at hqe
      subst hqe
      have h1 : condMean H (fun w => walkMean w s
          (fun x => pairMean w r (diag (g w)) x v) (w ⟨u, i⟩).1) =
          condMean H fun w => walkMean w s (fun x => pairMean w r (diag (g w)) x v) f.1 :=
        condMean_congr H fun w hw => by rw [mem_extensions.1 hw _ hq]
      rw [h1]
      exact (ih hH (by omega) (Or.inr hv)).trans (by linarith)
    · refine condMean_reveal_le hs.inDeg_le hs.size hH (by omega) he
        (A := insert u (seen H)) ?_ (fun w => hs.delayed_le_one w s r _ _) hb
        fun f hf hfA => ?_
      · have h1 := card_seen_le H
        have h2 := card_insert_le u (seen H)
        omega
      · simp only [mem_insert, not_or] at hfA
        have h1 : condMean (insert (⟨u, i⟩, f) H) (fun w => walkMean w s
            (fun x => pairMean w r (diag (g w)) x v) (w ⟨u, i⟩).1) =
            condMean (insert (⟨u, i⟩, f) H)
              fun w => walkMean w s (fun x => pairMean w r (diag (g w)) x v) f.1 :=
          condMean_congr _ fun w hw => by
            rw [mem_extensions.1 hw (⟨u, i⟩, f) (mem_insert_self _ _)]
        rw [h1]
        refine ih (extensions_insert_nonempty he hH hf) ?_
          (Or.inl ((isTip_of_notMem_seen hfA.2).insert (Ne.symm hfA.1) f))
        have := card_insert_le ((⟨u, i⟩ : OutStub d), f) H
        omega

-- The delayed walker from an unexplored vertex.
private theorem PairSetup.abs_condMean_delayed_le (hs : PairSetup d C h g Γ η)
    (hd : ∀ x, 2 ≤ d.outDeg x) {R S : ℕ} (s r : ℕ) (hr : r ≤ R) (hsS : s ≤ S) {H : Explored d}
    (hH : (extensions H).Nonempty) (hcard : H.card + (s + 2 * r) ≤ h) {u v : Fin n}
    (huv : u ≠ v) (hu : IsTip H u) (hv : IsTip H v) :
    |condMean H (fun w => walkMean w s (fun x => pairMean w r (diag (g w)) x v) u) -
      coincide d Γ r| ≤
      r * (collisionBound d C h * (η + (2 * R ^ 2 + 11 * R + 8) * collisionBound d C h)) +
        s * (2 * ((1 / 2) ^ r + η + (r * (2 * r + 5) + S) * collisionBound d C h) *
          collisionBound d C h) := by
  have hκ := hs.bounds.1
  have hη := hs.err_nonneg
  set κ := collisionBound d C h
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hpow : (0 : ℝ) ≤ (1 / 2) ^ r := by positivity
  set c := κ * (η + (2 * R ^ 2 + 11 * R + 8) * κ)
  have hc : 0 ≤ c := by positivity
  set B := (1 / 2 : ℝ) ^ r + η + (r * (2 * r + 5) + S) * κ
  have hB : 0 ≤ B := by positivity
  have hq := hs.coincide_bounds r
  have hqB : coincide d Γ r ≤ B := by
    have h1 : (r : ℝ) * κ ≤ (r * (2 * r + 5) + S) * κ := by
      refine mul_le_mul_of_nonneg_right ?_ hκ
      have : (0 : ℝ) ≤ S := Nat.cast_nonneg S
      nlinarith
    simp only [B]; linarith [hq.2]
  induction s generalizing H u with
  | zero =>
    simp only [walkMean, Nat.cast_zero, zero_mul, add_zero]
    exact hs.abs_condMean_coincide_le r hr hH (by omega) huv hu hv
  | succ s ih =>
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    rw [condMean_walkMean_succ]
    have key (i) : |condMean H (fun w => walkMean w s
        (fun x => pairMean w r (diag (g w)) x v) (w ⟨u, i⟩).1) - coincide d Γ r| ≤
        r * c + ((s + 1 : ℕ) : ℝ) * (2 * B * κ) := by
      have hrew (f : InStub d) : condMean (insert (⟨u, i⟩, f) H) (fun w => walkMean w s
          (fun x => pairMean w r (diag (g w)) x v) (w ⟨u, i⟩).1) =
          condMean (insert (⟨u, i⟩, f) H)
            fun w => walkMean w s (fun x => pairMean w r (diag (g w)) x v) f.1 :=
        condMean_congr _ fun w hw => by
          rw [mem_extensions.1 hw (⟨u, i⟩, f) (mem_insert_self _ _)]
      have hcard' (f : InStub d) : (insert ((⟨u, i⟩ : OutStub d), f) H).card ≤ H.card + 1 :=
        card_insert_le _ _
      have e0 : coincide d Γ r =
          (∑ _f : InStub d, coincide d Γ r) / ((∑ x, d.outDeg x : ℕ) : ℝ) := by
        rw [sum_const, card_univ, card_inStub, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hs.edges_pos.ne']
      rw [e0]
      have h1 := hs.abs_condMean_sub_le hH (by omega) (hu i)
        (A := insert u (insert v (seen H))) (by
          have h1 := card_seen_le H
          have h2 := card_insert_le u (insert v (seen H))
          have h3 := card_insert_le v (seen H)
          omega)
        (G := fun w => walkMean w s (fun x => pairMean w r (diag (g w)) x v) (w ⟨u, i⟩).1)
        (t := fun _ => coincide d Γ r) (δ := r * c + s * (2 * B * κ)) (by positivity) hB
        (fun _ => hq.1) (fun _ => hqB)
        (fun f _ => condMean_nonneg _ fun w => hs.delayed_nonneg w s r _ _) (fun f hf => ?_)
        (fun f hf hfA => ?_)
      · refine h1.trans (le_of_eq ?_)
        push_cast; ring
      · rw [hrew]
        refine (hs.condMean_delayed_le hd s r (extensions_insert_nonempty (hu i) hH hf)
          (by have := hcard' f; omega) (Or.inr (hv.insert huv f))).trans ?_
        have : (r * (2 * r + 5) + s : ℝ) * κ ≤ (r * (2 * r + 5) + S) * κ := by
          refine mul_le_mul_of_nonneg_right ?_ hκ
          have : (s : ℝ) ≤ S := by exact_mod_cast (by omega : s ≤ S)
          linarith
        simp only [B]; linarith
      · rw [hrew]
        simp only [mem_insert, not_or] at hfA
        exact ih (by omega) (extensions_insert_nonempty (hu i) hH hf)
          (by have := hcard' f; omega) hfA.2.1
          ((isTip_of_notMem_seen hfA.2.2).insert (Ne.symm hfA.1) f) (hv.insert huv f)
    exact abs_stubMean_sub_le u key

end Delayed

/-!
## Pursuit of one walker by another along an explored path

At each jump one of two walkers, chosen with probability one half, makes a step. As long as no
collision occurs, they meet only if the walker behind follows the path of the other one. The
probability of meeting from a gap `k` is then expressed through the powers of
`(1 - √(1 - ρ)) / ρ`.
-/

section Pursuit

open Finset

variable {n : ℕ} {d : Degrees n} {C h : ℕ}

-- The probability that the walkers at `x` and `y` meet within `L` jumps.
private noncomputable def met (w : d.Matching) : ℕ → Fin n → Fin n → ℝ
  | 0, x, y => if x = y then 1 else 0
  | L + 1, x, y => if x = y then 1 else
      1 / 2 * stubMean d x (fun i => met w L (w ⟨x, i⟩).1 y) +
        1 / 2 * stubMean d y (fun j => met w L x (w ⟨y, j⟩).1)

private theorem met_self (w : d.Matching) (L : ℕ) (x : Fin n) : met w L x x = 1 := by
  cases L <;> simp [met]

private theorem met_nonneg (w : d.Matching) (L : ℕ) (x y : Fin n) : 0 ≤ met w L x y := by
  induction L generalizing x y with
  | zero => simp only [met]; split <;> norm_num
  | succ L ih =>
    simp only [met]
    split
    · exact zero_le_one
    · have h1 := stubMean_nonneg (d := d) x fun i => ih (w ⟨x, i⟩).1 y
      have h2 := stubMean_nonneg (d := d) y fun j => ih x (w ⟨y, j⟩).1
      linarith

private theorem met_le_one (w : d.Matching) (L : ℕ) (x y : Fin n) : met w L x y ≤ 1 := by
  induction L generalizing x y with
  | zero => simp only [met]; split <;> norm_num
  | succ L ih =>
    simp only [met]
    split
    · exact le_rfl
    · have h1 := (stubMean_mono (d := d) x fun i => ih (w ⟨x, i⟩).1 y).trans (stubMean_const x 1).le
      have h2 := (stubMean_mono (d := d) y fun j => ih x (w ⟨y, j⟩).1).trans (stubMean_const y 1).le
      linarith

private theorem met_mono_succ (w : d.Matching) (L : ℕ) (x y : Fin n) :
    met w L x y ≤ met w (L + 1) x y := by
  induction L generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · subst hxy; simp [met_self]
    · have : met w 0 x y = 0 := by simp [met, hxy]
      rw [this]; exact met_nonneg w _ x y
  | succ L ih =>
    by_cases hxy : x = y
    · subst hxy; simp [met_self]
    · rw [met, met]
      simp only [hxy, ite_false]
      have h1 := stubMean_mono (d := d) x fun i => ih (w ⟨x, i⟩).1 y
      have h2 := stubMean_mono (d := d) y fun j => ih x (w ⟨y, j⟩).1
      linarith

private theorem met_mono (w : d.Matching) {L L' : ℕ} (hL : L ≤ L') (x y : Fin n) :
    met w L x y ≤ met w L' x y :=
  monotone_nat_of_le_succ (f := fun L => met w L x y) (fun L => met_mono_succ w L x y) hL

private theorem condMean_met_succ (H : Explored d) (L : ℕ) {x y : Fin n} (hxy : x ≠ y) :
    condMean H (fun w => met w (L + 1) x y) =
      1 / 2 * stubMean d x (fun i => condMean H fun w => met w L (w ⟨x, i⟩).1 y) +
        1 / 2 * stubMean d y (fun j => condMean H fun w => met w L x (w ⟨y, j⟩).1) := by
  rw [← condMean_stubMean, ← condMean_stubMean, ← condMean_const_mul, ← condMean_const_mul,
    ← condMean_add]
  refine condMean_congr H fun w _ => ?_
  simp only [met, hxy, ite_false]

private theorem condMean_insert_congr (H : Explored d) (e : OutStub d) (f : InStub d)
    (G : d.Matching → Fin n → ℝ) :
    condMean (insert (e, f) H) (fun w => G w (w e).1) =
      condMean (insert (e, f) H) fun w => G w f.1 :=
  condMean_congr _ fun w hw => by rw [mem_extensions.1 hw (e, f) (mem_insert_self _ _)]

private theorem card_insert_seen_le (H : Explored d) (u v : Fin n) :
    (insert u (insert v (seen H))).card ≤ 2 * H.card + 2 := by
  have h1 := card_seen_le H
  have h2 := card_insert_le u (insert v (seen H))
  have h3 := card_insert_le v (seen H)
  omega

-- Walkers at distinct unexplored vertices meet only through a collision.
private theorem condMean_met_tips_le (hC : ∀ x, d.inDeg x ≤ C) (hh : h < ∑ x, d.outDeg x) (L : ℕ)
    {H : Explored d} (hH : (extensions H).Nonempty) (hcard : H.card + L ≤ h) {x y : Fin n}
    (hxy : x ≠ y) (hx : IsTip H x) (hy : IsTip H y) :
    condMean H (fun w => met w L x y) ≤ L * collisionBound d C h := by
  have hκ := collisionBound_nonneg (C := C) hh
  set κ := collisionBound d C h
  induction L generalizing H x y with
  | zero =>
    have : (fun w : d.Matching => met w 0 x y) = fun _ => 0 := by funext w; simp [met, hxy]
    rw [this, condMean_const hH]; simp
  | succ L ih =>
    have hc (e : OutStub d) (f : InStub d) : (insert (e, f) H).card ≤ H.card + 1 :=
      card_insert_le _ _
    rw [condMean_met_succ H L hxy]
    have h1 (i) : condMean H (fun w => met w L (w ⟨x, i⟩).1 y) ≤ L * κ + κ := by
      refine condMean_reveal_le hC hh hH (by omega) (hx i)
        (A := insert x (insert y (seen H))) ((card_insert_seen_le H x y).trans (by omega))
        (fun w => met_le_one w L _ _) (by positivity) fun f hf hfA => ?_
      simp only [mem_insert, not_or] at hfA
      rw [condMean_insert_congr H _ f fun w z => met w L z y]
      exact ih (extensions_insert_nonempty (hx i) hH hf) (by have := hc ⟨x, i⟩ f; omega) hfA.2.1
        ((isTip_of_notMem_seen hfA.2.2).insert (Ne.symm hfA.1) f) (hy.insert hxy f)
    have h2 (j) : condMean H (fun w => met w L x (w ⟨y, j⟩).1) ≤ L * κ + κ := by
      refine condMean_reveal_le hC hh hH (by omega) (hy j)
        (A := insert x (insert y (seen H))) ((card_insert_seen_le H x y).trans (by omega))
        (fun w => met_le_one w L _ _) (by positivity) fun f hf hfA => ?_
      simp only [mem_insert, not_or] at hfA
      rw [condMean_insert_congr H _ f fun w z => met w L x z]
      exact ih (extensions_insert_nonempty (hy j) hH hf) (by have := hc ⟨y, j⟩ f; omega)
        (Ne.symm hfA.1) (hx.insert (Ne.symm hxy) f)
        ((isTip_of_notMem_seen hfA.2.2).insert (Ne.symm hfA.2.1) f)
    have h1' := (stubMean_mono x h1).trans (stubMean_const x _).le
    have h2' := (stubMean_mono y h2).trans (stubMean_const y _).le
    push_cast; linarith

/-! ### Explored paths -/

-- The vertices from `u` to `v` form an explored path of length `k` on which every vertex other
-- than `v` has a single explored out-stub, and `π` is the probability of following it.
private inductive Chain (H : Explored d) : ℕ → Fin n → Fin n → ℝ → Prop
  | tip {v : Fin n} (hv : IsTip H v) : Chain H 0 v v 1
  | step {k : ℕ} {u v : Fin n} {π : ℝ} (i : Fin (d.outDeg u)) (f : InStub d)
      (hmem : (⟨u, i⟩, f) ∈ H) (huniq : ∀ j, IsTail H ⟨u, j⟩ → j = i) (hc : Chain H k f.1 v π) :
      Chain H (k + 1) u v (π / d.outDeg u)

private theorem Chain.isTip {H : Explored d} {k : ℕ} {u v : Fin n} {π : ℝ} (hc : Chain H k u v π) :
    IsTip H v := by
  induction hc with
  | tip hv => exact hv
  | step _ _ _ _ _ ih => exact ih

private theorem Chain.prob {H : Explored d} {k : ℕ} {u v : Fin n} {π : ℝ} (hc : Chain H k u v π) :
    0 ≤ π ∧ π ≤ 1 := by
  induction hc with
  | tip hv => exact ⟨zero_le_one, le_rfl⟩
  | @step k u v π _ _ _ _ _ ih =>
    have h1 : (1 : ℝ) ≤ d.outDeg u := by exact_mod_cast d.out_pos u
    exact ⟨div_nonneg ih.1 (by linarith), (div_le_one (by linarith)).2 (ih.2.trans h1)⟩

private theorem Chain.extend {H : Explored d} {k : ℕ} {u v : Fin n} {π : ℝ} (hc : Chain H k u v π)
    (j : Fin (d.outDeg v)) {f : InStub d} (hfv : f.1 ≠ v) (hf : f.1 ∉ seen H) :
    Chain (insert (⟨v, j⟩, f) H) (k + 1) u f.1 (π / d.outDeg v) := by
  induction hc with
  | @tip v hv =>
    refine Chain.step j f (mem_insert_self _ _) (fun j' hj' => ?_)
      (Chain.tip ((isTip_of_notMem_seen hf).insert (Ne.symm hfv) f))
    rcases isTail_insert.1 hj' with h | h
    · simpa using h
    · exact absurd h (hv j')
  | @step k u v π i f' hmem huniq hc ih =>
    have huv : u ≠ v := by
      rintro rfl
      exact hc.isTip i (mem_image.2 ⟨_, hmem, rfl⟩)
    have h1 := Chain.step i f' (mem_insert_of_mem hmem) (fun j' hj' => ?_) (ih j hfv)
    · rwa [div_right_comm] at h1
    · rcases isTail_insert.1 hj' with h | h
      · exact absurd (congrArg Sigma.fst h) huv
      · exact huniq j' h

/-! ### The meeting probability along a path -/

-- The probability of closing a gap of one, divided by the mean reciprocal out-degree.
private noncomputable def closing (d : Degrees n) : ℝ := (1 - √(1 - d.rho)) / d.rho

-- The coefficient of the reciprocal out-degree of the leading walker's position.
private noncomputable def tipCoeff (d : Degrees n) : ℕ → ℝ
  | 0 => 0
  | k + 1 => 1 / 2 * closing d ^ (k + 2) + 1 / 2 * tipCoeff d k

private theorem closing_facts [NeZero n] (hd : ∀ x, 2 ≤ d.outDeg x) :
    0 ≤ closing d ∧ closing d ≤ 1 ∧
      closing d = 1 / 2 * d.rho * closing d ^ 2 + 1 / 2 := by
  obtain ⟨h0, h1⟩ := d.rho_bounds hd
  have hs := Real.sq_sqrt (by linarith : 0 ≤ 1 - d.rho)
  have hs0 := Real.sqrt_nonneg (1 - d.rho)
  have hs1 : √(1 - d.rho) ≤ 1 := by nlinarith
  refine ⟨div_nonneg (by linarith) h0.le, (div_le_one h0).2 (by nlinarith), ?_⟩
  unfold closing
  field_simp
  nlinarith

private theorem tipCoeff_bounds [NeZero n] (hd : ∀ x, 2 ≤ d.outDeg x) (k : ℕ) :
    0 ≤ tipCoeff d k ∧ tipCoeff d k ≤ 1 := by
  obtain ⟨h0, h1, -⟩ := closing_facts hd
  induction k with
  | zero => simp [tipCoeff]
  | succ k ih =>
    have h2 : 0 ≤ closing d ^ (k + 2) := pow_nonneg h0 _
    have h3 : closing d ^ (k + 2) ≤ 1 := pow_le_one₀ h0 h1
    simp only [tipCoeff]
    constructor <;> linarith [ih.1, ih.2]

private theorem tipCoeff_mul_rho [NeZero n] (hd : ∀ x, 2 ≤ d.outDeg x) (k : ℕ) :
    (1 / 2) ^ k + d.rho * tipCoeff d k = closing d ^ k := by
  obtain ⟨-, -, h2⟩ := closing_facts hd
  induction k with
  | zero => simp [tipCoeff]
  | succ k ih =>
    have e : closing d ^ (k + 1) = closing d ^ k * (1 / 2 * d.rho * closing d ^ 2 + 1 / 2) := by
      rw [← h2, pow_succ]
    simp only [tipCoeff]
    rw [e, pow_succ, pow_add]
    linear_combination 1 / 2 * ih

-- The limiting meeting probability from a gap `k` along a path followed with probability `π`.
private noncomputable def pursuit (d : Degrees n) (k : ℕ) (π : ℝ) (v : Fin n) : ℝ :=
  π * ((1 / 2) ^ k + tipCoeff d k * (1 / d.outDeg v))

private theorem one_div_outDeg_bounds (hd : ∀ x, 2 ≤ d.outDeg x) (v : Fin n) :
    0 ≤ 1 / (d.outDeg v : ℝ) ∧ 1 / (d.outDeg v : ℝ) ≤ 1 / 2 :=
  ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd v)⟩

private theorem pursuit_bounds [NeZero n] (hd : ∀ x, 2 ≤ d.outDeg x) (k : ℕ) {π : ℝ} (h0 : 0 ≤ π)
    (v : Fin n) : 0 ≤ pursuit d (k + 1) π v ∧ pursuit d (k + 1) π v ≤ π := by
  have ht := tipCoeff_bounds hd (k + 1)
  have hv := one_div_outDeg_bounds hd v
  have hp : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
  have hp1 : ((1 : ℝ) / 2) ^ (k + 1) ≤ 1 / 2 := by
    rw [pow_succ]
    have : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have h2 : tipCoeff d (k + 1) * (1 / d.outDeg v) ≤ 1 * (1 / 2) :=
    mul_le_mul ht.2 hv.2 hv.1 zero_le_one
  have h3 : 0 ≤ tipCoeff d (k + 1) * (1 / d.outDeg v) := mul_nonneg ht.1 hv.1
  unfold pursuit
  exact ⟨mul_nonneg h0 (by linarith), mul_le_of_le_one_right h0 (by linarith)⟩

private theorem sum_inStub (g : Fin n → ℝ) : ∑ f : InStub d, g f.1 = ∑ x, (d.inDeg x : ℝ) * g x :=
    by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun x _ => by simp

private theorem inMean_one_div_outDeg : inMean d (fun x => 1 / (d.outDeg x : ℝ)) = d.rho := by
  rw [inMean, sum_inStub fun x => 1 / (d.outDeg x : ℝ), Degrees.rho, Degrees.edges]
  simp only [mul_one_div]

private theorem trivialSetup (hC : ∀ x, d.inDeg x ≤ C) (h1 : 1 ≤ C) (hh : h < ∑ x, d.outDeg x) :
    PairSetup d C h (fun _ _ => 1) (fun _ => 1) 0 where
  inDeg_le := hC
  one_le := h1
  size := hh
  nonneg _ _ := zero_le_one
  le_one _ _ := le_rfl
  limit_nonneg _ := zero_le_one
  limit_le_one _ := le_rfl
  err_nonneg := le_rfl
  approx H x hH _ _ := by rw [condMean_const hH]; simp

variable [NeZero n]

-- The leading walker moves to a new vertex.
private theorem Chain.abs_condMean_lead_le (hC : ∀ x, d.inDeg x ≤ C) (hC1 : 1 ≤ C)
    (hh : h < ∑ x, d.outDeg x) (hd : ∀ x, 2 ≤ d.outDeg x) (L : ℕ) {H : Explored d}
    (hH : (extensions H).Nonempty) (hcard : H.card + (L + 1) ≤ h) {k : ℕ} {u v : Fin n} {π : ℝ}
    (hc : Chain H k u v π) (j : Fin (d.outDeg v)) {δ : ℝ} (hδ : 0 ≤ δ)
    (ih : ∀ {H : Explored d}, (extensions H).Nonempty → H.card + L ≤ h → ∀ {v' : Fin n},
      Chain H (k + 1) u v' (π / d.outDeg v) →
        |condMean H (fun w => met w L u v') - pursuit d (k + 1) (π / d.outDeg v) v'| ≤ δ) :
    |condMean H (fun w => met w L u (w ⟨v, j⟩).1) -
      π / d.outDeg v * closing d ^ (k + 1)| ≤ δ + 2 * collisionBound d C h := by
  have hv := hc.isTip
  have hdv : (1 : ℝ) ≤ d.outDeg v := by exact_mod_cast d.out_pos v
  have hp := hc.prob
  have hp0 : 0 ≤ π / d.outDeg v := div_nonneg hp.1 (by linarith)
  have hp1 : π / d.outDeg v ≤ 1 := (div_le_one (by linarith)).2 (hp.2.trans hdv)
  have hs := trivialSetup hC hC1 hh
  have hm := hs.edges_pos
  have hmean : (∑ f : InStub d, pursuit d (k + 1) (π / d.outDeg v) f.1) /
      (∑ x, d.outDeg x : ℕ) = π / d.outDeg v * closing d ^ (k + 1) := by
    have h1 := inMean_one_div_outDeg (d := d)
    rw [inMean] at h1
    simp only [pursuit, ← mul_sum, sum_add_distrib, sum_const, card_univ, card_inStub,
      nsmul_eq_mul]
    rw [mul_div_assoc, add_div, mul_div_cancel_left₀ _ hm.ne', mul_div_assoc, h1,
      ← tipCoeff_mul_rho hd (k + 1)]
    ring
  rw [← hmean]
  have hc' (f : InStub d) : (insert ((⟨v, j⟩ : OutStub d), f) H).card ≤ H.card + 1 :=
    card_insert_le _ _
  refine (hs.abs_condMean_sub_le hH (by omega) (hv j) (A := insert u (insert v (seen H)))
    ((card_insert_seen_le H u v).trans (by omega)) (B := 1) hδ zero_le_one
    (fun f => (pursuit_bounds hd k hp0 f.1).1)
    (fun f => (pursuit_bounds hd k hp0 f.1).2.trans hp1)
    (fun f _ => condMean_nonneg _ fun w => met_nonneg w L _ _)
    (fun f hf => (condMean_mono _ fun w _ => met_le_one w L _ _).trans
      (condMean_const (extensions_insert_nonempty (hv j) hH hf) 1).le)
    fun f hf hfA => ?_).trans (le_of_eq (by ring))
  simp only [mem_insert, not_or] at hfA
  rw [condMean_insert_congr H _ f fun w z => met w L u z]
  exact ih (extensions_insert_nonempty (hv j) hH hf) (by have := hc' f; omega)
    (hc.extend j hfA.2.1 hfA.2.2)

-- The probability of meeting within `L` jumps from a gap `k`.
private theorem Chain.abs_condMean_met_le (hC : ∀ x, d.inDeg x ≤ C) (hC1 : 1 ≤ C)
    (hh : h < ∑ x, d.outDeg x) (hd : ∀ x, 2 ≤ d.outDeg x) (L : ℕ) {H : Explored d}
    (hH : (extensions H).Nonempty) (hcard : H.card + L ≤ h) {k : ℕ} {u v : Fin n} {π : ℝ}
    (hc : Chain H k u v π) :
    |condMean H (fun w => met w L u v) - pursuit d k π v| ≤
      π * (3 / 2) ^ k * (3 / 4) ^ L + 3 * L * collisionBound d C h := by
  have hκ := collisionBound_nonneg (C := C) hh
  set κ := collisionBound d C h
  induction L generalizing H k u v π with
  | zero =>
    cases hc with
    | tip hv =>
      have : (fun w : d.Matching => met w 0 u u) = fun _ => 1 := by funext w; simp [met]
      rw [this, condMean_const hH]; simp [pursuit, tipCoeff]
    | @step k _ _ π i f hmem huniq hc =>
      have hc' := Chain.step i f hmem huniq hc
      have huv : u ≠ v := by
        rintro rfl; exact hc.isTip i (mem_image.2 ⟨_, hmem, rfl⟩)
      have : (fun w : d.Matching => met w 0 u v) = fun _ => 0 := by
        funext w; simp [met, huv]
      have hb := pursuit_bounds hd k hc'.prob.1 v
      rw [this, condMean_const hH, zero_sub, abs_neg, abs_of_nonneg hb.1]
      have h1 : (1 : ℝ) ≤ (3 / 2) ^ (k + 1) := one_le_pow₀ (by norm_num)
      have := mul_le_mul_of_nonneg_left h1 hc'.prob.1
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, pow_zero, mul_one]
      linarith [hb.2]
  | succ L ih =>
    have hν : (0 : ℝ) ≤ (3 / 4) ^ L := by positivity
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    cases hc with
    | tip hv =>
      have : (fun w : d.Matching => met w (L + 1) u u) = fun _ => 1 := by
        funext w; exact met_self w _ u
      rw [this, condMean_const hH]
      simp only [pursuit, tipCoeff, pow_zero, zero_mul, add_zero, mul_one, sub_self, abs_zero,
        one_mul]
      positivity
    | @step k _ _ π i f hmem huniq hc =>
      have hc' := Chain.step i f hmem huniq hc
      have huv : u ≠ v := by
        rintro rfl; exact hc.isTip i (mem_image.2 ⟨_, hmem, rfl⟩)
      have hp := hc.prob
      have hdu : (1 : ℝ) ≤ d.outDeg u := by exact_mod_cast d.out_pos u
      set π' := π / d.outDeg u
      have hπ' : 0 ≤ π' := hc'.prob.1
      have hv := one_div_outDeg_bounds hd v
      set D := 1 / (d.outDeg v : ℝ)
      rw [condMean_met_succ H L huv]
      -- the leading walker
      have hlead (j) : |condMean H (fun w => met w L u (w ⟨v, j⟩).1) -
          π' * D * closing d ^ (k + 2)| ≤
          (π' * D * (3 / 2) ^ (k + 2) * (3 / 4) ^ L + 3 * L * κ) + 2 * κ := by
        have e : π' * D = π' / d.outDeg v := by simp only [D]; ring
        rw [e]
        have hd0 : 0 ≤ π' / d.outDeg v := by positivity
        exact hc'.abs_condMean_lead_le hC hC1 hh hd L hH hcard j (by positivity)
          fun hH' hcard' _ hch => ih hH' hcard' hch
      -- the walker behind
      have hback (i') : |condMean H (fun w => met w L (w ⟨u, i'⟩).1 v) -
          if i' = i then pursuit d k π v else 0| ≤
          (if i' = i then π * (3 / 2) ^ k * (3 / 4) ^ L else 0) + 3 * (L + 1) * κ := by
        by_cases hi : i' = i
        · subst hi
          have h1 : condMean H (fun w => met w L (w ⟨u, i'⟩).1 v) =
              condMean H fun w => met w L f.1 v :=
            condMean_congr H fun w hw => by rw [mem_extensions.1 hw _ hmem]
          rw [h1]
          simp only [ite_true]
          exact (ih hH (by omega) hc).trans (by linarith)
        · simp only [hi, ite_false, sub_zero, zero_add]
          have ht : ¬ IsTail H ⟨u, i'⟩ := fun ht => hi (huniq i' ht)
          rw [abs_of_nonneg (condMean_nonneg _ fun w => met_nonneg w L _ _)]
          have h1 : condMean H (fun w => met w L (w ⟨u, i'⟩).1 v) ≤ L * κ + κ := by
            refine condMean_reveal_le hC hh hH (by omega) ht
              (A := insert u (insert v (seen H))) ((card_insert_seen_le H u v).trans (by omega))
              (fun w => met_le_one w L _ _) (by positivity) fun f' hf' hfA => ?_
            simp only [mem_insert, not_or] at hfA
            rw [condMean_insert_congr H _ f' fun w z => met w L z v]
            exact condMean_met_tips_le hC hh L (extensions_insert_nonempty ht hH hf')
              (by have := card_insert_le ((⟨u, i'⟩ : OutStub d), f') H; omega) hfA.2.1
              ((isTip_of_notMem_seen hfA.2.2).insert (Ne.symm hfA.1) f')
              (hc.isTip.insert huv f')
          have : 0 ≤ L * κ := by positivity
          linarith
      have hsingle (c : ℝ) : stubMean d u (fun i' => if i' = i then c else 0) = c / d.outDeg u := by
        simp [stubMean]
      have h1 := abs_stubMean_sub_stubMean_le u hback
      rw [stubMean_add, hsingle, hsingle, stubMean_const] at h1
      have h2 := abs_stubMean_sub_le v hlead
      have e1 : pursuit d k π v / d.outDeg u = π' * ((1 / 2) ^ k + tipCoeff d k * D) := by
        simp only [pursuit, π', D]; ring
      have e2 : π * (3 / 2) ^ k * (3 / 4) ^ L / d.outDeg u = π' * (3 / 2) ^ k * (3 / 4) ^ L := by
        simp only [π']; ring
      rw [e1, e2] at h1
      have e3 : pursuit d (k + 1) π' v = 1 / 2 * (π' * ((1 / 2) ^ k + tipCoeff d k * D)) +
          1 / 2 * (π' * D * closing d ^ (k + 2)) := by
        simp only [pursuit, tipCoeff, D, pow_succ]; ring
      rw [e3]
      have h5 : π' * D * (3 / 2) ^ (k + 2) * (3 / 4) ^ L ≤
          π' * (1 / 2) * (3 / 2) ^ (k + 2) * (3 / 4) ^ L := by gcongr; exact hv.2
      have h6 : 0 ≤ π' * (3 / 2) ^ k * (3 / 4) ^ L := by positivity
      have e4 : π' * (1 / 2) * (3 / 2) ^ (k + 2) * (3 / 4) ^ L =
          9 / 8 * (π' * (3 / 2) ^ k * (3 / 4) ^ L) := by ring
      have e5 : π' * (3 / 2) ^ (k + 1) * (3 / 4) ^ (L + 1) =
          9 / 8 * (π' * (3 / 2) ^ k * (3 / 4) ^ L) := by ring
      rw [e4] at h5
      rw [e5]
      push_cast
      have a1 := abs_le.1 h1
      have a2 := abs_le.1 h2
      rw [abs_le]
      constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]

-- The probability that walkers separating from `x` do not meet within `L` jumps.
private noncomputable def escape (w : d.Matching) (L : ℕ) (x : Fin n) : ℝ :=
  stubMean d x fun i => 1 - met w L x (w ⟨x, i⟩).1

omit [NeZero n] in
private theorem escape_bounds (w : d.Matching) (L : ℕ) (x : Fin n) :
    0 ≤ escape w L x ∧ escape w L x ≤ 1 :=
  ⟨stubMean_nonneg _ fun _ => sub_nonneg.2 (met_le_one w L _ _),
    (stubMean_mono _ fun _ => sub_le_self 1 (met_nonneg w L _ _)).trans (stubMean_const _ _).le⟩

omit [NeZero n] in
private theorem escape_anti (w : d.Matching) {L L' : ℕ} (hL : L ≤ L') (x : Fin n) :
    escape w L' x ≤ escape w L x :=
  stubMean_mono _ fun _ => sub_le_sub_left (met_mono w hL _ _) 1

private theorem abs_condMean_escape_le (hC : ∀ x, d.inDeg x ≤ C) (hC1 : 1 ≤ C)
    (hh : h < ∑ x, d.outDeg x) (hd : ∀ x, 2 ≤ d.outDeg x) (L : ℕ) {H : Explored d}
    (hH : (extensions H).Nonempty) (hcard : H.card + (L + 1) ≤ h) {x : Fin n} (hx : IsTip H x) :
    |condMean H (fun w => escape w L x) - (1 - closing d / d.outDeg x)| ≤
      (3 / 4) ^ L + (3 * L + 2) * collisionBound d C h := by
  have hκ := collisionBound_nonneg (C := C) hh
  set κ := collisionBound d C h
  have hv := one_div_outDeg_bounds hd x
  have hν : (0 : ℝ) ≤ (3 / 4) ^ L := by positivity
  have h1 (j) : |condMean H (fun w => met w L x (w ⟨x, j⟩).1) - closing d / d.outDeg x| ≤
      (3 / 4) ^ L + (3 * L + 2) * κ := by
    have h2 := (Chain.tip hx).abs_condMean_lead_le hC hC1 hh hd L hH hcard j
      (δ := 1 / d.outDeg x * (3 / 2) ^ 1 * (3 / 4) ^ L + 3 * L * κ) (by positivity)
      fun hH' hcard' _ hch => hch.abs_condMean_met_le hC hC1 hh hd L hH' hcard'
    have e : 1 / (d.outDeg x : ℝ) * closing d ^ (0 + 1) = closing d / d.outDeg x := by ring
    rw [e] at h2
    refine h2.trans ?_
    have : 1 / (d.outDeg x : ℝ) * (3 / 2) ^ 1 * (3 / 4) ^ L ≤ 1 / 2 * (3 / 2) ^ 1 * (3 / 4) ^ L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv.2 (by norm_num)) hν
    simp only [κ] at *
    linarith
  have e1 (j) : condMean H (fun w => 1 - met w L x (w ⟨x, j⟩).1) =
      1 - condMean H fun w => met w L x (w ⟨x, j⟩).1 := by
    have h3 := condMean_add H (fun w => 1 - met w L x (w ⟨x, j⟩).1)
      fun w => met w L x (w ⟨x, j⟩).1
    simp only [sub_add_cancel] at h3
    rw [condMean_const hH] at h3
    linarith
  simp only [escape]
  rw [condMean_stubMean H x fun j w => 1 - met w L x (w ⟨x, j⟩).1]
  refine abs_stubMean_sub_le x fun j => ?_
  rw [e1, sub_sub_sub_cancel_left, abs_sub_comm]
  exact h1 j

end Pursuit

/-!
## The meeting constant of the prescribed degrees

The mean-field meeting probability of two walkers, weighted by the probability of separating
afterwards, is `sepMass d / m` up to a geometrically small error, and
`2 * timeScale * sepMass d = m`.
-/

section Constants

open Finset

variable {n : ℕ} {d : Degrees n} {C : ℕ}

-- The limiting separation probability from an unexplored vertex.
private noncomputable def sepLimit (d : Degrees n) (x : Fin n) : ℝ := 1 - closing d / d.outDeg x

-- The number of edges times the limiting probability of coinciding and then separating.
private noncomputable def sepMass (d : Degrees n) : ℝ :=
  d.beta - 1 + (d.gamma - d.rho) / (1 - d.rho) * (1 - closing d)

private theorem edges_eq : ((∑ x, d.outDeg x : ℕ) : ℝ) = d.edges := rfl

variable [NeZero n]

private theorem edges_pos : (0 : ℝ) < d.edges := by
  have h : 0 < ∑ x, d.outDeg x := sum_pos (fun x _ => d.out_pos x) univ_nonempty
  exact_mod_cast h

omit [NeZero n] in
private theorem two_mul_le_edges (hd : ∀ x, 2 ≤ d.outDeg x) : 2 * (n : ℝ) ≤ d.edges := by
  have h : ∑ _x : Fin n, 2 ≤ ∑ x, d.outDeg x := sum_le_sum fun x _ => hd x
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  have : ((n * 2 : ℕ) : ℝ) ≤ ((∑ x, d.outDeg x : ℕ) : ℝ) := by exact_mod_cast h
  push_cast [Degrees.edges] at this ⊢
  linarith

omit [NeZero n] in
private theorem sum_inDeg_eq : ∑ x, (d.inDeg x : ℝ) = d.edges := by exact_mod_cast d.balance.symm

private theorem gamma_sub_rho_nonneg (hd : ∀ x, 2 ≤ d.outDeg x) : 0 ≤ d.gamma - d.rho := by
  have h1 := d.one_le_gamma
  have h2 := (d.rho_bounds hd).2
  linarith

private theorem beta_le (hC : ∀ x, d.inDeg x ≤ C) : d.beta ≤ C := by
  rw [Degrees.beta, div_le_iff₀ edges_pos, ← sum_inDeg_eq, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC x) (Nat.cast_nonneg _)

private theorem gamma_le (hC : ∀ x, d.inDeg x ≤ C) : d.gamma ≤ C := by
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) edges_pos.le)
    (beta_le hC)
  have : (1 : ℝ) ≤ d.outDeg x := by exact_mod_cast d.out_pos x
  exact div_le_self (sq_nonneg _) this

private theorem two_le_beta (hd : ∀ x, 2 ≤ d.outDeg x) : 2 ≤ d.beta := by
  refine le_trans ?_ d.delta_le_beta
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [Degrees.delta, le_div_iff₀ hn]
  exact two_mul_le_edges hd

private theorem ratio_bounds (hC : ∀ x, d.inDeg x ≤ C) (hd : ∀ x, 2 ≤ d.outDeg x) :
    0 ≤ (d.gamma - d.rho) / (1 - d.rho) ∧ (d.gamma - d.rho) / (1 - d.rho) ≤ 2 * C := by
  obtain ⟨h0, h1⟩ := d.rho_bounds hd
  have h2 := gamma_sub_rho_nonneg hd
  have h3 := gamma_le hC
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  refine ⟨div_nonneg h2 (by linarith), (div_le_iff₀ (by linarith)).2 ?_⟩
  nlinarith

private theorem sepMass_bounds (hC : ∀ x, d.inDeg x ≤ C) (hd : ∀ x, 2 ≤ d.outDeg x) :
    1 ≤ sepMass d ∧ sepMass d ≤ 3 * C := by
  have h1 := two_le_beta hd
  have h2 := beta_le hC
  have h3 := ratio_bounds hC hd
  obtain ⟨h4, h5, -⟩ := closing_facts hd
  have h6 := mul_nonneg h3.1 (sub_nonneg.2 h5)
  have h7 : (d.gamma - d.rho) / (1 - d.rho) * (1 - closing d) ≤
      (d.gamma - d.rho) / (1 - d.rho) := mul_le_of_le_one_right h3.1 (by linarith)
  unfold sepMass
  constructor <;> linarith [h3.2]

-- The time scale of the theorem.
private theorem timeScale_mul_sepMass (hd : ∀ x, 2 ≤ d.outDeg x) :
    2 * d.timeScale * sepMass d = d.edges := by
  obtain ⟨h0, h1⟩ := d.rho_bounds hd
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hm : (0 : ℝ) < d.edges := edges_pos
  have hr : 0 < 1 - d.rho := by linarith
  have h2 := d.one_le_gamma
  have h3 := two_le_beta hd
  obtain ⟨h4, h5, -⟩ := closing_facts hd
  set G := (d.gamma - d.rho) / (1 - d.rho) with hG
  have hG0 : 0 < G := div_pos (by linarith) hr
  have hb : 0 < d.beta - 1 := by linarith
  have hq : d.q = G / (G + (d.beta - 1)) := by
    rw [Degrees.q, hG]
    have : d.gamma - d.rho + (d.beta - 1) * (1 - d.rho) ≠ 0 := by
      have := mul_pos hb hr; linarith
    field_simp
  have hp : d.diagonalFactor = (G + (d.beta - 1)) / d.delta := by
    rw [Degrees.diagonalFactor, hG]; ring
  have hc : 1 - √(1 - d.rho) = d.rho * closing d := by
    unfold closing; field_simp
  have hs : sepMass d = (G + (d.beta - 1)) * (1 - d.q * closing d) := by
    have h7 : G + (d.beta - 1) ≠ 0 := by linarith
    have h8 : (G + (d.beta - 1)) * d.q = G := by rw [hq, mul_div_cancel₀ _ h7]
    have h9 : sepMass d = d.beta - 1 + G * (1 - closing d) := rfl
    rw [h9]
    linear_combination closing d * h8
  have hs0 : 0 < sepMass d := by
    have := mul_nonneg hG0.le (sub_nonneg.2 h5)
    unfold sepMass; linarith
  have hsum : 0 < G + (d.beta - 1) := by linarith
  have h6 : 0 < 1 - d.q * closing d := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos hsum.le (not_lt.1 hneg)
    linarith
  have hret : d.returnFactor = 1 / (1 - d.q * closing d) := by
    rw [Degrees.returnFactor, hc]
    have e : d.rho - d.q * (d.rho * closing d) = d.rho * (1 - d.q * closing d) := by ring
    rw [e]; field_simp
  have hδ : d.delta = d.edges / n := rfl
  rw [Degrees.timeScale, Degrees.theta, hret, hp, hs, hδ]
  field_simp

private theorem timeScale_bounds (hC : ∀ x, d.inDeg x ≤ C) (hC1 : 1 ≤ C)
    (hd : ∀ x, 2 ≤ d.outDeg x) :
    (n : ℝ) / (3 * C) ≤ d.timeScale ∧ d.timeScale ≤ C * n := by
  have h1 := timeScale_mul_sepMass hd
  obtain ⟨h2, h3⟩ := sepMass_bounds hC hd
  have h4 := two_mul_le_edges hd
  have hC0 : (1 : ℝ) ≤ C := by exact_mod_cast hC1
  have hm : (d.edges : ℝ) ≤ C * n := by
    rw [← sum_inDeg_eq]
    have := sum_le_card_nsmul (univ : Finset (Fin n)) (fun x => (d.inDeg x : ℝ)) C
      fun x _ => by exact_mod_cast hC x
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have ht : 0 ≤ d.timeScale := (d.timeScale_pos hd).le
  constructor
  · rw [div_le_iff₀ (by linarith)]
    nlinarith
  · nlinarith

/-! ### Solving the recursion -/

omit [NeZero n] in
private theorem inMean_const_mul (c : ℝ) (s : Fin n → ℝ) :
    inMean d (fun x => c * s x) = c * inMean d s := by
  simp only [inMean, ← mul_sum, mul_div_assoc]

private theorem together_sepLimit_succ (r : ℕ) (x : Fin n) :
    together d (sepLimit d) (r + 1) x =
      (1 - closing d * d.rho) * d.rho ^ r * (1 / d.outDeg x) := by
  have hm : ((∑ x, d.outDeg x : ℕ) : ℝ) ≠ 0 := edges_pos.ne'
  have h0 := inMean_one_div_outDeg (d := d)
  induction r generalizing x with
  | zero =>
    have h1 : inMean d (sepLimit d) = 1 - closing d * d.rho := by
      rw [← h0]
      simp only [inMean, sepLimit, sum_sub_distrib, sum_const, card_univ, card_inStub,
        nsmul_eq_mul, mul_one, sub_div, div_self hm, div_eq_mul_one_div (closing d), ← mul_sum,
        mul_div_assoc]
    simp only [together, h1, pow_zero, mul_one]
    ring
  | succ r ih =>
    have h1 : inMean d (together d (sepLimit d) (r + 1)) =
        (1 - closing d * d.rho) * d.rho ^ r * d.rho := by
      have h2 : together d (sepLimit d) (r + 1) =
          fun y => (1 - closing d * d.rho) * d.rho ^ r * (1 / (d.outDeg y : ℝ)) := funext ih
      rw [h2, inMean_const_mul, h0]
    rw [together, h1, pow_succ]
    ring

omit [NeZero n] in
private theorem sum_inStub_sub (g : Fin n → ℝ) :
    ∑ f : InStub d, ((d.inDeg f.1 : ℝ) - 1) * g f.1 =
      ∑ x, (d.inDeg x : ℝ) ^ 2 * g x - ∑ x, (d.inDeg x : ℝ) * g x := by
  rw [sum_inStub fun x => ((d.inDeg x : ℝ) - 1) * g x, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

private theorem sum_inStub_one_div :
    ∑ f : InStub d, ((d.inDeg f.1 : ℝ) - 1) * (1 / d.outDeg f.1) =
      d.edges * (d.gamma - d.rho) := by
  have hm : (d.edges : ℝ) ≠ 0 := edges_pos.ne'
  rw [sum_inStub_sub fun x => 1 / (d.outDeg x : ℝ), Degrees.gamma, Degrees.rho, ← sub_div,
    mul_div_cancel₀ _ hm]
  simp only [mul_one_div]

private theorem sum_inStub_sepLimit :
    ∑ f : InStub d, ((d.inDeg f.1 : ℝ) - 1) * sepLimit d f.1 =
      d.edges * (d.beta - 1 - closing d * (d.gamma - d.rho)) := by
  have hm : (d.edges : ℝ) ≠ 0 := edges_pos.ne'
  have h1 : ∑ f : InStub d, ((d.inDeg f.1 : ℝ) - 1) * 1 = d.edges * (d.beta - 1) := by
    rw [sum_inStub_sub fun _ => 1]
    simp only [mul_one]
    rw [sum_inDeg_eq, Degrees.beta, mul_sub, mul_div_cancel₀ _ hm, mul_one]
  calc _ = ∑ f : InStub d, (((d.inDeg f.1 : ℝ) - 1) * 1 -
        closing d * (((d.inDeg f.1 : ℝ) - 1) * (1 / d.outDeg f.1))) :=
        sum_congr rfl fun f _ => by unfold sepLimit; ring
    _ = _ := by
        rw [sum_sub_distrib, ← mul_sum, h1, sum_inStub_one_div]; ring

-- Closed form of the coincidence probability.
private theorem edges_mul_coincide (hd : ∀ x, 2 ≤ d.outDeg x) (s : ℕ) :
    d.edges * coincide d (sepLimit d) (s + 1) = sepMass d -
      (d.gamma - d.rho) / (1 - d.rho) * (1 - closing d * d.rho) * d.rho ^ s := by
  have hm : (0 : ℝ) < d.edges := edges_pos
  obtain ⟨h0, h1⟩ := d.rho_bounds hd
  have hr : 1 - d.rho ≠ 0 := by linarith
  induction s with
  | zero =>
    have e := sum_inStub_sepLimit (d := d)
    rw [coincide, coincide, zero_add]
    simp only [together]
    rw [e, edges_eq, sepMass]
    field_simp
    ring
  | succ s ih =>
    rw [coincide, mul_add, ih]
    have e : ∑ f : InStub d, ((d.inDeg f.1 : ℝ) - 1) * together d (sepLimit d) (s + 1) f.1 =
        (1 - closing d * d.rho) * d.rho ^ s * (d.edges * (d.gamma - d.rho)) := by
      rw [← sum_inStub_one_div, mul_sum]
      exact sum_congr rfl fun f _ => by rw [together_sepLimit_succ]; ring
    rw [e, edges_eq]
    field_simp
    ring

private theorem abs_coincide_sub_le (hC : ∀ x, d.inDeg x ≤ C) (hd : ∀ x, 2 ≤ d.outDeg x) (s : ℕ) :
    |d.edges * coincide d (sepLimit d) (s + 1) - sepMass d| ≤ 2 * C * (1 / 2) ^ s := by
  obtain ⟨h0, h1⟩ := d.rho_bounds hd
  obtain ⟨h2, h3⟩ := ratio_bounds hC hd
  obtain ⟨h4, h5, -⟩ := closing_facts hd
  rw [edges_mul_coincide hd]
  have h6 : 0 ≤ 1 - closing d * d.rho := by nlinarith
  have h7 : 1 - closing d * d.rho ≤ 1 := by nlinarith [mul_nonneg h4 h0.le]
  have h8 : d.rho ^ s ≤ (1 / 2) ^ s := pow_le_pow_left₀ h0.le h1 s
  have h9 : 0 ≤ d.rho ^ s := pow_nonneg h0.le s
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  calc _ ≤ 2 * C * 1 * d.rho ^ s := by gcongr
    _ ≤ _ := by rw [mul_one]; gcongr

private theorem sepLimit_bounds (hd : ∀ x, 2 ≤ d.outDeg x) (x : Fin n) :
    0 ≤ sepLimit d x ∧ sepLimit d x ≤ 1 := by
  obtain ⟨h4, h5, -⟩ := closing_facts hd
  have h1 := one_div_outDeg_bounds hd x
  have h2 : closing d / d.outDeg x = closing d * (1 / d.outDeg x) := by ring
  unfold sepLimit
  rw [h2]
  constructor <;> nlinarith [mul_nonneg h4 h1.1]

end Constants

/-!
## Concentration of coincidence probabilities

`avgPair w s φ` is the mean of `φ` over two walkers with independent uniform starts after `s`
steps. Its mean over the matchings extending any small explored part, and its variance over all
matchings, are bounded up to second-order collision errors (`condMean_avgPair_le`,
`condMean_sq_sub_le`).
-/

section SecondMoment

open Finset

section Decoupled

variable {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

-- `G` depends on at most `N` further edges, and `Z` has mean at most `b` given any explored part
-- of size at most `M`.
private def Decoupled (Z : (E ≃ F) → ℝ) (b : ℝ) (M N : ℕ) (G : (E ≃ F) → ℝ) : Prop :=
  ∀ H : Finset (E × F), (extensions H).Nonempty → H.card + N ≤ M →
    condMean H (fun w => G w * Z w) ≤ b * condMean H G

variable {Z : (E ≃ F) → ℝ} {b : ℝ} {M N : ℕ}

private theorem Decoupled.const (hZ : ∀ H : Finset (E × F), (extensions H).Nonempty → H.card ≤ M →
    condMean H Z ≤ b) {c : ℝ} (hc : 0 ≤ c) (N : ℕ) : Decoupled Z b M N fun _ => c := by
  intro H hH hcard
  rw [condMean_const_mul, condMean_const hH, mul_comm]
  exact mul_le_mul_of_nonneg_right (hZ H hH (by omega)) hc

private theorem Decoupled.add {G G' : (E ≃ F) → ℝ} (h : Decoupled Z b M N G)
    (h' : Decoupled Z b M N G') :
    Decoupled Z b M N fun w => G w + G' w := by
  intro H hH hcard
  simp only [add_mul]
  rw [condMean_add, condMean_add, mul_add]
  exact add_le_add (h H hH hcard) (h' H hH hcard)

private theorem Decoupled.const_mul {G : (E ≃ F) → ℝ} (h : Decoupled Z b M N G) {c : ℝ}
    (hc : 0 ≤ c) :
    Decoupled Z b M N fun w => c * G w := by
  intro H hH hcard
  simp only [mul_assoc]
  rw [condMean_const_mul, condMean_const_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h H hH hcard) hc

private theorem Decoupled.sum {ι : Type*} (s : Finset ι) {G : ι → (E ≃ F) → ℝ}
    (h : ∀ i ∈ s, Decoupled Z b M N (G i)) : Decoupled Z b M N fun w => ∑ i ∈ s, G i w := by
  intro H hH hcard
  simp only [sum_mul]
  rw [condMean_sum, condMean_sum, mul_sum]
  exact sum_le_sum fun i hi => h i hi H hH hcard

-- Looking at the image of `e` costs one edge.
private theorem Decoupled.node (e : E) {G : F → (E ≃ F) → ℝ} (h : ∀ f, Decoupled Z b M N (G f)) :
    Decoupled Z b M (N + 1) fun w => G (w e) w := by
  intro H hH hcard
  by_cases he : e ∈ H.image Prod.fst
  · obtain ⟨⟨e', f⟩, hq, rfl⟩ := mem_image.1 he
    have h1 : condMean H (fun w => G (w e') w * Z w) = condMean H fun w => G f w * Z w :=
      condMean_congr H fun w hw => by rw [mem_extensions.1 hw _ hq]
    have h2 : condMean H (fun w => G (w e') w) = condMean H (G f) :=
      condMean_congr H fun w hw => by rw [mem_extensions.1 hw _ hq]
    simp only
    rw [h1, h2]
    exact h f H hH (by omega)
  · rw [condMean_reveal he hH, condMean_reveal he hH, ← mul_div_assoc, mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun f hf => ?_) (Nat.cast_nonneg _)
    have h1 : condMean (insert (e, f) H) (fun w => G (w e) w * Z w) =
        condMean (insert (e, f) H) fun w => G f w * Z w :=
      condMean_congr _ fun w hw => by rw [mem_extensions.1 hw (e, f) (mem_insert_self _ _)]
    have h2 : condMean (insert (e, f) H) (fun w => G (w e) w) =
        condMean (insert (e, f) H) (G f) :=
      condMean_congr _ fun w hw => by rw [mem_extensions.1 hw (e, f) (mem_insert_self _ _)]
    rw [h1, h2]
    refine h f _ (extensions_insert_nonempty he hH (mem_sdiff.1 hf).2) ?_
    have := card_insert_le (e, f) H
    omega

end Decoupled

variable {n : ℕ} {d : Degrees n} {C h : ℕ}

private theorem Decoupled.stubMean {Z : d.Matching → ℝ} {b : ℝ} {M N : ℕ} {v : Fin n}
    {G : Fin (d.outDeg v) → d.Matching → ℝ} (h : ∀ i, Decoupled Z b M N (G i)) :
    Decoupled Z b M N fun w => stubMean d v fun i => G i w := by
  have h1 := (Decoupled.sum univ fun i _ => h i).const_mul
    (inv_nonneg.2 (Nat.cast_nonneg (d.outDeg v)) : (0 : ℝ) ≤ (d.outDeg v : ℝ)⁻¹)
  have e : (fun w : d.Matching => DirectedConfiguration.stubMean d v fun i => G i w) =
      fun w => (d.outDeg v : ℝ)⁻¹ * ∑ i, G i w := by
    funext w; rw [DirectedConfiguration.stubMean, div_eq_inv_mul]
  rw [e]; exact h1

private theorem stubMean_one_sub (v : Fin n) (g : Fin (d.outDeg v) → ℝ) :
    stubMean d v (fun i => 1 - g i) = 1 - stubMean d v g := by
  have h := stubMean_add (d := d) v (fun i => 1 - g i) g
  simp only [sub_add_cancel, stubMean_const] at h
  linarith

section Observables

variable {Z : d.Matching → ℝ} {b : ℝ} {M : ℕ}

private theorem decoupled_met (hZ : ∀ H : Explored d, (extensions H).Nonempty → H.card ≤ M →
    condMean H Z ≤ b) (L : ℕ) (x y : Fin n) :
    Decoupled Z b M L fun w => 1 - met w L x y := by
  induction L generalizing x y with
  | zero =>
    have e : (fun w : d.Matching => 1 - met w 0 x y) = fun _ => 1 - if x = y then 1 else 0 := rfl
    rw [e]
    exact Decoupled.const hZ (by split <;> norm_num) 0
  | succ L ih =>
    by_cases hxy : x = y
    · have e : (fun w : d.Matching => 1 - met w (L + 1) x y) = fun _ => 0 := by
        funext w; rw [hxy, met_self]; simp
      rw [e]; exact Decoupled.const hZ le_rfl _
    · have e : (fun w : d.Matching => 1 - met w (L + 1) x y) = fun w =>
          1 / 2 * stubMean d x (fun i => 1 - met w L (w ⟨x, i⟩).1 y) +
            1 / 2 * stubMean d y (fun j => 1 - met w L x (w ⟨y, j⟩).1) := by
        funext w
        rw [stubMean_one_sub, stubMean_one_sub]
        simp only [met, hxy, ite_false]
        ring
      rw [e]
      refine Decoupled.add (Decoupled.const_mul (Decoupled.stubMean fun i => ?_) (by norm_num))
        (Decoupled.const_mul (Decoupled.stubMean fun j => ?_) (by norm_num))
      · exact Decoupled.node (⟨x, i⟩ : OutStub d) (G := fun f w => 1 - met w L f.1 y)
          fun f => ih f.1 y
      · exact Decoupled.node (⟨y, j⟩ : OutStub d) (G := fun f w => 1 - met w L x f.1)
          fun f => ih x f.1

private theorem decoupled_escape (hZ : ∀ H : Explored d, (extensions H).Nonempty → H.card ≤ M →
    condMean H Z ≤ b) (L : ℕ) (x : Fin n) :
    Decoupled Z b M (L + 1) fun w => escape w L x :=
  Decoupled.stubMean fun i => Decoupled.node (⟨x, i⟩ : OutStub d)
    (G := fun f w => 1 - met w L x f.1) fun f => decoupled_met hZ L x f.1

private theorem decoupled_pairMean (hZ : ∀ H : Explored d, (extensions H).Nonempty → H.card ≤ M →
    condMean H Z ≤ b) {N : ℕ} {g : d.Matching → Fin n → ℝ}
    (hg : ∀ x, Decoupled Z b M N fun w => g w x) (r : ℕ) (u v : Fin n) :
    Decoupled Z b M (N + 2 * r) fun w => pairMean w r (diag (g w)) u v := by
  induction r generalizing u v with
  | zero =>
    by_cases huv : u = v
    · have e : (fun w : d.Matching => pairMean w 0 (diag (g w)) u v) = fun w => g w u := by
        funext w; simp [pairMean, diag, huv]
      rw [e]; exact hg u
    · have e : (fun w : d.Matching => pairMean w 0 (diag (g w)) u v) = fun _ => 0 := by
        funext w; simp [pairMean, diag, huv]
      rw [e]; exact Decoupled.const hZ le_rfl _
  | succ r ih =>
    have e : N + 2 * (r + 1) = N + 2 * r + 1 + 1 := by ring
    rw [e]
    refine Decoupled.stubMean fun i => Decoupled.stubMean fun j => ?_
    exact Decoupled.node (⟨u, i⟩ : OutStub d)
      (G := fun f w => pairMean w r (diag (g w)) f.1 (w ⟨v, j⟩).1) fun f =>
        Decoupled.node (⟨v, j⟩ : OutStub d)
          (G := fun f' w => pairMean w r (diag (g w)) f.1 f'.1) fun f' => ih f.1 f'.1

end Observables

-- Two walkers with independent uniform starts.
private noncomputable def avgPair (w : d.Matching) (s : ℕ) (φ : Fin n → Fin n → ℝ) : ℝ :=
  1 / (n : ℝ) ^ 2 * ∑ u, ∑ v, pairMean w s φ u v

private theorem condMean_avgPair (H : Explored d) (s : ℕ) (φ : d.Matching → Fin n → Fin n → ℝ) :
    condMean H (fun w => avgPair w s (φ w)) =
      1 / (n : ℝ) ^ 2 * ∑ u, ∑ v, condMean H fun w => pairMean w s (φ w) u v := by
  simp only [avgPair]
  rw [condMean_const_mul, condMean_sum]
  simp only [condMean_sum]

variable {g : d.Matching → Fin n → ℝ} {Γ : Fin n → ℝ} {η : ℝ}

-- The error in the two-walker estimate.
private noncomputable def pairError (κ η : ℝ) (s : ℕ) : ℝ :=
  s * (κ * (η + (2 * s ^ 2 + 11 * s + 8) * κ))

-- The error for the averaged observable given an explored part of size at most `M`.
private noncomputable def avgError (n : ℕ) (κ η : ℝ) (s M : ℕ) : ℝ :=
  pairError κ η s + 8 * M * s * κ / n + 4 * M ^ 2 / n ^ 2 +
    ((1 / 2) ^ s + η + s * (2 * s + 3) * κ) / n

private theorem PairSetup.condMean_avgPair_le (hs : PairSetup d C h g Γ η) (hn : 0 < n)
    (hd : ∀ x, 2 ≤ d.outDeg x) (s : ℕ) {M : ℕ} {H : Explored d} (hH : (extensions H).Nonempty)
    (hM : H.card ≤ M) (hcard : H.card + 2 * s ≤ h) :
    condMean H (fun w => avgPair w s (diag (g w))) ≤
      coincide d Γ s + avgError n (collisionBound d C h) η s M := by
  have hκ := hs.bounds.1
  have hη := hs.err_nonneg
  set κ := collisionBound d C h
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hq := hs.coincide_bounds s
  set q := coincide d Γ s
  set e₁ := pairError κ η s
  have he₁ : 0 ≤ e₁ := by simp only [e₁, pairError]; positivity
  set e₂ := (1 / 2 : ℝ) ^ s + η + s * (2 * s + 3) * κ
  have he₂ : 0 ≤ e₂ := by positivity
  set S := seen H
  have hS : (S.card : ℝ) ≤ 2 * M := by
    have := card_seen_le H
    exact_mod_cast (this.trans (Nat.mul_le_mul_left 2 hM))
  have hκ2 : 0 ≤ 2 * s * κ := by positivity
  have key (u v : Fin n) : condMean H (fun w => pairMean w s (diag (g w)) u v) ≤
      (q + e₁) + (if u ∈ S then 2 * s * κ else 0) + (if v ∈ S then 2 * s * κ else 0) +
        (if u ∈ S then 1 else 0) * (if v ∈ S then 1 else 0) + if u = v then e₂ else 0 := by
    by_cases huv : u = v
    · subst huv
      by_cases hu : u ∈ S
      · have h1 : condMean H (fun w => pairMean w s (diag (g w)) u u) ≤ 1 :=
          (condMean_mono _ fun w _ => hs.pair_le_one w s u u).trans (condMean_const hH 1).le
        simp only [hu, ite_true]; linarith [hq.1]
      · have h1 := (abs_le.1 (hs.abs_condMean_together_le s hH hcard
          (isTip_of_notMem_seen hu))).2
        have h2 := hs.together_le_pow hd s u
        simp only [hu, ite_false, ite_true]; linarith [hq.1]
    · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · have h1 : condMean H (fun w => pairMean w s (diag (g w)) u v) ≤ 1 :=
          (condMean_mono _ fun w _ => hs.pair_le_one w s u v).trans (condMean_const hH 1).le
        simp only [hu, hv, huv, ite_true, ite_false]; linarith [hq.1]
      · have h1 := hs.condMean_pair_le s hH hcard huv (Or.inr (isTip_of_notMem_seen hv))
        simp only [hu, hv, huv, ite_true, ite_false]; linarith [hq.1]
      · have h1 := hs.condMean_pair_le s hH hcard huv (Or.inl (isTip_of_notMem_seen hu))
        simp only [hu, hv, huv, ite_true, ite_false]; linarith [hq.1]
      · have h1 := (abs_le.1 (hs.abs_condMean_coincide_le s le_rfl hH hcard huv
          (isTip_of_notMem_seen hu) (isTip_of_notMem_seen hv))).2
        simp only [hu, hv, huv, ite_false]
        simp only [e₁, pairError]; linarith
  rw [condMean_avgPair]
  have hind (c : ℝ) : ∑ u : Fin n, (if u ∈ S then c else 0) = S.card * c := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp
  have hsum : ∑ u, ∑ v, condMean H (fun w => pairMean w s (diag (g w)) u v) ≤
      n ^ 2 * (q + e₁) + 2 * n * (S.card * (2 * s * κ)) + S.card ^ 2 + n * e₂ := by
    refine (sum_le_sum fun u _ => sum_le_sum fun v _ => key u v).trans (le_of_eq ?_)
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hind,
      ← mul_sum, ← sum_mul, sum_ite_eq, mem_univ, ite_true]
    ring
  have h1 : (S.card : ℝ) * (2 * s * κ) ≤ 2 * M * (2 * s * κ) :=
    mul_le_mul_of_nonneg_right hS hκ2
  have h2 : (S.card : ℝ) ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hS 2
  have h3 : 1 / (n : ℝ) ^ 2 * (n ^ 2 * (q + e₁) + 2 * n * (2 * M * (2 * s * κ)) + (2 * M) ^ 2 +
      n * e₂) = q + avgError n κ η s M := by
    simp only [avgError]; field_simp; ring
  rw [← h3]
  refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (by positivity)
  have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * n)
  linarith

private theorem PairSetup.le_condMean_avgPair (hs : PairSetup d C h g Γ η) (hn : 0 < n) (s : ℕ)
    (hcard : 2 * s ≤ h) :
    coincide d Γ s - (pairError (collisionBound d C h) η s + coincide d Γ s / n) ≤
      condMean ∅ fun w => avgPair w s (diag (g w)) := by
  have hκ := hs.bounds.1
  have hη := hs.err_nonneg
  set κ := collisionBound d C h
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hq := hs.coincide_bounds s
  set q := coincide d Γ s
  set e₁ := pairError κ η s
  have he₁ : 0 ≤ e₁ := by simp only [e₁, pairError]; positivity
  have hH : (extensions (∅ : Explored d)).Nonempty := extensions_empty_nonempty
  have htip (x : Fin n) : IsTip (∅ : Explored d) x := by intro i hi; simp [IsTail] at hi
  have key (u v : Fin n) : (q - e₁) - (if u = v then q else 0) ≤
      condMean ∅ fun w => pairMean w s (diag (g w)) u v := by
    by_cases huv : u = v
    · have h1 : 0 ≤ condMean ∅ fun w => pairMean w s (diag (g w)) u v :=
        condMean_nonneg _ fun w => hs.pair_nonneg w s u v
      simp only [huv, ite_true] at h1 ⊢
      linarith
    · have h1 := (abs_le.1 (hs.abs_condMean_coincide_le s le_rfl hH (by simpa using hcard) huv
        (htip u) (htip v))).1
      simp only [huv, ite_false]
      simp only [e₁, pairError]; linarith
  rw [condMean_avgPair]
  have hsum : (n : ℝ) ^ 2 * (q - e₁) - n * q ≤
      ∑ u, ∑ v, condMean ∅ fun w => pairMean w s (diag (g w)) u v := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun u _ => sum_le_sum fun v _ => key u v)
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq,
      mem_univ, ite_true]
    ring
  have h3 : q - (e₁ + q / n) = 1 / (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * (q - e₁) - n * q) := by
    field_simp; ring
  rw [h3]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

-- The variance of the averaged observable.
private theorem PairSetup.condMean_sq_sub_le (hs : PairSetup d C h g Γ η) (hn : 0 < n)
    (hd : ∀ x, 2 ≤ d.outDeg x) {N : ℕ}
    (hg : ∀ (Z : d.Matching → ℝ) (b : ℝ) (M : ℕ), (∀ H : Explored d, (extensions H).Nonempty →
      H.card ≤ M → condMean H Z ≤ b) → ∀ x, Decoupled Z b M N fun w => g w x)
    (s : ℕ) (hcard : N + 4 * s ≤ h) :
    condMean ∅ (fun w => (avgPair w s (diag (g w)) - coincide d Γ s) ^ 2) ≤
      coincide d Γ s * (pairError (collisionBound d C h) η s + coincide d Γ s / n) +
        avgError n (collisionBound d C h) η s (N + 2 * s) *
          (coincide d Γ s + avgError n (collisionBound d C h) η s (N + 2 * s)) := by
  have hH : (extensions (∅ : Explored d)).Nonempty := extensions_empty_nonempty
  have hκ := hs.bounds.1
  have hη := hs.err_nonneg
  set κ := collisionBound d C h
  set q := coincide d Γ s
  have hq := hs.coincide_bounds s
  set β := avgError n κ η s (N + 2 * s)
  have hβ : 0 ≤ β := by simp only [β, avgError, pairError]; positivity
  set Z : d.Matching → ℝ := fun w => avgPair w s (diag (g w))
  have hZ (H : Explored d) (hH : (extensions H).Nonempty) (hM : H.card ≤ N + 2 * s) :
      condMean H Z ≤ q + β := hs.condMean_avgPair_le hn hd s hH hM (by omega)
  have hdec : Decoupled Z (q + β) (N + 2 * s) (N + 2 * s) Z := by
    refine Decoupled.const_mul (Decoupled.sum _ fun u _ => Decoupled.sum _ fun v _ => ?_)
      (by positivity)
    exact decoupled_pairMean hZ (hg Z _ _ hZ) s u v
  have h1 := hdec ∅ hH (by simp)
  have h2 := hZ ∅ hH (by simp)
  have h3 := hs.le_condMean_avgPair hn s (by omega)
  have e : condMean ∅ (fun w => (Z w - q) ^ 2) =
      condMean ∅ (fun w => Z w * Z w) - 2 * q * condMean ∅ Z + q ^ 2 := by
    have e1 : (fun w => (Z w - q) ^ 2) = fun w => (Z w * Z w + -(2 * q) * Z w) + q ^ 2 := by
      funext w; ring
    rw [e1, condMean_add, condMean_add, condMean_const_mul, condMean_const hH]; ring
  rw [e]
  set z := condMean ∅ Z
  set α := pairError κ η s + q / n
  have h4 := mul_le_mul_of_nonneg_left h3 hq.1
  have h5 := mul_le_mul_of_nonneg_left h2 hβ
  nlinarith

end SecondMoment

/-!
## Small sets of vertices expand

When all out-degrees are at least two, with high probability no small set `A` of vertices has all
its out-neighbours in a set `B ⊇ A` with `2 |B| ≤ 3 |A|`. On such a matching every vertex
reaches the complement of a set of `K` vertices in `O(log K)` steps.
-/

section Expansion

open Finset

variable {n : ℕ} {d : Degrees n} {C h : ℕ}

open scoped Classical in
-- The probability that a given set of out-stubs is matched into a given set of in-stubs.
private theorem condMean_forall_le (T : Finset (InStub d)) (hh : h < ∑ x, d.outDeg x)
    (S : Finset (OutStub d)) {H : Explored d} (hH : (extensions H).Nonempty)
    (hcard : H.card + S.card ≤ h) (hS : ∀ e ∈ S, ¬ IsTail H e) :
    condMean H (fun w => if ∀ e ∈ S, w e ∈ T then 1 else 0) ≤
      ((T.card : ℝ) / ((∑ x, d.outDeg x : ℕ) - h)) ^ S.card := by
  have hm : (h : ℝ) < (∑ x, d.outDeg x : ℕ) := by exact_mod_cast hh
  set y := (T.card : ℝ) / ((∑ x, d.outDeg x : ℕ) - h)
  have hy : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on generalizing H with
  | empty => simp [condMean_const hH]
  | insert e S he ih =>
    rw [card_insert_of_notMem he] at hcard ⊢
    have heH := hS e (mem_insert_self _ _)
    have hcu := card_unused hH
    rw [card_inStub] at hcu
    have hHc : (H.card : ℝ) ≤ h := by exact_mod_cast (by omega : H.card ≤ h)
    set N : ℝ := ((univ \ used H).card : ℝ)
    have hN : (∑ x, d.outDeg x : ℕ) - (h : ℝ) ≤ N := by rw [hcu]; linarith
    have hN0 : 0 < N := by linarith
    rw [condMean_reveal heH hH, div_le_iff₀ hN0]
    have h1 (f : InStub d) (hf : f ∈ univ \ used H) : condMean (insert (e, f) H)
        (fun w => if ∀ e' ∈ insert e S, w e' ∈ T then (1 : ℝ) else 0) ≤
        if f ∈ T then y ^ S.card else 0 := by
      have hne := extensions_insert_nonempty heH hH (mem_sdiff.1 hf).2
      by_cases hfT : f ∈ T
      · rw [ite_eq_left hfT]
        refine le_trans (condMean_mono _ fun w _ => ?_) (ih hne ?_ fun e' he' ht => ?_)
        · by_cases hw : ∀ e' ∈ insert e S, w e' ∈ T
          · have : ∀ e' ∈ S, w e' ∈ T := fun e' he' => hw e' (mem_insert_of_mem he')
            rw [ite_eq_left hw, ite_eq_left this]
          · rw [ite_eq_right hw]; split <;> norm_num
        · have := card_insert_le (e, f) H; omega
        · rcases isTail_insert.1 ht with h | h
          · exact he (h ▸ he')
          · exact hS e' (mem_insert_of_mem he') h
      · rw [ite_eq_right hfT]
        refine (condMean_congr _ fun w hw => ?_).trans_le (condMean_const hne 0).le
        have hwe := mem_extensions.1 hw (e, f) (mem_insert_self _ _)
        simp only at hwe
        rw [ite_eq_right]
        intro hall
        have := hall e (mem_insert_self _ _)
        rw [hwe] at this
        exact hfT this
    refine (sum_le_sum h1).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h2 : (((univ \ used H).filter fun f => f ∈ T).card : ℝ) ≤ T.card := by
      exact_mod_cast card_le_card fun f hf => (mem_filter.1 hf).2
    have h3 : (T.card : ℝ) ≤ y * N := by
      have : y * ((∑ x, d.outDeg x : ℕ) - h) = T.card := div_mul_cancel₀ _ (by linarith)
      rw [← this]; exact mul_le_mul_of_nonneg_left hN hy
    calc _ ≤ y * N * y ^ S.card :=
          mul_le_mul_of_nonneg_right (h2.trans h3) (pow_nonneg hy _)
      _ = _ := by ring

-- All out-edges of `A` end in `B ⊇ A`.
private def Trapped (w : d.Matching) (A B : Finset (Fin n)) : Prop :=
  A ⊆ B ∧ ∀ x ∈ A, ∀ i, (w ⟨x, i⟩).1 ∈ B

open scoped Classical in
private theorem condMean_trapped_le (hC : ∀ x, d.inDeg x ≤ C) (hd : ∀ x, 2 ≤ d.outDeg x)
    (hh : h < ∑ x, d.outDeg x) (A B : Finset (Fin n)) (hA : 2 * A.card ≤ h) :
    condMean ∅ (fun w : d.Matching => if Trapped w A B then 1 else 0) ≤
      ((C * B.card : ℝ) / ((∑ x, d.outDeg x : ℕ) - h)) ^ (2 * A.card) := by
  have hm : (h : ℝ) < (∑ x, d.outDeg x : ℕ) := by exact_mod_cast hh
  let S : Finset (OutStub d) := A.sigma fun x => {⟨0, d.out_pos x⟩, ⟨1, hd x⟩}
  have hS : S.card = 2 * A.card := by
    rw [card_sigma, sum_congr rfl (g := fun _ => 2) fun x _ => ?_, sum_const, smul_eq_mul, mul_comm]
    rw [card_pair]; simp
  have h1 := condMean_forall_le (stubsOf (d := d) B) hh S extensions_empty_nonempty
    (by rw [hS]; simpa using hA) fun e _ => by simp [IsTail]
  rw [hS] at h1
  refine le_trans (condMean_mono _ fun w _ => ?_) (h1.trans ?_)
  · by_cases hw : Trapped w A B
    · have : ∀ e ∈ S, w e ∈ stubsOf B := by
        rintro ⟨x, i⟩ he
        exact mem_stubsOf.2 (hw.2 x (mem_sigma.1 he).1 i)
      rw [ite_eq_left hw, ite_eq_left this]
    · rw [ite_eq_right hw]; split <;> norm_num
  · refine pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by linarith)) ?_ _
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    exact_mod_cast card_stubsOf_le hC B

open scoped Classical in
-- The probability that some small set does not expand.
private theorem condMean_exists_trapped_le (hC : ∀ x, d.inDeg x ≤ C) (hd : ∀ x, 2 ≤ d.outDeg x)
    {K : ℕ}
    (hh : 2 * K < ∑ x, d.outDeg x) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht : (C * (2 * K) : ℝ) / ((∑ x, d.outDeg x : ℕ) - (2 * K : ℕ)) ≤ t ^ 3)
    (hsmall : n * (2 * t ^ 4) ≤ 1 / 2) :
    condMean ∅ (fun w : d.Matching => if ∃ A B : Finset (Fin n), A.Nonempty ∧ A.card ≤ K ∧
      2 * B.card ≤ 3 * A.card ∧ Trapped w A B then 1 else 0) ≤ 2 * (n * (2 * t ^ 4)) := by
  have hm : ((2 * K : ℕ) : ℝ) < (∑ x, d.outDeg x : ℕ) := by exact_mod_cast hh
  let I := (univ : Finset (Finset (Fin n))).filter Finset.Nonempty
  -- union bound
  have h1 : condMean ∅ (fun w : d.Matching => if ∃ A B : Finset (Fin n), A.Nonempty ∧ A.card ≤ K ∧
      2 * B.card ≤ 3 * A.card ∧ Trapped w A B then (1 : ℝ) else 0) ≤
      ∑ B ∈ I, ∑ A ∈ B.powerset, t ^ (4 * B.card) := by
    have h2 : condMean ∅ (fun w : d.Matching => if ∃ A B : Finset (Fin n), A.Nonempty ∧
        A.card ≤ K ∧ 2 * B.card ≤ 3 * A.card ∧ Trapped w A B then (1 : ℝ) else 0) ≤
        condMean ∅ fun w : d.Matching => ∑ B ∈ I, ∑ A ∈ B.powerset,
          if A.card ≤ K ∧ 2 * B.card ≤ 3 * A.card ∧ Trapped w A B then (1 : ℝ) else 0 := by
      refine condMean_mono _ fun w _ => ?_
      have h0 (A B : Finset (Fin n)) : (0 : ℝ) ≤
          if A.card ≤ K ∧ 2 * B.card ≤ 3 * A.card ∧ Trapped w A B then (1 : ℝ) else 0 := by
        split <;> norm_num
      split
      · next hex =>
        obtain ⟨A, B, hA, hAK, hAB, htr⟩ := hex
        have hB : B ∈ I := mem_filter.2 ⟨mem_univ _, hA.mono htr.1⟩
        refine le_trans ?_ (single_le_sum (f := fun B => ∑ A ∈ B.powerset,
          if A.card ≤ K ∧ 2 * B.card ≤ 3 * A.card ∧ Trapped w A B then (1 : ℝ) else 0)
          (fun B _ => sum_nonneg fun A _ => h0 A B) hB)
        refine le_trans ?_ (single_le_sum (f := fun A =>
          if A.card ≤ K ∧ 2 * B.card ≤ 3 * A.card ∧ Trapped w A B then (1 : ℝ) else 0)
          (fun A _ => h0 A B) (mem_powerset.2 htr.1))
        simp [hAK, hAB, htr]
      · exact sum_nonneg fun B _ => sum_nonneg fun A _ => h0 A B
    refine h2.trans ?_
    rw [condMean_sum]
    refine sum_le_sum fun B _ => ?_
    rw [condMean_sum]
    refine sum_le_sum fun A _ => ?_
    by_cases hc : A.card ≤ K ∧ 2 * B.card ≤ 3 * A.card
    · have h3 := condMean_trapped_le hC hd hh A B (Nat.mul_le_mul_left 2 hc.1)
      have h4 : condMean ∅ (fun w : d.Matching =>
          if A.card ≤ K ∧ 2 * B.card ≤ 3 * A.card ∧ Trapped w A B then (1 : ℝ) else 0) =
          condMean ∅ fun w : d.Matching => if Trapped w A B then (1 : ℝ) else 0 := by
        congr 1; funext w; simp [hc.1, hc.2]
      rw [h4]
      refine h3.trans ?_
      have h5 : (C * B.card : ℝ) / ((∑ x, d.outDeg x : ℕ) - (2 * K : ℕ)) ≤ t ^ 3 := by
        refine le_trans (div_le_div_of_nonneg_right ?_ (by linarith)) ht
        have : (B.card : ℝ) ≤ 2 * K := by exact_mod_cast (by omega : B.card ≤ 2 * K)
        exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      have h6 : 0 ≤ (C * B.card : ℝ) / ((∑ x, d.outDeg x : ℕ) - (2 * K : ℕ)) :=
        div_nonneg (by positivity) (by linarith)
      calc _ ≤ (t ^ 3) ^ (2 * A.card) := pow_le_pow_left₀ h6 h5 _
        _ = t ^ (6 * A.card) := by rw [← pow_mul]; ring_nf
        _ ≤ t ^ (4 * B.card) := pow_le_pow_of_le_one ht0 ht1 (by omega)
    · have h4 : (fun w : d.Matching =>
          if A.card ≤ K ∧ 2 * B.card ≤ 3 * A.card ∧ Trapped w A B then (1 : ℝ) else 0) =
          fun _ => 0 := by
        funext w; rw [ite_eq_right]; exact fun h => hc ⟨h.1, h.2.1⟩
      rw [h4, condMean_const extensions_empty_nonempty]
      positivity
  refine h1.trans ?_
  have h2 : ∑ B ∈ I, ∑ _A ∈ B.powerset, t ^ (4 * B.card) = (1 + 2 * t ^ 4) ^ n - 1 := by
    have h3 : ∑ B : Finset (Fin n), (2 * t ^ 4) ^ B.card = (1 + 2 * t ^ 4) ^ n := by
      have := Fintype.sum_pow_mul_eq_add_pow (Fin n) (2 * t ^ 4) 1
      simp only [one_pow, mul_one, Fintype.card_fin] at this
      rw [this, add_comm]
    have h4 : ∑ B ∈ I, ∑ _A ∈ B.powerset, t ^ (4 * B.card) = ∑ B ∈ I, (2 * t ^ 4) ^ B.card := by
      refine sum_congr rfl fun B _ => ?_
      rw [sum_const, card_powerset, nsmul_eq_mul, mul_pow, ← pow_mul]
      push_cast; ring
    have h5 : I = univ.erase ∅ := by
      ext B; simp [I, nonempty_iff_ne_empty]
    rw [h4, h5, ← h3, ← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))]
    simp
  rw [h2]
  set x := 2 * t ^ 4
  have hx : 0 ≤ x := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set u := (n : ℝ) * x
  have hu : 0 ≤ u := by positivity
  have h3 : (1 + x) ^ n ≤ Real.exp u := by
    calc (1 + x) ^ n ≤ Real.exp x ^ n :=
          pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp x) n
      _ = Real.exp u := by rw [← Real.exp_nat_mul]
  have h4 : Real.exp u ≤ 1 + 2 * u := by
    have h5 := Real.add_one_le_exp (-u)
    rw [Real.exp_neg] at h5
    have h6 := Real.exp_pos u
    have h7 : (1 - u) * Real.exp u ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h5 h6.le
      rw [inv_mul_cancel₀ h6.ne'] at this
      linarith
    nlinarith
  linarith

/-! ### Reaching the complement of a small set -/

-- The vertices reached from `y` in at most `j` steps.
private def reach (w : d.Matching) (y : Fin n) : ℕ → Finset (Fin n)
  | 0 => {y}
  | j + 1 => reach w y j ∪ (reach w y j).biUnion fun x => univ.image fun i => (w ⟨x, i⟩).1

private theorem reach_nonempty (w : d.Matching) (y : Fin n) (j : ℕ) : (reach w y j).Nonempty := by
  induction j with
  | zero => exact singleton_nonempty y
  | succ j ih => exact ih.mono subset_union_left

private theorem exists_reach_card_gt {w : d.Matching} {K : ℕ}
    (hw : ¬ ∃ A B : Finset (Fin n), A.Nonempty ∧ A.card ≤ K ∧
      2 * B.card ≤ 3 * A.card ∧ Trapped w A B) (y : Fin n) {ℓ : ℕ} (hℓ : K * 2 ^ ℓ < 3 ^ ℓ) :
    ∃ j ≤ ℓ, K < (reach w y j).card := by
  by_contra! hcon
  have key : ∀ j ≤ ℓ, 3 ^ j ≤ (reach w y j).card * 2 ^ j := by
    intro j hj
    induction j with
    | zero => simp [reach]
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 : ¬ 2 * (reach w y (j + 1)).card ≤ 3 * (reach w y j).card := fun h3 =>
        hw ⟨_, _, reach_nonempty w y j, hcon j (by omega), h3, subset_union_left,
          fun x hx i => mem_union_right _ (mem_biUnion.2 ⟨x, hx, mem_image.2 ⟨i, mem_univ _, rfl⟩⟩)⟩
      rw [pow_succ, pow_succ]
      nlinarith [Nat.two_pow_pos j]
  have h1 := key ℓ le_rfl
  have h2 := Nat.mul_le_mul_right (2 ^ ℓ) (hcon ℓ le_rfl)
  omega

-- The transition matrix of the walk.
private noncomputable def kernel (w : d.Matching) : Matrix (Fin n) (Fin n) ℝ := d.jump w

private theorem kernel_nonneg (w : d.Matching) (x y : Fin n) : 0 ≤ kernel w x y :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem kernel_pow_nonneg (w : d.Matching) (j : ℕ) (x y : Fin n) : 0 ≤ (kernel w ^ j) x y :=
    by
  induction j generalizing x y with
  | zero => rw [pow_zero, Matrix.one_apply]; split <;> norm_num
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun z _ => mul_nonneg (ih x z) (kernel_nonneg w z y)

-- Reached vertices are reached with a probability bounded below.
private theorem exists_pow_ge_of_mem_reach (hC : ∀ x, d.outDeg x ≤ C) (w : d.Matching) (y : Fin n)
    (j : ℕ) {z : Fin n} (hz : z ∈ reach w y j) :
    ∃ i ≤ j, (1 / (C : ℝ)) ^ i ≤ (kernel w ^ i) y z := by
  induction j generalizing z with
  | zero =>
    rw [reach, mem_singleton] at hz
    subst hz
    exact ⟨0, le_rfl, by simp⟩
  | succ j ih =>
    rcases mem_union.1 hz with hz | hz
    · obtain ⟨i, hi, h1⟩ := ih hz
      exact ⟨i, by omega, h1⟩
    · obtain ⟨x, hx, hxz⟩ := mem_biUnion.1 hz
      obtain ⟨a, _, rfl⟩ := mem_image.1 hxz
      obtain ⟨i, hi, h1⟩ := ih hx
      refine ⟨i + 1, by omega, ?_⟩
      have h2 : 1 / (C : ℝ) ≤ kernel w x (w ⟨x, a⟩).1 := by
        have hx0 : (0 : ℝ) < d.outDeg x := Nat.cast_pos.2 (d.out_pos x)
        have h3 : (1 : ℝ) ≤ d.adjacency w x (w ⟨x, a⟩).1 := by
          have : 1 ≤ d.adjacency w x (w ⟨x, a⟩).1 := by
            unfold Degrees.adjacency
            refine le_trans ?_ (single_le_sum (f := fun i => if (w ⟨x, i⟩).1 = (w ⟨x, a⟩).1
              then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ a))
            simp
          exact_mod_cast this
        calc 1 / (C : ℝ) ≤ 1 / d.outDeg x :=
              one_div_le_one_div_of_le hx0 (by exact_mod_cast hC x)
          _ ≤ _ := div_le_div_of_nonneg_right h3 hx0.le
      rw [pow_succ, pow_succ, Matrix.mul_apply]
      refine le_trans ?_ (single_le_sum (f := fun u => (kernel w ^ i) y u *
        kernel w u (w ⟨x, a⟩).1) (fun u _ => mul_nonneg (kernel_pow_nonneg w i y u)
          (kernel_nonneg w _ _)) (mem_univ x))
      exact mul_le_mul h1 h2 (by positivity) (kernel_pow_nonneg w i y x)

end Expansion

/-!
## Powers of the transition matrix

The recursive means over walkers are expressed through powers of the transition matrix, and a
matrix whose rows overlap uniformly at some time mixes geometrically fast.
-/

section Powers

open Finset Matrix

variable {n : ℕ} {d : Degrees n}

private theorem mulVec_le_mulVec {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ x y, 0 ≤ Q x y)
    {f g : Fin n → ℝ}
    (h : ∀ y, f y ≤ g y) (x : Fin n) : (Q *ᵥ f) x ≤ (Q *ᵥ g) x := by
  simp only [mulVec, dotProduct]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hQ x y)

private theorem kernel_mulVec (w : d.Matching) (u : Fin n) (f : Fin n → ℝ) :
    (kernel w *ᵥ f) u = stubMean d u fun i => f (w ⟨u, i⟩).1 := sum_jump_mul w u f

private theorem sum_kernel (w : d.Matching) (u : Fin n) : ∑ v, kernel w u v = 1 := d.sum_jump w u

private theorem kernel_mulVec_one (w : d.Matching) : kernel w *ᵥ (fun _ => 1) = fun _ => 1 := by
  funext u
  simp [mulVec, dotProduct, sum_kernel]

private theorem kernel_pow_mulVec_one (w : d.Matching) (r : ℕ) :
    (kernel w ^ r) *ᵥ (fun _ => 1) = fun _ => 1 := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ← mulVec_mulVec, kernel_mulVec_one, ih]

private theorem sum_kernel_pow (w : d.Matching) (r : ℕ) (u : Fin n) : ∑ v, (kernel w ^ r) u v = 1 :=
    by
  have := congrFun (kernel_pow_mulVec_one w r) u
  simpa [mulVec, dotProduct] using this

private theorem walkMean_eq (w : d.Matching) (r : ℕ) (f : Fin n → ℝ) (u : Fin n) :
    walkMean w r f u = ((kernel w ^ r) *ᵥ f) u := by
  induction r generalizing u with
  | zero => simp [walkMean]
  | succ r ih =>
    rw [walkMean, pow_succ', ← mulVec_mulVec, kernel_mulVec]
    simp only [ih]

private theorem pairMean_eq (w : d.Matching) (r : ℕ) (φ : Fin n → Fin n → ℝ) (u v : Fin n) :
    pairMean w r φ u v = ∑ x, ∑ y, (kernel w ^ r) u x * (kernel w ^ r) v y * φ x y := by
  induction r generalizing u v with
  | zero =>
    simp only [pairMean, pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero]
    simp
  | succ r ih =>
    have h1 (u v : Fin n) (F : Fin n → Fin n → ℝ) :
        stubMean d u (fun i => stubMean d v fun j => F (w ⟨u, i⟩).1 (w ⟨v, j⟩).1) =
          ∑ a, ∑ b, kernel w u a * kernel w v b * F a b := by
      have e1 (a : Fin n) : stubMean d v (fun j => F a (w ⟨v, j⟩).1) =
          ∑ b, kernel w v b * F a b := (sum_jump_mul w v (F a)).symm
      calc _ = stubMean d u fun i => (fun a => ∑ b, kernel w v b * F a b) (w ⟨u, i⟩).1 := by
            simp only [e1]
        _ = ∑ a, kernel w u a * ∑ b, kernel w v b * F a b :=
            (sum_jump_mul w u fun a => ∑ b, kernel w v b * F a b).symm
        _ = _ := by simp only [mul_sum, mul_assoc]
    rw [pairMean, h1 u v fun a b => pairMean w r φ a b]
    simp only [ih, pow_succ', Matrix.mul_apply, sum_mul, mul_sum]
    calc _ = ∑ a, ∑ x, ∑ b, ∑ y, kernel w u a * kernel w v b *
          ((kernel w ^ r) a x * (kernel w ^ r) b y * φ x y) :=
          sum_congr rfl fun a _ => sum_comm
      _ = ∑ x, ∑ a, ∑ y, ∑ b, kernel w u a * kernel w v b *
          ((kernel w ^ r) a x * (kernel w ^ r) b y * φ x y) := by
          rw [sum_comm]
          exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => sum_comm
      _ = _ := by
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

private theorem pairMean_diag_eq (w : d.Matching) (r : ℕ) (g : Fin n → ℝ) (u v : Fin n) :
    pairMean w r (diag g) u v = ∑ x, (kernel w ^ r) u x * (kernel w ^ r) v x * g x := by
  rw [pairMean_eq]
  refine sum_congr rfl fun x _ => ?_
  simp [diag]

private theorem delayed_eq (w : d.Matching) (i r : ℕ) (g : Fin n → ℝ) (u v : Fin n) :
    walkMean w i (fun x => pairMean w r (diag g) x v) u =
      ∑ z, (kernel w ^ (i + r)) u z * (kernel w ^ r) v z * g z := by
  rw [walkMean_eq]
  simp only [mulVec, dotProduct, pairMean_diag_eq, pow_add, Matrix.mul_apply, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

-- The squared distance between two rows of possibly different powers.
private theorem sum_sq_sub_eq (w : d.Matching) (i r : ℕ) (u v : Fin n) :
    ∑ z, ((kernel w ^ (i + r)) u z - (kernel w ^ r) v z) ^ 2 =
      pairMean w (i + r) (diag fun _ => 1) u u + pairMean w r (diag fun _ => 1) v v -
        2 * walkMean w i (fun x => pairMean w r (diag fun _ => 1) x v) u := by
  rw [delayed_eq, pairMean_diag_eq, pairMean_diag_eq, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by ring

/-! ### Uniformly overlapping rows -/

variable {Q : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ}

-- Averages with respect to different rows of `Q` differ by at most `θ` times the oscillation.
private def Contracts (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) : Prop :=
  ∀ (f : Fin n → ℝ) (ω : ℝ), (∀ x y, f x - f y ≤ ω) →
    ∀ x y, (Q *ᵥ f) x - (Q *ᵥ f) y ≤ θ * ω

private theorem Contracts.pow (h : Contracts Q θ) (k : ℕ) : Contracts (Q ^ k) (θ ^ k) := by
  induction k with
  | zero => intro f ω hf x y; simpa using hf x y
  | succ k ih =>
    intro f ω hf x y
    rw [pow_succ', ← mulVec_mulVec, pow_succ']
    have := h _ _ (ih f ω hf) x y
    rwa [← mul_assoc] at this

-- Uniform lower bounds for the means of functions with values in the unit interval.
private theorem contracts_of_unit (hsum : ∀ x, ∑ y, Q x y = 1)
    (h : ∀ f : Fin n → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      ∀ x y, (Q *ᵥ f) x - (Q *ᵥ f) y ≤ θ) : Contracts Q θ := by
  intro f ω hf x y
  have : Nonempty (Fin n) := ⟨x⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min f
  have hω : 0 ≤ ω := by simpa using hf x x
  rcases hω.eq_or_lt with h0 | h0
  · have hc : f = fun _ => f x₀ := by
      funext z
      have h1 := hf z x₀
      have h2 := hx₀ z
      linarith
    rw [hc]
    simp only [mulVec, dotProduct, ← sum_mul, hsum]
    rw [← h0]; simp
  · let g (z : Fin n) : ℝ := (f z - f x₀) / ω
    have hg := h g (fun z => div_nonneg (sub_nonneg.2 (hx₀ z)) h0.le)
      (fun z => (div_le_one h0).2 (hf z x₀)) x y
    have e (z : Fin n) : (Q *ᵥ f) z = f x₀ + ω * (Q *ᵥ g) z := by
      have h1 (v : Fin n) : Q z v * f v = Q z v * f x₀ + ω * (Q z v * g v) := by
        simp only [g]; field_simp; ring
      simp only [mulVec, dotProduct]
      rw [sum_congr rfl fun v _ => h1 v, sum_add_distrib, ← sum_mul, hsum, one_mul, mul_sum]
    rw [e, e]
    nlinarith

-- A contracting power gives a unique invariant law and geometric mixing.
private theorem exists_stationary_of_contracts [NeZero n] (w : d.Matching) {τ : ℕ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hc : Contracts (kernel w ^ τ) θ) :
    ∃ p : PMF (Fin n), d.Invariant w p ∧ (∀ q, d.Invariant w q → q = p) ∧
      ∀ k t : ℕ, τ * k ≤ t → ∀ x, ∑ y, |(kernel w ^ t) x y - (p y).toReal| ≤ 2 * θ ^ k := by
  have hrow : kernel w ∈ rowStochastic ℝ (Fin n) := by
    rw [mem_rowStochastic]
    exact ⟨kernel_nonneg w, kernel_mulVec_one w⟩
  obtain ⟨π, hπ0, hπ1, hπ⟩ :=
    MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary hrow
  have hπp (t : ℕ) : π ᵥ* (kernel w ^ t) = π := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← vecMul_vecMul, ih, hπ]
  -- the distance of a row to any invariant vector
  have key (q : Fin n → ℝ) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1)
      (hq : ∀ t, q ᵥ* (kernel w ^ t) = q) (k t : ℕ) (ht : τ * k ≤ t) (x : Fin n) :
      ∑ y, |(kernel w ^ t) x y - q y| ≤ 2 * θ ^ k := by
    let f (y : Fin n) : ℝ := if 0 ≤ (kernel w ^ t) x y - q y then 1 else -1
    have hf (a b : Fin n) : f a - f b ≤ 2 := by
      simp only [f]; split <;> split <;> norm_num
    have hosc (a b : Fin n) : (kernel w ^ t *ᵥ f) a - (kernel w ^ t *ᵥ f) b ≤ θ ^ k * 2 := by
      have e : kernel w ^ t = (kernel w ^ τ) ^ k * kernel w ^ (t - τ * k) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [e, ← mulVec_mulVec]
      refine hc.pow k _ 2 (fun a' b' => ?_) a b
      -- averaging does not increase the oscillation
      have h1 (z : Fin n) : (kernel w ^ (t - τ * k) *ᵥ f) z ≤ 1 := by
        rw [← congrFun (kernel_pow_mulVec_one w (t - τ * k)) z]
        refine mulVec_le_mulVec (kernel_pow_nonneg w _) (fun y => ?_) z
        simp only [f]; split <;> norm_num
      have h2 (z : Fin n) : -1 ≤ (kernel w ^ (t - τ * k) *ᵥ f) z := by
        have h3 : (kernel w ^ (t - τ * k) *ᵥ fun _ => (-1 : ℝ)) z = -1 := by
          simp [mulVec, dotProduct, sum_kernel_pow]
        rw [← h3]
        refine mulVec_le_mulVec (kernel_pow_nonneg w _) (fun y => ?_) z
        simp only [f]; split <;> norm_num
      linarith [h1 a', h2 b']
    have e1 : ∑ y, |(kernel w ^ t) x y - q y| = (kernel w ^ t *ᵥ f) x - ∑ y, q y * f y := by
      simp only [mulVec, dotProduct, ← sum_sub_distrib, ← sub_mul]
      refine sum_congr rfl fun y _ => ?_
      simp only [f]; split
      · next h => rw [abs_of_nonneg h, mul_one]
      · next h => rw [abs_of_neg (not_le.1 h)]; ring
    have e2 : ∑ y, q y * f y = ∑ z, q z * (kernel w ^ t *ᵥ f) z := by
      have h3 : q ⬝ᵥ (kernel w ^ t *ᵥ f) = (q ᵥ* kernel w ^ t) ⬝ᵥ f :=
        dotProduct_mulVec q (kernel w ^ t) f
      rw [hq t] at h3
      exact h3.symm
    have e3 : (kernel w ^ t *ᵥ f) x = ∑ z, q z * (kernel w ^ t *ᵥ f) x := by
      rw [← sum_mul, hq1, one_mul]
    rw [e1, e2, e3, ← sum_sub_distrib]
    calc _ ≤ ∑ z, q z * (θ ^ k * 2) := sum_le_sum fun z _ => by
          rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hosc x z) (hq0 z)
      _ = _ := by rw [← sum_mul, hq1]; ring
  let p : PMF (Fin n) := PMF.ofFintype (fun y => ENNReal.ofReal (π y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hπ0 y, hπ1, ENNReal.ofReal_one])
  have hp (y : Fin n) : (p y).toReal = π y := by
    simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hπ0 y)]
  refine ⟨p, fun y => ?_, fun q hq => ?_, fun k t ht x => ?_⟩
  · simp only [hp]
    exact congrFun hπ y
  · -- uniqueness
    let q' (y : Fin n) : ℝ := (q y).toReal
    have hq0 (y : Fin n) : 0 ≤ q' y := ENNReal.toReal_nonneg
    have hq1 : ∑ y, q' y = 1 := by
      simp only [q']
      rw [← ENNReal.toReal_sum fun x _ => PMF.apply_ne_top _ _]
      have := q.tsum_coe
      rw [tsum_fintype] at this
      rw [this, ENNReal.toReal_one]
    have hq' (t : ℕ) : q' ᵥ* (kernel w ^ t) = q' := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ, ← vecMul_vecMul, ih]
        funext y; exact hq y
    have x₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    have hle (k : ℕ) (y : Fin n) : |q' y - π y| ≤ 4 * θ ^ k := by
      have h1 := key q' hq0 hq1 hq' k _ le_rfl x₀
      have h2 := key π hπ0 hπ1 hπp k _ le_rfl x₀
      have h3 := (single_le_sum (f := fun y => |(kernel w ^ (τ * k)) x₀ y - q' y|)
        (fun _ _ => abs_nonneg _) (mem_univ y)).trans h1
      have h4 := (single_le_sum (f := fun y => |(kernel w ^ (τ * k)) x₀ y - π y|)
        (fun _ _ => abs_nonneg _) (mem_univ y)).trans h2
      have h5 := abs_sub_le (q' y) ((kernel w ^ (τ * k)) x₀ y) (π y)
      rw [abs_sub_comm (q' y) ((kernel w ^ (τ * k)) x₀ y)] at h5
      linarith
    refine PMF.ext fun y => ?_
    have h6 : q' y = π y := by
      have h7 : Filter.Tendsto (fun k : ℕ => 4 * θ ^ k) Filter.atTop (nhds (4 * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul 4
      rw [mul_zero] at h7
      have h8 : |q' y - π y| ≤ 0 := ge_of_tendsto' h7 fun k => hle k y
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h8 (abs_nonneg _)))
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hp]
    exact h6
  · simp only [hp]
    exact key π hπ0 hπ1 hπp k t ht x

end Powers

/-!
## Few starting vertices mix slowly

For two different starting vertices the squared distance between the rows of the transition powers
has a mean of order `1 / n²` up to logarithms, and the set of vertices whose rows are far from a
fixed row has a mean size bounded by a power of the logarithm. On a matching with few such
vertices whose small sets expand, some power of the transition matrix contracts oscillations.
-/

section BadStarts

open Finset Matrix

variable {n : ℕ} {d : Degrees n} {C h : ℕ} {g : d.Matching → Fin n → ℝ} {Γ : Fin n → ℝ} {η : ℝ}

private theorem PairSetup.coincide_add_sub_le (hs : PairSetup d C h g Γ η)
    (hd : ∀ x, 2 ≤ d.outDeg x)
    (r i : ℕ) :
    coincide d Γ (i + r) - coincide d Γ r ≤ i * ((1 / 2) ^ r * collisionBound d C h) := by
  have hκ := hs.bounds.1
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := hs.coincide_succ_sub_le_of_together (i + r) fun x => hs.together_le_pow hd (i + r) x
    have h2 : (1 / 2 : ℝ) ^ (i + r) ≤ (1 / 2) ^ r :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 := mul_le_mul_of_nonneg_right h2 hκ
    have e : i + 1 + r = i + r + 1 := by ring
    rw [e]
    push_cast
    linarith

private theorem isTip_empty (x : Fin n) : IsTip (∅ : Explored d) x := by
  intro i hi; simp [IsTail] at hi

private theorem collision_numeric {κ R : ℝ} (hR : 1 ≤ R) :
    κ * (2 * (0 + (2 * R ^ 2 + 5 * R + 2) * κ)) +
      2 * (R * (κ * (0 + (2 * R ^ 2 + 11 * R + 8) * κ))) ≤ 60 * R ^ 3 * κ ^ 2 := by
  have hR2 : R ≤ R ^ 2 := by nlinarith
  have hR3 : R ^ 2 ≤ R ^ 3 := by nlinarith [sq_nonneg R]
  have h1 : 2 * (2 * R ^ 2 + 5 * R + 2) + 2 * R * (2 * R ^ 2 + 11 * R + 8) ≤ 60 * R ^ 3 := by
    have e : 2 * R * (2 * R ^ 2 + 11 * R + 8) = 4 * R ^ 3 + 22 * R ^ 2 + 16 * R := by ring
    rw [e]; linarith
  calc _ = (2 * (2 * R ^ 2 + 5 * R + 2) + 2 * R * (2 * R ^ 2 + 11 * R + 8)) * κ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg κ)

private theorem delay_numeric {κ a R r i J : ℝ} (ha : 0 ≤ a) (hR : 1 ≤ R)
    (hr0 : 0 ≤ r) (hJ0 : 0 ≤ J) (hrR : r ≤ R) (hJR : J ≤ R) (hiR : i ≤ R)
    (hiκ : i * κ ≤ 1) :
    r * (κ * (0 + (2 * R ^ 2 + 11 * R + 8) * κ)) +
      i * (2 * (a + 0 + (r * (2 * r + 5) + J) * κ) * κ) ≤ 37 * R ^ 3 * κ ^ 2 + 2 * a := by
  have hR2 : R ≤ R ^ 2 := by nlinarith
  have hR0 : 0 ≤ R := by linarith
  have c1 : r * (2 * R ^ 2 + 11 * R + 8) ≤ R * (21 * R ^ 2) :=
    mul_le_mul hrR (by linarith) (by positivity) hR0
  have c2 : r * (2 * r + 5) + J ≤ 8 * R ^ 2 := by
    have : r * (2 * r + 5) ≤ R * (2 * R + 5) :=
      mul_le_mul hrR (by linarith) (by positivity) hR0
    have e : R * (2 * R + 5) = 2 * R ^ 2 + 5 * R := by ring
    linarith
  have c3 : i * (2 * (r * (2 * r + 5) + J)) ≤ R * (2 * (8 * R ^ 2)) :=
    mul_le_mul hiR (by linarith) (by positivity) hR0
  have c4 := mul_le_mul_of_nonneg_right c1 (sq_nonneg κ)
  have c5 := mul_le_mul_of_nonneg_right c3 (sq_nonneg κ)
  have c6 := mul_le_mul_of_nonneg_left hiκ (by positivity : 0 ≤ 2 * a)
  calc _ = r * (2 * R ^ 2 + 11 * R + 8) * κ ^ 2 +
        i * (2 * (r * (2 * r + 5) + J)) * κ ^ 2 + 2 * a * (i * κ) := by ring
    _ ≤ _ := by linarith

private theorem distance_numeric {κ a R r i J b q q' X Y D : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a)
    (hR : 1 ≤ R) (hr0 : 0 ≤ r) (hJ0 : 0 ≤ J) (hrR : r ≤ R) (hJR : J ≤ R)
    (hiR : i ≤ R) {ir : ℕ} (hirR : (ir : ℝ) ≤ R) (hb : b ≤ a) (hRκ : R * κ ≤ 1)
    (a1 : X ≤ q' + b * (1 + ir * κ) + (κ * (2 * (0 + (2 * R ^ 2 + 5 * R + 2) * κ)) +
      2 * (R * (κ * (0 + (2 * R ^ 2 + 11 * R + 8) * κ)))))
    (a2 : Y ≤ q + a * (1 + r * κ) + (κ * (2 * (0 + (2 * R ^ 2 + 5 * R + 2) * κ)) +
      2 * (R * (κ * (0 + (2 * R ^ 2 + 11 * R + 8) * κ)))))
    (a3 : -(r * (κ * (0 + (2 * R ^ 2 + 11 * R + 8) * κ)) +
      i * (2 * (a + 0 + (r * (2 * r + 5) + J) * κ) * κ)) ≤ D - q)
    (a4 : q' - q ≤ i * (a * κ)) :
    X + Y - 2 * D ≤ 10 * a + 200 * R ^ 3 * κ ^ 2 := by
  have hiκ : i * κ ≤ 1 := (mul_le_mul_of_nonneg_right hiR hκ).trans hRκ
  have hirκ : ir * κ ≤ 1 := (mul_le_mul_of_nonneg_right hirR hκ).trans hRκ
  have hrκ : r * κ ≤ 1 := (mul_le_mul_of_nonneg_right hrR hκ).trans hRκ
  have b1 : b * (1 + ir * κ) ≤ a * 2 :=
    mul_le_mul hb (by linarith) (by positivity) ha
  have b2 : a * (1 + r * κ) ≤ a * 2 := mul_le_mul_of_nonneg_left (by linarith) ha
  have b3 : i * (a * κ) ≤ a := by
    have := mul_le_mul_of_nonneg_left hiκ ha
    linarith
  have b4 := collision_numeric (κ := κ) hR
  have b5 := delay_numeric ha hR hr0 hJ0 hrR hJR hiR hiκ
  have b6 : 0 ≤ R ^ 3 * κ ^ 2 := by positivity
  linarith

-- The mean squared distance between the rows of two different vertices.
private theorem condMean_sum_sq_sub_le (hC : ∀ x, d.inDeg x ≤ C) (hC1 : 1 ≤ C)
    (hh : h < ∑ x, d.outDeg x) (hd : ∀ x, 2 ≤ d.outDeg x) {R J r i : ℕ} (hR : 1 ≤ R)
    (hrJ : r + J ≤ R) (hi : i ≤ J) (hRh : 2 * R ≤ h) (hRκ : R * collisionBound d C h ≤ 1)
    {x y : Fin n} (hxy : y ≠ x) :
    condMean ∅ (fun w : d.Matching =>
      ∑ z, ((kernel w ^ (i + r)) y z - (kernel w ^ r) x z) ^ 2) ≤
      10 * (1 / 2) ^ r + 200 * R ^ 3 * collisionBound d C h ^ 2 := by
  have hs := trivialSetup hC hC1 hh
  have hκ := hs.bounds.1
  have hH : (extensions (∅ : Explored d)).Nonempty := extensions_empty_nonempty
  have a1 := hs.condMean_same_le hd (R := R) (i + r) (by omega) hH (by simp; omega) isPath_empty
    (isTip_empty y)
  have a2 := hs.condMean_same_le hd (R := R) r (by omega) hH (by simp; omega) isPath_empty
    (isTip_empty x)
  have a3 := (abs_le.1 (hs.abs_condMean_delayed_le hd (R := R) (S := J) i r (by omega) hi hH
    (by simp; omega) hxy (isTip_empty y) (isTip_empty x))).1
  have a4 := hs.coincide_add_sub_le hd r i
  have e : condMean ∅ (fun w : d.Matching =>
      ∑ z, ((kernel w ^ (i + r)) y z - (kernel w ^ r) x z) ^ 2) =
      condMean ∅ (fun w : d.Matching => pairMean w (i + r) (diag fun _ => 1) y y) +
        condMean ∅ (fun w : d.Matching => pairMean w r (diag fun _ => 1) x x) -
        2 * condMean ∅ fun w : d.Matching =>
          walkMean w i (fun u => pairMean w r (diag fun _ => 1) u x) y := by
    simp only [sum_sq_sub_eq]
    have e1 : (fun w : d.Matching => pairMean w (i + r) (diag fun _ => 1) y y +
        pairMean w r (diag fun _ => 1) x x -
          2 * walkMean w i (fun u => pairMean w r (diag fun _ => 1) u x) y) =
        fun w => pairMean w (i + r) (diag fun _ => 1) y y +
          pairMean w r (diag fun _ => 1) x x +
          -2 * walkMean w i (fun u => pairMean w r (diag fun _ => 1) u x) y := by
      funext w; ring
    rw [e1, condMean_add, condMean_add, condMean_const_mul]; ring
  rw [e]
  have hκ' : (0 : ℝ) ≤ (1 / 2) ^ r := by positivity
  exact distance_numeric hκ hκ' (by exact_mod_cast hR) (Nat.cast_nonneg r)
    (Nat.cast_nonneg J) (by exact_mod_cast (by omega : r ≤ R))
    (by exact_mod_cast (by omega : J ≤ R)) (by exact_mod_cast (by omega : i ≤ R))
    (by push_cast; exact_mod_cast (by omega : i + r ≤ R))
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hRκ a1 a2 a3 a4

open scoped Classical in
-- The vertices whose rows are far from the row of `x` at some time in `[r, r + J]`.
private noncomputable def badStarts (w : d.Matching) (x : Fin n) (r J : ℕ) : Finset (Fin n) :=
  univ.filter fun y => ∃ i ≤ J, 1 / 4 < ∑ z, |(kernel w ^ (i + r)) y z - (kernel w ^ r) x z|

private theorem condMean_card_badStarts_le (hC : ∀ x, d.inDeg x ≤ C) (hC1 : 1 ≤ C)
    (hh : h < ∑ x, d.outDeg x) (hd : ∀ x, 2 ≤ d.outDeg x) {R J r : ℕ} (hR : 1 ≤ R)
    (hrJ : r + J ≤ R) (hRh : 2 * R ≤ h) (hRκ : R * collisionBound d C h ≤ 1) (x : Fin n) :
    condMean ∅ (fun w : d.Matching => ((badStarts w x r J).card : ℝ)) ≤
      1 + n * ((J + 1) * (16 * n *
        (10 * (1 / 2) ^ r + 200 * R ^ 3 * collisionBound d C h ^ 2))) := by
  classical
  have hH : (extensions (∅ : Explored d)).Nonempty := extensions_empty_nonempty
  have hκ := collisionBound_nonneg (C := C) hh
  set b := 10 * (1 / 2 : ℝ) ^ r + 200 * R ^ 3 * collisionBound d C h ^ 2
  have hb : 0 ≤ b := by positivity
  let l2 (w : d.Matching) (y : Fin n) (i : ℕ) : ℝ :=
    ∑ z, ((kernel w ^ (i + r)) y z - (kernel w ^ r) x z) ^ 2
  have hl2 (w y i) : 0 ≤ l2 w y i := sum_nonneg fun z _ => sq_nonneg _
  have hpt (w : d.Matching) : ((badStarts w x r J).card : ℝ) ≤
      1 + ∑ y ∈ univ.erase x, ∑ i ∈ range (J + 1), 16 * n * l2 w y i := by
    have h1 : ((badStarts w x r J).card : ℝ) =
        ∑ y, if y ∈ badStarts w x r J then (1 : ℝ) else 0 := by simp
    rw [h1, ← add_sum_erase _ _ (mem_univ x)]
    refine add_le_add (by split <;> norm_num) (sum_le_sum fun y _ => ?_)
    have h0 (i : ℕ) : 0 ≤ 16 * n * l2 w y i := mul_nonneg (by positivity) (hl2 w y i)
    split
    · next hy =>
      obtain ⟨i, hi, hlt⟩ := (mem_filter.1 hy).2
      refine le_trans ?_ (single_le_sum (f := fun i => 16 * (n : ℝ) * l2 w y i)
        (fun i _ => h0 i) (mem_range.2 (by omega : i < J + 1)))
      have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n)))
        (f := fun z => |(kernel w ^ (i + r)) y z - (kernel w ^ r) x z|)
      simp only [sq_abs, card_univ, Fintype.card_fin] at h2
      have h3 : (1 / 4 : ℝ) ^ 2 < (∑ z, |(kernel w ^ (i + r)) y z - (kernel w ^ r) x z|) ^ 2 :=
        pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
      simp only [l2]
      linarith
    · exact sum_nonneg fun i _ => h0 i
  refine (condMean_mono _ fun w _ => hpt w).trans ?_
  rw [condMean_add, condMean_const hH, condMean_sum]
  refine add_le_add le_rfl ?_
  have h4 (y : Fin n) (hy : y ∈ univ.erase x) :
      condMean ∅ (fun w => ∑ i ∈ range (J + 1), 16 * n * l2 w y i) ≤ (J + 1) * (16 * n * b) := by
    rw [condMean_sum]
    have := sum_le_card_nsmul (range (J + 1)) (fun i => condMean ∅ fun w => 16 * n * l2 w y i)
      (16 * n * b) fun i hi => by
        rw [condMean_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact condMean_sum_sq_sub_le hC hC1 hh hd hR hrJ (by have := mem_range.1 hi; omega) hRh hRκ
          (ne_of_mem_erase hy)
    rw [card_range, nsmul_eq_mul] at this
    push_cast at this; exact this
  refine (sum_le_card_nsmul _ _ _ h4).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : (univ.erase x).card ≤ n := by
    rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]; omega
  exact_mod_cast this

-- Expansion and few bad starts give a contracting power.
private theorem contracts_of_card_badStarts_le (hC : ∀ x, d.outDeg x ≤ C) (hC1 : 1 ≤ C)
    {w : d.Matching} {K : ℕ} (hw : ¬ ∃ A B : Finset (Fin n), A.Nonempty ∧ A.card ≤ K ∧
      2 * B.card ≤ 3 * A.card ∧ Trapped w A B) {x : Fin n} {r J ℓ : ℕ}
    (hbad : (badStarts w x r J).card ≤ K) (hℓ : K * 2 ^ ℓ < 3 ^ ℓ) (hℓJ : ℓ ≤ J) :
    Contracts (kernel w ^ (ℓ + r)) (1 - (1 / (C : ℝ)) ^ ℓ / 2) := by
  set δ := (1 / (C : ℝ)) ^ ℓ
  have hC0 : (1 : ℝ) ≤ C := by exact_mod_cast hC1
  have hδ : 0 ≤ δ := by positivity
  let μ (f : Fin n → ℝ) : ℝ := ∑ z, (kernel w ^ r) x z * f z
  have key (f : Fin n → ℝ) (h0 : ∀ z, 0 ≤ f z) (h1 : ∀ z, f z ≤ 1) (y : Fin n) :
      δ * (μ f - 1 / 4) ≤ (kernel w ^ (ℓ + r) *ᵥ f) y := by
    obtain ⟨j, hj, hcard⟩ := exists_reach_card_gt hw y hℓ
    obtain ⟨z, hz, hzb⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_lt hcard)
    obtain ⟨i, hi, hp⟩ := exists_pow_ge_of_mem_reach hC w y j hz
    have hδp : δ ≤ (kernel w ^ i) y z := by
      refine le_trans ?_ hp
      refine pow_le_pow_of_le_one (by positivity) ?_ (by omega)
      rw [div_le_one (by linarith)]; exact hC0
    have hsplit : kernel w ^ (ℓ + r) = kernel w ^ i * kernel w ^ (ℓ - i + r) := by
      rw [← pow_add]; congr 1; omega
    have hg0 (u : Fin n) : 0 ≤ (kernel w ^ (ℓ - i + r) *ᵥ f) u := by
      simp only [mulVec, dotProduct]
      exact sum_nonneg fun v _ => mul_nonneg (kernel_pow_nonneg w _ u v) (h0 v)
    have hclose : μ f - 1 / 4 ≤ (kernel w ^ (ℓ - i + r) *ᵥ f) z := by
      have hnb : ∑ v, |(kernel w ^ (ℓ - i + r)) z v - (kernel w ^ r) x v| ≤ 1 / 4 := by
        by_contra hcon
        exact hzb (mem_filter.2 ⟨mem_univ _, ℓ - i, by omega, not_le.1 hcon⟩)
      have h2 : μ f - (kernel w ^ (ℓ - i + r) *ᵥ f) z ≤
          ∑ v, |(kernel w ^ (ℓ - i + r)) z v - (kernel w ^ r) x v| := by
        simp only [μ, mulVec, dotProduct, ← sum_sub_distrib, ← sub_mul]
        refine sum_le_sum fun v _ => ?_
        rw [abs_sub_comm]
        calc _ ≤ |(kernel w ^ r) x v - (kernel w ^ (ℓ - i + r)) z v| * f v :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (h0 v)
          _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (h1 v)
      linarith
    rw [hsplit, ← mulVec_mulVec]
    calc δ * (μ f - 1 / 4) ≤ δ * (kernel w ^ (ℓ - i + r) *ᵥ f) z :=
          mul_le_mul_of_nonneg_left hclose hδ
      _ ≤ (kernel w ^ i) y z * (kernel w ^ (ℓ - i + r) *ᵥ f) z :=
          mul_le_mul_of_nonneg_right hδp (hg0 z)
      _ ≤ _ := single_le_sum (f := fun u => (kernel w ^ i) y u *
          (kernel w ^ (ℓ - i + r) *ᵥ f) u)
          (fun u _ => mul_nonneg (kernel_pow_nonneg w _ _ _) (hg0 u)) (mem_univ z)
  refine contracts_of_unit (sum_kernel_pow w _) fun f h0 h1 y y' => ?_
  have a1 := key f h0 h1 y'
  have a2 := key (fun z => 1 - f z) (fun z => sub_nonneg.2 (h1 z))
    (fun z => sub_le_self 1 (h0 z)) y
  have e1 : μ (fun z => 1 - f z) = 1 - μ f := by
    simp only [μ, mul_sub, mul_one, sum_sub_distrib, sum_kernel_pow]
  have e2 : (kernel w ^ (ℓ + r) *ᵥ fun z => 1 - f z) y = 1 - (kernel w ^ (ℓ + r) *ᵥ f) y := by
    simp only [mulVec, dotProduct, mul_sub, mul_one, sum_sub_distrib, sum_kernel_pow]
  rw [e1, e2] at a2
  linarith

end BadStarts

/-!
## Continuous-time walks and their jump chains

The walk in continuous time is the walk in discrete time at a Poisson number of jumps, and the
meeting probability of two walkers is the mean of `met` at a Poisson number of jumps. The two time
scales are compared up to exponentially small errors.
-/

section JumpChain

open Finset Matrix ProbabilityTheory

-- The Poisson weights, for a real parameter of any sign.
private noncomputable def poissonWeight (a : ℝ) (k : ℕ) : ℝ := Real.exp (-a) * (a ^ k / k.factorial)

private theorem poissonWeight_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ poissonWeight a k := by
  unfold poissonWeight; positivity

private theorem hasSum_poissonWeight_mul_pow (a θ : ℝ) :
    HasSum (fun k => poissonWeight a k * θ ^ k) (Real.exp (a * (θ - 1))) := by
  have h : HasSum (fun k : ℕ => (a * θ) ^ k / (k.factorial : ℝ)) (Real.exp (a * θ)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (a * θ)
  have h2 := h.mul_left (Real.exp (-a))
  rw [← Real.exp_add] at h2
  convert h2 using 1
  · funext k; unfold poissonWeight; rw [mul_pow]; ring
  · congr 1; ring

private theorem hasSum_poissonWeight (a : ℝ) : HasSum (poissonWeight a) 1 := by
  simpa using hasSum_poissonWeight_mul_pow a 1

-- Solutions of the backward equation of a uniform jump chain are Poisson mixtures.
private theorem hasSum_poissonWeight_mul {S : Type*} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ}
    {c : ℝ} {u : ℝ → S → ℝ}
    (hu : ∀ t s, HasDerivAt (fun t => u t s) (c * ((A *ᵥ u t) s - u t s)) t) (t : ℝ) (s : S) :
    HasSum (fun k => poissonWeight (c * t) k * (A ^ k *ᵥ u 0) s) (u t s) := by
  set N : Matrix S S ℝ := c • A - c • (1 : Matrix S S ℝ)
  have hN (v : S → ℝ) (s : S) : (N *ᵥ v) s = c * ((A *ᵥ v) s - v s) := by
    simp only [N, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- uniqueness for the linear equation
  have hconst (r : ℝ) : HasDerivAt (fun r => ∑ z, ctmcTransition N (t - r) s z * u r z) 0 r := by
    have h1 := hasDerivAt_ctmcTransition_forward N (t - r)
    have h2 (z : S) : HasDerivAt (fun r => ctmcTransition N (t - r) s z)
        (-(ctmcTransition N (t - r) * N) s z) r := by
      have h0 := ((hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 s)) z).comp r
        ((hasDerivAt_id r).const_sub t)
      exact h0.congr_deriv (by rw [mul_neg_one])
    have h3 := HasDerivAt.fun_sum (u := univ) fun z _ => (h2 z).mul (hu r z)
    refine h3.congr_deriv ?_
    have e1 : ∑ z, (ctmcTransition N (t - r) * N) s z * u r z =
        ∑ z, ctmcTransition N (t - r) s z * (N *ᵥ u r) z := by
      have := congrFun (mulVec_mulVec (u r) (ctmcTransition N (t - r)) N) s
      simpa only [mulVec, dotProduct] using this.symm
    simp only [← hN, sum_add_distrib, neg_mul, sum_neg_distrib, e1]
    ring
  have h4 := is_const_of_deriv_eq_zero (fun r => (hconst r).differentiableAt)
    (fun r => (hconst r).deriv) t 0
  have h5 : u t s = (ctmcTransition N t *ᵥ u 0) s := by
    simp only [sub_self, ctmcTransition_zero, sub_zero, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, sum_ite_eq, mem_univ, ite_true] at h4
    exact h4
  -- the exponential series
  have h6 : ctmcTransition N t = Real.exp (-(c * t)) • ctmcTransition (c • A) t := by
    rw [ctmcTransition_eq_exp_smul_uniformized N c t]
    simp only [N, sub_add_cancel]
  have h7 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • ((c * t) • A) ^ k) *ᵥ u 0)
      (ctmcTransition (c • A) t *ᵥ u 0) := by
    let := Matrix.linftyOpNormedRing (n := S) (α := ℝ)
    let := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := S) (α := ℝ)
    have h8 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((c * t) • A)
    rw [ctmcTransition_smul, ctmcTransition]
    exact h8.map (AddMonoidHom.mk' (fun X : Matrix S S ℝ => X *ᵥ u 0)
      fun X Y => Matrix.add_mulVec X Y (u 0)) (continuous_id.matrix_mulVec continuous_const)
  have h9 := (Pi.hasSum.1 h7 s).mul_left (Real.exp (-(c * t)))
  rw [h5, h6, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  refine h9.congr_fun fun k => ?_
  rw [smul_pow, smul_mulVec, smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    poissonWeight]
  ring

variable {n : ℕ} {d : Degrees n}

private theorem hasSum_walk (w : d.Matching) (t : ℝ) (x y : Fin n) :
    HasSum (fun k => poissonWeight t k * (kernel w ^ k) x y) (walk (kernel w) t x y) := by
  have h := hasSum_poissonWeight_mul (A := kernel w) (c := 1)
    (u := fun t x => walk (kernel w) t x y) (fun t x => by
      refine (hasDerivAt_walk t x y).congr_deriv ?_
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_kernel, one_mul, mulVec, dotProduct]) t x
  rw [one_mul] at h
  refine h.congr_fun fun k => ?_
  congr 1
  simp only [mulVec, dotProduct, walk, avg_zero, id_eq, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ite_true]

-- One jump of two walkers, of which one moves.
private noncomputable def pairKernel (w : d.Matching) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  fun p q => if p.1 = p.2 then (if q = p then 1 else 0) else
    1 / 2 * (if q.2 = p.2 then kernel w p.1 q.1 else 0) +
      1 / 2 * (if q.1 = p.1 then kernel w p.2 q.2 else 0)

private theorem pairKernel_mulVec (w : d.Matching) (f : Fin n × Fin n → ℝ) (x y : Fin n) :
    (pairKernel w *ᵥ f) (x, y) = if x = y then f (x, y) else
      1 / 2 * ∑ v, kernel w x v * f (v, y) + 1 / 2 * ∑ v, kernel w y v * f (x, v) := by
  by_cases hxy : x = y
  · simp [mulVec, dotProduct, pairKernel, hxy]
  · simp only [mulVec, dotProduct, pairKernel, hxy, ite_false, Fintype.sum_prod_type, add_mul,
      sum_add_distrib, mul_assoc, ← mul_sum, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    congr 2
    rw [sum_comm]
    simp

private theorem met_eq (w : d.Matching) (k : ℕ) (x y : Fin n) :
    (pairKernel w ^ k *ᵥ fun p => if p.1 = p.2 then 1 else 0) (x, y) = met w k x y := by
  induction k generalizing x y with
  | zero => simp [met]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, pairKernel_mulVec]
    simp only [ih, met]
    by_cases hxy : x = y
    · simp [hxy, met_self]
    · simp only [hxy, ite_false]
      have h1 := sum_jump_mul w x fun v => met w k v y
      have h2 := sum_jump_mul w y fun v => met w k x v
      rw [← h1, ← h2]; rfl

private theorem hasDerivAt_meet (w : d.Matching) (t : ℝ) (x y : Fin n) :
    HasDerivAt (fun t => meet (kernel w) t x y)
      (2 * ((pairKernel w *ᵥ fun p => meet (kernel w) t p.1 p.2) (x, y) -
        meet (kernel w) t x y)) t := by
  have h := hasDerivAt_avg_comp (P := kernel w) t ![x, y] fun z => if z 0 = z 1 then (1 : ℝ) else 0
  have e (t : ℝ) (a b : Fin n) : (avg (kernel w) t fun φ =>
      if (φ ∘ ![a, b]) 0 = (φ ∘ ![a, b]) 1 then (1 : ℝ) else 0) = meet (kernel w) t a b := by
    simp [meet]
  simp only [e] at h
  refine h.congr_deriv ?_
  have hm (a b : Fin n) : moveAll ![x, y] a b = ![move a b x, move a b y] := by
    funext i; fin_cases i <;> simp [moveAll]
  simp only [hm, e]
  rw [pairKernel_mulVec]
  have hself (a : Fin n) : meet (kernel w) t a a = 1 := by
    simp [meet, avg_const (kernel_nonneg w)]
  by_cases hxy : x = y
  · subst hxy
    simp [hself]
  · simp only [hxy, ite_false]
    have h0 (a : Fin n) (hax : a ≠ x) (hay : a ≠ y) : ∑ b, kernel w a b *
        (meet (kernel w) t (move a b x) (move a b y) - meet (kernel w) t x y) = 0 :=
      sum_eq_zero fun b _ => by simp [move, Ne.symm hax, Ne.symm hay]
    rw [Fintype.sum_eq_add x y hxy fun a ha => h0 a ha.1 ha.2]
    have h1 : ∑ b, kernel w x b * (meet (kernel w) t (move x b x) (move x b y) -
        meet (kernel w) t x y) = ∑ b, kernel w x b * meet (kernel w) t b y -
          meet (kernel w) t x y := by
      simp only [move, ite_true, Ne.symm hxy, ite_false, mul_sub, sum_sub_distrib, ← sum_mul,
        sum_kernel, one_mul]
    have h2 : ∑ b, kernel w y b * (meet (kernel w) t (move y b x) (move y b y) -
        meet (kernel w) t x y) = ∑ b, kernel w y b * meet (kernel w) t x b -
          meet (kernel w) t x y := by
      simp only [move, ite_true, hxy, ite_false, mul_sub, sum_sub_distrib, ← sum_mul,
        sum_kernel, one_mul]
    rw [h1, h2]; ring

private theorem hasSum_meet (w : d.Matching) (t : ℝ) (x y : Fin n) :
    HasSum (fun k => poissonWeight (2 * t) k * met w k x y) (meet (kernel w) t x y) := by
  have h := hasSum_poissonWeight_mul (A := pairKernel w) (c := 2)
    (u := fun t p => meet (kernel w) t p.1 p.2) (fun t p => hasDerivAt_meet w t p.1 p.2) t (x, y)
  refine h.congr_fun fun k => ?_
  congr 1
  rw [← met_eq]
  congr 2
  funext p
  simp [meet]

-- Comparison of the meeting probability at a time and after a number of jumps.
private theorem met_sub_le_meet (w : d.Matching) {t : ℝ} (ht : 0 ≤ t) (L : ℕ) (x y : Fin n) :
    met w L x y - 2 ^ L * Real.exp (-t) ≤ meet (kernel w) t x y := by
  have h1 := ((hasSum_poissonWeight (2 * t)).mul_right (met w L x y)).sub
    ((hasSum_poissonWeight_mul_pow (2 * t) (1 / 2)).mul_left (2 ^ L))
  have e : 1 * met w L x y - 2 ^ L * Real.exp (2 * t * (1 / 2 - 1)) =
      met w L x y - 2 ^ L * Real.exp (-t) := by ring_nf
  rw [e] at h1
  refine hasSum_le (fun k => ?_) h1 (hasSum_meet w t x y)
  have hp := poissonWeight_nonneg (by linarith : 0 ≤ 2 * t) k
  have h2 : met w L x y - 2 ^ L * (1 / 2) ^ k ≤ met w k x y := by
    by_cases hk : L ≤ k
    · have := met_mono w hk x y
      have h3 : (0 : ℝ) ≤ 2 ^ L * (1 / 2) ^ k := by positivity
      linarith
    · have h3 : (1 : ℝ) ≤ 2 ^ L * (1 / 2) ^ k := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [met_le_one w L x y, met_nonneg w k x y]
  nlinarith [mul_le_mul_of_nonneg_left h2 hp]

private theorem meet_le_met_add (w : d.Matching) {t : ℝ} (ht : 0 ≤ t) (L : ℕ) (x y : Fin n) :
    meet (kernel w) t x y ≤ met w L x y + (1 / 2) ^ L * Real.exp (2 * t) := by
  have h1 := ((hasSum_poissonWeight (2 * t)).mul_right (met w L x y)).add
    ((hasSum_poissonWeight_mul_pow (2 * t) 2).mul_left ((1 / 2) ^ L))
  have e : 1 * met w L x y + (1 / 2) ^ L * Real.exp (2 * t * (2 - 1)) =
      met w L x y + (1 / 2) ^ L * Real.exp (2 * t) := by ring_nf
  rw [e] at h1
  refine hasSum_le (fun k => ?_) (hasSum_meet w t x y) h1
  have hp := poissonWeight_nonneg (by linarith : 0 ≤ 2 * t) k
  have h2 : met w k x y ≤ met w L x y + (1 / 2) ^ L * 2 ^ k := by
    by_cases hk : k ≤ L
    · have := met_mono w hk x y
      have h3 : (0 : ℝ) ≤ (1 / 2) ^ L * 2 ^ k := by positivity
      linarith
    · have h3 : (1 : ℝ) ≤ (1 / 2) ^ L * 2 ^ k := by
        rw [one_div, inv_pow, mul_comm, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [met_le_one w k x y, met_nonneg w L x y]
  nlinarith [mul_le_mul_of_nonneg_left h2 hp]

-- Mixing in discrete time gives mixing in continuous time.
private theorem mixesBy_of_discrete (w : d.Matching) {p : Fin n → ℝ} (hp0 : ∀ y, 0 ≤ p y)
    (hp1 : ∑ y, p y = 1) {L : ℕ} {ε T : ℝ} (hT : 0 ≤ T)
    (h : ∀ k, L ≤ k → ∀ x, ∑ y, |(kernel w ^ k) x y - p y| ≤ ε) :
    MixesBy (kernel w) p T (ε + 2 * 2 ^ L * Real.exp (-T / 2)) := by
  intro t ht x
  have ht0 : 0 ≤ t := hT.trans ht
  have hε : 0 ≤ ε := (sum_nonneg fun y _ => abs_nonneg _).trans (h L le_rfl x)
  let σ (y : Fin n) : ℝ := if 0 ≤ walk (kernel w) t x y - p y then 1 else -1
  have hσ (y : Fin n) : |σ y| ≤ 1 := by simp only [σ]; split <;> simp
  have h1 (y : Fin n) : HasSum (fun k => poissonWeight t k * (σ y * ((kernel w ^ k) x y - p y)))
      |walk (kernel w) t x y - p y| := by
    have h2 := ((hasSum_walk w t x y).sub ((hasSum_poissonWeight t).mul_right (p y))).mul_left (σ y)
    have e : σ y * (walk (kernel w) t x y - 1 * p y) = |walk (kernel w) t x y - p y| := by
      rw [one_mul]; simp only [σ]; split
      · next h => rw [abs_of_nonneg h, one_mul]
      · next h => rw [abs_of_neg (not_le.1 h)]; ring
    rw [e] at h2
    exact h2.congr_fun fun k => by ring
  have h2 := hasSum_sum fun y (_ : y ∈ (univ : Finset (Fin n))) => h1 y
  have h3 := ((hasSum_poissonWeight t).mul_right ε).add
    ((hasSum_poissonWeight_mul_pow t (1 / 2)).mul_left (2 * 2 ^ L))
  have hle := hasSum_le (fun k => ?_) h2 h3
  · refine hle.trans ?_
    rw [one_mul]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
      (by positivity))
  · have hpk := poissonWeight_nonneg ht0 k
    rw [← mul_sum]
    have h4 : ∑ y, σ y * ((kernel w ^ k) x y - p y) ≤ ∑ y, |(kernel w ^ k) x y - p y| := by
      refine sum_le_sum fun y _ => (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hσ y)
    have h5 : ∑ y, |(kernel w ^ k) x y - p y| ≤ ε + 2 * 2 ^ L * (1 / 2) ^ k := by
      by_cases hk : L ≤ k
      · have h6 : (0 : ℝ) ≤ 2 * 2 ^ L * (1 / 2) ^ k := by positivity
        linarith [h k hk x]
      · have h6 : (1 : ℝ) ≤ 2 ^ L * (1 / 2) ^ k := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have h7 : ∑ y, |(kernel w ^ k) x y - p y| ≤ ∑ y, ((kernel w ^ k) x y + p y) :=
          sum_le_sum fun y _ => by
            have a1 := kernel_pow_nonneg w k x y
            have a2 := hp0 y
            rw [abs_le]; constructor <;> linarith
        rw [sum_add_distrib, sum_kernel_pow, hp1] at h7
        linarith
    have h8 := mul_le_mul_of_nonneg_left (h4.trans h5) hpk
    linarith

end JumpChain

/-!
## The separation rate of a mixing walk

For a walk that mixes by time `s`, the separation rate of two stationary walkers is read off the
averaged coincidence probabilities `avgPair w s (diag (escape w L))`.
-/

section RateBounds

open Finset Matrix

variable {n : ℕ} {d : Degrees n} {w : d.Matching} {p : Fin n → ℝ}

private theorem escape_eq_sum (w : d.Matching) (L : ℕ) (x : Fin n) :
    escape w L x = ∑ y, kernel w x y * (1 - met w L x y) :=
  (sum_jump_mul w x fun y => 1 - met w L x y).symm

-- Squares of stationary masses are close to products of transition probabilities.
private theorem abs_sum_sq_mul_sub_avgPair_le (hn : 0 < n) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    {s : ℕ} {ε : ℝ} (h : ∀ x, ∑ y, |(kernel w ^ s) x y - p y| ≤ ε) {g : Fin n → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    |∑ x, p x ^ 2 * g x - avgPair w s (diag g)| ≤ 2 * ε := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hple (x : Fin n) : p x ≤ 1 := by
    rw [← hp1]; exact single_le_sum (fun y _ => hp0 y) (mem_univ x)
  have hPle (u x : Fin n) : (kernel w ^ s) u x ≤ 1 := by
    rw [← sum_kernel_pow w s u]
    exact single_le_sum (fun y _ => kernel_pow_nonneg w s u y) (mem_univ x)
  have key (u v : Fin n) : |∑ x, p x ^ 2 * g x - pairMean w s (diag g) u v| ≤ 2 * ε := by
    rw [pairMean_diag_eq, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ x, (|(kernel w ^ s) u x - p x| + |(kernel w ^ s) v x - p x|) := by
          refine sum_le_sum fun x _ => ?_
          have e : p x ^ 2 * g x - (kernel w ^ s) u x * (kernel w ^ s) v x * g x =
              -(((kernel w ^ s) u x - p x) * p x + ((kernel w ^ s) v x - p x) *
                (kernel w ^ s) u x) * g x := by ring
          rw [e, abs_mul, abs_neg, abs_of_nonneg (hg0 x)]
          refine (mul_le_of_le_one_right (abs_nonneg _) (hg1 x)).trans ?_
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg (hp0 x)]
            exact mul_le_of_le_one_right (abs_nonneg _) (hple x)
          · rw [abs_mul, abs_of_nonneg (kernel_pow_nonneg w s u x)]
            exact mul_le_of_le_one_right (abs_nonneg _) (hPle u x)
      _ ≤ _ := by
          rw [sum_add_distrib]; linarith [h u, h v]
  have e1 : ∑ x, p x ^ 2 * g x - avgPair w s (diag g) =
      1 / (n : ℝ) ^ 2 * ∑ u : Fin n, ∑ v : Fin n,
        (∑ x, p x ^ 2 * g x - pairMean w s (diag g) u v) := by
    simp only [avgPair, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [e1, abs_mul, abs_of_nonneg (by positivity)]
  have h2 : |∑ u : Fin n, ∑ v : Fin n, (∑ x, p x ^ 2 * g x - pairMean w s (diag g) u v)| ≤
      n * (n * (2 * ε)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun u _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun v _ => key u v)).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ ≤ 1 / (n : ℝ) ^ 2 * (n * (n * (2 * ε))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp

private theorem sum_sq_le_one (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) : ∑ x, p x ^ 2 ≤ 1 := by
  calc _ ≤ ∑ x, p x := sum_le_sum fun x _ => by
        have : p x ≤ 1 := by rw [← hp1]; exact single_le_sum (fun y _ => hp0 y) (mem_univ x)
        rw [sq]; exact mul_le_of_le_one_right (hp0 x) this
    _ = 1 := hp1

private theorem rate_le_escape (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) {t : ℝ} (ht : 0 ≤ t)
    (L : ℕ) :
    rate (kernel w) p t ≤
      2 * ∑ x, p x ^ 2 * escape w L x + 2 * (2 ^ L * Real.exp (-t)) := by
  have hc : 0 ≤ 2 ^ L * Real.exp (-t) := by positivity
  have h1 (x : Fin n) : ∑ y, kernel w x y * (1 - meet (kernel w) t x y) ≤
      escape w L x + 2 ^ L * Real.exp (-t) := by
    have h2 : escape w L x + 2 ^ L * Real.exp (-t) =
        ∑ y, kernel w x y * (1 - met w L x y + 2 ^ L * Real.exp (-t)) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, sum_kernel, one_mul, escape_eq_sum]
    rw [h2]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (by linarith [met_sub_le_meet w ht L x y]) (kernel_nonneg w x y)
  have h3 : ∑ x, p x ^ 2 * ∑ y, kernel w x y * (1 - meet (kernel w) t x y) ≤
      ∑ x, p x ^ 2 * escape w L x + (∑ x, p x ^ 2) * (2 ^ L * Real.exp (-t)) := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (h1 x) (sq_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right (sum_sq_le_one hp0 hp1) hc
  unfold rate
  linarith

private theorem escape_le_rate (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) {t : ℝ} (ht : 0 ≤ t)
    (L : ℕ) :
    2 * ∑ x, p x ^ 2 * escape w L x - 2 * ((1 / 2) ^ L * Real.exp (2 * t)) ≤
      rate (kernel w) p t := by
  have hc : 0 ≤ (1 / 2) ^ L * Real.exp (2 * t) := by positivity
  have h1 (x : Fin n) : escape w L x ≤ ∑ y, kernel w x y * (1 - meet (kernel w) t x y) +
      (1 / 2) ^ L * Real.exp (2 * t) := by
    have h2 : ∑ y, kernel w x y * (1 - meet (kernel w) t x y) + (1 / 2) ^ L * Real.exp (2 * t) =
        ∑ y, kernel w x y * (1 - meet (kernel w) t x y + (1 / 2) ^ L * Real.exp (2 * t)) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, sum_kernel, one_mul]
    rw [h2, escape_eq_sum]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (by linarith [meet_le_met_add w ht L x y]) (kernel_nonneg w x y)
  have h3 : ∑ x, p x ^ 2 * escape w L x ≤
      ∑ x, p x ^ 2 * ∑ y, kernel w x y * (1 - meet (kernel w) t x y) +
        (∑ x, p x ^ 2) * ((1 / 2) ^ L * Real.exp (2 * t)) := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (h1 x) (sq_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right (sum_sq_le_one hp0 hp1) hc
  unfold rate
  linarith

-- The consequences for the separation rate of a graph on which the averaged coincidence
-- probabilities are close to their means.
private theorem rate_bounds (hn : 0 < n) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) {s : ℕ} {ε : ℝ}
    (h : ∀ x, ∑ y, |(kernel w ^ s) x y - p y| ≤ ε) {T : ℝ} (hT : 0 ≤ T) {L₁ L₂ : ℕ} {q δ : ℝ}
    (h1 : |avgPair w s (diag (escape w L₁)) - q| ≤ δ)
    (h2 : avgPair w s (diag (escape w L₁)) - avgPair w s (diag (escape w L₂)) ≤ δ) {ξ : ℝ}
    (hξ1 : 2 ^ L₁ * Real.exp (-T) ≤ ξ) (hξ2 : (1 / 2) ^ L₂ * Real.exp (2 * (T + T)) ≤ ξ) :
    |rate (kernel w) p T - 2 * q| ≤ 4 * δ + 4 * ε + 2 * ξ ∧
      rate (kernel w) p T - rate (kernel w) p (T + T) ≤ 2 * δ + 8 * ε + 4 * ξ := by
  have a1 := abs_le.1 (abs_sum_sq_mul_sub_avgPair_le hn hp0 hp1 h (g := escape w L₁)
    (fun x => (escape_bounds w L₁ x).1) fun x => (escape_bounds w L₁ x).2)
  have a2 := abs_le.1 (abs_sum_sq_mul_sub_avgPair_le hn hp0 hp1 h (g := escape w L₂)
    (fun x => (escape_bounds w L₂ x).1) fun x => (escape_bounds w L₂ x).2)
  have a3 := rate_le_escape (w := w) hp0 hp1 hT L₁
  have a4 := escape_le_rate (w := w) hp0 hp1 hT L₂
  have a5 := escape_le_rate (w := w) hp0 hp1 (add_nonneg hT hT) L₂
  have a6 : (1 / 2 : ℝ) ^ L₂ * Real.exp (2 * T) ≤ (1 / 2) ^ L₂ * Real.exp (2 * (T + T)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have a7 := abs_le.1 h1
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  refine ⟨?_, by linarith⟩
  rw [abs_le]; constructor <;> linarith

end RateBounds

/-!
## Orders of magnitude up to logarithms

`Small c f` says that `f k` is at most a power of the logarithm of `k + 1` divided by
`(k + 1) ^ c`. Markov's inequality turns such bounds for means over matchings into properties
that hold with high probability.
-/

section PolyLog

open Finset Filter
open scoped Topology ENNReal

-- The number of binary digits of the number of vertices, up to a constant.
private def bits (k : ℕ) : ℕ := Nat.clog 2 (k + 1) + 1

private theorem one_le_bits (k : ℕ) : 1 ≤ bits k := Nat.le_add_left _ _

private theorem size_le_two_pow_bits (k : ℕ) : ((k : ℝ) + 1) ≤ 2 ^ bits k := by
  have h1 : k + 1 ≤ 2 ^ Nat.clog 2 (k + 1) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Nat.clog 2 (k + 1) ≤ 2 ^ bits k :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
  exact_mod_cast h1.trans h2

private theorem two_pow_bits_le (k : ℕ) : (2 : ℝ) ^ bits k ≤ 4 * ((k : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [bits]; norm_num
  · have h1 := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < k + 1)
    have h3 : 1 ≤ Nat.clog 2 (k + 1) := Nat.clog_pos (by norm_num) (by omega)
    have h2 : 2 ^ bits k = 4 * 2 ^ (Nat.clog 2 (k + 1)).pred := by
      have e : bits k = (Nat.clog 2 (k + 1)).pred + 2 := by
        simp only [bits, Nat.pred_eq_sub_one]; omega
      rw [e, pow_add]; ring
    have h4 : 2 ^ bits k ≤ 4 * (k + 1) := by rw [h2]; omega
    exact_mod_cast h4

private theorem tendsto_bits : Tendsto bits atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [eventually_ge_atTop (2 ^ N)] with k hk
  by_contra hlt
  have h1 := size_le_two_pow_bits k
  have h2 : (2 : ℝ) ^ bits k ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : ((2 ^ N : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  push_cast at h3
  linarith

-- At most a power of the logarithm divided by the `c`-th power of the size.
private def Small (c : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ (e : ℕ) (A : ℝ), 0 ≤ A ∧
    ∀ᶠ k in atTop, |f k| ≤ A * (bits k : ℝ) ^ e * ((k : ℝ) + 1) ^ (-c)

variable {c c' : ℝ} {f g : ℕ → ℝ}

private theorem one_le_bits_real (k : ℕ) : (1 : ℝ) ≤ bits k := by exact_mod_cast one_le_bits k

private theorem size_pos (k : ℕ) : (0 : ℝ) < (k : ℝ) + 1 := by positivity

private theorem one_le_size (k : ℕ) : (1 : ℝ) ≤ (k : ℝ) + 1 := by
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

private theorem Small.of_le (hg : Small c g) (h : ∀ᶠ k in atTop, |f k| ≤ |g k|) : Small c f := by
  obtain ⟨e, A, hA, hk⟩ := hg
  exact ⟨e, A, hA, by filter_upwards [hk, h] with k h1 h2 using h2.trans h1⟩

private theorem Small.weaken (hf : Small c f) (h : c' ≤ c) : Small c' f := by
  obtain ⟨e, A, hA, hk⟩ := hf
  refine ⟨e, A, hA, ?_⟩
  filter_upwards [hk] with k h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow_of_exponent_le (one_le_size k) (by linarith)

private theorem Small.add (hf : Small c f) (hg : Small c g) : Small c fun k => f k + g k := by
  obtain ⟨e, A, hA, h1⟩ := hf
  obtain ⟨e', A', hA', h2⟩ := hg
  refine ⟨max e e', A + A', by positivity, ?_⟩
  filter_upwards [h1, h2] with k h1 h2
  have hb := one_le_bits_real k
  have hs : 0 ≤ ((k : ℝ) + 1) ^ (-c) := Real.rpow_nonneg (size_pos k).le _
  have b1 : (bits k : ℝ) ^ e ≤ (bits k : ℝ) ^ max e e' := pow_le_pow_right₀ hb (le_max_left _ _)
  have b2 : (bits k : ℝ) ^ e' ≤ (bits k : ℝ) ^ max e e' := pow_le_pow_right₀ hb (le_max_right _ _)
  calc _ ≤ |f k| + |g k| := abs_add_le _ _
    _ ≤ A * (bits k : ℝ) ^ max e e' * ((k : ℝ) + 1) ^ (-c) +
        A' * (bits k : ℝ) ^ max e e' * ((k : ℝ) + 1) ^ (-c) :=
        add_le_add (h1.trans (by gcongr)) (h2.trans (by gcongr))
    _ = _ := by ring

private theorem Small.mul (hf : Small c f) (hg : Small c' g) : Small (c + c') fun k => f k * g k :=
    by
  obtain ⟨e, A, hA, h1⟩ := hf
  obtain ⟨e', A', hA', h2⟩ := hg
  refine ⟨e + e', A * A', by positivity, ?_⟩
  filter_upwards [h1, h2] with k h1 h2
  rw [abs_mul]
  refine (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)).trans (le_of_eq ?_)
  rw [neg_add, Real.rpow_add (size_pos k), pow_add]; ring

private theorem small_const (A : ℝ) : Small 0 fun _ => A :=
  ⟨0, |A|, abs_nonneg _, by simp⟩

private theorem small_bits : Small 0 fun k => (bits k : ℝ) :=
  ⟨1, 1, zero_le_one, Eventually.of_forall fun k => by simp⟩

private theorem Small.const_mul (A : ℝ) (hf : Small c f) : Small c fun k => A * f k := by
  simpa using (small_const A).mul hf

private theorem Small.pow (hf : Small 0 f) (j : ℕ) : Small 0 fun k => f k ^ j := by
  induction j with
  | zero => simpa using small_const 1
  | succ j ih => simpa [pow_succ] using ih.mul hf

private theorem small_rpow (c : ℝ) : Small c fun k => ((k : ℝ) + 1) ^ (-c) :=
  ⟨0, 1, zero_le_one, Eventually.of_forall fun k => by
    rw [abs_of_nonneg (Real.rpow_nonneg (size_pos k).le _)]; simp⟩

private theorem small_inv : Small 1 fun k => 1 / ((k : ℝ) + 1) := by
  have h := small_rpow 1
  refine h.of_le (Eventually.of_forall fun k => le_of_eq ?_)
  rw [Real.rpow_neg_one, one_div]

private theorem small_size : Small (-1) fun k => (k : ℝ) + 1 := by
  have h := small_rpow (-1)
  refine h.of_le (Eventually.of_forall fun k => le_of_eq ?_)
  rw [neg_neg, Real.rpow_one]

private theorem Small.tendsto_zero (hf : Small c f) (hc : 0 < c) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨e, A, hA, h1⟩ := hf
  set r : ℝ := 2 ^ (-c)
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one e
    (by rwa [abs_of_pos hr0] : |r| < 1)).comp tendsto_bits
  have h3 := h2.const_mul (A * 4 ^ c)
  rw [mul_zero] at h3
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [h1] with k h1
  rw [Real.norm_eq_abs]
  refine h1.trans ?_
  have h4 : ((k : ℝ) + 1) ^ (-c) ≤ 4 ^ c * r ^ bits k := by
    have h5 : (2 : ℝ) ^ bits k / 4 ≤ (k : ℝ) + 1 := by
      rw [div_le_iff₀ (by norm_num)]; linarith [two_pow_bits_le k]
    calc ((k : ℝ) + 1) ^ (-c) ≤ ((2 : ℝ) ^ bits k / 4) ^ (-c) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h5 (by linarith)
      _ = 4 ^ c * r ^ bits k := by
          rw [Real.div_rpow (by positivity) (by norm_num),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num),
            mul_comm (bits k : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
          ring
  calc _ ≤ A * (bits k : ℝ) ^ e * (4 ^ c * r ^ bits k) := by gcongr
    _ = _ := by simp only [Function.comp_apply]; ring

private theorem half_pow_bits_le (k : ℕ) : (1 / 2 : ℝ) ^ bits k ≤ 1 / ((k : ℝ) + 1) := by
  rw [one_div, inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (size_pos k) (size_le_two_pow_bits k)

/-! ### Markov's inequality over matchings -/

private theorem typical_of_small {d : (k : ℕ) → Degrees (k + 1)}
    {G : (k : ℕ) → (d k).Matching → ℝ} (hG : ∀ k w, 0 ≤ G k w) {τ : ℕ → ℝ}
    (hτ : ∀ᶠ k in atTop, 0 < τ k)
    (h : Tendsto (fun k => condMean (∅ : Explored (d k)) (G k) / τ k) atTop (𝓝 0)) :
    Typical d fun k w => G k w ≤ τ k := by
  classical
  have h2 := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hτ] with k hk
  have he : extensions (∅ : Explored (d k)) = univ := by simp [extensions]
  rw [Degrees.matchingLaw, PMF.toOuterMeasure_uniformFintype_apply]
  set N : ℝ := (Fintype.card (d k).Matching : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have h3 : ((Fintype.card {w : (d k).Matching | ¬ G k w ≤ τ k} : ℕ) : ℝ) * τ k ≤
      ∑ w, G k w := by
    have hc : Fintype.card {w : (d k).Matching | ¬ G k w ≤ τ k} =
        (univ.filter fun w => ¬ G k w ≤ τ k).card := by
      rw [← Set.toFinset_card]; congr 1; ext w; simp
    rw [hc, ← nsmul_eq_mul]
    calc _ ≤ ∑ w ∈ univ.filter fun w => ¬ G k w ≤ τ k, G k w :=
          card_nsmul_le_sum _ _ _ fun w hw => (not_le.1 (mem_filter.1 hw).2).le
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun w => hG k w
  have h4 : ((Fintype.card {w : (d k).Matching | ¬ G k w ≤ τ k} : ℕ) : ℝ) / N ≤
      condMean (∅ : Explored (d k)) (G k) / τ k := by
    rw [condMean, he, card_univ, div_div, div_le_div_iff₀ hN (by positivity)]
    calc _ = ((Fintype.card {w : (d k).Matching | ¬ G k w ≤ τ k} : ℕ) : ℝ) * τ k * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 hN.le
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h4)
  rw [ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

end PolyLog

/-!
## Time scales for bounded degrees

The mixing time `mixTime C E k` and the other time scales used for graphs with `k + 1` vertices
and degrees at most `C` are bounded by powers of the logarithm of the number of vertices.
-/

section Parameters

open Finset Filter
open scoped Topology

private def halves (k : ℕ) : ℕ := Nat.clog 2 (bits k)

-- The number of steps in which every vertex reaches the complement of a set of `bits k ^ E`
-- vertices.
private def hopLen (E k : ℕ) : ℕ := 2 * E * halves k + 1

-- The reciprocal of the probability of a path of that length.
private def invHop (C E k : ℕ) : ℕ := C ^ hopLen E k

-- The mixing time.
private def mixTime (C E k : ℕ) : ℕ := (hopLen E k + 2 * bits k) * (6 * bits k * invHop C E k)

private theorem bits_le_two_pow_halves (k : ℕ) : bits k ≤ 2 ^ halves k := Nat.le_pow_clog
    (by norm_num) _

private theorem two_pow_halves_le (k : ℕ) : 2 ^ halves k ≤ 2 * bits k := by
  rcases (one_le_bits k).eq_or_lt with h | h
  · simp [halves, ← h]
  · have h1 := Nat.pow_pred_clog_lt_self 2 h
    have h3 : 1 ≤ halves k := Nat.clog_pos (by norm_num) h
    have e : halves k = (Nat.clog 2 (bits k)).pred + 1 := by
      simp only [halves, Nat.pred_eq_sub_one] at h3 ⊢; omega
    rw [e, pow_succ]; omega

private theorem halves_le (k : ℕ) : halves k ≤ bits k :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

private theorem tendsto_halves : Tendsto halves atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [tendsto_bits.eventually_ge_atTop (2 ^ N)] with k hk
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (hk.trans (bits_le_two_pow_halves k))

private theorem hop_growth (E k : ℕ) : bits k ^ E * 2 ^ hopLen E k < 3 ^ hopLen E k := by
  have h1 : bits k ^ E ≤ 2 ^ (E * halves k) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (bits_le_two_pow_halves k) E
  have h2 : 2 ^ hopLen E k = 4 ^ (E * halves k) * 2 := by
    rw [hopLen, pow_succ, mul_assoc, pow_mul]; norm_num
  have h3 : 3 ^ hopLen E k = 9 ^ (E * halves k) * 3 := by
    rw [hopLen, pow_succ, mul_assoc, pow_mul]; norm_num
  rw [h2, h3]
  calc bits k ^ E * (4 ^ (E * halves k) * 2) ≤ 2 ^ (E * halves k) * (4 ^ (E * halves k) * 2) :=
        Nat.mul_le_mul_right _ h1
    _ = 8 ^ (E * halves k) * 2 := by rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ 9 ^ (E * halves k) * 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
    _ < 9 ^ (E * halves k) * 3 := by
        have : 0 < 9 ^ (E * halves k) := by positivity
        omega

private theorem eventually_hopLen_le (E : ℕ) : ∀ᶠ k in atTop, hopLen E k ≤ bits k := by
  have h1 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
    (by norm_num [abs_of_pos] : |(1 / 2 : ℝ)| < 1)).comp tendsto_halves
  have h2 := h1.const_mul (2 * (2 * (E : ℝ) + 1))
  rw [mul_zero] at h2
  filter_upwards [h2.eventually_le_const one_pos, tendsto_halves.eventually_ge_atTop 1] with k hk h3
  simp only [Function.comp_apply, pow_one, one_div, inv_pow] at hk
  have h4 : (0 : ℝ) < 2 ^ halves k := by positivity
  have h5 : 2 * (2 * (E : ℝ) + 1) * halves k ≤ 2 ^ halves k := by
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_one h4] at hk
    exact hk
  have h6 : 2 * ((2 * E + 1) * halves k) ≤ 2 ^ halves k := by
    have : ((2 * ((2 * E + 1) * halves k) : ℕ) : ℝ) ≤ ((2 ^ halves k : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have h7 := two_pow_halves_le k
  unfold hopLen
  nlinarith

private theorem small_nat_of_le {f g : ℕ → ℕ} (hg : Small 0 fun k => (g k : ℝ))
    (h : ∀ k, f k ≤ g k) :
    Small 0 fun k => (f k : ℝ) :=
  hg.of_le (Eventually.of_forall fun k => by
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast h k)

private theorem small_halves : Small 0 fun k => (halves k : ℝ) :=
    small_nat_of_le small_bits halves_le

private theorem small_hopLen (E : ℕ) : Small 0 fun k => (hopLen E k : ℝ) := by
  have h := (small_halves.const_mul (2 * (E : ℝ))).add (small_const 1)
  refine h.of_le (Eventually.of_forall fun k => le_of_eq ?_)
  simp [hopLen]

private theorem small_invHop (C E : ℕ) : Small 0 fun k => (invHop C E k : ℝ) := by
  have h := ((small_bits.const_mul 2).pow (2 * C * E)).const_mul (C : ℝ)
  refine h.of_le (Eventually.of_forall fun k => ?_)
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
  have h1 : invHop C E k ≤ C * (2 * bits k) ^ (2 * C * E) := by
    calc invHop C E k = (C ^ halves k) ^ (2 * E) * C := by
          rw [invHop, hopLen, pow_succ, ← pow_mul]; ring_nf
      _ ≤ ((2 ^ C) ^ halves k) ^ (2 * E) * C := by
          refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left ?_ _) _)
          exact Nat.lt_two_pow_self.le
      _ = C * (2 ^ halves k) ^ (2 * C * E) := by
          rw [mul_comm]; congr 1; simp only [← pow_mul]; ring_nf
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (two_pow_halves_le k) _)
  exact_mod_cast h1

private theorem small_mixTime (C E : ℕ) : Small 0 fun k => (mixTime C E k : ℝ) := by
  have h := ((small_hopLen E).add (small_bits.const_mul 2)).mul
    ((small_bits.const_mul 6).mul (small_invHop C E))
  simp only [add_zero] at h
  refine h.of_le (Eventually.of_forall fun k => le_of_eq ?_)
  simp [mixTime]

private theorem bits_le_mixTime {C : ℕ} (hC : 1 ≤ C) (E k : ℕ) : 12 * bits k ≤ mixTime C E k := by
  have h1 := one_le_bits k
  have h2 : 1 ≤ invHop C E k := Nat.one_le_pow _ _ hC
  have h3 : 2 ≤ hopLen E k + 2 * bits k := by omega
  have h4 : 6 * bits k ≤ 6 * bits k * invHop C E k := Nat.le_mul_of_pos_right _ h2
  calc 12 * bits k = 2 * (6 * bits k) := by ring
    _ ≤ _ := Nat.mul_le_mul h3 h4

private theorem Small.eventually_le_one {c : ℝ} {f : ℕ → ℝ} (hf : Small c f) (hc : 0 < c) :
    ∀ᶠ k in atTop, f k ≤ 1 := (hf.tendsto_zero hc).eventually_le_const one_pos

-- Collision probabilities for explored parts of logarithmic size.
private theorem eventually_lt_sum_outDeg {d : (k : ℕ) → Degrees (k + 1)}
    (hd : ∀ k x, 2 ≤ (d k).outDeg x)
    {N : ℕ → ℕ} (hN : Small 0 fun k => (N k : ℝ)) :
    ∀ᶠ k in atTop, N k ≤ k + 1 ∧ N k < ∑ x, (d k).outDeg x := by
  have h1 := hN.mul small_inv
  rw [zero_add] at h1
  filter_upwards [h1.eventually_le_one one_pos] with k hk
  have h2 : (N k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    rw [mul_one_div, div_le_one (size_pos k)] at hk
    push_cast; exact hk
  have h3 : N k ≤ k + 1 := by exact_mod_cast h2
  have h4 : ∑ _x : Fin (k + 1), 2 ≤ ∑ x, (d k).outDeg x := sum_le_sum fun x _ => hd k x
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h4
  exact ⟨h3, by omega⟩

private theorem small_collisionBound {d : (k : ℕ) → Degrees (k + 1)}
    (hd : ∀ k x, 2 ≤ (d k).outDeg x)
    (C : ℕ) {N : ℕ → ℕ} (hN : Small 0 fun k => (N k : ℝ)) :
    Small 1 fun k => collisionBound (d k) C (N k) := by
  have h := (((hN.const_mul 2).add (small_const 2)).const_mul (C : ℝ)).mul small_inv
  rw [zero_add] at h
  refine h.of_le ?_
  filter_upwards [eventually_lt_sum_outDeg hd hN] with k hk
  have h1 := two_mul_le_edges (hd k)
  have h2 : (N k : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hk.1
  push_cast at h1
  rw [abs_of_nonneg (collisionBound_nonneg hk.2), abs_of_nonneg (by positivity), collisionBound,
    mul_one_div]
  exact div_le_div_of_nonneg_left (by positivity) (size_pos k) (by
    have h3 : ((∑ x, (d k).outDeg x : ℕ) : ℝ) = (d k).edges := rfl
    rw [h3]; linarith)

-- Exponentials of multiples of `bits k`.
private theorem small_half_pow {N : ℕ → ℕ} (j : ℕ) (hN : ∀ k, j * bits k ≤ N k) :
    Small j fun k => (1 / 2 : ℝ) ^ N k := by
  refine (small_rpow j).of_le (Eventually.of_forall fun k => ?_)
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (Real.rpow_nonneg (size_pos k).le _)]
  calc (1 / 2 : ℝ) ^ N k ≤ (1 / 2) ^ (j * bits k) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (hN k)
    _ = ((1 / 2) ^ bits k) ^ j := by rw [mul_comm, pow_mul]
    _ ≤ (1 / ((k : ℝ) + 1)) ^ j := pow_le_pow_left₀ (by positivity) (half_pow_bits_le k) j
    _ = _ := by rw [Real.rpow_neg (size_pos k).le, Real.rpow_natCast, one_div, inv_pow]

-- The separation probability as an observable of a short exploration.
private theorem escapeSetup {n : ℕ} [NeZero n] {d : Degrees n} {C h : ℕ} (hC : ∀ x, d.inDeg x ≤ C)
    (hC1 : 1 ≤ C) (hd : ∀ x, 2 ≤ d.outDeg x) (hh : 2 * h < ∑ x, d.outDeg x) {L : ℕ}
    (hL : L + 1 ≤ h) :
    PairSetup d C h (fun w x => escape w L x) (sepLimit d)
      ((3 / 4) ^ L + (3 * L + 2) * collisionBound d C (2 * h)) where
  inDeg_le := hC
  one_le := hC1
  size := by omega
  nonneg w x := (escape_bounds w L x).1
  le_one w x := (escape_bounds w L x).2
  limit_nonneg x := (sepLimit_bounds hd x).1
  limit_le_one x := (sepLimit_bounds hd x).2
  err_nonneg := by have := collisionBound_nonneg (C := C) hh; positivity
  approx H x hH hcard hx :=
    abs_condMean_escape_le hC hC1 hh hd L hH (by omega) hx

end Parameters

/-!
## Properties of a typical matching

With probability tending to one, few vertices have rows far from a fixed row, small sets expand,
and the averaged coincidence probabilities are close to their means.
-/

section TypicalGraph

open Finset Filter
open scoped Topology

variable {d : (k : ℕ) → Degrees (k + 1)} {C : ℕ}

private theorem small_inv_cast : Small 1 fun k => 1 / ((k + 1 : ℕ) : ℝ) := by
  simpa using small_inv

private theorem Small.congr {c c' : ℝ} {f : ℕ → ℝ} (hf : Small c f) (h : c = c') : Small c' f :=
    h ▸ hf

-- A mean of smaller order than the threshold.
private theorem typical_of_small_mean {G : (k : ℕ) → (d k).Matching → ℝ} (hG : ∀ k w, 0 ≤ G k w)
    {B : ℕ → ℝ} {c c' : ℝ} (hB : Small c B)
    (h : ∀ᶠ k in atTop, condMean (∅ : Explored (d k)) (G k) ≤ B k) (hc : c' < c) :
    Typical d fun k w => G k w ≤ ((k : ℝ) + 1) ^ (-c') := by
  have hpos (k : ℕ) : 0 < ((k : ℝ) + 1) ^ (-c') := Real.rpow_pos_of_pos (size_pos k) _
  refine typical_of_small hG (Eventually.of_forall hpos) ?_
  have h1 := (hB.mul (small_rpow (-c'))).tendsto_zero (by linarith)
  refine squeeze_zero' (Eventually.of_forall fun k =>
    div_nonneg (condMean_nonneg _ (hG k)) (hpos k).le) ?_ h1
  filter_upwards [h] with k hk
  rw [div_eq_mul_inv, ← Real.rpow_neg (size_pos k).le]
  exact mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (size_pos k).le _)

private theorem Typical.mono {P Q : (k : ℕ) → (d k).Matching → Prop} (h : Typical d P)
    (hPQ : ∀ᶠ k in atTop, ∀ w, P k w → Q k w) : Typical d Q := by
  rw [typical_iff_eventually] at h ⊢
  filter_upwards [h, (tendsto_fst_typicalFilter d).eventually hPQ] with z h1 h2 using h2 z.2 h1

/-! ### Few bad starting vertices -/

private theorem exists_typical_badStarts (hin : ∀ k x, (d k).inDeg x ≤ C) (hC : 1 ≤ C)
    (hd : ∀ k x, 2 ≤ (d k).outDeg x) :
    ∃ E : ℕ, Typical d fun k w =>
      (badStarts w 0 (2 * bits k) (bits k)).card ≤ bits k ^ E := by
  have hN : Small 0 fun k => ((6 * bits k : ℕ) : ℝ) := by
    simpa using small_bits.const_mul 6
  have hκ := small_collisionBound hd C hN
  set κ : ℕ → ℝ := fun k => collisionBound (d k) C (6 * bits k)
  let B (k : ℕ) : ℝ := 1 + ((k : ℝ) + 1) * ((bits k + 1) * (16 * ((k : ℝ) + 1) *
    (10 * (1 / 2) ^ (2 * bits k) + 200 * (3 * bits k) ^ 3 * (κ k * κ k))))
  have hB : Small 0 B := by
    have h1 := (small_half_pow (N := fun k => 2 * bits k) 2 fun k => le_rfl).const_mul 10
    have h2 := (((small_bits.const_mul 3).pow 3).const_mul 200).mul (hκ.mul hκ)
    have h3 := h1.add (h2.congr (by norm_num : (0 : ℝ) + (1 + 1) = ((2 : ℕ) : ℝ)))
    have h4 := (small_bits.add (small_const 1)).mul ((small_size.const_mul 16).mul h3)
    have h5 := (small_size.mul h4).congr (by norm_num : (-1 : ℝ) + (0 + (-1 + ((2 : ℕ) : ℝ))) = 0)
    exact (small_const 1).add h5
  obtain ⟨e, A, hA, hBe⟩ := hB
  refine ⟨e + 1, ?_⟩
  have h : Typical d fun k w =>
      ((badStarts w 0 (2 * bits k) (bits k)).card : ℝ) ≤ (bits k : ℝ) ^ (e + 1) := by
    refine typical_of_small (fun _ _ => Nat.cast_nonneg _)
      (Eventually.of_forall fun k => by have := one_le_bits_real k; positivity) ?_
    have hlim : Tendsto (fun k => A / (bits k : ℝ)) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp tendsto_bits).const_div_atTop A
    refine squeeze_zero' (Eventually.of_forall fun k =>
      div_nonneg (condMean_nonneg _ fun _ => Nat.cast_nonneg _) (by positivity)) ?_ hlim
    have hRκ := ((small_bits.const_mul 3).mul hκ).eventually_le_one (by norm_num)
    filter_upwards [hBe, hRκ, eventually_lt_sum_outDeg hd hN] with k h1 h2 h3
    have hb := one_le_bits_real k
    have hb1 := one_le_bits k
    have h4 := condMean_card_badStarts_le (hin k) hC h3.2 (hd k) (R := 3 * bits k) (J := bits k)
      (r := 2 * bits k) (by omega) (by omega) (by omega) (by push_cast; exact h2) 0
    have h5 : condMean (∅ : Explored (d k)) (fun w =>
        ((badStarts w 0 (2 * bits k) (bits k)).card : ℝ)) ≤ A * (bits k : ℝ) ^ e := by
      refine h4.trans (le_trans ?_ ((le_abs_self _).trans h1 |>.trans (le_of_eq ?_)))
      · refine le_of_eq ?_
        simp only [B, κ]; push_cast; ring
      · simp
    rw [div_le_div_iff₀ (by positivity) (by linarith), pow_succ]
    calc _ ≤ A * (bits k : ℝ) ^ e * bits k := mul_le_mul_of_nonneg_right h5 (by linarith)
      _ = _ := by ring
  exact h.mono (Eventually.of_forall fun k w hw => by exact_mod_cast hw)

/-! ### Expansion -/

private theorem typical_not_trapped (hin : ∀ k x, (d k).inDeg x ≤ C)
    (hd : ∀ k x, 2 ≤ (d k).outDeg x)
    (E : ℕ) : Typical d fun k w => ¬ ∃ A B : Finset (Fin (k + 1)), A.Nonempty ∧
      A.card ≤ bits k ^ E ∧ 2 * B.card ≤ 3 * A.card ∧ Trapped w A B := by
  classical
  have hK : Small 0 fun k => ((2 * bits k ^ E : ℕ) : ℝ) := by
    simpa using (small_bits.pow E).const_mul 2
  let t (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (-(3 / 10) : ℝ)
  have ht0 (k : ℕ) : 0 ≤ t k := Real.rpow_nonneg (size_pos k).le _
  have ht1 (k : ℕ) : t k ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_size k) (by norm_num)
  have htp (k j : ℕ) : t k ^ j = ((k : ℝ) + 1) ^ (-(3 / 10) * j : ℝ) := by
    rw [Real.rpow_mul (size_pos k).le, Real.rpow_natCast]
  have hsmall : Small (1 / 5) fun k => ((k + 1 : ℕ) : ℝ) * (2 * t k ^ 4) := by
    have h1 := small_size.mul ((small_rpow (6 / 5)).const_mul 2)
    refine (h1.congr (by norm_num)).of_le (Eventually.of_forall fun k => le_of_eq ?_)
    rw [htp]; push_cast; norm_num
  have h : Typical d fun k w => (if ∃ A B : Finset (Fin (k + 1)), A.Nonempty ∧
      A.card ≤ bits k ^ E ∧ 2 * B.card ≤ 3 * A.card ∧ Trapped w A B then (1 : ℝ) else 0) ≤
        ((k : ℝ) + 1) ^ (-(1 / 10) : ℝ) := by
    refine typical_of_small_mean (c := 1 / 5) (fun k w => by split <;> norm_num)
      (B := fun k => 2 * (((k + 1 : ℕ) : ℝ) * (2 * t k ^ 4))) (hsmall.const_mul 2) ?_ (by norm_num)
    have h1 := ((hsmall.const_mul 2).eventually_le_one (by norm_num))
    have h2 : ∀ᶠ k in atTop, (C : ℝ) * (2 * (bits k : ℝ) ^ E) * (1 / ((k : ℝ) + 1)) *
        ((k : ℝ) + 1) ^ (-(-(9 / 10)) : ℝ) ≤ 1 := by
      have h3 := ((((small_bits.pow E).const_mul 2).const_mul (C : ℝ)).mul small_inv).mul
        (small_rpow (-(9 / 10)))
      exact h3.eventually_le_one (by norm_num)
    filter_upwards [h1, h2, eventually_lt_sum_outDeg hd hK] with k h1 h2 h3
    refine condMean_exists_trapped_le (hin k) (hd k) h3.2 (ht0 k) (ht1 k) ?_ (by linarith)
    have h4 := two_mul_le_edges (hd k)
    have h5 : ((2 * bits k ^ E : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast h3.1
    push_cast at h4
    calc _ ≤ (C * (2 * (bits k ^ E : ℕ)) : ℝ) / ((k : ℝ) + 1) := by
          refine div_le_div_of_nonneg_left (by positivity) (size_pos k) ?_
          have h6 : ((∑ x, (d k).outDeg x : ℕ) : ℝ) = (d k).edges := rfl
          rw [h6]; linarith
      _ = (C : ℝ) * (2 * (bits k : ℝ) ^ E) * (1 / ((k : ℝ) + 1)) := by push_cast; ring
      _ ≤ ((k : ℝ) + 1) ^ (-(9 / 10) : ℝ) := by
          have h7 : ((k : ℝ) + 1) ^ (-(-(9 / 10)) : ℝ) * ((k : ℝ) + 1) ^ (-(9 / 10) : ℝ) = 1 := by
            rw [← Real.rpow_add (size_pos k)]; norm_num
          have h8 := mul_le_mul_of_nonneg_right h2
            (Real.rpow_nonneg (size_pos k).le (-(9 / 10) : ℝ))
          rwa [mul_assoc, h7, mul_one, one_mul] at h8
      _ = t k ^ 3 := by rw [htp]; norm_num
  refine h.mono ?_
  filter_upwards [eventually_gt_atTop 0] with k hk w hw hex
  rw [ite_eq_left hex] at hw
  have : ((k : ℝ) + 1) ^ (-(1 / 10) : ℝ) < 1 := by
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  linarith

/-! ### Averaged coincidence probabilities -/

private theorem small_pairError {κ η : ℕ → ℝ} {S : ℕ → ℕ} (hκ : Small 1 κ) (hη : Small 1 η)
    (hS : Small 0 fun k => (S k : ℝ)) : Small 2 fun k => pairError (κ k) (η k) (S k) := by
  have h1 := ((((hS.pow 2).const_mul 2).add (hS.const_mul 11)).add (small_const 8)).mul hκ
  have h2 := hS.mul (hκ.mul (hη.add (h1.congr (by norm_num))))
  exact h2.congr (by norm_num)

private theorem small_avgError {κ η : ℕ → ℝ} {S M : ℕ → ℕ} (hκ : Small 1 κ) (hη : Small 1 η)
    (hS : Small 0 fun k => (S k : ℝ)) (hM : Small 0 fun k => (M k : ℝ))
    (hSb : ∀ k, 1 * bits k ≤ S k) :
    Small 2 fun k => avgError (k + 1) (κ k) (η k) (S k) (M k) := by
  have h1 := (((hM.const_mul 8).mul hS).mul hκ).mul small_inv_cast
  have h2 := ((hM.pow 2).const_mul 4).mul (small_inv_cast.mul small_inv_cast)
  have h3 := (hS.mul ((hS.const_mul 2).add (small_const 3))).mul hκ
  have h4 := (((small_half_pow 1 hSb).congr Nat.cast_one).add hη).add (h3.congr (by norm_num))
  have h5 := h4.mul small_inv_cast
  have h6 := (((small_pairError hκ hη hS).add (h1.congr (by norm_num))).add
    (h2.congr (by norm_num))).add (h5.congr (by norm_num))
  refine h6.of_le (Eventually.of_forall fun k => le_of_eq ?_)
  simp only [avgError]
  congr 1
  ring

private theorem small_escape_error (hd : ∀ k x, 2 ≤ (d k).outDeg x) {S L : ℕ → ℕ}
    (hS : Small 0 fun k => (S k : ℝ)) (hL : Small 0 fun k => (L k : ℝ))
    (hLb : ∀ k, 3 * bits k ≤ L k) : Small 1 fun k =>
      (3 / 4 : ℝ) ^ L k + (3 * L k + 2) * collisionBound (d k) C (2 * (50 * S k)) := by
  have hN : Small 0 fun k => ((2 * (50 * S k) : ℕ) : ℝ) := by
    simpa using (hS.const_mul 50).const_mul 2
  have h1 := (((hL.const_mul 3).add (small_const 2)).mul (small_collisionBound hd C hN)).congr
    (zero_add 1)
  refine Small.add (small_inv.of_le (Eventually.of_forall fun k => ?_)) h1
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by have := size_pos k; positivity)]
  calc (3 / 4 : ℝ) ^ L k ≤ (3 / 4) ^ (3 * bits k) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (hLb k)
    _ = (27 / 64) ^ bits k := by rw [pow_mul]; norm_num
    _ ≤ (1 / 2) ^ bits k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := half_pow_bits_le k

private theorem small_coincide {S : ℕ → ℕ} (hin : ∀ k x, (d k).inDeg x ≤ C) (hC : 1 ≤ C)
    (hd : ∀ k x, 2 ≤ (d k).outDeg x) (hS : Small 0 fun k => (S k : ℝ))
    (hSb : ∀ k, 12 * bits k ≤ S k) :
    Small 1 fun k => coincide (d k) (sepLimit (d k)) (S k) := by
  have hN : Small 0 fun k => ((100 * S k : ℕ) : ℝ) := by simpa using hS.const_mul 100
  have hN' : Small 0 fun k => ((50 * S k : ℕ) : ℝ) := by simpa using hS.const_mul 50
  have h := (hS.mul (small_collisionBound hd C hN')).congr (zero_add 1)
  refine h.of_le ?_
  filter_upwards [eventually_lt_sum_outDeg hd hN] with k hk
  have hs := escapeSetup (h := 50 * S k) (L := 0) (hin k) hC (hd k) (by omega)
    (by have := hSb k; have := one_le_bits k; omega)
  have h1 := hs.coincide_bounds (S k)
  rw [abs_of_nonneg h1.1]
  exact h1.2.trans (le_abs_self _)

private theorem typical_avgPair_one {S : ℕ → ℕ} (hin : ∀ k x, (d k).inDeg x ≤ C) (hC : 1 ≤ C)
    (hd : ∀ k x, 2 ≤ (d k).outDeg x) (hS : Small 0 fun k => (S k : ℝ))
    (hSb : ∀ k, 12 * bits k ≤ S k) :
    Typical d fun k w => avgPair w (S k) (diag fun _ => 1) ≤ ((k : ℝ) + 1) ^ (-(3 / 4) : ℝ) := by
  have hN : Small 0 fun k => ((50 * S k : ℕ) : ℝ) := by simpa using hS.const_mul 50
  have hκ := small_collisionBound hd C hN
  have h0 : Small 1 fun _ => (0 : ℝ) := ⟨0, 0, le_rfl, by simp⟩
  have hM : Small 0 fun _ => ((0 : ℕ) : ℝ) := small_const _
  have hB := ((hS.mul hκ).congr (zero_add 1)).add ((small_avgError hκ h0 hS hM
    fun k => by have := hSb k; omega).weaken (by norm_num : (1 : ℝ) ≤ 2))
  refine typical_of_small_mean (c := 1) (fun k w => ?_) hB ?_ (by norm_num)
  · refine mul_nonneg (by positivity) (sum_nonneg fun u _ => sum_nonneg fun v _ =>
      pairMean_nonneg w _ (fun x y => ?_) u v)
    unfold diag; split <;> norm_num
  · filter_upwards [eventually_lt_sum_outDeg hd hN] with k hk
    have hs := trivialSetup (hin k) hC hk.2
    have h1 := hs.condMean_avgPair_le (Nat.succ_pos k) (hd k) (S k) (M := 0)
      extensions_empty_nonempty (by simp) (by simp; omega)
    exact h1.trans (add_le_add (hs.coincide_bounds (S k)).2 le_rfl)

private theorem typical_avgPair_escape {S : ℕ → ℕ} (hin : ∀ k x, (d k).inDeg x ≤ C) (hC : 1 ≤ C)
    (hd : ∀ k x, 2 ≤ (d k).outDeg x) (hS : Small 0 fun k => (S k : ℝ))
    (hSb : ∀ k, 12 * bits k ≤ S k) :
    Typical d fun k w =>
      |avgPair w (S k) (diag (escape w (3 * bits k))) - coincide (d k) (sepLimit (d k)) (S k)| ≤
      ((k : ℝ) + 1) ^ (-(9 / 8) : ℝ) := by
  have hN : Small 0 fun k => ((50 * S k : ℕ) : ℝ) := by simpa using hS.const_mul 50
  have hN' : Small 0 fun k => ((2 * (50 * S k) : ℕ) : ℝ) := by
    simpa using (hS.const_mul 50).const_mul 2
  have hL : Small 0 fun k => ((3 * bits k : ℕ) : ℝ) := by simpa using small_bits.const_mul 3
  have hκ := small_collisionBound hd C hN
  have hη := small_escape_error (C := C) hd hS hL fun k => le_rfl
  have hq := small_coincide hin hC hd hS hSb
  have hSb' (k : ℕ) : 1 * bits k ≤ S k := by have := hSb k; omega
  have hM : Small 0 fun k => ((3 * bits k + 1 + 2 * S k : ℕ) : ℝ) := by
    have := (hL.add (small_const 1)).add (hS.const_mul 2)
    simpa using this
  have hp := small_pairError hκ hη hS
  have ha := small_avgError hκ hη hS hM hSb'
  have hB := (hq.mul (hp.add ((hq.mul small_inv_cast).congr (by norm_num)))).add
    ((ha.mul (hq.add (ha.weaken (by norm_num)))).congr (by norm_num))
  have h : Typical d fun k w => (avgPair w (S k) (diag (escape w (3 * bits k))) -
      coincide (d k) (sepLimit (d k)) (S k)) ^ 2 ≤ ((k : ℝ) + 1) ^ (-(9 / 4) : ℝ) := by
    refine typical_of_small_mean (c := 3) (fun k w => sq_nonneg _) (hB.congr (by norm_num)) ?_
      (by norm_num)
    filter_upwards [eventually_lt_sum_outDeg hd hN'] with k hk
    have hb := one_le_bits k
    have hSk := hSb k
    have hs := escapeSetup (h := 50 * S k) (L := 3 * bits k) (hin k) hC (hd k) hk.2 (by omega)
    have h1 := hs.condMean_sq_sub_le (Nat.succ_pos k) (hd k) (N := 3 * bits k + 1)
      (fun Z b M hZ x => decoupled_escape hZ (3 * bits k) x) (S k) (by omega)
    refine h1.trans (le_of_eq ?_)
    rw [mul_one_div]
  refine h.mono (Eventually.of_forall fun k w hw => ?_)
  have h2 : ((k : ℝ) + 1) ^ (-(9 / 4) : ℝ) = (((k : ℝ) + 1) ^ (-(9 / 8) : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (size_pos k).le]; norm_num
  rw [h2] at hw
  exact abs_le_of_sq_le_sq hw (Real.rpow_nonneg (size_pos k).le _)

private theorem typical_avgPair_sub {S : ℕ → ℕ} (hin : ∀ k x, (d k).inDeg x ≤ C) (hC : 1 ≤ C)
    (hd : ∀ k x, 2 ≤ (d k).outDeg x) (hS : Small 0 fun k => (S k : ℝ))
    (hSb : ∀ k, 12 * bits k ≤ S k) :
    Typical d fun k w =>
      avgPair w (S k) (diag (escape w (3 * bits k))) -
      avgPair w (S k) (diag (escape w (32 * S k + 3 * bits k))) ≤
        ((k : ℝ) + 1) ^ (-(9 / 8) : ℝ) := by
  have hN : Small 0 fun k => ((50 * S k : ℕ) : ℝ) := by simpa using hS.const_mul 50
  have hN' : Small 0 fun k => ((2 * (50 * S k) : ℕ) : ℝ) := by
    simpa using (hS.const_mul 50).const_mul 2
  have hL : Small 0 fun k => ((3 * bits k : ℕ) : ℝ) := by simpa using small_bits.const_mul 3
  have hL' : Small 0 fun k => ((32 * S k + 3 * bits k : ℕ) : ℝ) := by
    simpa using (hS.const_mul 32).add (small_bits.const_mul 3)
  have hκ := small_collisionBound hd C hN
  have hη := small_escape_error (C := C) hd hS hL fun k => le_rfl
  have hη' := small_escape_error (C := C) hd hS hL' fun k => by omega
  have hq := small_coincide hin hC hd hS hSb
  have hSb' (k : ℕ) : 1 * bits k ≤ S k := by have := hSb k; omega
  have hM : Small 0 fun _ => ((0 : ℕ) : ℝ) := small_const _
  have hB := (small_avgError hκ hη hS hM hSb').add ((small_pairError hκ hη' hS).add
    ((hq.mul small_inv_cast).congr (by norm_num)))
  refine typical_of_small_mean (c := 2) (fun k w => ?_) hB ?_ (by norm_num)
  · rw [sub_nonneg]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ =>
      pairMean_mono w _ (fun x y => ?_) u v) (by positivity)
    unfold diag; split
    · exact escape_anti w (by omega) x
    · exact le_rfl
  · filter_upwards [eventually_lt_sum_outDeg hd hN'] with k hk
    have hb := one_le_bits k
    have hSk := hSb k
    have hs := escapeSetup (h := 50 * S k) (L := 3 * bits k) (hin k) hC (hd k) hk.2 (by omega)
    have hs' := escapeSetup (h := 50 * S k) (L := 32 * S k + 3 * bits k) (hin k) hC (hd k) hk.2
      (by omega)
    have h1 := hs.condMean_avgPair_le (Nat.succ_pos k) (hd k) (S k) (M := 0)
      extensions_empty_nonempty (by simp) (by simp; omega)
    have h2 := hs'.le_condMean_avgPair (Nat.succ_pos k) (S k) (by omega)
    have e : condMean (∅ : Explored (d k)) (fun w : (d k).Matching =>
        avgPair w (S k) (diag (escape w (3 * bits k))) -
          avgPair w (S k) (diag (escape w (32 * S k + 3 * bits k)))) =
        condMean ∅ (fun w : (d k).Matching =>
          avgPair w (S k) (diag (escape w (3 * bits k)))) -
          condMean ∅ fun w : (d k).Matching =>
            avgPair w (S k) (diag (escape w (32 * S k + 3 * bits k))) := by
      simp only [condMean, sum_sub_distrib, sub_div]
    rw [e, mul_one_div]
    linarith

end TypicalGraph

/-!
## The walk on a typical matching is a mean-field family

On a typical matching the walk mixes in a time bounded by a power of the logarithm, its
stationary masses are small, and two stationary walkers separate at a rate asymptotic to the
inverse of the time scale of the prescribed degrees.
-/

section GraphInput

open ProbabilityTheory Matrix Finset Filter
open scoped Topology

private theorem isStationaryPair_initialWalk {n : ℕ} [NeZero n] (d : Degrees n) (w : d.Matching)
    (h : ∃! p, d.Invariant w p) :
    IsStationaryPair (d.jump w) fun x => (d.initialWalk w x).toReal where
  nonneg := kernel_nonneg w
  sum_row := d.sum_jump w
  prob_nonneg _ := ENNReal.toReal_nonneg
  sum_prob := by
    rw [← ENNReal.toReal_sum fun x _ => PMF.apply_ne_top _ _]
    have := (d.initialWalk w).tsum_coe
    rw [tsum_fintype] at this
    rw [this, ENNReal.toReal_one]
  invariant y := by
    obtain ⟨q, hq, hu⟩ := h
    rw [d.initialWalk_eq w hq hu]
    exact hq y

private theorem exp_neg_le_half_pow (N : ℕ) : Real.exp (-(N : ℝ)) ≤ (1 / 2) ^ N := by
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  calc Real.exp (-(N : ℝ)) = Real.exp (-1) ^ N := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 N

-- Mixing on a graph with few bad starting vertices and expansion of small sets.
private theorem mixing_of_good {k C E : ℕ} {d : Degrees (k + 1)} {w : d.Matching} (hC : 1 ≤ C)
    (hout : ∀ x, d.outDeg x ≤ C) (hk : hopLen E k ≤ bits k)
    (hbad : (badStarts w 0 (2 * bits k) (bits k)).card ≤ bits k ^ E)
    (hexp : ¬ ∃ A B : Finset (Fin (k + 1)), A.Nonempty ∧
      A.card ≤ bits k ^ E ∧ 2 * B.card ≤ 3 * A.card ∧ Trapped w A B) :
    (∃! p, d.Invariant w p) ∧ ∀ t, mixTime C E k ≤ t → ∀ x,
      ∑ y, |(kernel w ^ t) x y - (d.initialWalk w y).toReal| ≤ 2 * (1 / 2) ^ (3 * bits k) := by
  have hc := contracts_of_card_badStarts_le hout hC hexp hbad (hop_growth E k) hk
  set D := invHop C E k
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast Nat.one_le_pow _ _ hC
  have hδ : (1 / (C : ℝ)) ^ hopLen E k = 1 / D := by
    simp only [D, invHop, one_div, inv_pow, Nat.cast_pow]
  rw [hδ] at hc
  have hD1 : 1 / (D : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hD
  have hD0 : 0 < 1 / (D : ℝ) := by positivity
  obtain ⟨p, hp, hu, hmix⟩ := exists_stationary_of_contracts w (by linarith) (by linarith) hc
  refine ⟨⟨p, hp, hu⟩, fun t ht x => ?_⟩
  rw [d.initialWalk_eq w hp hu]
  refine (hmix (6 * bits k * D) t ht x).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc (1 - 1 / (D : ℝ) / 2) ^ (6 * bits k * D)
      ≤ Real.exp (-(1 / (D : ℝ) / 2)) ^ (6 * bits k * D) :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(1 / (D : ℝ) / 2))]) _
    _ = Real.exp (-((3 * bits k : ℕ) : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1; push_cast; field_simp; ring
    _ ≤ _ := exp_neg_le_half_pow _

variable {d : (k : ℕ) → Degrees (k + 1)} {C : ℕ}

private theorem tendsto_of_typical {F : (Σ k, (d k).Matching) → ℝ} {B : ℕ → ℝ}
    (hB : Tendsto B atTop (𝓝 0)) (h : ∀ᶠ z in typicalFilter d, |F z| ≤ B z.1) :
    Tendsto F (typicalFilter d) (𝓝 0) :=
  squeeze_zero_norm' h (hB.comp (tendsto_fst_typicalFilter d))

private theorem small_timeScale (hin : ∀ k x, (d k).inDeg x ≤ C) (hC : 1 ≤ C)
    (hd : ∀ k x, 2 ≤ (d k).outDeg x) :
    Small (-1) (fun k => (d k).timeScale) ∧ Small 1 fun k => 1 / (d k).timeScale := by
  constructor
  · refine (small_size.const_mul (C : ℝ)).of_le (Eventually.of_forall fun k => ?_)
    have h1 := (timeScale_bounds (hin k) hC (hd k)).2
    push_cast at h1
    rw [abs_of_pos ((d k).timeScale_pos (hd k))]
    exact h1.trans (le_abs_self _)
  · refine (small_inv.const_mul (3 * (C : ℝ))).of_le (Eventually.of_forall fun k => ?_)
    have h1 := (timeScale_bounds (hin k) hC (hd k)).1
    push_cast at h1
    have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
    have h2 := (d k).timeScale_pos (hd k)
    have h3 := size_pos k
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity), mul_one_div]
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_div_iff₀ h2 h3]
    linarith

-- The time scale times the mean separation rate.
private theorem small_scale_mul_coincide (hin : ∀ k x, (d k).inDeg x ≤ C) (hC : 1 ≤ C)
    (hd : ∀ k x, 2 ≤ (d k).outDeg x) {S : ℕ → ℕ} (hSb : ∀ k, 1 * bits k ≤ S k) :
    Small 1 fun k => (d k).timeScale * (2 * coincide (d k) (sepLimit (d k)) (S k)) - 1 := by
  have h := ((small_half_pow 1 hSb).congr Nat.cast_one).const_mul (4 * (C : ℝ) ^ 2)
  refine h.of_le (Eventually.of_forall fun k => ?_)
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  obtain ⟨s, hs⟩ : ∃ s, S k = s + 1 :=
    ⟨S k - 1, by have := hSb k; have := one_le_bits k; omega⟩
  have h1 := abs_coincide_sub_le (hin k) (hd k) s
  have h2 := timeScale_mul_sepMass (hd k)
  have h3 := (timeScale_bounds (hin k) hC (hd k)).2
  have h4 := two_mul_le_edges (hd k)
  have hm : (0 : ℝ) < (d k).edges := edges_pos
  have ha := (d k).timeScale_pos (hd k)
  rw [← hs] at h1
  set q := coincide (d k) (sepLimit (d k)) (S k)
  have e : (d k).timeScale * (2 * q) - 1 =
      2 * (d k).timeScale / (d k).edges * ((d k).edges * q - sepMass (d k)) := by
    rw [mul_sub, div_mul_eq_mul_div, div_mul_eq_mul_div, h2, div_self hm.ne']
    field_simp
  have h6 : 0 ≤ 2 * (d k).timeScale / (d k).edges := by positivity
  have h7 : 0 ≤ 4 * (C : ℝ) ^ 2 * (1 / 2) ^ S k := by positivity
  rw [e, abs_mul, abs_of_nonneg h6, abs_of_nonneg h7]
  have h5 : 2 * (d k).timeScale / (d k).edges ≤ C := by
    rw [div_le_iff₀ hm]
    nlinarith
  calc _ ≤ (C : ℝ) * (2 * C * (1 / 2) ^ s) := mul_le_mul h5 h1 (abs_nonneg _) hC0.le
    _ = 4 * (C : ℝ) ^ 2 * (1 / 2) ^ S k := by rw [hs, pow_succ]; ring

/-- **The walk on a typical matching is a mean-field family.** Let `d k` be prescribed balanced
degrees on `k + 1` vertices such that every out-degree is at least two and a common constant bounds
all in- and out-degrees. Then there are mixing times, mixing errors, mass bounds and group sizes,
depending on the matching, for which the walks on the uniform stub matchings, with the invariant
laws `Degrees.initialWalk`, form a mean-field family (`IsMeanField`) on the time scales
`(d k).timeScale` along `typicalFilter d`. -/
theorem exists_isMeanField (d : (k : ℕ) → Degrees (k + 1))
    (hdeg : ∃ C : ℕ, 2 ≤ C ∧ ∀ k x,
      2 ≤ (d k).outDeg x ∧ (d k).outDeg x ≤ C ∧ (d k).inDeg x ≤ C) :
    ∃ (T ε M : (Σ k, (d k).Matching) → ℝ) (m₀ M₀ : (Σ k, (d k).Matching) → ℕ),
      IsMeanField (typicalFilter d) (fun z => z.1 + 1) (fun z => (d z.1).jump z.2)
        (fun z x => ((d z.1).initialWalk z.2 x).toReal) (fun z => (d z.1).timeScale)
        T ε M m₀ M₀ := by
  obtain ⟨C, hC2, hdeg⟩ := hdeg
  have hC : 1 ≤ C := by omega
  have hin (k x) : (d k).inDeg x ≤ C := (hdeg k x).2.2
  have hout (k x) : (d k).outDeg x ≤ C := (hdeg k x).2.1
  have hd (k x) : 2 ≤ (d k).outDeg x := (hdeg k x).1
  obtain ⟨E, hbad⟩ := exists_typical_badStarts hin hC hd
  have hexp := typical_not_trapped hin hd E
  set S := mixTime C E
  have hS : Small 0 fun k => (S k : ℝ) := small_mixTime C E
  have hSb (k : ℕ) : 12 * bits k ≤ S k := bits_le_mixTime hC E k
  have hone := typical_avgPair_one hin hC hd hS hSb
  have hesc := typical_avgPair_escape hin hC hd hS hSb
  have hsub := typical_avgPair_sub hin hC hd hS hSb
  rw [typical_iff_eventually] at hbad hexp hone hesc hsub
  have hk := (tendsto_fst_typicalFilter d).eventually (eventually_hopLen_le E)
  -- the parameters
  let e (k : ℕ) : ℝ := (1 / 2) ^ (3 * bits k)
  have he0 (k : ℕ) : 0 ≤ e k := by positivity
  have he : Small 3 e := (small_half_pow 3 fun k => le_rfl).congr (by norm_num)
  let δ (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (-(9 / 8) : ℝ)
  have hδ : Small (9 / 8) δ := small_rpow _
  let M (k : ℕ) : ℝ := 3 * ((k : ℝ) + 1) ^ (-(3 / 8) : ℝ)
  have hM : Small (3 / 8) M := (small_rpow (3 / 8)).const_mul 3
  have hM0 (k : ℕ) : 0 ≤ M k :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (size_pos k).le (-(3 / 8) : ℝ))
  let σ (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (-(3 / 4) : ℝ) + 4 * e k
  have hσ : Small (3 / 4) σ := (small_rpow (3 / 4)).add
    ((he.const_mul 4).weaken (by norm_num))
  have hT : Small 0 fun k => 4 * (S k : ℝ) := hS.const_mul 4
  obtain ⟨ha, ha'⟩ := small_timeScale hin hC hd
  -- the facts for one graph
  have hgood : ∀ᶠ z in typicalFilter d,
      IsStationaryPair ((d z.1).jump z.2) (fun x => ((d z.1).initialWalk z.2 x).toReal) ∧
      MixesBy ((d z.1).jump z.2) (fun x => ((d z.1).initialWalk z.2 x).toReal)
        (4 * (S z.1 : ℝ)) (4 * e z.1) ∧
      ∑ x, ((d z.1).initialWalk z.2 x).toReal ^ 2 ≤ σ z.1 ∧
      |rate ((d z.1).jump z.2) (fun x => ((d z.1).initialWalk z.2 x).toReal) (4 * (S z.1 : ℝ)) -
        2 * coincide (d z.1) (sepLimit (d z.1)) (S z.1)| ≤ 4 * δ z.1 + 10 * e z.1 ∧
      rate ((d z.1).jump z.2) (fun x => ((d z.1).initialWalk z.2 x).toReal) (4 * (S z.1 : ℝ)) -
        rate ((d z.1).jump z.2) (fun x => ((d z.1).initialWalk z.2 x).toReal)
          (4 * (S z.1 : ℝ) + 4 * (S z.1 : ℝ)) ≤ 2 * δ z.1 + 20 * e z.1 := by
    filter_upwards [hbad, hexp, hone, hesc, hsub, hk] with ⟨k, w⟩ h1 h2 h3 h4 h5 h6
    simp only at h1 h2 h3 h4 h5 h6 ⊢
    obtain ⟨hu, hmix⟩ := mixing_of_good hC (hout k) h6 h1 h2
    have hst := isStationaryPair_initialWalk (d k) w hu
    have hb := hSb k
    have hS0 : (0 : ℝ) ≤ S k := Nat.cast_nonneg _
    set p : Fin (k + 1) → ℝ := fun x => ((d k).initialWalk w x).toReal
    have hs := hmix (S k) le_rfl
    refine ⟨hst, ?_, ?_, ?_⟩
    · have h7 := mixesBy_of_discrete w hst.prob_nonneg hst.sum_prob (T := 4 * (S k : ℝ))
        (by positivity) hmix
      intro t ht x
      refine (h7 t ht x).trans ?_
      have h8 : 2 ^ S k * Real.exp (-(4 * (S k : ℝ)) / 2) ≤ e k := by
        have h9 : Real.exp (-(4 * (S k : ℝ)) / 2) ≤ (1 / 2) ^ (2 * S k) := by
          have := exp_neg_le_half_pow (2 * S k)
          convert this using 2; push_cast; ring
        calc _ ≤ 2 ^ S k * (1 / 2 : ℝ) ^ (2 * S k) := mul_le_mul_of_nonneg_left h9 (by positivity)
          _ = (1 / 2) ^ S k := by
              rw [two_mul, pow_add, ← mul_assoc, ← mul_pow]; norm_num
          _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      simp only [e] at h8 ⊢
      linarith
    · have h7 := abs_le.1 (abs_sum_sq_mul_sub_avgPair_le (Nat.succ_pos k) hst.prob_nonneg
        hst.sum_prob hs (g := fun _ => 1) (fun _ => zero_le_one) fun _ => le_rfl)
      simp only [mul_one] at h7
      simp only [σ, e]
      linarith [h7.2]
    · have hξ1 : 2 ^ (3 * bits k) * Real.exp (-(4 * (S k : ℝ))) ≤ e k := by
        have h9 : Real.exp (-(4 * (S k : ℝ))) ≤ (1 / 2) ^ (4 * S k) := by
          have := exp_neg_le_half_pow (4 * S k)
          push_cast at this; exact this
        calc _ ≤ 2 ^ (3 * bits k) * (1 / 2 : ℝ) ^ (3 * bits k + 3 * bits k) :=
              mul_le_mul_of_nonneg_left (h9.trans
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))) (by positivity)
          _ = _ := by
              rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num [e]
      have hξ2 : (1 / 2) ^ (32 * S k + 3 * bits k) *
          Real.exp (2 * (4 * (S k : ℝ) + 4 * (S k : ℝ))) ≤ e k := by
        have h9 : Real.exp (2 * (4 * (S k : ℝ) + 4 * (S k : ℝ))) ≤ 2 ^ (32 * S k) := by
          have h10 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
          calc _ = Real.exp 1 ^ (16 * S k) := by
                rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            _ ≤ 4 ^ (16 * S k) := pow_le_pow_left₀ (Real.exp_pos _).le h10 _
            _ = _ := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
        calc _ ≤ (1 / 2) ^ (32 * S k + 3 * bits k) * 2 ^ (32 * S k) :=
              mul_le_mul_of_nonneg_left h9 (by positivity)
          _ = _ := by
              rw [pow_add, mul_right_comm, ← mul_pow]; norm_num [e]
      have h7 := rate_bounds (Nat.succ_pos k) hst.prob_nonneg hst.sum_prob hs
        (by positivity : (0 : ℝ) ≤ 4 * S k) h4 h5 hξ1 hξ2
      refine ⟨h7.1.trans (le_of_eq ?_), h7.2.trans (le_of_eq ?_)⟩
      · simp only [δ, e]; ring
      · simp only [δ, e]; ring
  have hrapid : ∀ᶠ z in typicalFilter d,
      IsRapid ((d z.1).jump z.2) (fun x => ((d z.1).initialWalk z.2 x).toReal)
        (d z.1).timeScale (4 * (S z.1 : ℝ)) (4 * e z.1) (M z.1) := by
    filter_upwards [hgood, (tendsto_fst_typicalFilter d).eventually
      (hM.eventually_le_one (by norm_num)), (tendsto_fst_typicalFilter d).eventually
      ((((he.const_mul 4).mul (small_rpow (-(3 / 4)))).eventually_le_one (by norm_num)))]
      with ⟨k, w⟩ h1 h2 h3
    simp only at h1 h2 h3 ⊢
    refine ⟨h1.1, h1.2.1, by positivity, by have := he0 k; positivity, fun x => ?_, hM0 k, h2,
      (d k).timeScale_pos (hd k)⟩
    have h4 := (single_le_sum (f := fun x => ((d k).initialWalk w x).toReal ^ 2)
      (fun x _ => sq_nonneg _) (mem_univ x)).trans h1.2.2.1
    refine abs_le_of_sq_le_sq' (h4.trans ?_) (hM0 k) |>.2
    have h5 : ((k : ℝ) + 1) ^ (-(3 / 4) : ℝ) = (((k : ℝ) + 1) ^ (-(3 / 8) : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (size_pos k).le]; norm_num
    have h6 : 4 * e k ≤ ((k : ℝ) + 1) ^ (-(3 / 4) : ℝ) := by
      have h7 : ((k : ℝ) + 1) ^ (-(-(3 / 4)) : ℝ) * ((k : ℝ) + 1) ^ (-(3 / 4) : ℝ) = 1 := by
        rw [← Real.rpow_add (size_pos k)]; norm_num
      have h8 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (size_pos k).le (-(3 / 4) : ℝ))
      rwa [mul_assoc, h7, mul_one, one_mul] at h8
    simp only [σ, M]
    rw [mul_pow, ← h5]
    have := Real.rpow_nonneg (size_pos k).le (-(3 / 4) : ℝ)
    linarith
  have hbits : Tendsto (fun k => (bits k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_bits
  have hinv : Tendsto (fun k => 1 / (bits k : ℝ)) atTop (𝓝 0) := hbits.const_div_atTop 1
  have hlog (k : ℕ) : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) ∧ Real.log ((k + 1 : ℕ) : ℝ) ≤ bits k := by
    push_cast
    refine ⟨Real.log_nonneg (one_le_size k), ?_⟩
    calc Real.log ((k : ℝ) + 1) ≤ Real.log (2 ^ bits k) :=
          Real.log_le_log (size_pos k) (size_le_two_pow_bits k)
      _ = bits k * Real.log 2 := Real.log_pow _ _
      _ ≤ bits k * 1 := mul_le_mul_of_nonneg_left
          (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg _)
      _ = _ := mul_one _
  refine ⟨fun z => 4 * (S z.1 : ℝ), fun z => 4 * e z.1, fun z => M z.1, fun z => bits z.1 ^ 2,
    fun z => bits z.1 ^ 3, hrapid, Eventually.of_forall fun z => Nat.succ_pos _, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- the separation rate
    have hB := ((ha.mul ((hδ.const_mul 4).add ((he.const_mul 10).weaken
      (by norm_num : (9 / 8 : ℝ) ≤ 3)))).add (((small_scale_mul_coincide hin hC hd
        (S := S) fun k => by have := hSb k; omega)).weaken (by norm_num :
          (-1 : ℝ) + 9 / 8 ≤ 1) |>.of_le (f := fun k => |(d k).timeScale *
            (2 * coincide (d k) (sepLimit (d k)) (S k)) - 1|)
              (Eventually.of_forall fun k => by rw [abs_abs]))).tendsto_zero (by norm_num)
    have h := tendsto_of_typical (d := d) (F := fun z => (d z.1).timeScale *
      rate ((d z.1).jump z.2) (fun x => ((d z.1).initialWalk z.2 x).toReal)
        (4 * (S z.1 : ℝ)) - 1) hB (by
      filter_upwards [hgood] with ⟨k, w⟩ h1
      have h2 := h1.2.2.2.1
      have h3 := (d k).timeScale_pos (hd k)
      simp only at h2 ⊢
      set ρ := rate ((d k).jump w) (fun x => ((d k).initialWalk w x).toReal) (4 * (S k : ℝ))
      set q := coincide (d k) (sepLimit (d k)) (S k)
      calc |(d k).timeScale * ρ - 1| = |(d k).timeScale * (ρ - 2 * q) +
            ((d k).timeScale * (2 * q) - 1)| := by congr 1; ring
        _ ≤ _ := by
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [abs_mul, abs_of_pos h3]
          exact mul_le_mul_of_nonneg_left h2 h3.le)
    simpa using h.add_const 1
  · exact ((hM.mul ((small_const 1).add hT)).tendsto_zero (by norm_num)).comp
      (tendsto_fst_typicalFilter d)
  · have h := (((small_bits.pow 3).mul (he.const_mul 4)).tendsto_zero (by norm_num)).comp
      (tendsto_fst_typicalFilter d)
    refine h.congr fun z => ?_
    simp
  · -- the error in the lineage equation
    have h1 := ((hM.const_mul 5).mul ((small_const 1).add (hT.const_mul 4))).add
      (((he.const_mul 4).const_mul 2).weaken (by norm_num : (3 / 8 : ℝ) + 0 ≤ 3))
    have h2 := (hσ.mul h1).add (((hδ.const_mul 2).add ((he.const_mul 20).weaken
      (by norm_num : (9 / 8 : ℝ) ≤ 3))).congr (by norm_num : (9 / 8 : ℝ) = 3 / 4 + (3 / 8 + 0)))
    have hB := (((small_bits.pow 3).pow 8).mul (ha.mul h2)).tendsto_zero (by norm_num)
    refine tendsto_of_typical hB ?_
    filter_upwards [hgood, hrapid] with ⟨k, w⟩ h1 h2
    have h3 := h2.lineageError_nonneg
    have h4 := h1.2.2.1
    have h5 := h1.2.2.2.2
    have h6 := (d k).timeScale_pos (hd k)
    have h7 := hM0 k
    have h8 := he0 k
    simp only at h3 h4 h5 ⊢
    rw [abs_of_nonneg (mul_nonneg (by positivity) h3)]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold lineageError
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ h5) h6.le
    refine le_trans (mul_le_mul_of_nonneg_right h4 (by positivity)) (le_of_eq ?_)
    ring
  · have h : Tendsto (fun k => (bits k : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).comp hbits
    refine (h.comp (tendsto_fst_typicalFilter d)).congr fun z => ?_
    simp
  · exact Eventually.of_forall fun z =>
      Nat.pow_le_pow_right (one_le_bits _) (by norm_num)
  · refine tendsto_of_typical hinv (Eventually.of_forall fun z => ?_)
    have h1 := hlog z.1
    have h2 := one_le_bits_real z.1
    rw [abs_of_nonneg (div_nonneg h1.1 (Nat.cast_nonneg _))]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    push_cast at h1
    nlinarith [h1.2]
  · refine tendsto_of_typical hinv (Eventually.of_forall fun z => le_of_eq ?_)
    have h2 := one_le_bits_real z.1
    push_cast
    rw [abs_of_nonneg (by positivity)]
    field_simp
  · have h1 := ((small_bits.pow 2).mul (small_bits.add (small_const 1))).add
      ((small_bits.pow 3).congr (by norm_num : (0 : ℝ) = 0 + 0))
    have hB := ((hT.mul ha').mul h1).tendsto_zero (by norm_num)
    refine tendsto_of_typical hB (Eventually.of_forall fun z => ?_)
    have h2 := hlog z.1
    have h3 := (d z.1).timeScale_pos (hd z.1)
    have h4 := one_le_bits_real z.1
    push_cast at h2 ⊢
    rw [abs_of_nonneg (by have := h2.1; positivity), mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left h2.2 (by positivity : (0 : ℝ) ≤ (bits z.1 : ℝ) ^ 2)
    linarith

end GraphInput

end DirectedConfiguration
