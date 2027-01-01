/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonianBook.CrossingParity
public import MathlibExt.GraphTheory.BookThicknessOfSubdivisionsDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-!
# Coloring chords of a circuit

Index a periodic tour visiting each vertex once per period. For four strictly increasing
indices in the first period, split at the first and third. The two arcs between those vertices
contain the second and fourth respectively. The wraparound arc uses the next period,
so the construction also works when the first index is zero.
-/

namespace MetaMathlibExt.FiveColor.HamiltonianBook

variable {V : Type} {G : SimpleGraph V} (D : Drawing G) (f : ℕ → V)

private noncomputable def prefixSum (r : ℕ) : ℝ → ℝ → ℤ :=
  ∑ i ∈ Finset.range r, rayEdge D (f i) (f (i + 1))

private theorem portion (step : ∀ i, G.Adj (f i) (f (i + 1))) (S : Set V)
    {r s : ℕ} (hrs : r ≤ s) (h : ∀ i, r ≤ i → i ≤ s → f i ∈ S) :
    Arc D S (f r) (f s) (prefixSum D f s - prefixSum D f r) := by
  induction s, hrs using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact .nil (h r le_rfl le_rfl)
  | succ s hrs ih =>
    have he : prefixSum D f (s + 1) - prefixSum D f r =
        prefixSum D f s - prefixSum D f r + rayEdge D (f s) (f (s + 1)) := by
      unfold prefixSum
      rw [Finset.sum_range_succ]
      abel
    rw [he]
    exact .join (ih fun i hl hr => h i hl (by omega))
      (.edge (h _ hrs (by omega)) (h _ (by omega) le_rfl) (step s))

private theorem split_sum {n i k : ℕ} (period : ∀ t, f (n + t) = f t) (hn : 0 < n) :
    prefixSum D f n = rayEdge D (f i) (f (i + 1)) +
      (prefixSum D f k - prefixSum D f (i + 1)) +
      (prefixSum D f (n + i - 1) - prefixSum D f k) +
      rayEdge D (f (n + i - 1)) (f i) := by
  have he : prefixSum D f (n + i) = prefixSum D f n + prefixSum D f i := by
    unfold prefixSum
    rw [Finset.sum_range_add]
    simp only [Nat.add_assoc, period]
  have hs (r : ℕ) : prefixSum D f (r + 1) =
      prefixSum D f r + rayEdge D (f r) (f (r + 1)) := Finset.sum_range_succ _ _
  have h := hs (n + i - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n + i), period, he] at h
  rw [hs i, ← add_sub_cancel_right (prefixSum D f n) (prefixSum D f i), h]
  abel

variable {n : ℕ} (pos : V → ℕ) (index : ∀ i, pos (f i) = i % n)
    (step : ∀ i, G.Adj (f i) (f (i + 1))) (period : ∀ i, f (n + i) = f i)

include index step period in
private theorem alternating {τ : V → V → ℝ} (near : ∀ a b, a ≠ b → Near D a b (τ a b))
    {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n)
    (hac : G.Adj (f i) (f k)) (hbd : G.Adj (f j) (f l)) :
    pageAt D τ (prefixSum D f n) (f i) (f k) ≠ pageAt D τ (prefixSum D f n) (f j) (f l) := by
  let S := {v | i < pos v ∧ pos v ≤ k}
  let T := {v | k ≤ pos v ∨ pos v < i}
  let P := {v | i < pos v ∧ pos v ≤ j}
  let Q := {v | l ≤ pos v ∨ pos v < i}
  let r := n + i - 1
  have low (t : ℕ) (ht : t < n) : pos (f t) = t := (index t).trans (Nat.mod_eq_of_lt ht)
  have wrap (a t : ℕ) (ha : a ≤ t) (ht : t ≤ r) : a ≤ pos (f t) ∨ pos (f t) < i := by
    dsimp [r] at ht
    rcases lt_or_ge t n with h | h
    · exact .inl (ha.trans_eq (low t h).symm)
    · rw [index, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : t - n < n)]
      omega
  have hr : l ≤ r := by dsimp [r]; omega
  have hX := portion D f step S (show i + 1 ≤ k by omega) (by
    intro t h₁ h₂
    simp only [S, Set.mem_ofPred_eq, low t (by omega)]
    omega)
  have hY := portion D f step T (show k ≤ r by omega) (wrap k)
  have hU := portion D f step P (show i + 1 ≤ j by omega) (by
    intro t h₁ h₂
    simp only [P, Set.mem_ofPred_eq, low t (by omega)]
    omega)
  have hZ := portion D f step Q hr (wrap l)
  have hav := (step r).symm
  rw [show r + 1 = n + i by dsimp [r]; omega, period] at hav
  have hi := low i (by omega)
  have hu := low (i + 1) (by omega)
  have hc := low k (by omega)
  have hv := wrap l r hr le_rfl
  refine opposite_pages near (step i) hav hac hbd ?_ ?_ ?_ ?_ ?_ hX hY hU hZ ?_ ?_
    (split_sum D f period (by omega))
  · intro e
    rw [e] at hu
    omega
  · intro e
    rw [e] at hu
    omega
  · intro e
    rw [e] at hv
    omega
  · simp [S, hi]
  · simp [T, hi, show i < k by omega]
  · intro w hw
    change i < pos w ∧ pos w ≤ j at hw
    rintro (rfl | hw')
    · omega
    · change k ≤ pos w ∨ pos w < i at hw'
      omega
  · intro w hw
    change l ≤ pos w ∨ pos w < i at hw
    rintro (rfl | hw')
    · omega
    · change i < pos w ∧ pos w ≤ k at hw'
      omega

include D index step period in
/-- Suppose a finite graph with a straight-line planar drawing with distinct abscissae has a
periodic vertex sequence `f` of period `n`, with consecutive vertices adjacent.
Suppose the inverse positions recover each vertex in the first period and give
the residue modulo `n` on the sequence. Then the graph admits a two-page embedding. -/
public theorem book_of_circuit [Finite V] (bound : ∀ a, pos a < n)
    (recover : ∀ a, f (pos a) = a) :
    MathlibExt.GraphTheory.BookThicknessOfSubdivisionsWanted.HasBookEmbedding G 2 := by
  obtain ⟨τ, near⟩ := near_points D
  have inj : Function.Injective pos := Function.LeftInverse.injective recover
  let color := pageAt D τ (prefixSum D f n)
  let pair := fun a b => if pos a < pos b then color a b else color b a
  have sym (a b) : pair a b = pair b a := by
    rcases lt_trichotomy (pos a) (pos b) with h | h | h
    · simp [pair, h, h.not_gt]
    · rw [inj h]
    · simp [pair, h, h.not_gt]
  let page := Sym2.lift ⟨pair, sym⟩
  have differ {a b c d : V} (hac : G.Adj a c) (hbd : G.Adj b d)
      (h₁ : pos a < pos b) (h₂ : pos b < pos c) (h₃ : pos c < pos d) :
      page s(a, c) ≠ page s(b, d) := by
    have he := alternating D f pos index step period near h₁ h₂ h₃ (bound d)
      (by simpa only [recover] using hac) (by simpa only [recover] using hbd)
    simp only [recover] at he
    simpa only [page, Sym2.lift_mk, pair, h₁.trans h₂, h₂.trans h₃, ite_true] using he
  refine ⟨pos, inj, fun e => page e.val, ?_⟩
  rintro ⟨e, he⟩ ⟨e', he'⟩ ⟨a, c, b, d, ha, hc, hac, hb, hd, hbd, h⟩
  obtain rfl := (Sym2.mem_and_mem_iff hac).mp ⟨ha, hc⟩
  obtain rfl := (Sym2.mem_and_mem_iff hbd).mp ⟨hb, hd⟩
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact differ he he' h₁ h₂ h₃
  · exact (differ he' he h₁ h₂ h₃).symm

end MetaMathlibExt.FiveColor.HamiltonianBook
