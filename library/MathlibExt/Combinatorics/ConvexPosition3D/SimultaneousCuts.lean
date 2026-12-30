/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ConvexPosition3D.FractionCut
import Mathlib.Data.Fintype.EquivFin

/-!
# Simultaneous positive-fraction separation

A finite list of prescribed cuts of $d+1$ distinct groups can be enforced by successive
thinning. A later cut only discards points, so all the earlier strict inequalities persist.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open scoped InnerProductSpace

/-- **Restriction of a general-position family.** If every subfamily of at most $d+1$ points
is affinely independent over a division ring, this remains true after reindexing by any
injection into the original index set. -/
public theorem generalPosition_comp {K V E A B : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [AddTorsor V E] {d : ℕ} {p : A → E} (h : IsGeneralPosition K d p)
    (e : B ↪ A) : IsGeneralPosition K d (p ∘ e) := by
  intro s hs
  let j : s ↪ s.map e := ⟨fun x ↦ ⟨e x, Finset.mem_map_of_mem _ x.property⟩,
    fun _ _ hxy ↦ Subtype.ext (e.injective (congrArg Subtype.val hxy))⟩
  exact (h (s.map e) (by simpa using hs)).comp_embedding j

private theorem select_indices {n m : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (h : m ≤ Fintype.card {i // P i}) : ∃ e : Fin m ↪ Fin n, ∀ i, P (e i) := by
  let e := (Fin.castLEEmb h).trans (Fintype.equivFin {i // P i}).symm.toEmbedding
  exact ⟨e.trans (Function.Embedding.subtype P), fun i ↦ (e i).property⟩

private theorem select_one_cut {I : Type*} {d m : ℕ} (hd : 0 < d) (hm : d ≤ m)
    (p : I → Fin (2 * (d + 1) * m) → EuclideanSpace ℝ (Fin d))
    (gp : ∀ i, IsGeneralPosition ℝ d (p i)) (s : Fin (d + 1) ↪ I) (lower : Fin (d + 1) → Bool) :
    ∃ e : I → Fin m ↪ Fin (2 * (d + 1) * m), ∃ v : EuclideanSpace ℝ (Fin d),
      v ≠ 0 ∧ ∃ b : ℝ, ∀ j a, if lower j then ⟪v, p (s j) (e (s j) a)⟫_ℝ < b
        else b < ⟪v, p (s j) (e (s j) a)⟫_ℝ := by
  classical
  let c := 2 * (d + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hn : 2 * d * (d + 1) ≤ c * m := by
    calc
      _ = c * d := by dsimp [c]; ring
      _ ≤ c * m := Nat.mul_le_mul_left c hm
  obtain ⟨v, hv, b, h⟩ := exists_fraction_cut hd (fun _ ↦ c * m) (fun j ↦ p (s j))
    (fun _ ↦ hn) (fun j ↦ gp (s j)) lower
  let good (j : Fin (d + 1)) (a : Fin (c * m)) :=
    if lower j then ⟪v, p (s j) a⟫_ℝ < b else b < ⟪v, p (s j) a⟫_ℝ
  have rows (j) : ∃ e : Fin m ↪ Fin (c * m), ∀ a, good j (e a) := by
    apply select_indices
    apply Nat.le_of_mul_le_mul_left (c := c) _ hc
    by_cases hside : lower j = true <;> simpa [good, hside, c] using h j
  choose emb hemb using rows
  let e (i : I) : Fin m ↪ Fin (c * m) :=
    if hi : ∃ j, s j = i then emb hi.choose else Fin.castLEEmb (Nat.le_mul_of_pos_left m hc)
  refine ⟨e, v, hv, b, ?_⟩
  intro j a
  have he (h : ∃ r, s r = s j) : h.choose = j := s.injective h.choose_spec
  simpa only [e, dite_eq_left (show ∃ r, s r = s j from ⟨j, rfl⟩), he] using hemb j a

/-- **Simultaneous positive-fraction cuts.** In $\mathbb R^d$ with $d>0$, start with groups of
$N$ points, each in general position. Prescribe $r$ cuts; each assigns lower or upper sides to
$d+1$ distinct groups. If $m\ge d$ and $N\ge (2(d+1))^r m$, one can keep $m$ distinct indices
in each group so that for each cut a single oriented hyperplane places all retained points of
the designated groups on their prescribed open sides. -/
public theorem exists_simultaneous_cuts {I J : Type*} {d N : ℕ} (hd : 0 < d)
    (p : I → Fin N → EuclideanSpace ℝ (Fin d)) (gp : ∀ i, IsGeneralPosition ℝ d (p i))
    (s : J → Fin (d + 1) ↪ I) (lower : J → Fin (d + 1) → Bool) (R : Finset J)
    (m : ℕ) (hm : d ≤ m) (hN : (2 * (d + 1)) ^ R.card * m ≤ N) :
    ∃ e : I → Fin m ↪ Fin N, ∀ j ∈ R, ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧
      ∃ b : ℝ, ∀ l a, if lower j l then ⟪v, p (s j l) (e (s j l) a)⟫_ℝ < b
        else b < ⟪v, p (s j l) (e (s j l) a)⟫_ℝ := by
  classical
  induction R using Finset.induction_on generalizing m with
  | empty => exact ⟨fun _ ↦ Fin.castLEEmb (by simpa using hN), by simp⟩
  | @insert j R hj ih =>
    let c := 2 * (d + 1)
    have hm' : d ≤ c * m := hm.trans (Nat.le_mul_of_pos_left _ (by dsimp [c]; positivity))
    obtain ⟨e, he⟩ := ih (c * m) hm' (by
      simpa only [Finset.card_insert_of_notMem hj, pow_succ, Nat.mul_assoc, c] using hN)
    obtain ⟨e', v, hv, b, hcut⟩ := select_one_cut hd hm (fun i ↦ p i ∘ e i)
      (fun i ↦ generalPosition_comp (gp i) (e i)) (s j) (lower j)
    refine ⟨fun i ↦ (e' i).trans (e i), ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨v, hv, b, hcut⟩
    · obtain ⟨w, hw, t, ht⟩ := he r hr
      exact ⟨w, hw, t, fun l a ↦ ht l (e' (s r l) a)⟩

end MathlibExt.Combinatorics.ConvexPosition3D
