/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.GridLogic
import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Assembly
import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Seams

/-!
# Numbering the grid for the parity argument

The output itself uses row-major numbers. For the obstruction only, reverse
the columns in every odd row and apply the corresponding local permutation.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open TriangleFreeIndependentSet Cell Drawing
open RayIntersectionClique.Book (column block backward column_spec)

private def index (n i j x : ℕ) := block n i j * 311 + pos (decide (i % 2 = 1)) x

private def number (n v : ℕ) : ℕ :=
  index n (locate n v).1 (locate n v).2.1 (locate n v).2.2

variable {n i j x y : ℕ}

private theorem quotient (hj : j < n) : block n i j / n = i := by
  have hc := (column_spec i hj).1
  exact ((Nat.div_mod_unique (a := block n i j) (b := n) (d := i) (c := column n i j)
    (Nat.zero_lt_of_lt hj)).mpr ⟨by simp [block, Nat.add_comm, Nat.mul_comm], hc⟩).1

private theorem coords (n i j : ℕ) (hx : x < 311) :
    index n i j x / 311 = block n i j ∧
    index n i j x % 311 = pos (decide (i % 2 = 1)) x :=
  (Nat.div_mod_unique (by decide)).mpr
    ⟨by simp [index, Nat.add_comm, Nat.mul_comm], pos_lt _ hx⟩

private theorem numbered (i : ℕ) (hj : j < n) (hx : x < 311) :
    number n (addr n i j x) = index n i j x := by
  simp [number, locate_addr hj hx]

private theorem index_inj {k l : ℕ} (hj : j < n) (hl : l < n)
    (hx : x < 311) (hy : y < 311) (he : index n i j x = index n k l y) :
    addr n i j x = addr n k l y := by
  obtain ⟨h₁, h₂⟩ := coords n i j hx
  rw [he, (coords n k l hy).1] at h₁
  have hki := congrArg (· / n) h₁
  rw [quotient hj, quotient hl] at hki
  subst k
  have hlj : l = j := by
    unfold block column backward at h₁
    split at h₁ <;> omega
  subst l
  rw [he, (coords n i j hy).2] at h₂
  rw [pos_inj hy hx h₂]

private theorem numbering_inj (m : ℕ) (hn : 0 < n) :
    Function.Injective (fun v : Fin (m * n * 311) => number n v.val) := by
  have rep (v : ℕ) : ∃ i j x, j < n ∧ x < 311 ∧ v = addr n i j x := by
    refine ⟨v / 311 / n, v / 311 % n, v % 311, Nat.mod_lt _ hn, Nat.mod_lt _ (by decide), ?_⟩
    unfold addr
    rw [Nat.mul_comm (v / 311 / n), Nat.div_add_mod, Nat.mul_comm, Nat.div_add_mod]
  intro u v he
  apply Fin.ext
  change number n u.val = number n v.val at he
  obtain ⟨i, j, x, hj, hx, hu⟩ := rep u.val
  obtain ⟨k, l, y, hl, hy, hv⟩ := rep v.val
  rw [hu, hv, numbered i hj hx, numbered k hl hy] at he
  exact hu.trans ((index_inj hj hl hx hy he).trans hv.symm)

private theorem inner_drawn (hj : j < n) (h : (x, y) ∈ superEdges) :
    ∃ f, Drawn n (index n i j x) (index n i j y) f := by
  obtain ⟨hu, hv⟩ := super_bounds _ h
  obtain ⟨ha, ha'⟩ := coords n i j (hu.trans hv)
  obtain ⟨hb, hb'⟩ := coords n i j hv
  obtain ⟨f, hf⟩ := certified_of_edge (decide (i % 2 = 1)) h
  refine ⟨_, Or.inl (.inner _ ha hb f ?_)⟩
  rw [quotient hj, ha', hb']
  exact hf

private theorem across_row (i : ℕ) (hj : j + 1 < n) (b : Bool) :
    ∃ f, Drawn n (index n i j (port 202 b)) (index n i (j + 1) (port 18 (!b))) f := by
  have he := coords n i j (x := port 202 b) (by cases b <;> decide)
  have hw := coords n i (j + 1) (x := port 18 (!b)) (by cases b <;> decide)
  by_cases hi : i % 2 = 1
  · refine ⟨_, Or.inr (.seam false (.inl ⟨rfl, ?_⟩))⟩
    unfold Horizontal
    rw [he.1, he.2, hw.1, hw.2]
    cases b <;> simp [block, column, backward, hi, port, pos] <;> omega
  · refine ⟨_, Or.inl (.seam false (.inl ⟨rfl, ?_⟩))⟩
    unfold Horizontal
    rw [he.1, he.2, hw.1, hw.2]
    cases b <;> simp [block, column, backward, hi, port, pos] <;> omega

private theorem down_column (i : ℕ) (hj : j < n) (b : Bool) :
    ∃ f, Drawn n (index n i j (port 176 b)) (index n (i + 1) j (port 40 (!b))) f := by
  have hs := coords n i j (x := port 176 b) (by cases b <;> decide)
  have ht := coords n (i + 1) j (x := port 40 (!b)) (by cases b <;> decide)
  refine ⟨_, Or.inl (.seam _ (.inr ⟨i, rfl, ?_⟩))⟩
  rw [hs.1, hs.2, ht.1, ht.2]
  by_cases hi : i % 2 = 1
  · have hi' : (i + 1) % 2 ≠ 1 := by omega
    cases b <;> simp [block, column, backward, Nat.succ_mul, hi, hi', port, pos] <;> omega
  · have hi' : (i + 1) % 2 = 1 := by omega
    cases b <;> simp [block, column, backward, Nat.succ_mul, hi, hi', port, pos] <;> omega

private theorem edge_drawn {m : ℕ} {bits : List Bool} (he : (x, y) ∈ (grid m n bits).2.1) :
    ∃ f, Drawn n (number n x) (number n y) f := by
  obtain ⟨i, _, j, hj, hh⟩ := mem_board.mp he
  rcases mem_chunk.mp hh with ⟨⟨u,v⟩, h, rfl, rfl⟩ | ⟨hj', b, rfl, rfl⟩ | ⟨_, b, rfl, rfl⟩
  · obtain ⟨hu, hv⟩ := local_bounds h
    rw [numbered i hj (hu.trans hv), numbered i hj hv]
    exact inner_drawn hj (edges_sub _ _ _ _ _ h)
  · rw [numbered i hj (by cases b <;> decide), numbered i hj' (by cases b <;> decide)]
    exact across_row i hj' b
  · rw [numbered i hj (by cases b <;> decide), numbered (i + 1) hj (by cases b <;> decide)]
    exact down_column i hj b

/-- For every positive width, the graph emitted for any height and any mask
has no subdivision of K₃,₃. -/
public theorem grid_excludes (m : ℕ) (hn : 0 < n) (bits : List Bool) :
    ¬ HasK33Subdivision (Graph (grid m n bits)) := by
  refine excludes (G := Graph (grid m n bits)) n _ (numbering_inj m hn) ?_
  intro u v h
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h | h
  · exact edge_drawn h
  · obtain ⟨f, hf⟩ := edge_drawn h
    exact ⟨f, Or.symm hf⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free
