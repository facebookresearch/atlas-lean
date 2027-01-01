/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.GroupTheory.NielsenLengths.Relabel
public import MathlibExt.GroupTheory.NielsenLengths.Packing
import Mathlib.Tactic.Linarith

/-!
# Evaluating projected kernels at verified representatives

A table row gives a pair of base word codes and a witness for each slot.
A single table can be used for several projections. The first check is
independent of the integer matrices. The second matches the word pairs in
triangular order and checks that the projection uses only verified slots.
-/

@[expose] public section

namespace MathlibExt.NielsenLengths.Evaluator

/-- An ordered pair of word codes and the hints for its slots. -/
abbrev Entry := (ℕ × ℕ) × List ℕ

/-- A list of integer rows labeled by base word codes. -/
abbrev Matrix := List (List ℤ × ℕ)

/-- A code table assigns a representative of length at most four to each key. -/
def representative (r : ℕ → ℕ) (i : ℕ) := Odd.decode 4 (r i)

/-- Key carried by a hint, above its six signed basis witness digits. -/
def key (h : ℕ) := h / 1000000

/-- Check the signed basis witness in the last six digits against the
indicated representative. -/
def verify (r : ℕ → ℕ) (w : Odd.Word) (h : ℕ) :=
  Relabel.verify w (r (key h)) (h % 1000000)

/-- Verify slots `0,…,n−1` for every pair of words in a table. -/
def check (r : ℕ → ℕ) (n : ℕ) (t : List Entry) :=
  t.all fun e => (List.range n).all fun i =>
    verify r (Alignments.word e.1 i) (e.2[i]?.getD 0)

/-- If two tables pass the same slot checks, their concatenation passes too. -/
theorem check_append (r : ℕ → ℕ) (n : ℕ) (s t : List Entry)
    (a : check r n s = true) (b : check r n t = true) : check r n (s ++ t) = true := by
  simp only [check, List.all_append, Bool.and_eq_true] at *
  exact ⟨a,b⟩

/-- Replace slots in a coefficient list with the corresponding keys,
defaulting to the key of hint zero beyond the end of `h`. -/
def replace (h : List ℕ) (p : List (ℤ × ℕ)) :=
  p.map fun z => (z.1, key (h[z.2]?.getD 0))

/-- Pair each contraction coefficient with the corresponding table entry,
scaling the indicated projection at each pair. Stop if either list ends. -/
def run (p : List (ℤ × ℕ)) (s : List (ℤ × ℕ × ℕ)) (t : List Entry) :=
  (List.zipWith (fun a e => Alignments.scale a.1 (replace e.2 p)) s t).flatten

variable {D : Cost} {r : ℕ → ℕ} {n : ℕ}

private theorem replace_value (inv : Odd.Invariant D) (e : Entry)
    (h : ∀ i ∈ List.range n, verify r (Alignments.word e.1 i) (e.2[i]?.getD 0) = true)
    (p : List (ℤ × ℕ)) (hp : ∀ i ∈ p, i.2 < n) :
    value (cost D ∘ representative r) (replace e.2 p) =
      value (cost D ∘ Alignments.word e.1) p := by
  simp only [value, replace, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact congrArg ((a.1 : ℝ) * ·)
    (Relabel.verify_eq D inv _ _ _ (h _ (List.mem_range.mpr (hp _ ha)))).symm

private theorem run_value (inv : Odd.Invariant D) (a b c : Part)
    (hp : ∀ i ∈ Alignments.packet a b c, i.2 < n)
    (s : List (ℤ × ℕ × ℕ)) (t : List Entry) (ok : check r n t = true)
    (shape : s.map Prod.snd = t.map Prod.fst) :
    value (cost D ∘ representative r) (run (Alignments.packet a b c) s t) =
      value (block (Alignments.family D) a b c) s := by
  induction s generalizing t with
  | nil => cases t <;> rfl
  | cons z s ih =>
    cases t with
    | nil => contradiction
    | cons e t =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at shape
      simp only [check, List.all_cons, Bool.and_eq_true, List.all_eq_true] at ok
      have next := ih t (List.all_eq_true.mpr fun e he => List.all_eq_true.mpr (ok.2 e he)) shape.2
      have eq : run (Alignments.packet a b c) (z :: s) (e :: t) =
          Alignments.scale z.1 (replace e.2 (Alignments.packet a b c)) ++
          run (Alignments.packet a b c) s t := by simp only [run, List.zipWith_cons_cons,
            List.flatten_cons]
      have plus (u v : List (ℤ × ℕ)) (f : ℕ → ℝ) :
          value f (u ++ v) = value f u + value f v := by simp [value]
      rw [eq, plus, Alignments.scale_value, replace_value inv e ok.1 _ hp,
        Alignments.packet_value, next, ← shape.1]
      rfl

/-- Suppose the cost is invariant under signed basis changes on both sides
and inversion, and the triple kernel is symmetric and nonnegative on finite
integer combinations. Any projected contraction evaluated using a verified
table is nonnegative if its slots are in range and its word pairs agree
with the table in order. -/
theorem nonneg (inv : Odd.Invariant D) (pos : Form (triples (Alignments.family D)))
    (a b c : Part) (m : Matrix) (t : List Entry)
    (hp : (Alignments.packet a b c).all (fun i => decide (i.2 < n)) = true)
    (ok : check r n t = true)
    (shape : (contraction m).map Prod.snd = t.map Prod.fst) :
    0 ≤ value (cost D ∘ representative r) (run (Alignments.packet a b c) (contraction m) t) := by
  rw [run_value inv a b c
    (fun i hi => of_decide_eq_true (List.all_eq_true.mp hp i hi)) _ t ok shape]
  exact contraction_nonneg _ (pos.block a b c).symm (pos.block a b c).pos m

/-- Verify a list of individual words using a hint per term. -/
def direct (r : ℕ → ℕ) : List (ℤ × Odd.Word) → List ℕ → Bool
  | [], [] => true
  | a :: t, h :: l => verify r a.2 h && direct r t l
  | _, _ => false

/-- Replace a list of words by the keys of corresponding hints. Stop if
either list ends. -/
def reduced (t : List (ℤ × Odd.Word)) (h : List ℕ) :=
  List.zipWith (fun a k => (a.1,key k)) t h

/-- Directly verified replacements preserve evaluation of a list of words
for any length invariant under signed basis changes and inversion. -/
theorem direct_value (inv : Odd.Invariant D) (t : List (ℤ × Odd.Word)) (h : List ℕ)
    (ok : direct r t h = true) :
    value (cost D ∘ representative r) (reduced t h) = value (cost D) t := by
  induction t generalizing h with
  | nil => cases h <;> rfl
  | cons a t ih =>
    cases h with
    | nil => contradiction
    | cons k l =>
      rw [direct, Bool.and_eq_true] at ok
      have eq := ih l ok.2
      simp only [value, reduced, List.zipWith_cons_cons, List.map_cons, List.sum_cons] at eq ⊢
      rw [eq]
      exact congrArg (fun x => (a.1 : ℝ) * x + _) (Relabel.verify_eq D inv _ _ _ ok.1).symm

end MathlibExt.NielsenLengths.Evaluator
