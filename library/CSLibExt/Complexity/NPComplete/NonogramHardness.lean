/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NonogramDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to NONOGRAM

The reduction is derived here, starting from the loop-free 3-coloring instances produced by
`CSLibExt.Complexity.NPComplete.GraphColoring.Hardness`. Given `n` vertices and a loop-free edge
list `es` of length `m`, pad the vertex count to `V = n + 1` so that the grid is nonempty. Create
`N = 3 * (V + m)` Boolean variables: `x_{v, c}` indicating that vertex `v < V` receives color
`c < 3`, and `s_{e, c}` indicating that neither endpoint of edge `e < m` receives color `c < 3`.
These satisfy `M = V + 3 * m` three-variable exact-one constraints: each vertex has one color, and
each edge-color pair `(e, c)` has one true variable among `{x_{u, c}, x_{w, c}, s_{e, c}}`. In any
satisfying assignment the total number of true variables is fixed to `K = V + m`.

Encode this system as a `2 * N` by `4 * M` nonogram whose odd rows are empty and whose column clues
are all runs of length `1`. Each even row `2 * i` consists of `M` four-cell blocks: `[1, 1]` when
variable `i` participates in constraint `j` and `[3]` otherwise. Every such row has total slack `1`
(`sum + length = 4 * M`), so each variable row must have `true` at column `0`, at `4 * M - 1`,
or both. Columns `0` and `4 * M - 1` demand `K` and `N - K` ones respectively, forcing every even
row to be uniquely locked to either its left-aligned (`x_i = true`) or right-aligned (`x_i = false`)
placement. Column `4 * j + 2` then counts `N - 3` fixed ones plus the true variables in constraint
`j`, so its clue of `N - 2` ones enforces every exact-one constraint.

The polynomial-time encoder parses the unary graph encoding produced by `reduceCol` directly with
finite-state scans, `polyFlatMapRange`, and a bounded iteration over the framed edge list, emitting
only the constant clue values `1` and `3`. Its correctness theorem applies to well-formed unary
graph encodings `encodeE n es` as produced by `reduceCol`.

## References

- [N. Ueda and T. Nagao, *NP-completeness results for NONOGRAM via parsimonious reductions*
  (Technical Report TR96-0008, 1996)][ueda1996nonogram] (not read; unverified), for the underlying
  NP-hardness result.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Nonogram

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap bitEncode_cons)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ

/-! ### Run-length structure -/

private theorem runs_false_cons (l : Bits) : Runs (false :: l) = Runs l := by
  simp [Runs, RunsStep]

private theorem runs_append_false (l : Bits) : Runs (l ++ [false]) = Runs l := by
  simp [Runs, RunsStep]

private theorem foldr_runsStep_append (l : Bits) (rs : List ℕ) :
    l.foldr RunsStep (0, rs) =
      ((l.foldr RunsStep (0, [])).1, (l.foldr RunsStep (0, [])).2 ++ rs) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldr_cons, ih, RunsStep]
    cases b with
    | true => rfl
    | false =>
      cases (l.foldr RunsStep (0, [])).1 <;> simp

private theorem runs_append_false_cons (l₁ l₂ : Bits) :
    Runs (l₁ ++ false :: l₂) = Runs l₁ ++ Runs l₂ := by
  have h : (false :: l₂).foldr RunsStep (0, []) = (0, Runs l₂) := by
    simp [Runs, RunsStep]
  unfold Runs
  rw [List.foldr_append, h, foldr_runsStep_append]
  dsimp only
  split <;> rfl

private theorem runs_replicate_false (n : ℕ) : Runs (List.replicate n false) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, runs_false_cons, ih]

private theorem runs_eq_nil_iff (l : Bits) : Runs l = [] ↔ ∀ b ∈ l, b = false := by
  induction l with
  | nil => simp [Runs]
  | cons b l ih =>
    cases b with
    | false => simp [runs_false_cons, ih]
    | true =>
      have hne : Runs (true :: l) ≠ [] := by
        simp [Runs, RunsStep]
      simp [hne]

private theorem runs_interleave_false (l : Bits) :
    Runs (l.flatMap fun b => [b, false]) = List.replicate (l.count true) 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change Runs ([b] ++ false :: l.flatMap fun b => [b, false]) = _
    rw [runs_append_false_cons, ih]
    cases b with
    | false => simp [Runs, RunsStep]
    | true => simp [Runs, RunsStep, List.replicate_succ]

private theorem runs_true_true_cons (l : Bits) :
    ∃ k rs, Runs (true :: l) = (k + 1) :: rs ∧ Runs (true :: true :: l) = (k + 2) :: rs := by
  refine ⟨(l.foldr RunsStep (0, [])).1, (l.foldr RunsStep (0, [])).2, ?_, ?_⟩
  · simp [Runs, RunsStep]
  · simp [Runs, RunsStep, Nat.add_assoc]

private theorem runs_bound (l : Bits) :
    (Runs l).sum + (Runs l).length ≤ l.length + (l.headD false).toNat := by
  induction l with
  | nil => simp [Runs]
  | cons b l ih =>
    cases b with
    | false =>
      rw [runs_false_cons]
      have h0 : (l.headD false).toNat ≤ 1 := by cases l.headD false <;> decide
      simp only [List.length_cons, List.headD_cons, Bool.toNat_false, Nat.add_zero]
      omega
    | true =>
      cases l with
      | nil => simp [Runs, RunsStep]
      | cons c t =>
        cases c with
        | false =>
          have h1 : Runs (true :: false :: t) = 1 :: Runs t := by
            simp [Runs, RunsStep]
          rw [h1]
          rw [runs_false_cons] at ih
          simp only [List.sum_cons, List.length_cons, List.headD_cons, Bool.toNat_false,
            Bool.toNat_true, Nat.add_zero] at ih ⊢
          omega
        | true =>
          obtain ⟨k, rs, h1, h2⟩ := runs_true_true_cons t
          rw [h2]
          rw [h1] at ih
          simp only [List.sum_cons, List.length_cons, List.headD_cons, Bool.toNat_true] at ih ⊢
          omega

private theorem runs_tight (l : Bits) :
    (Runs l).sum + (Runs l).length = l.length + 1 →
    l ++ [false] = (Runs l).flatMap (fun k => List.replicate k true ++ [false]) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    intro h
    cases l with
    | nil => simp [Runs] at h
    | cons b l =>
      cases b with
      | false =>
        have hb := runs_bound (false :: l)
        simp only [List.headD_cons, Bool.toNat_false, Nat.add_zero] at hb
        omega
      | true =>
        cases l with
        | nil => simp [Runs, RunsStep]
        | cons c t =>
          cases c with
          | false =>
            have h1 : Runs (true :: false :: t) = 1 :: Runs t := by
              simp [Runs, RunsStep]
            have ht : (Runs t).sum + (Runs t).length = t.length + 1 := by
              have hb := runs_bound t
              have h0 : (t.headD false).toNat ≤ 1 := by cases t.headD false <;> decide
              rw [h1] at h
              simp only [List.sum_cons, List.length_cons] at h
              have hlen : (true :: false :: t).length = t.length + 2 := rfl
              omega
            have iht := ih t.length (by simp only [List.length_cons] at hn; omega) t rfl ht
            rw [h1, List.flatMap_cons]
            simpa [List.replicate_one] using iht
          | true =>
            obtain ⟨k, rs, h1, h2⟩ := runs_true_true_cons t
            have ht : (Runs (true :: t)).sum + (Runs (true :: t)).length =
                (true :: t).length + 1 := by
              rw [h2] at h
              rw [h1]
              have hlen : (true :: true :: t).length = t.length + 2 := rfl
              simp only [List.sum_cons, List.length_cons] at h ⊢
              omega
            have ih1 := ih (true :: t).length
              (by simp only [List.length_cons] at hn ⊢; omega) (true :: t) rfl ht
            rw [h1] at ih1
            rw [h2]
            simp only [List.flatMap_cons, List.cons_append] at ih1 ⊢
            rw [List.replicate_succ, List.cons_append, List.cons_append]
            exact congrArg (true :: ·) ih1

private theorem false_cons_flatMap_right (rs : List ℕ) :
    false :: rs.flatMap (fun k => List.replicate k true ++ [false]) =
      rs.flatMap (fun k => false :: List.replicate k true) ++ [false] := by
  induction rs with
  | nil => rfl
  | cons k rs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.append_assoc]
    exact congrArg (fun t => false :: List.replicate k true ++ t) ih

private theorem runs_tight_right (l : Bits)
    (h : (Runs l).sum + (Runs l).length = l.length + 1) :
    false :: l = (Runs l).flatMap (fun k => false :: List.replicate k true) := by
  have h1 := congrArg (false :: ·) (runs_tight l h)
  rw [false_cons_flatMap_right] at h1
  exact List.append_inj_left' h1 rfl

/-! ### The 3-coloring to NONOGRAM construction -/

private def mem (V : ℕ) (es : List Edge) (i j : ℕ) : Bool :=
  if j < V then decide (i / 3 = j)
  else
    let e := (j - V) / 3
    let c := (j - V) % 3
    let p := es.getD e (0, 0)
    decide (i % 3 = c ∧ (i / 3 = p.1 ∨ i / 3 = p.2 ∨ i / 3 = V + e))

private def rowClue (V : ℕ) (es : List Edge) (i : ℕ) : List ℕ :=
  (List.range (V + 3 * es.length)).flatMap fun j => if mem V es i j then [1, 1] else [3]

private def rowsOf (V : ℕ) (es : List Edge) : List (List ℕ) :=
  (List.range (3 * (V + es.length))).flatMap fun i => [rowClue V es i, []]

private def colBlock (V m : ℕ) : List (List ℕ) :=
  [List.replicate (V + m) 1,
   List.replicate (3 * (V + m) - 1) 1,
   List.replicate (3 * (V + m) - 2) 1,
   List.replicate (2 * (V + m)) 1]

private def colsOf (V m : ℕ) : List (List ℕ) :=
  (List.replicate (V + 3 * m) (colBlock V m)).flatten

private def target (V : ℕ) (es : List Edge) : NonogramInstance :=
  (rowsOf V es, colsOf V es.length)

private def cellBlock (inC val : Bool) : Bits :=
  match inC, val with
  | false, true => [true, true, true, false]
  | false, false => [false, true, true, true]
  | true, true => [true, false, true, false]
  | true, false => [false, true, false, true]

private def rowBits (V : ℕ) (es : List Edge) (x : ℕ → Bool) (i : ℕ) : Bits :=
  (List.range (V + 3 * es.length)).flatMap fun j => cellBlock (mem V es i j) (x i)

private theorem length_rowBits (V : ℕ) (es : List Edge) (x : ℕ → Bool) (i : ℕ) :
    (rowBits V es x i).length = 4 * (V + 3 * es.length) := by
  have h : (List.range (V + 3 * es.length)).map
      (fun j => (cellBlock (mem V es i j) (x i)).length) =
      List.replicate (List.range (V + 3 * es.length)).length 4 := by
    rw [List.map_eq_replicate_iff]
    intro j _
    cases mem V es i j <;> cases x i <;> rfl
  rw [rowBits, List.length_flatMap, h, List.sum_replicate, smul_eq_mul, List.length_range,
    Nat.mul_comm]

private theorem rowBits_eq_flatMap_clue (V : ℕ) (es : List Edge) (x : ℕ → Bool) (i : ℕ) :
    rowBits V es x i =
      if x i then (rowClue V es i).flatMap (fun k => List.replicate k true ++ [false])
      else (rowClue V es i).flatMap (fun k => false :: List.replicate k true) := by
  unfold rowBits rowClue
  cases hx : x i with
  | true =>
    simp only [↓reduceIte, List.flatMap_assoc]
    refine List.flatMap_congr fun j _ => ?_
    cases mem V es i j <;> rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_assoc]
    refine List.flatMap_congr fun j _ => ?_
    cases mem V es i j <;> rfl

private theorem runs_flatMap_left (rs : List ℕ) (hpos : ∀ k ∈ rs, 0 < k) :
    Runs (rs.flatMap fun k => List.replicate k true ++ [false]) = rs := by
  induction rs with
  | nil => rfl
  | cons k rs ih =>
    have hk : 0 < k := hpos k (by simp)
    have hrest : ∀ r ∈ rs, 0 < r := fun r hr => hpos r (by simp [hr])
    have hrep : Runs (List.replicate k true) = [k] := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      clear hk hpos hrest ih
      induction k' with
      | zero => rfl
      | succ k' ih =>
        have h := runs_true_true_cons (List.replicate k' true)
        rw [List.replicate_succ] at ih ⊢
        obtain ⟨m, r, h1, h2⟩ := h
        rw [h1] at ih
        injection ih with hm hr
        subst hr
        have : m = k' := by omega
        subst this
        exact h2
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append, runs_append_false_cons,
      hrep, ih hrest]
    rfl

private theorem runs_flatMap_right (rs : List ℕ) (hpos : ∀ k ∈ rs, 0 < k) :
    Runs (rs.flatMap fun k => false :: List.replicate k true) = rs := by
  rw [← runs_append_false, ← false_cons_flatMap_right, runs_false_cons]
  exact runs_flatMap_left rs hpos

private theorem rowClue_pos (V : ℕ) (es : List Edge) (i k : ℕ) (hk : k ∈ rowClue V es i) :
    0 < k := by
  simp only [rowClue, List.mem_flatMap] at hk
  obtain ⟨j, -, hj⟩ := hk
  split at hj <;> simp at hj <;> omega

private theorem rowClue_sum_add_length (V : ℕ) (es : List Edge) (i : ℕ) :
    (rowClue V es i).sum + (rowClue V es i).length = 4 * (V + 3 * es.length) := by
  have h : ∀ l : List ℕ,
      (l.flatMap fun j => if mem V es i j then [1, 1] else [3]).sum +
      (l.flatMap fun j => if mem V es i j then [1, 1] else [3]).length = 4 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.sum_append, List.length_append, List.length_cons]
      cases mem V es i a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.sum_cons,
        List.sum_nil, List.length_cons, List.length_nil] <;> omega
  simpa [rowClue] using h (List.range (V + 3 * es.length))

private theorem runs_rowBits (V : ℕ) (es : List Edge) (x : ℕ → Bool) (i : ℕ) :
    Runs (rowBits V es x i) = rowClue V es i := by
  rw [rowBits_eq_flatMap_clue]
  cases x i with
  | true => exact runs_flatMap_left _ (rowClue_pos V es i)
  | false => exact runs_flatMap_right _ (rowClue_pos V es i)

private theorem getD_flatMap_const_length {α β : Type*} (l : List α) (f : α → List β) (d : ℕ)
    (hd : 0 < d) (hlen : ∀ a ∈ l, (f a).length = d) (k : ℕ) (hk : k < d * l.length) (z : β)
    (a₀ : α) :
    (l.flatMap f).getD k z = (f (l.getD (k / d) a₀)).getD (k % d) z := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    rw [List.flatMap_cons]
    have ha : (f a).length = d := hlen a (by simp)
    have hl : (l.flatMap f).length = d * l.length := by
      have hm : l.map (fun x => (f x).length) = List.replicate l.length d := by
        rw [List.map_eq_replicate_iff]
        exact fun x hx => hlen x (by simp [hx])
      rw [List.length_flatMap, hm, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    by_cases hlt : k < d
    · have hdiv : k / d = 0 := Nat.div_eq_of_lt hlt
      have hmod : k % d = k := Nat.mod_eq_of_lt hlt
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, ha]; omega),
        List.getElem_append_left (by omega)]
      simp only [hdiv, hmod, List.getD_cons_zero]
      exact (List.getD_eq_getElem (f a) z (by omega)).symm
    · have hge : d ≤ k := by omega
      have hk' : k - d < d * l.length := by
        rw [List.length_cons, Nat.mul_succ] at hk; omega
      have hdiv : k / d = (k - d) / d + 1 := Nat.div_eq_sub_div hd hge
      have hmod : k % d = (k - d) % d := Nat.mod_eq_sub_mod hge
      have hsub : (f a ++ l.flatMap f)[k]'(by rw [List.length_append, ha, hl]; omega) =
          (l.flatMap f)[k - d]'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        congr 1
        omega
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, ha, hl]; omega), hsub,
        ← List.getD_eq_getElem (l.flatMap f) z (by omega),
        ih (fun x hx => hlen x (by simp [hx])) (k - d) hk']
      simp only [hdiv, hmod, List.getD_cons_succ]

private theorem rowBits_getD (V : ℕ) (es : List Edge) (x : ℕ → Bool) (i j r : ℕ)
    (hj : j < V + 3 * es.length) (hr : r < 4) :
    (rowBits V es x i).getD (4 * j + r) false =
      (cellBlock (mem V es i j) (x i)).getD r false := by
  have h := getD_flatMap_const_length (List.range (V + 3 * es.length))
    (fun j => cellBlock (mem V es i j) (x i)) 4 (by omega)
    (fun a _ => by cases mem V es i a <;> cases x i <;> rfl) (4 * j + r)
    (by simp; omega) false 0
  rw [rowBits, h, show (4 * j + r) / 4 = j by omega, show (4 * j + r) % 4 = r by omega,
    List.getD_eq_getElem (List.range _) 0 (by simp; omega), List.getElem_range]

private theorem rowsOf_length (V : ℕ) (es : List Edge) :
    (rowsOf V es).length = 2 * (3 * (V + es.length)) := by
  rw [rowsOf, List.length_flatMap]
  have hm : (List.range (3 * (V + es.length))).map (fun i => ([rowClue V es i, []]).length) =
      List.replicate (List.range (3 * (V + es.length))).length 2 := by
    rw [List.map_eq_replicate_iff]
    intro _ _; rfl
  rw [hm, List.sum_replicate, smul_eq_mul, List.length_range, Nat.mul_comm]

private theorem rowsOf_getD_even (V : ℕ) (es : List Edge) (i : ℕ)
    (hi : i < 3 * (V + es.length)) :
    (rowsOf V es).getD (2 * i) [] = rowClue V es i := by
  have h := getD_flatMap_const_length (List.range (3 * (V + es.length)))
    (fun i => [rowClue V es i, []]) 2 (by omega) (fun _ _ => rfl) (2 * i)
    (by simp; omega) [] 0
  rw [rowsOf, h, show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega,
    List.getD_eq_getElem (List.range _) 0 (by simp; omega), List.getElem_range]
  rfl

private theorem rowsOf_getD_odd (V : ℕ) (es : List Edge) (i : ℕ)
    (hi : i < 3 * (V + es.length)) :
    (rowsOf V es).getD (2 * i + 1) [] = [] := by
  have h := getD_flatMap_const_length (List.range (3 * (V + es.length)))
    (fun i => [rowClue V es i, []]) 2 (by omega) (fun _ _ => rfl) (2 * i + 1)
    (by simp; omega) [] 0
  rw [rowsOf, h, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]
  rfl

private theorem colsOf_length (V m : ℕ) : (colsOf V m).length = 4 * (V + 3 * m) := by
  simp [colsOf, colBlock]
  omega

private theorem colsOf_getD (V m j r : ℕ) (hj : j < V + 3 * m) (hr : r < 4) :
    (colsOf V m).getD (4 * j + r) [] = (colBlock V m).getD r [] := by
  have hrep : colsOf V m = (List.range (V + 3 * m)).flatMap (fun _ => colBlock V m) := by
    unfold colsOf
    generalize V + 3 * m = k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, ih]
  have h := getD_flatMap_const_length (List.range (V + 3 * m))
    (fun _ => colBlock V m) 4 (by omega) (fun _ _ => rfl) (4 * j + r) (by simp; omega) [] 0
  rw [hrep, h, show (4 * j + r) % 4 = r by omega]

private theorem count_true_eq_sum_range (N : ℕ) (p : ℕ → Bool) :
    ((List.range N).map p).count true = (Finset.range N).sum fun i => (p i).toNat := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.count_append, Finset.sum_range_succ, ih]
    cases hp : p N <;> simp [hp, List.count]

private theorem mem_vertex_iff (V : ℕ) (es : List Edge) (i v : ℕ) (hv : v < V) :
    mem V es i v = decide (i / 3 = v) := by
  simp [mem, hv]

private theorem mem_edge_iff (V : ℕ) (es : List Edge) (i e c : ℕ) (hc : c < 3) :
    mem V es i (V + 3 * e + c) =
      decide (i % 3 = c ∧ (i / 3 = (es.getD e (0, 0)).1 ∨
        i / 3 = (es.getD e (0, 0)).2 ∨ i / 3 = V + e)) := by
  have hge : ¬ (V + 3 * e + c < V) := by omega
  have hdiv : (V + 3 * e + c - V) / 3 = e := by omega
  have hmod : (V + 3 * e + c - V) % 3 = c := by omega
  simp [mem, hge, hdiv, hmod]

private theorem sum_range_three_mul (k : ℕ) (g : ℕ → ℕ) :
    (Finset.range (3 * k)).sum g =
      (Finset.range k).sum fun t => g (3 * t) + g (3 * t + 1) + g (3 * t + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    omega

private theorem sum_three_distinct {N a b c : ℕ} (ha : a < N) (hb : b < N) (hc : c < N)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (g : ℕ → ℕ) :
    (Finset.range N).sum (fun i => if i = a ∨ i = b ∨ i = c then g i else 0) =
      g a + g b + g c := by
  have hsplit (i : ℕ) :
      (if i = a ∨ i = b ∨ i = c then g i else 0) =
      (if i = a then g i else 0) + (if i = b then g i else 0) + (if i = c then g i else 0) := by
    by_cases h1 : i = a
    · subst h1; simp [hab, hac]
    · by_cases h2 : i = b
      · subst h2; simp [h1, hbc]
      · by_cases h3 : i = c
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
  simp [ha, hb, hc]

private theorem sum_mem_vertex (V : ℕ) (es : List Edge) (v : ℕ) (hv : v < V) (g : ℕ → ℕ) :
    (Finset.range (3 * (V + es.length))).sum (fun i => if mem V es i v then g i else 0) =
      g (3 * v) + g (3 * v + 1) + g (3 * v + 2) := by
  rw [← sum_three_distinct (N := 3 * (V + es.length)) (a := 3 * v) (b := 3 * v + 1)
    (c := 3 * v + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) g]
  apply Finset.sum_congr rfl
  intro i _
  rw [mem_vertex_iff V es i v hv]
  by_cases h : i / 3 = v
  · have : i = 3 * v ∨ i = 3 * v + 1 ∨ i = 3 * v + 2 := by omega
    simp only [h, this, decide_true, ↓reduceIte]
  · have : ¬ (i = 3 * v ∨ i = 3 * v + 1 ∨ i = 3 * v + 2) := by omega
    simp only [h, this, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem sum_mem_edge {V : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < V ∧ e.2 < V ∧ e.1 ≠ e.2)
    (e c : ℕ) (he : e < es.length) (hc : c < 3) (g : ℕ → ℕ) :
    (Finset.range (3 * (V + es.length))).sum
        (fun i => if mem V es i (V + 3 * e + c) then g i else 0) =
      g (3 * (es.getD e (0, 0)).1 + c) + g (3 * (es.getD e (0, 0)).2 + c) +
        g (3 * (V + e) + c) := by
  have hmem_e : es.getD e (0, 0) ∈ es := by simp [List.getD, List.getElem?_eq_getElem he]
  obtain ⟨hu, hw, hne⟩ := hb _ hmem_e
  rw [← sum_three_distinct (N := 3 * (V + es.length))
    (a := 3 * (es.getD e (0, 0)).1 + c) (b := 3 * (es.getD e (0, 0)).2 + c)
    (c := 3 * (V + e) + c)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) g]
  apply Finset.sum_congr rfl
  intro i _
  rw [mem_edge_iff V es i e c hc]
  have hiff : (i % 3 = c ∧ (i / 3 = (es.getD e (0, 0)).1 ∨
      i / 3 = (es.getD e (0, 0)).2 ∨ i / 3 = V + e)) ↔
      (i = 3 * (es.getD e (0, 0)).1 + c ∨ i = 3 * (es.getD e (0, 0)).2 + c ∨
        i = 3 * (V + e) + c) := by omega
  by_cases h : i % 3 = c ∧ (i / 3 = (es.getD e (0, 0)).1 ∨
      i / 3 = (es.getD e (0, 0)).2 ∨ i / 3 = V + e)
  · simp only [h, hiff.mp h, and_self, decide_true, ↓reduceIte]
  · simp only [h, mt hiff.mpr h, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem sum_mem_card {V : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < V ∧ e.2 < V ∧ e.1 ≠ e.2) (j : ℕ) (hj : j < V + 3 * es.length) :
    (Finset.range (3 * (V + es.length))).sum (fun i => if mem V es i j then 1 else 0) = 3 := by
  by_cases hjv : j < V
  · exact sum_mem_vertex V es j hjv (fun _ => 1)
  · have hEq : j = V + 3 * ((j - V) / 3) + (j - V) % 3 := by omega
    rw [hEq]
    exact sum_mem_edge hb ((j - V) / 3) ((j - V) % 3) (by omega) (by omega) (fun _ => 1)

private def assignOfColor (V : ℕ) (es : List Edge) (f : ℕ → Fin 3) (i : ℕ) : Bool :=
  if i < 3 * V then decide ((f (i / 3)).val = i % 3)
  else
    let e := i / 3 - V
    let c := i % 3
    let p := es.getD e (0, 0)
    decide ((f p.1).val ≠ c ∧ (f p.2).val ≠ c)

private theorem feasible_of_color {V : ℕ} {es : List Edge} {f : ℕ → Fin 3}
    (hb : ∀ e ∈ es, e.1 < V ∧ e.2 < V ∧ e.1 ≠ e.2) (hf : ColProper f es) :
    NonogramFeasible (target V es) := by
  let N := 3 * (V + es.length)
  let M := V + 3 * es.length
  let x := assignOfColor V es f
  let pic : List Bits := (List.range N).flatMap fun i =>
    [rowBits V es x i, List.replicate (4 * M) false]
  have hpic_len : pic.length = 2 * N := by
    rw [show pic = _ from rfl, List.length_flatMap]
    have hm : (List.range N).map
        (fun i => ([rowBits V es x i, List.replicate (4 * M) false]).length) =
        List.replicate (List.range N).length 2 := by
      rw [List.map_eq_replicate_iff]
      intro _ _; rfl
    rw [hm, List.sum_replicate, smul_eq_mul, List.length_range, Nat.mul_comm]
  have hpic_even : ∀ i < N, pic.getD (2 * i) [] = rowBits V es x i := by
    intro i hi
    have h := getD_flatMap_const_length (List.range N)
      (fun i => [rowBits V es x i, List.replicate (4 * M) false]) 2 (by omega)
      (fun _ _ => rfl) (2 * i) (by simp; omega) [] 0
    rw [show pic = _ from rfl, h, show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega,
      List.getD_eq_getElem (List.range _) 0 (by simp; omega), List.getElem_range]
    rfl
  have hpic_odd : ∀ i < N, pic.getD (2 * i + 1) [] = List.replicate (4 * M) false := by
    intro i hi
    have h := getD_flatMap_const_length (List.range N)
      (fun i => [rowBits V es x i, List.replicate (4 * M) false]) 2 (by omega)
      (fun _ _ => rfl) (2 * i + 1) (by simp; omega) [] 0
    rw [show pic = _ from rfl, h, show (2 * i + 1) / 2 = i by omega,
      show (2 * i + 1) % 2 = 1 by omega]
    rfl
  -- Each vertex block and each edge slack block has sum 1.
  have hv_sum : ∀ v < V,
      (x (3 * v)).toNat + (x (3 * v + 1)).toNat + (x (3 * v + 2)).toNat = 1 := by
    intro v hv
    have h0 : x (3 * v) = decide ((f v).val = 0) := by
      simp [x, assignOfColor, show 3 * v < 3 * V by omega]
    have h1 : x (3 * v + 1) = decide ((f v).val = 1) := by
      simp [x, assignOfColor, show 3 * v + 1 < 3 * V by omega,
        show (3 * v + 1) / 3 = v by omega, show (3 * v + 1) % 3 = 1 by omega]
    have h2 : x (3 * v + 2) = decide ((f v).val = 2) := by
      simp [x, assignOfColor, show 3 * v + 2 < 3 * V by omega,
        show (3 * v + 2) / 3 = v by omega, show (3 * v + 2) % 3 = 2 by omega]
    rw [h0, h1, h2]
    have hlt := (f v).isLt
    rcases (show (f v).val = 0 ∨ (f v).val = 1 ∨ (f v).val = 2 by omega) with h | h | h <;>
      simp [h]
  have he_sum : ∀ e < es.length,
      (x (3 * (V + e))).toNat + (x (3 * (V + e) + 1)).toNat + (x (3 * (V + e) + 2)).toNat = 1 := by
    intro e he
    have hmem : es.getD e (0, 0) ∈ es := by simp [List.getD, List.getElem?_eq_getElem he]
    have hne : (f (es.getD e (0, 0)).1).val ≠ (f (es.getD e (0, 0)).2).val :=
      mt Fin.ext (hf _ hmem)
    have h0 : x (3 * (V + e)) = decide ((f (es.getD e (0, 0)).1).val ≠ 0 ∧
        (f (es.getD e (0, 0)).2).val ≠ 0) := by
      simp [x, assignOfColor, show ¬ 3 * (V + e) < 3 * V by omega]
    have h1 : x (3 * (V + e) + 1) = decide ((f (es.getD e (0, 0)).1).val ≠ 1 ∧
        (f (es.getD e (0, 0)).2).val ≠ 1) := by
      simp [x, assignOfColor, show ¬ 3 * (V + e) + 1 < 3 * V by omega,
        show (3 * (V + e) + 1) / 3 - V = e by omega,
        show (3 * (V + e) + 1) % 3 = 1 by omega]
    have h2 : x (3 * (V + e) + 2) = decide ((f (es.getD e (0, 0)).1).val ≠ 2 ∧
        (f (es.getD e (0, 0)).2).val ≠ 2) := by
      simp [x, assignOfColor, show ¬ 3 * (V + e) + 2 < 3 * V by omega,
        show (3 * (V + e) + 2) / 3 - V = e by omega,
        show (3 * (V + e) + 2) % 3 = 2 by omega]
    rw [h0, h1, h2]
    have ha := (f (es.getD e (0, 0)).1).isLt
    have hb' := (f (es.getD e (0, 0)).2).isLt
    rcases (show (f (es.getD e (0, 0)).1).val = 0 ∨ (f (es.getD e (0, 0)).1).val = 1 ∨
      (f (es.getD e (0, 0)).1).val = 2 by omega) with h | h | h <;>
    rcases (show (f (es.getD e (0, 0)).2).val = 0 ∨ (f (es.getD e (0, 0)).2).val = 1 ∨
      (f (es.getD e (0, 0)).2).val = 2 by omega) with h' | h' | h' <;>
      simp_all
  have htotal : (Finset.range N).sum (fun i => (x i).toNat) = V + es.length := by
    rw [show N = 3 * (V + es.length) from rfl, sum_range_three_mul]
    have h1 : ∀ t ∈ Finset.range (V + es.length),
        (x (3 * t)).toNat + (x (3 * t + 1)).toNat + (x (3 * t + 2)).toNat = 1 := by
      intro t ht
      rw [Finset.mem_range] at ht
      by_cases htv : t < V
      · exact hv_sum t htv
      · have he : t - V < es.length := by omega
        have ht_eq : V + (t - V) = t := by omega
        simpa [ht_eq] using he_sum (t - V) he
    rw [Finset.sum_congr rfl h1]
    simp
  have hcon_sum : ∀ j < M,
      (Finset.range N).sum (fun i => if mem V es i j then (x i).toNat else 0) = 1 := by
    intro j hj
    by_cases hjv : j < V
    · rw [sum_mem_vertex V es j hjv (fun i => (x i).toNat)]
      exact hv_sum j hjv
    · let e := (j - V) / 3
      let col := (j - V) % 3
      have he : e < es.length := by omega
      have hcol : col < 3 := by omega
      have hj_eq : j = V + 3 * e + col := by omega
      have hmem_e : es.getD e (0, 0) ∈ es := by simp [List.getD, List.getElem?_eq_getElem he]
      obtain ⟨hu, hw, hne⟩ := hb _ hmem_e
      let u := (es.getD e (0, 0)).1
      let w := (es.getD e (0, 0)).2
      rw [hj_eq, sum_mem_edge hb e col he hcol (fun i => (x i).toNat)]
      change (x (3 * u + col)).toNat + (x (3 * w + col)).toNat + (x (3 * (V + e) + col)).toNat = 1
      have hx1 : x (3 * u + col) = decide ((f u).val = col) := by
        simp [x, assignOfColor, show 3 * u + col < 3 * V by omega,
          show (3 * u + col) / 3 = u by omega, show (3 * u + col) % 3 = col by omega]
      have hx2 : x (3 * w + col) = decide ((f w).val = col) := by
        simp [x, assignOfColor, show 3 * w + col < 3 * V by omega,
          show (3 * w + col) / 3 = w by omega, show (3 * w + col) % 3 = col by omega]
      have hx3 : x (3 * (V + e) + col) = decide ((f u).val ≠ col ∧ (f w).val ≠ col) := by
        simp [x, assignOfColor, u, w, show ¬ 3 * (V + e) + col < 3 * V by omega,
          show (3 * (V + e) + col) / 3 - V = e by omega,
          show (3 * (V + e) + col) % 3 = col by omega]
      have hdiff : (f u).val ≠ (f w).val := mt Fin.ext (hf _ hmem_e)
      rw [hx1, hx2, hx3]
      by_cases hfu : (f u).val = col <;> by_cases hfw : (f w).val = col <;> simp_all
  refine ⟨pic, ?_, ?_, ?_, ?_⟩
  · rw [hpic_len, target, rowsOf_length]
  · intro row hrow
    simp only [pic, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hrow
    obtain ⟨i, -, rfl | rfl⟩ := hrow
    · rw [length_rowBits, target, colsOf_length]
    · rw [List.length_replicate, target, colsOf_length]
  · intro r hr
    rw [target, rowsOf_length] at hr
    rcases Nat.even_or_odd' r with ⟨i, rfl | rfl⟩
    · rw [hpic_even i (by omega), target, rowsOf_getD_even V es i (by omega), runs_rowBits]
    · rw [hpic_odd i (by omega), target, rowsOf_getD_odd V es i (by omega),
        runs_replicate_false]
  · intro col hcol
    rw [target, colsOf_length] at hcol
    let j := col / 4
    let r := col % 4
    have hj : j < M := by omega
    have hr : r < 4 := by omega
    have hcol_eq : col = 4 * j + r := by omega
    have hcol_list : (List.range pic.length).map (fun row => (pic.getD row []).getD col false) =
        ((List.range N).map fun i => (cellBlock (mem V es i j) (x i)).getD r false).flatMap
          fun b => [b, false] := by
      rw [hpic_len]
      have hsplit : ∀ k : ℕ, k ≤ N →
          (List.range (2 * k)).map (fun row => (pic.getD row []).getD col false) =
          ((List.range k).map fun i => (cellBlock (mem V es i j) (x i)).getD r false).flatMap
            fun b => [b, false] := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Nat.mul_succ, List.range_succ, List.range_succ, List.map_append, List.map_append,
            List.range_succ, List.map_append, List.flatMap_append, ih (by omega)]
          simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
          rw [hpic_even k (by omega), hpic_odd k (by omega), hcol_eq,
            rowBits_getD V es x k j r hj hr]
          have hf0 : (List.replicate (4 * M) false).getD (4 * j + r) false = false := by
            simp [List.getD, show 4 * j + r < 4 * M by omega]
          rw [hf0]
      exact hsplit N le_rfl
    rw [hcol_list, runs_interleave_false, count_true_eq_sum_range, target, hcol_eq,
      colsOf_getD V es.length j r hj hr]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with hr0 | hr1 | hr2 | hr3
    · rw [hr0]
      have hsum :
          (Finset.range N).sum (fun i => ((cellBlock (mem V es i j) (x i)).getD 0 false).toNat) =
          (Finset.range N).sum (fun i => (x i).toNat) := by
        apply Finset.sum_congr rfl; intro i _; cases mem V es i j <;> cases x i <;> rfl
      rw [hsum, htotal]; rfl
    · rw [hr1]
      have h1 :
          (Finset.range N).sum (fun i => ((cellBlock (mem V es i j) (x i)).getD 1 false).toNat) +
          (Finset.range N).sum (fun i => if mem V es i j then (x i).toNat else 0) = N := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ i ∈ Finset.range N,
            ((cellBlock (mem V es i j) (x i)).getD 1 false).toNat +
              (if mem V es i j then (x i).toNat else 0) = 1 := by
          intro i _; cases mem V es i j <;> cases x i <;> rfl
        rw [Finset.sum_congr rfl hpt]
        simp
      have hcs := hcon_sum j hj
      have hval : (Finset.range N).sum
          (fun i => ((cellBlock (mem V es i j) (x i)).getD 1 false).toNat) = N - 1 := by omega
      rw [hval]; rfl
    · rw [hr2]
      have hcard3' : (Finset.range N).sum (fun i => if mem V es i j then 1 else 0) = 3 :=
        sum_mem_card hb j hj
      have h1 :
          (Finset.range N).sum (fun i => ((cellBlock (mem V es i j) (x i)).getD 2 false).toNat) +
          (Finset.range N).sum (fun i => if mem V es i j then 1 else 0) =
          N + (Finset.range N).sum (fun i => if mem V es i j then (x i).toNat else 0) := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ i ∈ Finset.range N,
            ((cellBlock (mem V es i j) (x i)).getD 2 false).toNat +
              (if mem V es i j then 1 else 0) =
            1 + (if mem V es i j then (x i).toNat else 0) := by
          intro i _; cases mem V es i j <;> cases x i <;> rfl
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
        simp
      have hcs := hcon_sum j hj
      have hval : (Finset.range N).sum
          (fun i => ((cellBlock (mem V es i j) (x i)).getD 2 false).toNat) = N - 2 := by
        omega
      rw [hval]; rfl
    · rw [hr3]
      have hsum :
          (Finset.range N).sum (fun i => ((cellBlock (mem V es i j) (x i)).getD 3 false).toNat) +
          (Finset.range N).sum (fun i => (x i).toNat) = N := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ i ∈ Finset.range N,
            ((cellBlock (mem V es i j) (x i)).getD 3 false).toNat + (x i).toNat = 1 := by
          intro i _; cases mem V es i j <;> cases x i <;> rfl
        rw [Finset.sum_congr rfl hpt]
        simp
      have hval : (Finset.range N).sum
          (fun i => ((cellBlock (mem V es i j) (x i)).getD 3 false).toNat) =
          2 * (V + es.length) := by
        omega
      rw [hval]; rfl

private theorem color_of_feasible {V : ℕ} {es : List Edge} (hV : 0 < V)
    (hb : ∀ e ∈ es, e.1 < V ∧ e.2 < V ∧ e.1 ≠ e.2)
    (hf : NonogramFeasible (target V es)) : ∃ f, ColProper f es := by
  let N := 3 * (V + es.length)
  let M := V + 3 * es.length
  obtain ⟨pic, hlen, hwidth, hrows, hcols⟩ := hf
  rw [target, rowsOf_length] at hlen hrows
  rw [target, colsOf_length] at hwidth hcols
  have hrow_len : ∀ r < 2 * N, (pic.getD r []).length = 4 * M := by
    intro r hr
    have hmem : pic.getD r [] ∈ pic := by
      simp [List.getD, List.getElem?_eq_getElem (by omega : r < pic.length)]
    exact hwidth _ hmem
  have hodd_false : ∀ i < N, ∀ c < 4 * M, (pic.getD (2 * i + 1) []).getD c false = false := by
    intro i hi c hc
    have hr := hrows (2 * i + 1) (by omega)
    dsimp only at hr
    rw [rowsOf_getD_odd V es i hi, runs_eq_nil_iff] at hr
    have hl := hrow_len (2 * i + 1) (by omega)
    have hmem : (pic.getD (2 * i + 1) []).getD c false ∈ pic.getD (2 * i + 1) [] := by
      rw [List.getD_eq_getElem (pic.getD (2 * i + 1) []) false (by omega)]
      exact List.getElem_mem _
    exact hr _ hmem
  have hcol_sum : ∀ j < M, ∀ r < 4,
      (Finset.range N).sum (fun i => ((pic.getD (2 * i) []).getD (4 * j + r) false).toNat) =
        ((colBlock V es.length).getD r []).length := by
    intro j hj r hr
    have hc := hcols (4 * j + r) (by omega)
    dsimp only at hc
    rw [colsOf_getD V es.length j r hj hr] at hc
    have hcol_list :
        (List.range pic.length).map (fun row => (pic.getD row []).getD (4 * j + r) false) =
        ((List.range N).map fun i => (pic.getD (2 * i) []).getD (4 * j + r) false).flatMap
          fun b => [b, false] := by
      rw [hlen]
      have hsplit : ∀ k ≤ N,
          (List.range (2 * k)).map (fun row => (pic.getD row []).getD (4 * j + r) false) =
          ((List.range k).map fun i => (pic.getD (2 * i) []).getD (4 * j + r) false).flatMap
            fun b => [b, false] := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Nat.mul_succ, List.range_succ, List.range_succ, List.map_append, List.map_append,
            List.range_succ, List.map_append, List.flatMap_append, ih (by omega)]
          simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
            hodd_false k (by omega) (4 * j + r) (by omega)]
      exact hsplit N le_rfl
    rw [hcol_list, runs_interleave_false, count_true_eq_sum_range] at hc
    have hlen_eq := congrArg List.length hc
    simpa only [List.length_replicate] using hlen_eq
  -- Define u_i = pic[2i][0] and v_i = pic[2i][4M - 1].
  let u : ℕ → Bool := fun i => (pic.getD (2 * i) []).getD 0 false
  let v : ℕ → Bool := fun i => (pic.getD (2 * i) []).getD (4 * M - 1) false
  have huv_ge : ∀ i < N, (u i).toNat + (v i).toNat ≥ 1 := by
    intro i hi
    have hrl := hrow_len (2 * i) (by omega)
    have hr := hrows (2 * i) (by omega)
    dsimp only at hr
    rw [rowsOf_getD_even V es i hi] at hr
    by_contra hlt
    have hu0 : u i = false := by cases h : u i <;> simp_all
    have hv0 : v i = false := by cases h : v i <;> simp_all
    -- Write pic[2i] = false :: mid ++ [false] and contradict runs_bound.
    have hne : pic.getD (2 * i) [] ≠ [] := by
      intro he; rw [he] at hrl; simp [M] at hrl; omega
    obtain ⟨b0, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
    have hb0 : b0 = false := by
      have : (pic.getD (2 * i) []).getD 0 false = b0 := by rw [hcons]; rfl
      exact this.symm.trans hu0
    subst hb0
    have hrest_ne : rest ≠ [] := by
      intro he; rw [hcons, he] at hrl; simp [M] at hrl; omega
    obtain ⟨mid, blast, hlast⟩ : ∃ mid blast, rest = mid ++ [blast] :=
      ⟨rest.dropLast, rest.getLast hrest_ne, (List.dropLast_append_getLast hrest_ne).symm⟩
    have hblast : blast = false := by
      have hidx : (pic.getD (2 * i) []).getD (4 * M - 1) false = blast := by
        have hlm : mid.length = 4 * M - 2 := by
          rw [hcons, hlast] at hrl; simp at hrl; omega
        rw [hcons, hlast, List.getD_eq_getElem _ _ (by simp [hlm]; omega)]
        simp only [show 4 * M - 1 = (mid.length + 1) by omega, List.getElem_cons_succ,
          List.getElem_append_right (le_rfl : mid.length ≤ mid.length), Nat.sub_self,
          List.getElem_cons_zero]
      exact hidx.symm.trans hv0
    subst hblast
    have hruns_mid : Runs mid = rowClue V es i := by
      rw [← hr, hcons, hlast, runs_false_cons, runs_append_false]
    have hbd := runs_bound mid
    have hsum := rowClue_sum_add_length V es i
    have hlm : mid.length = 4 * M - 2 := by
      rw [hcons, hlast] at hrl; simp at hrl; omega
    have hhead : (mid.headD false).toNat ≤ 1 := by cases mid.headD false <;> decide
    rw [hruns_mid, hsum, hlm] at hbd
    omega
  have hsum_u : (Finset.range N).sum (fun i => (u i).toNat) = V + es.length := by
    simpa [u, colBlock] using hcol_sum 0 (by omega) 0 (by omega)
  have hsum_v : (Finset.range N).sum (fun i => (v i).toNat) = 2 * (V + es.length) := by
    have h := hcol_sum (M - 1) (by omega) 3 (by omega)
    have hidx : 4 * (M - 1) + 3 = 4 * M - 1 := by omega
    rw [hidx] at h
    simpa [v, colBlock] using h
  have huv_eq : ∀ i < N, (u i).toNat + (v i).toNat = 1 := by
    have htot : (Finset.range N).sum (fun i => (u i).toNat + (v i).toNat) = N := by
      rw [Finset.sum_add_distrib, hsum_u, hsum_v]; omega
    intro i hi
    by_contra hne
    have hgt : (u i).toNat + (v i).toNat ≥ 2 := by have := huv_ge i hi; omega
    have hsum_ge : (Finset.range N).sum (fun k => (u k).toNat + (v k).toNat) ≥ N + 1 := by
      have h1 : (Finset.range N).sum (fun k => if k = i then 2 else 1) ≤
          (Finset.range N).sum (fun k => (u k).toNat + (v k).toNat) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_range] at hk
        by_cases hki : k = i
        · subst hki; simpa using hgt
        · simp [hki, huv_ge k hk]
      have h2 : (Finset.range N).sum (fun k => if k = i then 2 else 1) = N + 1 := by
        have hpt : ∀ k : ℕ, (if k = i then 2 else 1) = 1 + (if k = i then 1 else 0) := by
          intro k; split <;> omega
        simp_rw [hpt, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq', hi]
      omega
    omega
  -- Lock every even row to `rowBits V es u i`.
  have hrow_lock : ∀ i < N, pic.getD (2 * i) [] = rowBits V es u i := by
    intro i hi
    have hrl := hrow_len (2 * i) (by omega)
    have hr := hrows (2 * i) (by omega)
    dsimp only at hr
    rw [rowsOf_getD_even V es i hi] at hr
    have hsum := rowClue_sum_add_length V es i
    rw [rowBits_eq_flatMap_clue]
    cases hu : u i with
    | true =>
      simp only [↓reduceIte]
      have hv0 : v i = false := by
        have := huv_eq i hi; rw [hu] at this; cases h : v i <;> simp_all
      have hne : pic.getD (2 * i) [] ≠ [] := by
        intro he; rw [he] at hrl; simp [M] at hrl; omega
      obtain ⟨init, blast, hlast⟩ : ∃ init blast, pic.getD (2 * i) [] = init ++ [blast] :=
        ⟨(pic.getD (2 * i) []).dropLast, (pic.getD (2 * i) []).getLast hne,
          (List.dropLast_append_getLast hne).symm⟩
      have hblast : blast = false := by
        have hli : init.length = 4 * M - 1 := by rw [hlast] at hrl; simp at hrl; omega
        have hidx : (pic.getD (2 * i) []).getD (4 * M - 1) false = blast := by
          rw [hlast, List.getD_eq_getElem _ _ (by rw [List.length_append, hli]; simp)]
          simp [← hli]
        exact hidx.symm.trans hv0
      subst hblast
      have hri : Runs init = rowClue V es i := by rw [← hr, hlast, runs_append_false]
      have htight : (Runs init).sum + (Runs init).length = init.length + 1 := by
        rw [hri, hsum]; rw [hlast] at hrl; simp at hrl; omega
      rw [hlast, runs_tight init htight, hri]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : pic.getD (2 * i) [] ≠ [] := by
        intro he; rw [he] at hrl; simp [M] at hrl; omega
      obtain ⟨b0, tail, hcons⟩ := List.exists_cons_of_ne_nil hne
      have hb0 : b0 = false := by
        have hidx : (pic.getD (2 * i) []).getD 0 false = b0 := by rw [hcons]; rfl
        exact hidx.symm.trans hu
      subst hb0
      have hrt : Runs tail = rowClue V es i := by rw [← hr, hcons, runs_false_cons]
      have htight : (Runs tail).sum + (Runs tail).length = tail.length + 1 := by
        rw [hrt, hsum]; rw [hcons] at hrl; simp at hrl; omega
      rw [hcons, runs_tight_right tail htight, hrt]
  -- Column `4 * j + 2` enforces every exact-one constraint on `u`.
  have hcon : ∀ j < M,
      (Finset.range N).sum (fun i => if mem V es i j then (u i).toNat else 0) = 1 := by
    intro j hj
    have hc2 := hcol_sum j hj 2 (by omega)
    simp only [colBlock, List.getD_cons_succ, List.getD_cons_zero, List.length_replicate] at hc2
    have hrew :
        (Finset.range N).sum (fun i => ((pic.getD (2 * i) []).getD (4 * j + 2) false).toNat) =
        (Finset.range N).sum (fun i => ((cellBlock (mem V es i j) (u i)).getD 2 false).toNat) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hrow_lock i hi, rowBits_getD V es u i j 2 hj (by omega)]
    rw [hrew] at hc2
    have hcard3' : (Finset.range N).sum (fun i => if mem V es i j then 1 else 0) = 3 :=
      sum_mem_card hb j hj
    have h1 :
        (Finset.range N).sum (fun i => ((cellBlock (mem V es i j) (u i)).getD 2 false).toNat) +
        (Finset.range N).sum (fun i => if mem V es i j then 1 else 0) =
        N + (Finset.range N).sum (fun i => if mem V es i j then (u i).toNat else 0) := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ i ∈ Finset.range N,
          ((cellBlock (mem V es i j) (u i)).getD 2 false).toNat +
            (if mem V es i j then 1 else 0) =
          1 + (if mem V es i j then (u i).toNat else 0) := by
        intro i _; cases mem V es i j <;> cases u i <;> rfl
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
      simp
    have hN : N = 3 * (V + es.length) := rfl
    omega
  -- Extract the proper 3-coloring `f`.
  let f : ℕ → Fin 3 := fun v =>
    if u (3 * v) then 0 else if u (3 * v + 1) then 1 else 2
  have hv_one : ∀ v < V,
      (u (3 * v)).toNat + (u (3 * v + 1)).toNat + (u (3 * v + 2)).toNat = 1 := by
    intro v hv
    have h := hcon v (by omega)
    rw [sum_mem_vertex V es v hv (fun i => (u i).toNat)] at h
    exact h
  have hf_true : ∀ v < V, u (3 * v + (f v).val) = true := by
    intro v hv
    have h1 := hv_one v hv
    dsimp only [f]
    by_cases h0 : u (3 * v) = true
    · simp only [h0, ↓reduceIte, Fin.val_zero, Nat.add_zero]
    · by_cases h1' : u (3 * v + 1) = true
      · simp only [h0, h1', Bool.false_eq_true, ↓reduceIte, Fin.val_one]
      · have h0f : u (3 * v) = false := Bool.eq_false_iff.mpr h0
        have h1f : u (3 * v + 1) = false := Bool.eq_false_iff.mpr h1'
        have h2t : u (3 * v + 2) = true := by
          cases h2 : u (3 * v + 2)
          · simp [h0f, h1f, h2] at h1
          · rfl
        simp only [h0, h1', Bool.false_eq_true, ↓reduceIte, Fin.val_two, h2t]
  refine ⟨f, fun e he hsame => ?_⟩
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he
  have hgetD : es.getD idx (0, 0) = e := by
    simp [List.getD, List.getElem?_eq_getElem hidx, hget]
  obtain ⟨hu, hw, hne⟩ := hb e he
  let col := (f e.1).val
  have hcol : col < 3 := (f e.1).isLt
  have hj := hcon (V + 3 * idx + col) (by omega)
  rw [sum_mem_edge hb idx col hidx hcol (fun i => (u i).toNat), hgetD] at hj
  have h1 := hf_true e.1 hu
  have h2 := hf_true e.2 hw
  rw [← hsame] at h2
  change u (3 * e.1 + col) = true at h1
  change u (3 * e.2 + col) = true at h2
  rw [h1, h2] at hj
  simp only [Bool.toNat_true] at hj
  omega

/-! ### Polynomial-time encoding of the nonogram instance -/

private def enc1 : Bits := [true, true, false]
private def enc11 : Bits := [true, true, false, true, true, false]
private def enc3 : Bits := [true, true, true, true, false]

private def tripleMiss : Bits := enc3 ++ enc3 ++ enc3

private def tripleHit : Fin 3 → Bits
  | 0 => enc11 ++ enc3 ++ enc3
  | 1 => enc3 ++ enc11 ++ enc3
  | 2 => enc3 ++ enc3 ++ enc11

private theorem bitEncode_one : delimit (bitEncode (1 : ℕ)) = enc1 := rfl
private theorem bitEncode_clue11 : bitEncode ([1, 1] : List ℕ) = enc11 := rfl
private theorem bitEncode_clue3 : bitEncode ([3] : List ℕ) = enc3 := rfl
private theorem bitEncode_nil_clue : delimit (bitEncode ([] : List ℕ)) = [false] := rfl

private def vertStep : Bool → Bool → Bool × Bits
  | true, true => (true, [false])
  | true, false => (false, [false])
  | false, _ => (false, [])

private def vertUnary : Bits → Bits := scan vertStep (fun _ => []) true

private theorem vertUnary_encodeE (n : ℕ) (es : List Edge) :
    vertUnary (encodeE n es) = List.replicate (n + 1) false := by
  have hzero (z : Bits) : scan vertStep (fun _ => []) false z = [] := by
    induction z with
    | nil => rfl
    | cons b z ih => simp [scan, vertStep, ih]
  rw [encodeE_eq, vertUnary]
  induction n with
  | zero => simp [scan, vertStep, hzero]
  | succ n ih => simp [List.replicate_succ, scan, vertStep, ih]

private def edgeStep : Bool → Bool → Bool × Bits
  | false, true => (false, [])
  | false, false => (true, [])
  | true, true => (true, [true, false])
  | true, false => (true, [false])

private def edgeFrames : Bits → Bits := scan edgeStep (fun _ => []) false

private def framesOfEdges (es : List Edge) : Bits :=
  es.flatMap fun e => delimit (List.replicate e.1 false) ++ delimit (List.replicate e.2 false)

private theorem edgeFrames_encodeE (n : ℕ) (es : List Edge) :
    edgeFrames (encodeE n es) = framesOfEdges es := by
  have hskip (k : ℕ) (z : Bits) :
      scan edgeStep (fun _ => []) false (List.replicate k true ++ false :: z) =
        scan edgeStep (fun _ => []) true z := by
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ, scan, edgeStep] using ih
  have hunary (u : ℕ) (z : Bits) :
      scan edgeStep (fun _ => []) true (List.replicate u true ++ false :: z) =
        delimit (List.replicate u false) ++ scan edgeStep (fun _ => []) true z := by
    induction u with
    | zero => rfl
    | succ u ih =>
      simp [List.replicate_succ, scan, edgeStep, delimit, ih]
  rw [encodeE_eq, edgeFrames, hskip]
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he : edgeBits (e :: es) =
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ false :: edgeBits es) := by
      simp [edgeBits]
    rw [he, hunary, hunary, ih]
    simp [framesOfEdges, List.append_assoc]

private def edgeCountStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [])
  | 0, false => (1, [])
  | 1, true => (1, [])
  | 1, false => (2, [])
  | 2, true => (2, [])
  | 2, false => (1, [false])

private def edgeCount : Bits → Bits := scan edgeCountStep (fun _ => []) 0

private theorem edgeCount_encodeE (n : ℕ) (es : List Edge) :
    edgeCount (encodeE n es) = List.replicate es.length false := by
  have hskip (k : ℕ) (z : Bits) :
      scan edgeCountStep (fun _ => []) 0 (List.replicate k true ++ false :: z) =
        scan edgeCountStep (fun _ => []) 1 z := by
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ, scan, edgeCountStep] using ih
  have h1 (u : ℕ) (z : Bits) :
      scan edgeCountStep (fun _ => []) 1 (List.replicate u true ++ false :: z) =
        scan edgeCountStep (fun _ => []) 2 z := by
    induction u with
    | zero => rfl
    | succ u ih => simpa [List.replicate_succ, scan, edgeCountStep] using ih
  have h2 (u : ℕ) (z : Bits) :
      scan edgeCountStep (fun _ => []) 2 (List.replicate u true ++ false :: z) =
        false :: scan edgeCountStep (fun _ => []) 1 z := by
    induction u with
    | zero => rfl
    | succ u ih => simpa [List.replicate_succ, scan, edgeCountStep] using ih
  rw [encodeE_eq, edgeCount, hskip]
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he : edgeBits (e :: es) =
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ false :: edgeBits es) := by
      simp [edgeBits]
    rw [he, h1, h2, ih]
    simp [List.replicate_succ]

private def eqLen (a b : Bits) : Bool :=
  decide (a.length ≤ b.length) && decide (b.length ≤ a.length)

private theorem eqLen_iff (a b : Bits) : eqLen a b = decide (a.length = b.length) := by
  rw [Bool.eq_iff_iff]
  simp [eqLen]
  omega

private theorem polyEqLen {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => eqLen (a x) (b x) :=
  combine Bool.and ((polyPair hb ha).comp polyLengthLe) ((polyPair ha hb).comp polyLengthLe)

private def onesEnc : Bits → Bits :=
  scan (fun (_ : Unit) (_ : Bool) => ((), enc1)) (fun _ => []) ()

private theorem onesEnc_replicate (k : ℕ) :
    onesEnc (List.replicate k false) = bitEncode (List.replicate k (1 : ℕ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, onesEnc, scan, List.replicate_succ, bitEncode_cons, bitEncode_one]
    exact congrArg (enc1 ++ ·) ih

private def rep3 : Bits → Bits :=
  scan (fun (_ : Unit) (_ : Bool) => ((), enc3)) (fun _ => []) ()

private theorem rep3_replicate (k : ℕ) :
    rep3 (List.replicate k false) = bitEncode (List.replicate k (3 : ℕ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, rep3, scan, List.replicate_succ, bitEncode_cons]
    exact congrArg (enc3 ++ ·) ih

private def colBlockEnc (x : Bits) : Bits :=
  let uK := vertUnary x ++ edgeCount x
  let u3K := uK ++ (uK ++ uK)
  delimit (onesEnc uK) ++ (delimit (onesEnc u3K.tail) ++
    (delimit (onesEnc u3K.tail.tail) ++ delimit (onesEnc (uK ++ uK))))

private theorem colBlockEnc_encodeE (n : ℕ) (es : List Edge) :
    colBlockEnc (encodeE n es) = bitEncode (colBlock (n + 1) es.length) := by
  have hK : vertUnary (encodeE n es) ++ edgeCount (encodeE n es) =
      List.replicate ((n + 1) + es.length) false := by
    rw [vertUnary_encodeE, edgeCount_encodeE, ← List.replicate_add]
  have h2K : List.replicate ((n + 1) + es.length) false ++
      List.replicate ((n + 1) + es.length) false =
      List.replicate (2 * ((n + 1) + es.length)) false := by
    rw [← List.replicate_add]; congr 1; omega
  have h3K : List.replicate ((n + 1) + es.length) false ++
      List.replicate (2 * ((n + 1) + es.length)) false =
      List.replicate (3 * ((n + 1) + es.length)) false := by
    rw [← List.replicate_add]; congr 1; omega
  have htail (k : ℕ) : (List.replicate k false).tail = List.replicate (k - 1) false := by
    cases k <;> rfl
  simp only [colBlockEnc, hK, h2K, h3K, htail, onesEnc_replicate,
    show 3 * (n + 1 + es.length) - 1 - 1 = 3 * (n + 1 + es.length) - 2 by omega]
  simp only [colBlock, bitEncode_cons,
    show bitEncode ([] : List (List ℕ)) = [] from rfl, List.append_nil]

private theorem polyColBlockEnc : IsPolyTime colBlockEnc := by
  have huV : IsPolyTime vertUnary := polyScan _ _ _
  have huE : IsPolyTime edgeCount := polyScan _ _ _
  have huK := polyAppend huV huE
  have hu2K := polyAppend huK huK
  have hu3K := polyAppend huK hu2K
  have h1 : IsPolyTime onesEnc := polyScan _ _ _
  exact polyAppend ((huK.comp h1).comp polyDelimit)
    (polyAppend (((hu3K.comp polyTail).comp h1).comp polyDelimit)
      (polyAppend ((((hu3K.comp polyTail).comp polyTail).comp h1).comp polyDelimit)
        ((hu2K.comp h1).comp polyDelimit)))

private def colsEnc (x : Bits) : Bits :=
  (List.range (vertUnary x ++ (edgeCount x ++ (edgeCount x ++ edgeCount x))).length).flatMap
    fun _ => colBlockEnc x

private theorem colsEnc_encodeE (n : ℕ) (es : List Edge) :
    colsEnc (encodeE n es) = bitEncode (colsOf (n + 1) es.length) := by
  have hlen : (vertUnary (encodeE n es) ++
      (edgeCount (encodeE n es) ++ (edgeCount (encodeE n es) ++ edgeCount (encodeE n es)))).length =
      (n + 1) + 3 * es.length := by
    simp [vertUnary_encodeE, edgeCount_encodeE]; omega
  rw [colsEnc, hlen, colBlockEnc_encodeE, colsOf]
  have h : ∀ k : ℕ, (List.range k).flatMap (fun _ => bitEncode (colBlock (n + 1) es.length)) =
      bitEncode (List.replicate k (colBlock (n + 1) es.length)).flatten := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.replicate_succ', List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil,
        bitEncode_eq_flatMap ((List.replicate k _).flatten ++ _), List.flatMap_append,
        ← bitEncode_eq_flatMap, ← bitEncode_eq_flatMap, ih]
  exact h _

private theorem polyColsEnc : IsPolyTime colsEnc := by
  have huV : IsPolyTime vertUnary := polyScan _ _ _
  have huE : IsPolyTime edgeCount := polyScan _ _ _
  have huM := polyAppend huV (polyAppend huE (polyAppend huE huE))
  have hrep : IsPolyTime fun x => List.replicate
      (vertUnary x ++ (edgeCount x ++ (edgeCount x ++ edgeCount x))).length false := by
    have he : ∀ z : Bits, scan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => []) () z =
        List.replicate z.length false := by
      intro z; induction z <;> simp_all [scan, List.replicate_succ]
    simpa [Function.comp_def, he] using
      huM.comp (polyScan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => []) ())
  exact polyFlatMapRange hrep (polyAfterFrame.comp polyColBlockEnc)

-- Walk the framed edge endpoints to emit the edge portion of a vertex-variable row.
private def walkSt (uv rem out : Bits) : Bits :=
  delimit uv ++ (delimit rem ++ out)

private def walkStep (c : Fin 3) (s : Bits) : Bits :=
  let uv := firstFrame s
  let rem := firstFrame (afterFrame s)
  let out := afterFrame (afterFrame s)
  if rem.isEmpty then s
  else
    let u := firstFrame rem
    let w := firstFrame (afterFrame rem)
    let rest := afterFrame (afterFrame rem)
    walkSt uv rest (out ++ if eqLen u uv || eqLen w uv then tripleHit c else tripleMiss)

private theorem polyWalkStep (c : Fin 3) : IsPolyTime (walkStep c) := by
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have huv := polyFirstFrame
  have hrem := polyAfterFrame.comp polyFirstFrame
  have hout := polyAfterFrame.comp polyAfterFrame
  have hu := hrem.comp polyFirstFrame
  have hw := (hrem.comp polyAfterFrame).comp polyFirstFrame
  have hrest := (hrem.comp polyAfterFrame).comp polyAfterFrame
  have hhit := combine Bool.or (polyEqLen hu huv) (polyEqLen hw huv)
  have hchunk := polyIte hhit (polyConst (tripleHit c)) (polyConst tripleMiss)
  exact polyIte (hrem.comp polyIsEmpty) hid
    (polyPack huv (polyPack hrest (polyAppend hout hchunk)))

private theorem walkStep_bound (c : Fin 3) (s : Bits) :
    (bitEncode (walkStep c s)).length ≤ (bitEncode s).length + 54 := by
  have h1 := length_frames s
  have h2 := length_frames (afterFrame s)
  have h3 := length_frames (firstFrame (afterFrame s))
  have h4 := length_afterFrame_le (afterFrame (firstFrame (afterFrame s)))
  have hch : (if eqLen (firstFrame (firstFrame (afterFrame s))) (firstFrame s) ||
      eqLen (firstFrame (afterFrame (firstFrame (afterFrame s)))) (firstFrame s) then
      tripleHit c else tripleMiss).length ≤ 16 := by
    split
    · fin_cases c <;> decide
    · decide
  rw [length_bitEncode_bits, length_bitEncode_bits]
  unfold walkStep
  dsimp only
  split
  · omega
  · simp only [walkSt, List.length_append, length_delimit]
    omega

private theorem walkStep_run (c : Fin 3) (v : ℕ) (es : List Edge) (out : Bits) (k : ℕ)
    (hk : es.length ≤ k) :
    afterFrame (afterFrame
        ((walkStep c)^[k] (walkSt (List.replicate v false) (framesOfEdges es) out))) =
      out ++ es.flatMap fun e => if e.1 = v ∨ e.2 = v then tripleHit c else tripleMiss := by
  induction es generalizing out k with
  | nil =>
    have hfix : walkStep c (walkSt (List.replicate v false) [] out) =
        walkSt (List.replicate v false) [] out := by
      simp [walkStep, walkSt]
    rw [show framesOfEdges [] = [] from rfl, Function.iterate_fixed hfix]
    simp [walkSt]
  | cons e es ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hrem : framesOfEdges (e :: es) =
          delimit (List.replicate e.1 false) ++
            (delimit (List.replicate e.2 false) ++ framesOfEdges es) := by
        simp [framesOfEdges, List.append_assoc]
      have hne : (framesOfEdges (e :: es)).isEmpty = false := by
        have hdel : delimit (List.replicate e.1 false) ≠ [] := by
          intro h; have := congrArg List.length h; simp [length_delimit] at this
        rw [hrem, List.isEmpty_eq_false_iff]
        exact List.append_ne_nil_of_left_ne_nil hdel _
      have hstep : walkStep c (walkSt (List.replicate v false) (framesOfEdges (e :: es)) out) =
          walkSt (List.replicate v false) (framesOfEdges es)
            (out ++ if e.1 = v ∨ e.2 = v then tripleHit c else tripleMiss) := by
        simp only [walkStep, walkSt, firstFrame_delimit, afterFrame_delimit, hne,
          Bool.false_eq_true, ↓reduceIte]
        rw [hrem, firstFrame_delimit, afterFrame_delimit, firstFrame_delimit, afterFrame_delimit,
          eqLen_iff, eqLen_iff]
        simp [decide_eq_true_eq]
      rw [Function.iterate_succ_apply, hstep, ih _ k (by simpa using hk)]
      simp [List.append_assoc]

private def vertexEdgePart (c : Fin 3) (uv x : Bits) : Bits :=
  let init := walkSt uv (edgeFrames x) []
  afterFrame (afterFrame ((walkStep c)^[(bitEncode init).length + 1] init))

private theorem polyVertexEdgePart (c : Fin 3) :
    IsPolyTime fun s => vertexEdgePart c (firstFrame s) (afterFrame s) := by
  have hinit := polyPack polyFirstFrame
    (polyPack (polyAfterFrame.comp (polyScan edgeStep (fun _ => []) false)) (polyConst []))
  exact (hinit.comp ((polyWalkStep c).iterate 54 (walkStep_bound c))).comp
    (polyAfterFrame.comp polyAfterFrame)

private theorem framesOfEdges_length_ge (es : List Edge) :
    es.length ≤ (framesOfEdges es).length := by
  induction es with
  | nil => simp [framesOfEdges]
  | cons e es ih =>
    simp only [framesOfEdges, List.flatMap_cons, List.length_append, length_delimit,
      List.length_cons] at ih ⊢
    omega

private theorem vertexEdgePart_encodeE (c : Fin 3) (v n : ℕ) (es : List Edge) :
    vertexEdgePart c (List.replicate v false) (encodeE n es) =
      es.flatMap fun e => if e.1 = v ∨ e.2 = v then tripleHit c else tripleMiss := by
  unfold vertexEdgePart
  rw [edgeFrames_encodeE]
  have hlen : es.length ≤
      (bitEncode (walkSt (List.replicate v false) (framesOfEdges es) [])).length + 1 := by
    have h := framesOfEdges_length_ge es
    rw [length_bitEncode_bits]
    simp only [walkSt, List.length_append, length_delimit]
    omega
  simpa using walkStep_run c v es [] _ hlen

private def vertexVertPart (uv x : Bits) : Bits :=
  (List.range (vertUnary x).length).flatMap fun v' =>
    if eqLen (List.replicate v' false) uv then enc11 else enc3

private theorem polyVertexVertPart :
    IsPolyTime fun s => vertexVertPart (firstFrame s) (afterFrame s) := by
  have hzero : IsPolyTime fun z : Bits => List.replicate z.length false := by
    simpa [Function.comp_def] using polySize Polynomial.X
  have hn : IsPolyTime fun s => List.replicate (vertUnary (afterFrame s)).length false :=
    (polyAfterFrame.comp (polyScan vertStep (fun _ => []) true)).comp hzero
  have hbody := polyIte (polyEqLen polyFirstFrame (polyAfterFrame.comp polyFirstFrame))
    (polyConst enc11) (polyConst enc3)
  have hf : IsPolyTime fun t =>
      (if eqLen (List.replicate (firstFrame t).length false) (firstFrame (afterFrame t))
        then enc11 else enc3) := by
    convert hbody using 2 with t
    simp [eqLen_iff]
  exact polyFlatMapRange
    (n := fun s => (vertUnary (afterFrame s)).length)
    (f := fun s v' => if eqLen (List.replicate v' false) (firstFrame s) then enc11 else enc3)
    hn hf

private def vertexRowPair (c : Fin 3) (uv x : Bits) : Bits :=
  delimit (vertexVertPart uv x ++ vertexEdgePart c uv x) ++ [false]

private def vertexRowsEnc (x : Bits) : Bits :=
  (List.range (vertUnary x).length).flatMap fun v =>
    let uv := List.replicate v false
    vertexRowPair 0 uv x ++ (vertexRowPair 1 uv x ++ vertexRowPair 2 uv x)

private theorem polyVertexRowsEnc : IsPolyTime vertexRowsEnc := by
  have hzero : IsPolyTime fun z : Bits => List.replicate z.length false := by
    simpa [Function.comp_def] using polySize Polynomial.X
  have hn : IsPolyTime fun x => List.replicate (vertUnary x).length false :=
    (polyScan vertStep (fun _ => []) true).comp hzero
  have huv : IsPolyTime fun s => List.replicate (firstFrame s).length false :=
    polyFirstFrame.comp hzero
  have hpair : IsPolyTime fun s =>
      delimit (List.replicate (firstFrame s).length false) ++ afterFrame s :=
    polyPack huv polyAfterFrame
  have hrow (c : Fin 3) :
      IsPolyTime fun s =>
        vertexRowPair c (List.replicate (firstFrame s).length false) (afterFrame s) := by
    have h1 : IsPolyTime fun s => vertexRowPair c (firstFrame s) (afterFrame s) :=
      polyAppend ((polyAppend polyVertexVertPart (polyVertexEdgePart c)).comp polyDelimit)
        (polyConst [false])
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using hpair.comp h1
  have hbody := polyAppend (hrow 0) (polyAppend (hrow 1) (hrow 2))
  exact polyFlatMapRange hn hbody

private def edgeEdgePart (c : Fin 3) (ue x : Bits) : Bits :=
  (List.range (edgeCount x).length).flatMap fun e' =>
    if eqLen (List.replicate e' false) ue then tripleHit c else tripleMiss

private theorem polyEdgeEdgePart (c : Fin 3) :
    IsPolyTime fun s => edgeEdgePart c (firstFrame s) (afterFrame s) := by
  have hzero : IsPolyTime fun z : Bits => List.replicate z.length false := by
    simpa [Function.comp_def] using polySize Polynomial.X
  have hn : IsPolyTime fun s => List.replicate (edgeCount (afterFrame s)).length false :=
    (polyAfterFrame.comp (polyScan edgeCountStep (fun _ => []) 0)).comp hzero
  have hbody := polyIte (polyEqLen polyFirstFrame (polyAfterFrame.comp polyFirstFrame))
    (polyConst (tripleHit c)) (polyConst tripleMiss)
  have hf : IsPolyTime fun t =>
      (if eqLen (List.replicate (firstFrame t).length false) (firstFrame (afterFrame t))
        then tripleHit c else tripleMiss) := by
    convert hbody using 2 with t
    simp [eqLen_iff]
  exact polyFlatMapRange
    (n := fun s => (edgeCount (afterFrame s)).length)
    (f := fun s e' => if eqLen (List.replicate e' false) (firstFrame s) then
      tripleHit c else tripleMiss)
    hn hf

private def edgeRowPair (c : Fin 3) (ue x : Bits) : Bits :=
  delimit (rep3 (vertUnary x) ++ edgeEdgePart c ue x) ++ [false]

private def edgeRowsEnc (x : Bits) : Bits :=
  (List.range (edgeCount x).length).flatMap fun e =>
    let ue := List.replicate e false
    edgeRowPair 0 ue x ++ (edgeRowPair 1 ue x ++ edgeRowPair 2 ue x)

private theorem polyEdgeRowsEnc : IsPolyTime edgeRowsEnc := by
  have hzero : IsPolyTime fun z : Bits => List.replicate z.length false := by
    simpa [Function.comp_def] using polySize Polynomial.X
  have hn : IsPolyTime fun x => List.replicate (edgeCount x).length false :=
    (polyScan edgeCountStep (fun _ => []) 0).comp hzero
  have hue : IsPolyTime fun s => List.replicate (firstFrame s).length false :=
    polyFirstFrame.comp hzero
  have hpair : IsPolyTime fun s =>
      delimit (List.replicate (firstFrame s).length false) ++ afterFrame s :=
    polyPack hue polyAfterFrame
  have hrep3 : IsPolyTime fun s => rep3 (vertUnary (afterFrame s)) :=
    (polyAfterFrame.comp (polyScan vertStep (fun _ => []) true)).comp (polyScan _ _ _)
  have hrow (c : Fin 3) :
      IsPolyTime fun s =>
        edgeRowPair c (List.replicate (firstFrame s).length false) (afterFrame s) := by
    have h1 : IsPolyTime fun s => edgeRowPair c (firstFrame s) (afterFrame s) :=
      polyAppend ((polyAppend hrep3 (polyEdgeEdgePart c)).comp polyDelimit) (polyConst [false])
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using hpair.comp h1
  have hbody := polyAppend (hrow 0) (polyAppend (hrow 1) (hrow 2))
  exact polyFlatMapRange hn hbody

private def reduce (x : Bits) : Bits :=
  delimit (vertexRowsEnc x ++ edgeRowsEnc x) ++ colsEnc x

private theorem polyReduce : IsPolyTime reduce :=
  polyAppend ((polyAppend polyVertexRowsEnc polyEdgeRowsEnc).comp polyDelimit) polyColsEnc

/-! ### Matching the encoder against `bitEncode (target (n + 1) es)` -/

private theorem flatMap_range_three {α : Type*} (k : ℕ) (f : ℕ → List α) :
    (List.range (3 * k)).flatMap f =
      (List.range k).flatMap fun t => f (3 * t) ++ (f (3 * t + 1) ++ f (3 * t + 2)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, List.range_succ, List.range_succ, List.range_succ, List.range_succ,
      List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append, ih]
    simp [List.append_assoc]

private theorem bitEncode_vertex_rowClue (n : ℕ) (es : List Edge) (v : ℕ) (hv : v < n + 1)
    (c : Fin 3) :
    bitEncode (rowClue (n + 1) es (3 * v + c.val)) =
      vertexVertPart (List.replicate v false) (encodeE n es) ++
        vertexEdgePart c (List.replicate v false) (encodeE n es) := by
  rw [rowClue, bitEncode_eq_flatMap, List.flatMap_assoc, List.range_add, List.flatMap_append,
    List.flatMap_map, flatMap_range_three]
  simp_rw [← bitEncode_eq_flatMap]
  congr 1
  · rw [vertexVertPart, vertUnary_encodeE, List.length_replicate]
    refine List.flatMap_congr fun v' hv' => ?_
    rw [List.mem_range] at hv'
    rw [mem_vertex_iff (n + 1) es (3 * v + c.val) v' hv',
      show (3 * v + c.val) / 3 = v by omega, eqLen_iff, List.length_replicate,
      List.length_replicate]
    by_cases h : v = v'
    · subst h; simp [bitEncode_clue11]
    · simp [h, Ne.symm h, bitEncode_clue3]
  · rw [vertexEdgePart_encodeE]
    have hidx : ∀ l : List Edge, (List.range l.length).map (fun e => l.getD e (0, 0)) = l := by
      intro l
      apply List.ext_getElem (by simp)
      intro i hi _
      simp [List.getD, List.getElem?_eq_getElem (by simpa using hi)]
    conv_rhs => rw [← hidx es]
    rw [List.flatMap_map]
    refine List.flatMap_congr fun e _ => ?_
    simp only [← Nat.add_assoc]
    have h0 := mem_edge_iff (n + 1) es (3 * v + c.val) e 0 (by omega)
    have h1 := mem_edge_iff (n + 1) es (3 * v + c.val) e 1 (by omega)
    have h2 := mem_edge_iff (n + 1) es (3 * v + c.val) e 2 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, h1, h2]
    have hdiv : (3 * v + c.val) / 3 = v := by omega
    have hmod : (3 * v + c.val) % 3 = c.val := by omega
    have hne : v ≠ n + 1 + e := by omega
    simp only [hdiv, hmod, hne, or_false]
    fin_cases c <;>
      by_cases h1' : (es.getD e (0, 0)).1 = v <;>
      by_cases h2' : (es.getD e (0, 0)).2 = v <;>
      simp only [zero_ne_one, one_ne_zero,
        show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, h1', h2', eq_comm (a := v), true_and, false_and,
        or_true, or_false, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        bitEncode_clue11, bitEncode_clue3, tripleHit, tripleMiss, List.append_assoc]

private theorem bitEncode_edge_rowClue (n : ℕ) (es : List Edge)
    (hb : ∀ e ∈ es, e.1 < n + 1 ∧ e.2 < n + 1) (e : ℕ) (c : Fin 3) :
    bitEncode (rowClue (n + 1) es (3 * (n + 1 + e) + c.val)) =
      rep3 (vertUnary (encodeE n es)) ++
        edgeEdgePart c (List.replicate e false) (encodeE n es) := by
  rw [rowClue, bitEncode_eq_flatMap, List.flatMap_assoc, List.range_add, List.flatMap_append,
    List.flatMap_map, flatMap_range_three]
  simp_rw [← bitEncode_eq_flatMap]
  congr 1
  · rw [vertUnary_encodeE, rep3_replicate]
    have h : (List.range (n + 1)).flatMap (fun v' =>
        bitEncode (if mem (n + 1) es (3 * (n + 1 + e) + c.val) v' then [1, 1] else [3])) =
        (List.range (n + 1)).flatMap (fun _ => enc3) := by
      refine List.flatMap_congr fun v' hv' => ?_
      rw [List.mem_range] at hv'
      rw [mem_vertex_iff (n + 1) es (3 * (n + 1 + e) + c.val) v' hv']
      have hne : (3 * (n + 1 + e) + c.val) / 3 ≠ v' := by omega
      simp [hne, bitEncode_clue3]
    rw [h]
    have hrep : ∀ k : ℕ, (List.range k).flatMap (fun _ => enc3) =
        bitEncode (List.replicate k (3 : ℕ)) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.replicate_succ', bitEncode_eq_flatMap, List.flatMap_append,
          ← bitEncode_eq_flatMap, ← bitEncode_eq_flatMap, ih]
        rfl
    exact hrep (n + 1)
  · rw [edgeEdgePart, edgeCount_encodeE, List.length_replicate]
    refine List.flatMap_congr fun e' he' => ?_
    rw [List.mem_range] at he'
    simp only [← Nat.add_assoc]
    have hmem : es.getD e' (0, 0) ∈ es := by simp [List.getD, List.getElem?_eq_getElem he']
    obtain ⟨hu, hw⟩ := hb _ hmem
    have h0 := mem_edge_iff (n + 1) es (3 * (n + 1 + e) + c.val) e' 0 (by omega)
    have h1 := mem_edge_iff (n + 1) es (3 * (n + 1 + e) + c.val) e' 1 (by omega)
    have h2 := mem_edge_iff (n + 1) es (3 * (n + 1 + e) + c.val) e' 2 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, h1, h2, eqLen_iff, List.length_replicate, List.length_replicate]
    have hdiv : (3 * (n + 1 + e) + c.val) / 3 = n + 1 + e := by omega
    have hmod : (3 * (n + 1 + e) + c.val) % 3 = c.val := by omega
    have hnu : n + 1 + e ≠ (es.getD e' (0, 0)).1 := by omega
    have hnw : n + 1 + e ≠ (es.getD e' (0, 0)).2 := by omega
    simp only [hdiv, hmod, hnu, hnw, false_or]
    fin_cases c <;> by_cases heq : e = e' <;>
      simp [heq, Ne.symm, bitEncode_clue11, bitEncode_clue3, tripleHit, tripleMiss,
        List.append_assoc]

private theorem reduce_encodeE (n : ℕ) (es : List Edge)
    (hb : ∀ e ∈ es, e.1 < n + 1 ∧ e.2 < n + 1) :
    reduce (encodeE n es) = bitEncode (target (n + 1) es) := by
  change delimit (vertexRowsEnc (encodeE n es) ++ edgeRowsEnc (encodeE n es)) ++
      colsEnc (encodeE n es) =
    delimit (bitEncode (rowsOf (n + 1) es)) ++ bitEncode (colsOf (n + 1) es.length)
  rw [colsEnc_encodeE]
  congr 2
  rw [rowsOf, bitEncode_eq_flatMap, List.flatMap_assoc, Nat.mul_add, List.range_add,
    List.flatMap_append, List.flatMap_map, flatMap_range_three, flatMap_range_three]
  simp_rw [← bitEncode_eq_flatMap]
  congr 1
  · rw [vertexRowsEnc, vertUnary_encodeE, List.length_replicate]
    refine List.flatMap_congr fun v hv => ?_
    rw [List.mem_range] at hv
    simp only [vertexRowPair, ← bitEncode_vertex_rowClue n es v hv 0,
      ← bitEncode_vertex_rowClue n es v hv 1, ← bitEncode_vertex_rowClue n es v hv 2,
      Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
    simp only [bitEncode_cons, show bitEncode ([] : List (List ℕ)) = [] from rfl,
      bitEncode_nil_clue, List.append_nil, List.append_assoc]
  · rw [edgeRowsEnc, edgeCount_encodeE, List.length_replicate]
    refine List.flatMap_congr fun e he => ?_
    rw [List.mem_range] at he
    have h0 : 3 * (n + 1) + 3 * e = 3 * (n + 1 + e) + (0 : Fin 3).val := by omega
    have h1 : 3 * (n + 1) + (3 * e + 1) = 3 * (n + 1 + e) + (1 : Fin 3).val := by omega
    have h2 : 3 * (n + 1) + (3 * e + 2) = 3 * (n + 1 + e) + (2 : Fin 3).val := by omega
    simp only [edgeRowPair, h0, h1, h2, ← bitEncode_edge_rowClue n es hb e 0,
      ← bitEncode_edge_rowClue n es hb e 1, ← bitEncode_edge_rowClue n es hb e 2]
    simp only [bitEncode_cons, show bitEncode ([] : List (List ℕ)) = [] from rfl,
      bitEncode_nil_clue, List.append_nil, List.append_assoc]

private theorem reduce_correct (n : ℕ) (es : List Edge)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = nonogramDec (reduce (encodeE n es)) := by
  classical
  have hb' : ∀ e ∈ es, e.1 < n + 1 ∧ e.2 < n + 1 ∧ e.1 ≠ e.2 :=
    fun e h => ⟨by have := (hb e h).1; omega, by have := (hb e h).2.1; omega, (hb e h).2.2⟩
  have hb2 : ∀ e ∈ es, e.1 < n + 1 ∧ e.2 < n + 1 := fun e h => ⟨(hb' e h).1, (hb' e h).2.1⟩
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, reduce_encodeE n es hb2]
  simp only [and_iff_right hr, colorable_iff_exists_colProper hb, nonogramDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun ⟨_, hf⟩ => feasible_of_color hb' hf, color_of_feasible (by omega) hb'⟩

/-- **SAT reduces to NONOGRAM.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: N. Ueda and T. Nagao, "NP-completeness results for nonogram
via parsimonious reductions" (1996). -/
public theorem satDec_polyManyOneRed_nonogram :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec nonogramDec := by
  refine ⟨reduce ∘ reduceCol, isPolyTime_reduceCol.comp polyReduce, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx]
  exact reduce_correct n es hb

end MetaMathlibExt.Complexity.NPComplete.Nonogram
