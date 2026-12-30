/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# NP-hardness of the antibiotic time machine

The antibiotic time machine problem asks for a sequence of `N` drugs, each acting on the genotypes
of a bacterial population by a row-stochastic matrix, that maximizes the probability of returning
to the wild type.

## Main definitions

* `Instance`: instances with rational matrices, on the canonical bitstring encoding; `WellFormed`
  says which of them are valid.
* `returnProbability`: the probability that a plan returns to the wild type.
* `timeMachineDec`: the decision problem for a given threshold.
* `exactOptimizerDec`: the comparison of an exact optimum with `1`.

## Main result

* `timeMachineDecision_npHard`: `timeMachineDec 1` is NP-hard, and so is `exactOptimizerDec` for
  every exact optimizer.

## Implementation notes

The proof reduces SAT to `timeMachineDec 1` through the 3-colorability of graphs. The step from
graphs to drugs is derived here; its parameters differ from those of the source's construction,
which the docstring of `timeMachineDecision_npHard` records.
-/

namespace WantedExt.Biology.AntibioticTimeMachineWanted

@[expose] public section

/-- An instance stores `(d - 1, N, drugs)`, with each drug given row by row as
`d²` fractions `(numerator, denominator)`. Naturals use the repository's binary
encoding, and products and lists use its canonical self-delimiting encoding. -/
abbrev Instance := ℕ × ℕ × List (List (ℕ × ℕ))

/-- The matrix of drug `k` on `d = i.1 + 1` genotypes. Out-of-range lookups
default to zero; well-formed instances and valid plans never use those defaults. -/
def drugMatrix (i : Instance) (k : ℕ) :
    Matrix (Fin (i.1 + 1)) (Fin (i.1 + 1)) ℚ := fun r c =>
  let p := (i.2.2.getD k []).getD (r.val * (i.1 + 1) + c.val) (0, 1)
  (p.1 : ℚ) / p.2

/-- There is at least one drug, every matrix has the specified size and positive
denominators, and every drug matrix is row-stochastic. -/
def WellFormed (i : Instance) : Prop :=
  i.2.2 ≠ [] ∧
    (∀ t ∈ i.2.2, t.length = (i.1 + 1) ^ 2 ∧ ∀ p ∈ t, 0 < p.2) ∧
    ∀ k : Fin i.2.2.length,
      drugMatrix i k.val ∈ Matrix.rowStochastic ℚ (Fin (i.1 + 1))

/-- A plan makes exactly `N` choices among the `K` drugs, allowing repetition. -/
def IsPlan (i : Instance) (plan : List ℕ) : Prop :=
  plan.length = i.2.1 ∧ ∀ k ∈ plan, k < i.2.2.length

/-- The `(0, 0)` entry of the ordered product is `s T₁ ⋯ Tₙ sᵀ` for the pure
wild-type population `s = (1, 0, …, 0)`. An empty plan uses the identity matrix. -/
def returnProbability (i : Instance) (plan : List ℕ) : ℚ :=
  (plan.map (drugMatrix i)).prod 0 0

open Classical in
/-- For a threshold `α`, accepts exactly the bitstrings that decode to a
well-formed instance for which some plan has return probability at least `α`,
provided `0 ≤ α ≤ 1`. Undecodable or malformed instances, and thresholds
outside `[0, 1]`, are rejected. -/
noncomputable def timeMachineDec (α : ℚ) : Cslib.Complexity.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := Instance) x with
  | some i => decide (WellFormed i ∧ 0 ≤ α ∧ α ≤ 1 ∧
      ∃ plan, IsPlan i plan ∧ α ≤ returnProbability i plan)
  | none => false

/-- An exact optimizer returns an attained maximum on every well-formed instance.
Nonempty drug collections ensure that plans exist for every length, including zero. -/
def IsExactOptimizer (optimum : Instance → ℚ) : Prop :=
  ∀ i, WellFormed i →
    (∃ plan, IsPlan i plan ∧ returnProbability i plan = optimum i) ∧
    ∀ plan, IsPlan i plan → returnProbability i plan ≤ optimum i

open Classical in
/-- A single exact optimization query followed by comparison with `1`, rejecting
undecodable and malformed instances. -/
noncomputable def exactOptimizerDec (optimum : Instance → ℚ) :
    Cslib.Complexity.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := Instance) x with
  | some i => decide (WellFormed i ∧ 1 ≤ optimum i)
  | none => false

end

/-! ### The instance of a graph -/

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp

/-
The instance of a graph with the vertices `0, …, n - 1` and `m` edges uses one more vertex, `n`,
which has no edges.

* A drug `(v, c)` gives the vertex `v ≤ n` the color `c < 3`.
* A request `(u, v, c)` is met by the drugs that give `u` or `v` a color other than `c`. There is
  one request `(v, v, 3)` for each vertex `v ≤ n`, met by every color of `v`, and one request
  `(u, v, c)` for each edge `(u, v)` and each color `c < 3`.
* The genotypes are the wild type `0` and one genotype for each request, genotype `1` for the
  request of the vertex `n`. Every drug sends the wild type to a uniformly random other genotype.
  It sends a genotype whose request it meets to `1`, or to `0` if that genotype is `1` itself, and
  it fixes the remaining genotypes.

So there are `n + 3 m + 2` genotypes and `3 n + 3` drugs, and plans have length `n + 2`.
-/

/-- A vertex and the color that the drug gives it. -/
private abbrev Drug := ℕ × ℕ

/-- Two vertices and a color. -/
private abbrev Request := ℕ × ℕ × ℕ

/-- The drug gives one of the two vertices of the request a color other than that of the request. -/
private abbrev Meets (r : Request) (a : Drug) : Prop :=
  (a.1 = r.1 ∨ a.1 = r.2.1) ∧ a.2 ≠ r.2.2

/-- The genotype to which the drug `a` sends the genotype `q.2 ≠ 0` with the request `q.1`. -/
private def dest (a : Drug) (q : Request × ℕ) : ℕ :=
  if Meets q.1 a then if q.2 = 1 then 0 else 1 else q.2

/-- The entry, as a fraction, of the matrix of the drug `a` in the row of the genotype `q.2` with
the request `q.1` and in the column `t`, when there are `m` genotypes other than the wild type.
The request in the row of the wild type is not used. -/
private def entry (m : ℕ) (a : Drug) (q : Request × ℕ) (t : ℕ) : ℕ × ℕ :=
  if q.2 = 0 then if t = 0 then (0, 1) else (1, m)
  else if t = dest a q then (1, 1) else (0, 1)

/-- The matrix of the drug `a`, row by row, when `rs` lists the requests of the genotypes
`1, 2, …`. -/
private def table (rs : List Request) (a : Drug) : List (ℕ × ℕ) :=
  ((0, 0, 0) :: rs).zipIdx.flatMap fun q => (List.range (rs.length + 1)).map (entry rs.length a q)

/-- The instance with the drugs `ds` and plans of length `N`, when `rs` lists the requests of the
genotypes `1, 2, …`. -/
private def ofRequests (rs : List Request) (ds : List Drug) (N : ℕ) : Instance :=
  (rs.length, N, ds.map (table rs))

/-- The requests of the vertices `vs`, then those of the edges `es`. -/
private def requests (vs : List ℕ) (es : List (ℕ × ℕ)) : List Request :=
  vs.map (fun v => (v, v, 3)) ++ (List.range 3).flatMap fun c => es.map fun e => (e.1, e.2, c)

/-- The drugs that color the vertices `vs`. -/
private def drugs (vs : List ℕ) : List Drug :=
  vs.flatMap fun v => (List.range 3).map fun c => (v, c)

/-- The instance of the graph with the vertices `vs = [0, …, n - 1]` and the edges `es`. The added
vertex is `vs.length`. -/
private def ofGraph (vs : List ℕ) (es : List (ℕ × ℕ)) : Instance :=
  ofRequests ((vs.length, vs.length, 3) :: requests vs es) (drugs (vs.length :: vs)) (vs.length + 2)

/-! ### The matrices of the drugs -/

section Matrices

-- Entry `c` of the block `r` in a concatenation of blocks of length `n`.
private theorem getD_flatMap {α β : Type} (f : α → List β) (d : β) {n c : ℕ}
    (hf : ∀ a, (f a).length = n) (hc : c < n) (l : List α) :
    ∀ (r : ℕ) (hr : r < l.length), (l.flatMap f).getD (r * n + c) d = (f l[r]).getD c d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro r hr
    rw [List.flatMap_cons]
    cases r with
    | zero => rw [Nat.zero_mul, Nat.zero_add, List.getD_append _ _ _ _ (by rwa [hf])]; rfl
    | succ r =>
      have h : (r + 1) * n + c = n + (r * n + c) := by ring
      rw [h, List.getD_append_right _ _ _ _ (by rw [hf]; omega), hf, Nat.add_sub_cancel_left,
        ih r (Nat.lt_of_succ_lt_succ hr)]
      rfl

variable (r₁ : Request) (rs : List Request)

/-- The genotypes when `r₁ :: rs` lists the requests of the genotypes `1, 2, …`. -/
private abbrev Genotype := Fin (rs.length + 2)

/-- The request of a genotype. That of the wild type is not used. -/
private def request (r : Genotype rs) : Request := ((0, 0, 0) :: r₁ :: rs)[r]

/-- The matrix of a drug. -/
private def mat (a : Drug) : Matrix (Genotype rs) (Genotype rs) ℚ := fun r c =>
  let p := entry (rs.length + 1) a (request r₁ rs r, r) c
  (p.1 : ℚ) / p.2

/-- The genotype to which a drug sends a genotype other than the wild type. -/
private def step (a : Drug) (r : Genotype rs) : Genotype rs :=
  if Meets (request r₁ rs r) a then if r = 1 then 0 else 1 else r

variable {r₁ rs}

private theorem drugMatrix_ofRequests {ds : List Drug} (N : ℕ) {k : ℕ} (hk : k < ds.length) :
    drugMatrix (ofRequests (r₁ :: rs) ds N) k = mat r₁ rs ds[k] := by
  funext r c
  have hc : c.val < rs.length + 1 + 1 := c.isLt
  have h := getD_flatMap
    (fun q => (List.range (rs.length + 1 + 1)).map (entry (rs.length + 1) ds[k] q)) (0, 1)
    (fun q => by simp) hc ((0, 0, 0) :: r₁ :: rs).zipIdx r.val
    (by rw [List.length_zipIdx]; exact r.isLt)
  have ht : (ofRequests (r₁ :: rs) ds N).2.2.getD k [] = table (r₁ :: rs) ds[k] := by
    simp [ofRequests, List.getD, hk]
  have he : ((ofRequests (r₁ :: rs) ds N).2.2.getD k []).getD
      (r.val * ((ofRequests (r₁ :: rs) ds N).1 + 1) + c.val) (0, 1) =
      entry (rs.length + 1) ds[k] (request r₁ rs r, r) c := by
    rw [ht]
    refine h.trans ?_
    rw [List.getElem_zipIdx, Nat.zero_add]
    simp [List.getD, hc, request]
    rfl
  simp only [drugMatrix, mat, he]

private theorem mat_zero (a : Drug) (c : Genotype rs) :
    mat r₁ rs a 0 c = if c = 0 then 0 else 1 / (rs.length + 1 : ℚ) := by
  by_cases hc : c = 0
  · simp [mat, entry, hc]
  · have : c.val ≠ 0 := fun h => hc (Fin.ext h)
    simp [mat, entry, hc]

private theorem mat_of_ne_zero (a : Drug) {r : Genotype rs} (hr : r ≠ 0) (c : Genotype rs) :
    mat r₁ rs a r c = if c = step r₁ rs a r then 1 else 0 := by
  have h0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
  have h1 : r.val = 1 ↔ r = 1 := by rw [Fin.ext_iff]; rfl
  have hs : (step r₁ rs a r).val = dest a (request r₁ rs r, r) := by
    simp only [step, dest, h1]
    split_ifs <;> rfl
  simp only [mat, entry, h0, ite_false, Fin.ext_iff, hs]
  split_ifs <;> simp

private theorem mat_mem (a : Drug) : mat r₁ rs a ∈ Matrix.rowStochastic ℚ (Genotype rs) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun r c => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun r => ?_⟩
  by_cases hr : r = 0
  · subst hr
    simp only [mat_zero, Fin.sum_univ_succ (n := rs.length + 1)]
    have : (rs.length + 1 : ℚ) ≠ 0 := by positivity
    simp [Fin.succ_ne_zero, this]
  · simp [mat_of_ne_zero a hr]

/-! ### The probability of returning to the wild type -/

variable (r₁ rs) in
/-- The probability that the drugs `w` lead from the genotype `r` to the wild type. -/
private def ret (w : List Drug) (r : Genotype rs) : ℚ := (w.map (mat r₁ rs)).prod r 0

private theorem ret_cons (a : Drug) (w : List Drug) (r : Genotype rs) :
    ret r₁ rs (a :: w) r = ∑ c, mat r₁ rs a r c * ret r₁ rs w c := by
  rw [ret, List.map_cons, List.prod_cons, Matrix.mul_apply]
  rfl

private theorem ret_step (a : Drug) (w : List Drug) {r : Genotype rs} (hr : r ≠ 0) :
    ret r₁ rs (a :: w) r = ret r₁ rs w (step r₁ rs a r) := by
  simp [ret_cons, mat_of_ne_zero a hr]

private theorem ret_le_one (w : List Drug) (r : Genotype rs) : ret r₁ rs w r ≤ 1 := by
  refine Matrix.le_one_of_mem_rowStochastic (Submonoid.list_prod_mem _ fun M hM => ?_)
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hM
  exact mat_mem a

-- The first drug spreads the wild type over all other genotypes, so each of them has to return.
private theorem ret_ne_zero {a : Drug} {w : List Drug} (h : 1 ≤ ret r₁ rs (a :: w) 0)
    {r : Genotype rs} (hr : r ≠ 0) : ret r₁ rs w r ≠ 0 := by
  intro h0
  refine h.not_gt ?_
  rw [ret_cons, ← Matrix.sum_row_of_mem_rowStochastic (mat_mem (r₁ := r₁) (rs := rs) a) 0]
  have hpos (c : Genotype rs) : 0 ≤ mat r₁ rs a 0 c :=
    Matrix.nonneg_of_mem_rowStochastic (mat_mem a)
  refine Finset.sum_lt_sum (fun c _ => mul_le_of_le_one_right (hpos c) (ret_le_one w c))
    ⟨r, Finset.mem_univ _, ?_⟩
  rw [h0, mul_zero, mat_zero]
  simp only [hr, ite_false]
  positivity

private theorem one_le_ret_cons {a : Drug} {w : List Drug}
    (h : ∀ r : Genotype rs, r ≠ 0 → ret r₁ rs w r = 1) : 1 ≤ ret r₁ rs (a :: w) 0 := by
  rw [ret_cons, ← Matrix.sum_row_of_mem_rowStochastic (mat_mem (r₁ := r₁) (rs := rs) a) 0]
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases hc : c = 0
  · simp [mat_zero, hc]
  · rw [h c hc, mul_one]

-- A genotype above `1` can only return if a drug before the last one meets its request.
private theorem met_of_ret_ne_zero {w : List Drug} {r : Genotype rs} (h0 : r ≠ 0) (h1 : r ≠ 1)
    (h : ret r₁ rs w r ≠ 0) : ∃ a ∈ w.dropLast, Meets (request r₁ rs r) a := by
  induction w with
  | nil => simp [ret, h0] at h
  | cons a w ih =>
    rw [ret_step a w h0] at h
    have hw : w ≠ [] := by
      rintro rfl
      have : step r₁ rs a r ≠ 0 := by
        unfold step
        split_ifs <;> simp_all
      exact h (by simp [ret, this])
    rw [List.dropLast_cons_of_ne_nil hw]
    by_cases hm : Meets (request r₁ rs r) a
    · exact ⟨a, by simp, hm⟩
    · rw [step, ite_eq_right hm] at h
      obtain ⟨b, hb, hb'⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

-- If the drugs `w` meet the request of `r` but not that of `1`, they collect `r` at `1`, and a
-- last drug that meets the request of `1` returns it.
private theorem ret_eq_one {w : List Drug} {b : Drug} (hw : ∀ a ∈ w, ¬Meets r₁ a) (hb : Meets r₁ b)
    {r : Genotype rs} (h0 : r ≠ 0) (hr : r = 1 ∨ ∃ a ∈ w, Meets (request r₁ rs r) a) :
    ret r₁ rs (w ++ [b]) r = 1 := by
  induction w generalizing r with
  | nil =>
    obtain rfl : r = 1 := by simpa using hr
    have : step r₁ rs b 1 = 0 := by
      rw [step, ite_eq_left (show Meets (request r₁ rs 1) b from hb), ite_eq_left rfl]
    rw [List.nil_append, ret_step b [] h0, this]
    simp [ret]
  | cons a w ih =>
    have ih' := @ih (fun c hc => hw c (List.mem_cons_of_mem _ hc))
    rw [List.cons_append, ret_step a _ h0]
    by_cases hm : Meets (request r₁ rs r) a
    · have h1 : r ≠ 1 := by
        rintro rfl
        exact hw a (by simp) hm
      rw [step, ite_eq_left hm, ite_eq_right h1]
      exact ih' (by simp) (.inl rfl)
    · rw [step, ite_eq_right hm]
      refine ih' h0 (hr.imp_right ?_)
      rintro ⟨c, hc, hc'⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd hc' hm
      · exact ⟨c, hc, hc'⟩

private theorem word_of_ret {n : ℕ} {w : List Drug} (hl : w.length = n + 2)
    (h : 1 ≤ ret r₁ rs w 0) :
    ∃ v : List Drug, v.length = n ∧ v ⊆ w ∧ ∀ r ∈ rs, ∃ a ∈ v, Meets r a := by
  obtain ⟨a, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
  refine ⟨w.dropLast, by simp at hl ⊢; omega,
    fun b hb => List.mem_cons_of_mem _ (List.dropLast_subset _ hb), fun r hr => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  have h0 : (⟨j + 2, by omega⟩ : Genotype rs) ≠ 0 := by simp [Fin.ext_iff]
  exact met_of_ret_ne_zero h0 (by simp [Fin.ext_iff]) (ret_ne_zero h h0)

private theorem ret_of_word {w : List Drug} {b : Drug} (a : Drug) (hw : ∀ a ∈ w, ¬Meets r₁ a)
    (hb : Meets r₁ b) (hr : ∀ r ∈ rs, ∃ a ∈ w, Meets r a) : 1 ≤ ret r₁ rs (a :: (w ++ [b])) 0 := by
  refine one_le_ret_cons fun r h0 => ret_eq_one hw hb h0 ?_
  obtain ⟨_ | _ | j, hj⟩ := r
  · exact absurd rfl h0
  · exact .inl rfl
  · exact .inr (hr _ (List.getElem_mem (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))

end Matrices

-- A plan lists positions in `ds`; the proofs below use the drugs at these positions instead.
private theorem exists_plan_iff {r₁ : Request} {rs : List Request} {ds : List Drug} {N : ℕ} :
    (∃ plan, IsPlan (ofRequests (r₁ :: rs) ds N) plan ∧
        1 ≤ returnProbability (ofRequests (r₁ :: rs) ds N) plan) ↔
      ∃ w : List Drug, w.length = N ∧ w ⊆ ds ∧ 1 ≤ ret r₁ rs w 0 := by
  have hlen : (ofRequests (r₁ :: rs) ds N).2.2.length = ds.length := by simp [ofRequests]
  constructor
  · rintro ⟨plan, ⟨hl, hk⟩, h⟩
    rw [hlen] at hk
    refine ⟨plan.map fun k => ds.getD k (0, 0), (List.length_map _).trans hl, ?_, ?_⟩
    · intro a ha
      obtain ⟨k, hk', rfl⟩ := List.mem_map.mp ha
      simp [List.getD, hk k hk']
    · rw [ret, List.map_map]
      refine h.trans_eq (congrArg (fun l : List (Matrix (Genotype rs) (Genotype rs) ℚ) =>
        l.prod 0 0) (List.map_congr_left fun k hk' => ?_))
      rw [drugMatrix_ofRequests N (hk k hk'), Function.comp_apply,
        List.getD_eq_getElem _ _ (hk k hk')]
  · rintro ⟨w, hl, hw, h⟩
    refine ⟨w.map ds.idxOf, ⟨(List.length_map _).trans hl, ?_⟩, ?_⟩
    · intro k hk
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
      rw [hlen]
      exact List.idxOf_lt_length_iff.mpr (hw ha)
    · rw [returnProbability, List.map_map]
      refine h.trans_eq (congrArg (fun l : List (Matrix (Genotype rs) (Genotype rs) ℚ) =>
        l.prod 0 0) (List.map_congr_left fun a ha => ?_))
      have hi := List.idxOf_lt_length_iff.mpr (hw ha)
      rw [Function.comp_apply, drugMatrix_ofRequests N hi]
      simp

/-! ### Plans that return with probability `1` and proper colorings -/

private theorem mem_drugs {vs : List ℕ} {a : Drug} : a ∈ drugs vs ↔ a.1 ∈ vs ∧ a.2 < 3 := by
  obtain ⟨v, c⟩ := a
  simp only [drugs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hv, _, hc, rfl, rfl⟩
    exact ⟨hv, hc⟩
  · rintro ⟨hv, hc⟩
    exact ⟨v, hv, c, hc, rfl, rfl⟩

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem exists_colProper (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {w : List Drug}
    (hl : w.length = n) (h3 : ∀ a ∈ w, a.2 < 3)
    (hw : ∀ r ∈ requests (List.range n) es, ∃ a ∈ w, Meets r a) : ∃ c, ColProper c es := by
  have hv (v : ℕ) (h : v < n) : ∃ a ∈ w, a.1 = v := by
    obtain ⟨a, ha, h', -⟩ := hw (v, v, 3) (List.mem_append_left _
      (List.mem_map.mpr ⟨v, List.mem_range.mpr h, rfl⟩))
    exact ⟨a, ha, h'.elim id id⟩
  -- The `n` drugs color all `n` vertices, so no two of them color the same vertex.
  have hperm : (List.range n).Perm (w.map Prod.fst) := by
    refine (List.nodup_range.subperm fun v h => ?_).perm_of_length_le (by simp [hl])
    obtain ⟨a, ha, rfl⟩ := hv v (List.mem_range.mp h)
    exact List.mem_map_of_mem ha
  have huniq := List.inj_on_of_nodup_map (hperm.nodup_iff.mp List.nodup_range)
  choose! p hp hpv using hv
  let c (v : ℕ) : Fin 3 := Fin.ofNat 3 (p v).2
  have hc (a : Drug) (ha : a ∈ w) (h : a.1 < n) : (c a.1).val = a.2 := by
    have : p a.1 = a := huniq (hp _ h) ha (hpv _ h)
    simp [c, this, Nat.mod_eq_of_lt (h3 a ha)]
  refine ⟨c, fun e he hce => ?_⟩
  obtain ⟨a, ha, h | h, hne⟩ := hw (e.1, e.2, (c e.1).val) (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (c e.1).isLt, List.mem_map.mpr ⟨e, he, rfl⟩⟩))
  · exact hne (by rw [← hc a ha (h ▸ (hb e he).1), h])
  · exact hne (by rw [← hc a ha (h ▸ (hb e he).2), h, hce])

private theorem meets_of_colProper (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {c : ℕ → Fin 3}
    (hc : ColProper c es) : ∀ r ∈ requests (List.range n) es,
      ∃ a ∈ (List.range n).map fun v => (v, (c v).val), Meets r a := by
  intro r hr
  have mem (v : ℕ) (h : v < n) : (v, (c v).val) ∈ (List.range n).map fun v => (v, (c v).val) :=
    List.mem_map.mpr ⟨v, List.mem_range.mpr h, rfl⟩
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, mem v (List.mem_range.mp hv), .inl rfl, (c v).isLt.ne⟩
  · obtain ⟨d, -, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    by_cases h : (c e.1).val = d
    · exact ⟨_, mem _ (hb e he).2, .inr rfl, fun h' => hc e he (Fin.ext (h.trans h'.symm))⟩
    · exact ⟨_, mem _ (hb e he).1, .inl rfl, h⟩

private theorem exists_plan_ofGraph (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (∃ plan, IsPlan (ofGraph (List.range n) es) plan ∧
        1 ≤ returnProbability (ofGraph (List.range n) es) plan) ↔ ∃ c, ColProper c es := by
  rw [ofGraph, exists_plan_iff, List.length_range]
  constructor
  · rintro ⟨w, hl, hw, h⟩
    obtain ⟨v, hv, hvw, hm⟩ := word_of_ret hl h
    exact exists_colProper hb hv (fun a ha => (mem_drugs.mp (hw (hvw ha))).2) hm
  · rintro ⟨c, hc⟩
    have hn : (n, 0) ∈ drugs (n :: List.range n) := mem_drugs.mpr ⟨by simp, by simp⟩
    refine ⟨(n, 0) :: ((List.range n).map (fun v => (v, (c v).val)) ++ [(n, 0)]), by simp, ?_,
      ret_of_word _ ?_ ⟨.inl rfl, by simp⟩ (meets_of_colProper hb hc)⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hn
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
        exact mem_drugs.mpr ⟨List.mem_cons_of_mem _ hv, (c v).isLt⟩
      · rw [List.mem_singleton.mp ha]
        exact hn
    · intro a ha h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
      exact (List.mem_range.mp hv).ne (h.1.elim id id)

private theorem wellFormed_ofGraph (vs : List ℕ) (es : List (ℕ × ℕ)) :
    WellFormed (ofGraph vs es) := by
  refine ⟨by simp [ofGraph, ofRequests, drugs], ?_, ?_⟩
  · intro t ht
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp (show t ∈ List.map _ _ from ht)
    constructor
    · simp [table, List.length_flatMap, ofGraph, ofRequests]
      ring
    · intro p hp
      obtain ⟨q, -, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
      unfold entry
      split_ifs <;> simp
  · intro k
    have hk : k.val < (drugs (vs.length :: vs)).length := by
      simpa [ofGraph, ofRequests] using k.isLt
    have h := drugMatrix_ofRequests (r₁ := (vs.length, vs.length, 3)) (rs := requests vs es)
      (vs.length + 2) hk
    exact (congrArg (· ∈ Matrix.rowStochastic ℚ (Genotype (requests vs es))) h).mpr (mat_mem _)

/-! ### The instance of a graph is computed in polynomial time -/

section PolynomialTime

open MetaMathlibExt (BitstringEncoding)
open Cslib.Complexity.PolynomialEncoding
open PolyRaw (pair fst snd const cons length listMap listFlatMap listFlatMapIdx natEq)

private theorem polyIfEq {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {f g : α → ℕ}
    {u v : α → β} (hf : PolyRaw f) (hg : PolyRaw g) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw fun a => if f a = g a then u a else v a :=
  (PolyRaw.ite ((hf.pair hg).comp natEq) hu hv).congr fun a => by simp only [decide_eq_true_eq]

private theorem polyMeets : PolyRaw fun x : Request × Drug => decide (Meets x.1 x.2) := by
  have h₁ : PolyRaw fun x : Request × Drug => decide (x.2.1 = x.1.1) :=
    (pair (snd.comp fst) (fst.comp fst)).comp natEq
  have h₂ : PolyRaw fun x : Request × Drug => decide (x.2.1 = x.1.2.1) :=
    (pair (snd.comp fst) ((fst.comp snd).comp fst)).comp natEq
  have h₃ : PolyRaw fun x : Request × Drug => decide (x.2.2 = x.1.2.2) :=
    (pair (snd.comp snd) ((fst.comp snd).comp snd)).comp natEq
  exact (PolyRaw.boolOp (fun b c => b && !c) (PolyRaw.boolOp or h₁ h₂) h₃).congr fun x => by
    simp [Meets]

private theorem polyDest : PolyRaw fun x : Drug × Request × ℕ => dest x.1 x.2 := by
  have hr : PolyRaw fun x : Drug × Request × ℕ => x.2.2 := snd.comp snd
  exact (PolyRaw.ite ((pair (snd.comp fst) fst).comp polyMeets)
    (polyIfEq hr (const 1) (const 0) (const 1)) hr).congr fun x => by
      simp only [decide_eq_true_eq, dest]

private theorem polyEntry :
    PolyRaw fun x : (ℕ × Drug) × (Request × ℕ) × ℕ => entry x.1.1 x.1.2 x.2.1 x.2.2 := by
  have hq : PolyRaw fun x : (ℕ × Drug) × (Request × ℕ) × ℕ => x.2.1 := snd.comp fst
  have ht : PolyRaw fun x : (ℕ × Drug) × (Request × ℕ) × ℕ => x.2.2 := snd.comp snd
  exact polyIfEq (hq.comp snd) (const 0)
    (polyIfEq ht (const 0) (const (0, 1)) (pair (const 1) (fst.comp fst)))
    (polyIfEq ht ((pair (fst.comp snd) hq).comp polyDest) (const (1, 1)) (const (0, 1)))

private theorem polyTable : PolyRaw fun x : List Request × Drug => table x.1 x.2 := by
  refine listFlatMapIdx (h := fun x : List Request × Drug => (0, 0, 0) :: x.1)
    (f := fun x q => (List.range (x.1.length + 1)).map (entry x.1.length x.2 q))
    (cons (const _) fst) ?_
  refine listMap (h := fun y : (List Request × Drug) × Request × ℕ =>
    List.range (y.1.1.length + 1)) (f := fun y t => entry y.1.1.length y.1.2 y.2 t) ?_ ?_
  · exact (cons (const (0, 0, 0)) (fst.comp fst)).comp PolyRaw.rangeLength
  · have h : PolyRaw fun z : ((List Request × Drug) × Request × ℕ) × ℕ => z.1.1 := fst.comp fst
    exact (pair (pair ((h.comp fst).comp length) (h.comp snd)) (pair (fst.comp snd) snd)).comp
      polyEntry

private theorem polyOfRequests : PolyRaw fun x : List Request × List Drug × ℕ =>
    ofRequests x.1 x.2.1 x.2.2 := by
  have hr : PolyRaw fun x : List Request × List Drug × ℕ => x.1 := fst
  have hd : PolyRaw fun x : List Request × List Drug × ℕ => x.2.1 := snd.comp fst
  exact pair (hr.comp length) (pair (snd.comp snd)
    (listMap (f := fun x a => table x.1 a) hd ((pair (fst.comp hr) snd).comp polyTable)))

private theorem polyRequests :
    PolyRaw fun g : List ℕ × List (ℕ × ℕ) => requests g.1 g.2 := by
  refine PolyRaw.append (listMap (f := fun (_ : List ℕ × List (ℕ × ℕ)) v => (v, v, 3)) fst
    (pair snd (pair snd (const 3)))) ?_
  refine listFlatMap (f := fun (g : List ℕ × List (ℕ × ℕ)) c => g.2.map fun e => (e.1, e.2, c))
    (const (List.range 3)) ?_
  exact listMap (f := fun (x : (List ℕ × List (ℕ × ℕ)) × ℕ) (e : ℕ × ℕ) => (e.1, e.2, x.2))
    (fst.comp snd) (pair (snd.comp fst) (pair (snd.comp snd) (fst.comp snd)))

private theorem polyDrugs : PolyRaw drugs :=
  listFlatMap (f := fun (_ : List ℕ) v => (List.range 3).map fun c => (v, c)) PolyRaw.id
    (listMap (f := fun (x : List ℕ × ℕ) c => (x.2, c)) (const (List.range 3))
      (pair (fst.comp snd) snd))

private theorem polyOfGraph :
    PolyRaw fun g : List ℕ × List (ℕ × ℕ) => ofGraph g.1 g.2 := by
  have hn : PolyRaw fun g : List ℕ × List (ℕ × ℕ) => g.1.length := fst.comp length
  have hr : PolyRaw fun g : List ℕ × List (ℕ × ℕ) =>
      (g.1.length, g.1.length, 3) :: requests g.1 g.2 :=
    cons (pair hn (pair hn (const 3))) polyRequests
  have hd : PolyRaw fun g : List ℕ × List (ℕ × ℕ) => drugs (g.1.length :: g.1) :=
    (cons hn fst).comp polyDrugs
  exact (pair hr (pair hd ((hn.comp PolyRaw.succ).comp PolyRaw.succ))).comp polyOfRequests

-- The encoding of a graph writes the number of vertices in binary, so listing the vertices takes
-- polynomial time only below a bound given in unary.
private theorem polyVertices :
    PolyRaw fun p : List Bool × ℕ => List.range (min p.1.length p.2) := by
  refine PolyRaw.range (g := fun p : List Bool × ℕ => min p.1.length p.2) ?_ Polynomial.X ?_
  · have hl : PolyRaw fun p : List Bool × ℕ => p.1.length := fst.comp length
    refine (PolyRaw.ite ((hl.pair snd).comp PolyRaw.natLt) hl snd).congr fun p => ?_
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  · intro p
    have := PolyRaw.length_le_encode_list p.1
    simp only [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append, length_delimit]
    omega

end PolynomialTime

/-! ### The reduction from SAT -/

section Reduction

open MetaMathlibExt.Complexity MetaMathlibExt.Complexity.NPComplete
open GraphColoring (GraphColoringInstance graphColoringDec)
open GraphColoring.Hardness GraphColoring.Transducer
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private theorem timeMachineDec_ofGraph (hw : GraphColoring.WellFormed (n, es, 3)) :
    timeMachineDec 1 (bitEncode (ofGraph (List.range n) es)) =
      graphColoringDec (bitEncode ((n, es, 3) : GraphColoringInstance)) := by
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  rw [Bool.eq_iff_iff]
  simp only [timeMachineDec, graphColoringDec, bitDecode_bitEncode, decide_eq_true_eq, hw,
    wellFormed_ofGraph, zero_le_one, le_refl, true_and,
    exists_plan_ofGraph fun e he => ⟨(hb e he).1, (hb e he).2.1⟩]
  exact (colorable_iff_exists_colProper hb).symm

private theorem le_length_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    n + 2 * es.length ≤ (encodeE n es).length := by
  induction es with
  | nil => simp [encodeE]
  | cons e es ih =>
    simp only [encodeE, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_replicate, List.length_nil] at ih ⊢
    omega

private theorem satDec_polyManyOneRed_timeMachineDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (timeMachineDec 1) := by
  have h : PolyRaw fun p : List Bool × GraphColoringInstance =>
      ofGraph (List.range (min p.1.length p.2.1)) p.2.2.1 :=
    (PolyRaw.pair ((PolyRaw.pair PolyRaw.fst (PolyRaw.snd.comp PolyRaw.fst)).comp polyVertices)
      ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst)).comp polyOfGraph
  obtain ⟨F, hF, hFe⟩ := h
  -- `convF` turns the unary encoding `y` of a graph into the encoding of a graph with three more
  -- vertices for each edge. This has at most twice as many vertices as `y` has bits.
  refine ⟨F ∘ (fun y => delimit (bitEncode (y ++ y)) ++ convF y) ∘ reduceCol, ?_, fun x => ?_⟩
  · exact (isPolyTime_reduceCol.comp (polyPack ((polyAppend polyId polyId).comp
      KeyTheorems.PHCollapse.polyEncode) isPolyTime_convF)).comp hF
  · obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
    have hw := wellFormed_target (n := n) (es := es) fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
    have hl : n + 3 * es.length ≤ (encodeE n es ++ encodeE n es).length := by
      have := le_length_encodeE n es
      rw [List.length_append]
      omega
    have he := hFe (encodeE n es ++ encodeE n es, target n es)
    rw [PolyRaw.encode_pair] at he
    rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, convF_encodeE,
      he, ← graphColoringDec_target hb]
    change _ = timeMachineDec 1 (bitEncode (ofGraph
      (List.range (min (encodeE n es ++ encodeE n es).length (n + 3 * es.length))) (gad n es)))
    rw [min_eq_right hl]
    exact (timeMachineDec_ofGraph hw).symm

end Reduction

-- An exact optimum is attained, so it is at least `1` exactly when some plan has a return
-- probability of at least `1`.
private theorem exactOptimizerDec_eq {optimum : Instance → ℚ} (h : IsExactOptimizer optimum) :
    exactOptimizerDec optimum = timeMachineDec 1 := by
  funext x
  unfold exactOptimizerDec timeMachineDec
  split
  · rename_i i _
    rw [decide_eq_decide]
    refine and_congr_right fun hi => ?_
    obtain ⟨⟨plan, hp, he⟩, hm⟩ := h i hi
    exact ⟨fun h1 => ⟨zero_le_one, le_rfl, plan, hp, h1.trans_eq he.symm⟩,
      fun ⟨_, _, q, hq, h1⟩ => h1.trans (hm q hq)⟩
  · rfl

/-- The antibiotic time machine decision problem is NP-hard already at threshold
`α = 1`. Consequently, exact optimization is NP-hard: thresholding any correct
exact optimizer at `1` gives an NP-hard decision language.

The finite nonempty genotype set is `Fin d`, with `d = i.1 + 1`; index `0` is
the source's state `1`, the wild type. The drug collection is finite and nonempty,
and plans have exactly `N = i.2.1` steps. This uses rational probabilities and a
binary finite encoding, a representation choice supported by the source's
rational reduction, rather than an encoding of arbitrary real numbers.
The source constructs `d = 3n + m + 3`, `K = 7m + 2`, and `N = m + 2`.

Source: Ngoc M. Tran and Jed Yang, "Antibiotics Time Machine is NP-hard",
arXiv:1505.02694, Section 1, problems (1)–(2) and Theorems 1–2, Sections 2–3,
https://doi.org/10.48550/arXiv.1505.02694; published as "Antibiotics Time Machines
Are Hard to Build", Notices of the American Mathematical Society 64 (2017),
1136–1140, https://doi.org/10.1090/noti1590. -/
public theorem timeMachineDecision_npHard :
    Cslib.Complexity.NPHard (timeMachineDec 1) ∧
      ∀ optimum : Instance → ℚ, IsExactOptimizer optimum →
        Cslib.Complexity.NPHard (exactOptimizerDec optimum) := by
  have h : Cslib.Complexity.NPHard (timeMachineDec 1) :=
    Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_timeMachineDec
  exact ⟨h, fun optimum ho => by rwa [exactOptimizerDec_eq ho]⟩

end WantedExt.Biology.AntibioticTimeMachineWanted
