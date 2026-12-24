/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Combination

/-!
# Tangents from an external point to a convex polygon

A convex polygon is given by its vertex array `v`, with `m = v.size ≥ 3` genuine vertices in
cyclic order (`CyclicConvex`), and the point `p` lies outside the closed polygon `carrier v`.
Two binary searches over the vertex array return a contact vertex on each of the two lines
through `p` that support the polygon. Each halving step asks three orientation tests, so the
two searches ask at most `6 * (1 + Nat.log2 m)` tests in all
(`tangents_logarithmic_orientation_tests`).

## Proof outline

Write `σ j` for the orientation, seen from `p`, of the edge from vertex `j` to the next vertex.

* *Local test.* If `σ (r - 1)` and `σ r` have weakly opposite signs, the line through `p` and
  vertex `r` has the whole polygon on one side. This uses the strict turn of the polygon at
  vertex `r`, which holds because the vertices are convex independent.
* *Angular order.* Seen from `p`, three vertices cannot turn the same way all around with at
  least one strict turn: `p` would then be a convex combination of them.
* *Bracketing.* The test at vertex `j` combines the signs of `σ (m - 1)`, of `σ j` and of the
  orientation of vertex `0` relative to vertex `j`. It holds at vertex `m - 1`, and each search
  halves an interval `[lo, hi)` such that the test fails at vertex `lo - 1` (unless `lo = 0`)
  and holds at vertex `hi - 1`. By the angular order, the local test succeeds at the vertex that
  remains. The second search reverses every sign, which gives the other supporting line.
* The two contact lines are distinct, since otherwise every vertex would lie on one line, and
  every supporting line through a vertex is one of them.

## References

* [T. M. Chan, *Optimal output-sensitive convex hull algorithms in two and three dimensions*
  (§2)][chan1996optimal]
* [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 3, Lemma, p. 17)][mount2020cmsc754]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.TangentSearch

/-- The closed polygon determined by its vertex array. -/
def carrier (v : Array (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  convexHull ℝ (Set.range fun i : Fin v.size => v[i]'i.isLt)

/-- The successor index includes the closing edge of the array. -/
def cyclicNext {m : Nat} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Genuine vertices in boundary order, with either traversal orientation. -/
def CyclicConvex (v : Array (ℝ × ℝ)) : Prop :=
  ConvexIndependent ℝ (fun i : Fin v.size => v[i]'i.isLt) ∧
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ i j : Fin v.size,
        0 ≤ s * direction (v[i]'i.isLt) (v[cyclicNext i]'(cyclicNext i).isLt) (v[j]'j.isLt)

/-- The line through the query point and a contact vertex. -/
def contactLine (v : Array (ℝ × ℝ)) (p : ℝ × ℝ) (i : Fin v.size) : Set (ℝ × ℝ) :=
  {x | direction p v[i] x = 0}

/-- A supporting line has the whole closed polygon on one side. -/
def Supports (v : Array (ℝ × ℝ)) (p : ℝ × ℝ) (i : Fin v.size) : Prop :=
  p ≠ v[i] ∧ ((∀ x ∈ carrier v, 0 ≤ direction p v[i] x) ∨
    (∀ x ∈ carrier v, direction p v[i] x ≤ 0))

/-- Indices below `m` address vertices; index `m` addresses the external point. -/
abbrev OrientationQuery (m : Nat) := Fin (m + 1) × Fin (m + 1) × Fin (m + 1)

/-- Resolve a point index without geometric tests. -/
def queryPoint (v : Array (ℝ × ℝ)) (p : ℝ × ℝ) (i : Fin (v.size + 1)) : ℝ × ℝ :=
  if h : i.val < v.size then v[i.val] else p

/-- One query evaluates the prerequisite orientation predicate once and returns its sign. -/
noncomputable def answer (v : Array (ℝ × ℝ)) (p : ℝ × ℝ)
    (q : OrientationQuery v.size) : Ordering :=
  let d := direction (queryPoint v p q.1) (queryPoint v p q.2.1) (queryPoint v p q.2.2)
  if d < 0 then .lt else if d = 0 then .eq else .gt

/-- A binary-search variant over the half-open vertex interval `[lo, hi)`.
Each round asks orientation queries and selects one midpoint half using only their answers.
Subsequent queries may depend on those answers; a singleton returns its vertex index. -/
inductive Search (m : Nat) : Nat → Nat → Type
  | leaf (lo : Nat) (hlo : lo < m) : Search m lo (lo + 1)
  | branch {lo hi : Nat} (h : lo + 1 < hi)
      (queries : List (OrientationQuery m)) (chooseLeft : List Ordering → Bool)
      (left : List Ordering → Search m lo ((lo + hi) / 2))
      (right : List Ordering → Search m ((lo + hi) / 2) hi) : Search m lo hi

/-- Execute the search, counting exactly the orientation queries on the selected path.
Array access, sign comparisons, index arithmetic and control flow are free in this model. -/
def run {m lo hi : Nat} (oracle : OrientationQuery m → Ordering)
    (search : Search m lo hi) : Fin m × Nat :=
  match search with
  | .leaf i h => (⟨i, h⟩, 0)
  | .branch _ queries chooseLeft left right =>
    let signs := queries.map oracle
    let result := if chooseLeft signs then run oracle (left signs) else run oracle (right signs)
    (result.1, queries.length + result.2)

/-! ### Orientation identities -/

private theorem direction_swap (p a b : ℝ × ℝ) : direction p a b = -direction p b a := by
  simp only [direction, cross, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem direction_self (p a : ℝ × ℝ) : direction p a a = 0 := by
  simp only [direction, cross]
  ring

private theorem mul_direction_swap (t : ℝ) (p a b : ℝ × ℝ) :
    t * direction p a b = -(t * direction p b a) := by
  rw [direction_swap p a b, mul_neg]

private theorem eq_zero_of_mul_sub {e : ℝ} {a p : ℝ × ℝ} (ha : a ≠ p)
    (h1 : e * (a.1 - p.1) = 0) (h2 : e * (a.2 - p.2) = 0) : e = 0 := by
  by_contra he
  apply ha
  have h1' := (mul_eq_zero.1 h1).resolve_left he
  have h2' := (mul_eq_zero.1 h2).resolve_left he
  exact Prod.ext (by linarith) (by linarith)

/-- Two points other than `p` on one line through `p` determine the same line. -/
private theorem setOf_direction_eq {p a b : ℝ × ℝ} (ha : a ≠ p) (hb : b ≠ p)
    (h : direction p a b = 0) : {x | direction p a x = 0} = {x | direction p b x = 0} := by
  ext x
  change direction p a x = 0 ↔ direction p b x = 0
  simp only [direction, cross, Prod.fst_sub, Prod.snd_sub] at h ⊢
  constructor
  · intro hx
    apply eq_zero_of_mul_sub ha
    · linear_combination (-(x.1 - p.1)) * h + (b.1 - p.1) * hx
    · linear_combination (-(x.2 - p.2)) * h + (b.2 - p.2) * hx
  · intro hx
    apply eq_zero_of_mul_sub hb
    · linear_combination (a.1 - p.1) * hx + (x.1 - p.1) * h
    · linear_combination (a.2 - p.2) * hx + (x.2 - p.2) * h

/-- Three points on one line through `p` are collinear. -/
private theorem direction_eq_zero_of_line {p q a b c : ℝ × ℝ} (hq : q ≠ p)
    (ha : direction p q a = 0) (hb : direction p q b = 0) (hc : direction p q c = 0) :
    direction a b c = 0 := by
  simp only [direction, cross, Prod.fst_sub, Prod.snd_sub] at ha hb hc ⊢
  apply eq_zero_of_mul_sub hq
  · linear_combination (-(c.1 - a.1)) * hb + (c.1 - a.1) * ha + (b.1 - a.1) * hc -
      (b.1 - a.1) * ha
  · linear_combination (-(c.2 - a.2)) * hb + (c.2 - a.2) * ha + (b.2 - a.2) * hc -
      (b.2 - a.2) * ha

/-! ### Convexity -/

/-- If `p` sees three points of a convex set turn the same way all around, with at least one
strict turn, then `p` is a convex combination of them, so it lies in the set. -/
private theorem mem_of_mul_direction_cycle {s : Set (ℝ × ℝ)} (hs : Convex ℝ s) {p a b c : ℝ × ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) {t : ℝ} (h1 : 0 ≤ t * direction p a b)
    (h2 : 0 ≤ t * direction p b c) (h3 : 0 ≤ t * direction p c a)
    (hpos : 0 < t * direction p a b + t * direction p b c + t * direction p c a) : p ∈ s := by
  have key : (t * direction p a b + t * direction p b c + t * direction p c a) • p =
      (t * direction p b c) • a + (t * direction p c a) • b + (t * direction p a b) • c := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      direction, cross, Prod.fst_sub, Prod.snd_sub] <;> ring
  generalize t * direction p a b = γ at *
  generalize t * direction p b c = α at *
  generalize t * direction p c a = β at *
  have hS : γ + α + β ≠ 0 := hpos.ne'
  have hS0 := inv_nonneg.2 hpos.le
  have hmem := hs.sum_mem (t := Finset.univ)
    (w := ![(γ + α + β)⁻¹ * α, (γ + α + β)⁻¹ * β, (γ + α + β)⁻¹ * γ]) (z := ![a, b, c])
    (by simp [Fin.forall_fin_succ, mul_nonneg hS0 h2, mul_nonneg hS0 h3, mul_nonneg hS0 h1])
    (by simp only [Fin.sum_univ_three, Matrix.cons_val]; field_simp; ring)
    (by simp [Fin.forall_fin_succ, ha, hb, hc])
  convert hmem using 1
  simp only [Fin.sum_univ_three, Matrix.cons_val]
  rw [mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, ← key, smul_smul,
    inv_mul_cancel₀ hS, one_smul]

/-- Three distinct points of a convex independent family are not collinear. -/
private theorem direction_ne_zero_of_convexIndependent {ι : Type*} {f : ι → ℝ × ℝ}
    (hf : ConvexIndependent ℝ f) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    direction (f i) (f j) (f k) ≠ 0 := by
  intro hd
  have key : ∀ {a b c : ι}, f a ∈ segment ℝ (f b) (f c) → a = b ∨ a = c := by
    intro a b c h
    have := hf {b, c} a (by rwa [Set.image_pair, convexHull_pair])
    simpa using this
  obtain ⟨μ, h1, h2⟩ := eq_param_of_direction_eq_zero (hf.injective.ne hij) hd
  rcases lt_or_ge 1 μ with hμ | hμ
  · have hμ0 : μ ≠ 0 := (by linarith : (0 : ℝ) < μ).ne'
    have hseg : f j ∈ segment ℝ (f i) (f k) :=
      ⟨(μ - 1) / μ, 1 / μ, div_nonneg (by linarith) (by linarith),
        div_nonneg zero_le_one (by linarith), by field_simp; ring, by
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, h1, h2] <;> field_simp <;> ring⟩
    rcases key hseg with h | h
    · exact hij h.symm
    · exact hjk h
  · rcases lt_or_ge μ 0 with hμ' | hμ'
    · have hμ1 : 1 - μ ≠ 0 := (by linarith : (0 : ℝ) < 1 - μ).ne'
      have hseg : f i ∈ segment ℝ (f j) (f k) :=
        ⟨-μ / (1 - μ), 1 / (1 - μ), div_nonneg (by linarith) (by linarith),
          div_nonneg zero_le_one (by linarith), by field_simp; ring, by
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul, h1, h2] <;> field_simp <;> ring⟩
      rcases key hseg with h | h
      · exact hij h
      · exact hik h
    · have hseg : f k ∈ segment ℝ (f i) (f j) :=
        ⟨1 - μ, μ, by linarith, hμ', by ring, by
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, h1, h2] <;> ring⟩
      rcases key hseg with h | h
      · exact hik h.symm
      · exact hjk h.symm

/-- A half-plane bounded by a line through `p` contains the polygon once it contains its
vertices. -/
private theorem mul_direction_nonpos_of_vertices {v : Array (ℝ × ℝ)} {t : ℝ} {p b : ℝ × ℝ}
    (h : ∀ i : Fin v.size, t * direction p b (v[i]'i.isLt) ≤ 0) :
    ∀ x ∈ carrier v, t * direction p b x ≤ 0 := by
  have hconv : Convex ℝ {x : ℝ × ℝ | t * direction p b x ≤ 0} := by
    intro x hx y hy α β hα hβ hαβ
    change t * direction p b x ≤ 0 at hx
    change t * direction p b y ≤ 0 at hy
    change t * direction p b (α • x + β • y) ≤ 0
    have key : t * direction p b (α • x + β • y) =
        α * (t * direction p b x) + β * (t * direction p b y) := by
      rw [show β = 1 - α by linarith]
      simp only [direction, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [key]
    nlinarith [mul_nonneg hα (neg_nonneg.2 hx), mul_nonneg hβ (neg_nonneg.2 hy)]
  intro x hx
  exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i) hconv hx

/-! ### The local test at a vertex -/

private theorem cyclicNext_val {m : Nat} (i : Fin m) :
    (cyclicNext i).val = if i.val + 1 < m then i.val + 1 else 0 := by
  change (i.val + 1) % m = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i.val + 1 = m by omega, Nat.mod_self]

private theorem cyclicNext_ne {m : Nat} (hm : 3 ≤ m) (j : Fin m) :
    j ≠ cyclicNext j ∧ j ≠ cyclicNext (cyclicNext j) ∧
      cyclicNext j ≠ cyclicNext (cyclicNext j) := by
  have h1 := cyclicNext_val j
  have h2 := cyclicNext_val (cyclicNext j)
  simp only [ne_eq, Fin.ext_iff]
  split_ifs at h1 h2 <;> omega

/-- Consecutive vertices of a polygon with genuine vertices turn strictly. -/
private theorem mul_direction_cyclicNext_pos {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hind : ConvexIndependent ℝ fun i : Fin v.size => v[i]'i.isLt) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hside : ∀ i j : Fin v.size,
      0 ≤ s * direction (v[i]'i.isLt) (v[cyclicNext i]'(cyclicNext i).isLt) (v[j]'j.isLt))
    (j : Fin v.size) :
    0 < s * direction v[j] v[cyclicNext j] v[cyclicNext (cyclicNext j)] := by
  obtain ⟨h1, h2, h3⟩ := cyclicNext_ne hm j
  have hne := direction_ne_zero_of_convexIndependent hind h1 h2 h3
  refine lt_of_le_of_ne (hside j _) fun h => hne ?_
  rcases hs with rfl | rfl <;> linarith

/-- The local test: if `p` sees the edges into and out of `b` with weakly opposite
orientations, every point on the inner side of both edges lies on one side of the line through
`p` and `b`. -/
private theorem local_extreme {s t : ℝ} {p a b c x : ℝ × ℝ} (habc : 0 < s * direction a b c)
    (hx1 : 0 ≤ s * direction a b x) (hx2 : 0 ≤ s * direction b c x)
    (h1 : 0 ≤ t * direction p a b) (h2 : t * direction p b c ≤ 0) :
    t * direction p b x ≤ 0 := by
  have key : s * direction a b c * (t * direction p b x) =
      s * direction a b x * (t * direction p b c) -
        s * direction b c x * (t * direction p a b) := by
    simp only [direction, cross, Prod.fst_sub, Prod.snd_sub]
    ring
  refine not_lt.1 fun hcon => ?_
  nlinarith [mul_pos habc hcon, mul_nonneg hx1 (neg_nonneg.2 h2), mul_nonneg hx2 h1]

/-! ### The searches -/

/-- Vertex `j` of the array, or the external point for an index past the vertices. -/
private def point (v : Array (ℝ × ℝ)) (p : ℝ × ℝ) (j : Nat) : ℝ × ℝ :=
  if h : j < v.size then v[j] else p

private theorem point_fin {v : Array (ℝ × ℝ)} {p : ℝ × ℝ} (i : Fin v.size) :
    point v p i.val = v[i] := by
  simp [point]

private theorem point_mem {v : Array (ℝ × ℝ)} {p : ℝ × ℝ} {j : Nat} (h : j < v.size) :
    point v p j ∈ carrier v := by
  rw [show point v p j = v[j] by simp [point, h]]
  exact subset_convexHull ℝ _ ⟨⟨j, h⟩, rfl⟩

/-- The sign that `answer` reports for an orientation value. -/
private noncomputable def signOf (d : ℝ) : Ordering :=
  if d < 0 then .lt else if d = 0 then .eq else .gt

private theorem signOf_eq_lt {d : ℝ} : signOf d = .lt ↔ d < 0 := by
  unfold signOf
  rcases lt_trichotomy d 0 with h | rfl | h
  · simp [h]
  · simp
  · simp [h.not_gt, h.ne']

private theorem signOf_eq_gt {d : ℝ} : signOf d = .gt ↔ 0 < d := by
  unfold signOf
  rcases lt_trichotomy d 0 with h | rfl | h
  · simp [h, h.not_gt]
  · simp
  · simp [h, h.not_gt, h.ne']

private theorem signOf_swap (d : ℝ) : (signOf d).swap = signOf (-d) := by
  unfold signOf
  rcases lt_trichotomy d 0 with h | rfl | h
  · simp [h, h.not_gt, h.ne]
  · simp
  · simp [h, h.not_gt, h.ne']

/-- The orientation sign of a search: the second search reverses all signs. -/
private def searchSign : Bool → ℝ
  | false => 1
  | true => -1

private theorem ite_swap_signOf (flag : Bool) (d : ℝ) :
    (if flag then (signOf d).swap else signOf d) = signOf (searchSign flag * d) := by
  cases flag
  · simp [searchSign]
  · simp [searchSign, signOf_swap]

/-- The test that decides each halving step. Seen from `p`, `e₁` is the orientation of the
closing edge, `e₂` that of the edge leaving a vertex `j`, and `e₃` that of vertex `0` relative to
vertex `j`. -/
private def TurnTest (e₁ e₂ e₃ : ℝ) : Prop :=
  e₁ < 0 ∧ e₂ ≤ 0 ∧ e₃ < 0 ∨ 0 ≤ e₁ ∧ (e₂ ≤ 0 ∨ 0 < e₃)

/-- `TurnTest` on the answers, which the second search reverses first. -/
private def pick (flag : Bool) (signs : List Ordering) : Bool :=
  match signs.map fun o => if flag then o.swap else o with
  | [a, b, c] => decide (a = .lt ∧ b ≠ .gt ∧ c = .lt ∨ a ≠ .lt ∧ (b ≠ .gt ∨ c = .gt))
  | _ => true

private theorem pick_signOf (flag : Bool) (d₁ d₂ d₃ : ℝ) :
    pick flag [signOf d₁, signOf d₂, signOf d₃] = true ↔
      TurnTest (searchSign flag * d₁) (searchSign flag * d₂) (searchSign flag * d₃) := by
  simp only [pick, List.map_cons, List.map_nil, ite_swap_signOf, decide_eq_true_eq, ne_eq,
    signOf_eq_lt, signOf_eq_gt, not_lt, TurnTest]

/-- The three orientation tests at a node whose right half starts at `mid`: the closing edge,
the edge entering `mid`, and vertex `0` relative to vertex `mid - 1`. -/
private def nodeQueries (m mid : Nat) (hmid : mid < m) : List (OrientationQuery m) :=
  [(Fin.last m, ⟨m - 1, by omega⟩, ⟨0, by omega⟩),
    (Fin.last m, ⟨mid - 1, by omega⟩, ⟨mid, by omega⟩),
    (Fin.last m, ⟨mid - 1, by omega⟩, ⟨0, by omega⟩)]

private theorem length_nodeQueries (m mid : Nat) (hmid : mid < m) :
    (nodeQueries m mid hmid).length = 3 :=
  rfl

private def leafAt (m lo hi : Nat) (h : hi = lo + 1) (hlo : lo < m) : Search m lo hi :=
  h ▸ .leaf lo hlo

private theorem run_leafAt {m lo hi : Nat} (oracle : OrientationQuery m → Ordering)
    (h : hi = lo + 1) (hlo : lo < m) : run oracle (leafAt m lo hi h hlo) = (⟨lo, hlo⟩, 0) := by
  subst h
  rfl

/-- The search over `[lo, hi)`: three tests per halving, then the remaining vertex. -/
private def build (m : Nat) (flag : Bool) (lo hi : Nat) (hlo : lo < hi) (hhi : hi ≤ m) :
    Search m lo hi :=
  if h : lo + 1 < hi then
    .branch h (nodeQueries m ((lo + hi) / 2) (by omega)) (pick flag)
      (fun _ => build m flag lo ((lo + hi) / 2) (by omega) (by omega))
      (fun _ => build m flag ((lo + hi) / 2) hi (by omega) hhi)
  else leafAt m lo hi (by omega) (by omega)
termination_by hi - lo
decreasing_by all_goals omega

/-- If every halving step keeps an invariant `P` of intervals on the half it selects, and `P` of
a singleton `[r, r + 1)` gives `Q r`, then a search started where `P` holds returns a vertex
satisfying `Q`. -/
private theorem run_build_spec {m : Nat} (flag : Bool) (oracle : OrientationQuery m → Ordering)
    (P : Nat → Nat → Prop) (Q : Nat → Prop)
    (hstep : ∀ lo hi (hmid : (lo + hi) / 2 < m), lo + 1 < hi → hi ≤ m → P lo hi →
      (pick flag ((nodeQueries m ((lo + hi) / 2) hmid).map oracle) = true →
          P lo ((lo + hi) / 2)) ∧
        (pick flag ((nodeQueries m ((lo + hi) / 2) hmid).map oracle) = false →
          P ((lo + hi) / 2) hi))
    (hleaf : ∀ lo, lo < m → P lo (lo + 1) → Q lo) :
    ∀ n lo hi (hlo : lo < hi) (hhi : hi ≤ m), hi - lo = n → P lo hi →
      Q (run oracle (build m flag lo hi hlo hhi)).1.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo hi hlo hhi hn hP
    rw [build]
    split_ifs with h
    · obtain ⟨hl, hr⟩ := hstep lo hi (by omega) h hhi hP
      simp only [run]
      split
      · rename_i hc
        exact ih _ (by omega) lo _ _ _ rfl (hl hc)
      · rename_i hc
        exact ih _ (by omega) _ hi _ _ rfl (hr (by simpa using hc))
    · obtain rfl : hi = lo + 1 := by omega
      rw [run_leafAt]
      exact hleaf lo (by omega) hP

/-- A search over at most `2 ^ k` vertices asks at most `3 * k` orientation tests. -/
private theorem run_build_count {m : Nat} (flag : Bool) (oracle : OrientationQuery m → Ordering)
    (k : Nat) : ∀ lo hi (hlo : lo < hi) (hhi : hi ≤ m), hi - lo ≤ 2 ^ k →
      (run oracle (build m flag lo hi hlo hhi)).2 ≤ 3 * k := by
  induction k with
  | zero =>
    intro lo hi hlo hhi hk
    rw [build]
    split
    · simp only [pow_zero] at hk
      omega
    · rw [run_leafAt]
  | succ k ih =>
    intro lo hi hlo hhi hk
    rw [pow_succ] at hk
    rw [build]
    split_ifs with h
    · simp only [run]
      rw [length_nodeQueries]
      split
      · have := ih lo ((lo + hi) / 2) (by omega) (by omega) (by omega)
        omega
      · have := ih ((lo + hi) / 2) hi (by omega) hhi (by omega)
        omega
    · rw [run_leafAt]
      omega

/-! ### Correctness of the halving steps -/

/-- Orientation of vertices `a` and `b` seen from `p`, with the search's sign. -/
private noncomputable def orient (v : Array (ℝ × ℝ)) (p : ℝ × ℝ) (t : ℝ) (a b : Nat) : ℝ :=
  t * direction p (point v p a) (point v p b)

/-- `TurnTest` at vertex `j`. If it fails at vertex `r - 1` (or `r = 0`) and holds at vertex `r`,
the polygon lies on the side of the line through `p` and vertex `r` given by the sign `t`
(`bracket_leaf`). -/
private def PastExtreme (v : Array (ℝ × ℝ)) (p : ℝ × ℝ) (t : ℝ) (j : Nat) : Prop :=
  TurnTest (orient v p t (v.size - 1) 0) (orient v p t j ((j + 1) % v.size)) (orient v p t j 0)

/-- The interval `[lo, hi)` brackets a transition of `PastExtreme`. -/
private def Bracket (v : Array (ℝ × ℝ)) (p : ℝ × ℝ) (t : ℝ) (lo hi : Nat) : Prop :=
  (0 < lo → ¬PastExtreme v p t (lo - 1)) ∧ PastExtreme v p t (hi - 1)

private theorem answer_last {v : Array (ℝ × ℝ)} {p : ℝ × ℝ} (a b : Nat) (ha : a < v.size + 1)
    (hb : b < v.size + 1) :
    answer v p (Fin.last v.size, ⟨a, ha⟩, ⟨b, hb⟩) =
      signOf (direction p (point v p a) (point v p b)) := by
  have : queryPoint v p (Fin.last v.size) = p := by simp [queryPoint]
  simp only [answer, this]
  rfl

private theorem pick_nodeQueries {v : Array (ℝ × ℝ)} {p : ℝ × ℝ} (flag : Bool) {mid : Nat}
    (h0 : 0 < mid) (hmid : mid < v.size) :
    pick flag ((nodeQueries v.size mid hmid).map (answer v p)) = true ↔
      PastExtreme v p (searchSign flag) (mid - 1) := by
  have hm : (mid - 1 + 1) % v.size = mid := by
    rw [Nat.sub_add_cancel h0]
    exact Nat.mod_eq_of_lt hmid
  simp only [nodeQueries, List.map_cons, List.map_nil, answer_last, pick_signOf, PastExtreme,
    orient, hm]

private theorem bracket_root {v : Array (ℝ × ℝ)} (hm : 0 < v.size) (p : ℝ × ℝ) (t : ℝ) :
    Bracket v p t 0 v.size := by
  refine ⟨fun h => absurd h (lt_irrefl 0), ?_⟩
  have : (v.size - 1 + 1) % v.size = 0 := by rw [Nat.sub_add_cancel hm, Nat.mod_self]
  simp only [PastExtreme, this, TurnTest]
  rcases lt_or_ge (orient v p t (v.size - 1) 0) 0 with h | h
  · exact Or.inl ⟨h, h.le, h⟩
  · exact Or.inr ⟨h, le_or_gt _ _⟩

private theorem mem_carrier_of_point_cycle {v : Array (ℝ × ℝ)} {p : ℝ × ℝ} {t : ℝ}
    {a b c : Nat} (ha : a < v.size) (hb : b < v.size) (hc : c < v.size)
    (h1 : 0 ≤ t * direction p (point v p a) (point v p b))
    (h2 : 0 ≤ t * direction p (point v p b) (point v p c))
    (h3 : 0 ≤ t * direction p (point v p c) (point v p a))
    (hpos : 0 < t * direction p (point v p a) (point v p b) +
      t * direction p (point v p b) (point v p c) +
      t * direction p (point v p c) (point v p a)) : p ∈ carrier v :=
  mem_of_mul_direction_cycle (convex_convexHull ℝ _) (point_mem ha) (point_mem hb) (point_mem hc)
    h1 h2 h3 hpos

/-- At a singleton bracket the line through `p` and the vertex supports the polygon. -/
private theorem bracket_leaf {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size) {p : ℝ × ℝ}
    (hconv : CyclicConvex v) (hp : p ∉ carrier v) {t : ℝ} {r : Nat} (hr : r < v.size)
    (hb : Bracket v p t r (r + 1)) : ∀ x ∈ carrier v, t * direction p v[r] x ≤ 0 := by
  obtain ⟨hind, s, hs, hside⟩ := hconv
  have loc : ∀ j : Fin v.size, (cyclicNext j).val = r → 0 ≤ orient v p t j r →
      orient v p t r ((r + 1) % v.size) ≤ 0 → ∀ x ∈ carrier v, t * direction p v[r] x ≤ 0 := by
    intro j hj h1 h2
    subst hj
    rw [show ((cyclicNext j).val + 1) % v.size = (cyclicNext (cyclicNext j)).val from rfl] at h2
    simp only [orient, point_fin] at h1 h2
    change ∀ x ∈ carrier v, t * direction p v[cyclicNext j] x ≤ 0
    apply mul_direction_nonpos_of_vertices
    intro k
    exact local_extreme (mul_direction_cyclicNext_pos hm hind hs hside j) (hside j k)
      (hside (cyclicNext j) k) h1 h2
  obtain ⟨hlo, hhi⟩ := hb
  simp only [Nat.add_sub_cancel] at hhi
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have h00 : orient v p t 0 0 = 0 := by simp [orient, direction_self]
    simp only [PastExtreme, TurnTest, h00] at hhi
    rcases hhi with ⟨_, _, h⟩ | ⟨h1, h2 | h2⟩
    · exact absurd h (lt_irrefl 0)
    · refine loc ⟨v.size - 1, by omega⟩ ?_ h1 h2
      change (v.size - 1 + 1) % v.size = 0
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    · exact absurd h2 (lt_irrefl 0)
  · have hr1 : (r - 1 + 1) % v.size = r := by
      rw [Nat.sub_add_cancel hr0]
      exact Nat.mod_eq_of_lt hr
    have hnot := hlo hr0
    simp only [PastExtreme, TurnTest, hr1] at hnot hhi
    refine loc ⟨r - 1, by omega⟩ hr1 ?_ ?_
    · have s1 := mul_direction_swap t p (point v p r) (point v p (r - 1))
      have s2 := mul_direction_swap t p (point v p 0) (point v p r)
      simp only [orient] at hnot hhi ⊢
      refine not_lt.1 fun hα => ?_
      rcases lt_or_ge (t * direction p (point v p (v.size - 1)) (point v p 0)) 0 with he | he
      · have hβ : 0 ≤ t * direction p (point v p (r - 1)) (point v p 0) :=
          not_lt.1 fun h => hnot (Or.inl ⟨he, hα.le, h⟩)
        have hδ : t * direction p (point v p r) (point v p 0) < 0 := by
          rcases hhi with ⟨_, _, h⟩ | ⟨h, _⟩
          · exact h
          · linarith
        exact hp (mem_carrier_of_point_cycle hr (b := r - 1) (c := 0) (by omega) (by omega)
          (by linarith) hβ (by linarith) (by linarith))
      · exact hnot (Or.inr ⟨he, Or.inl hα.le⟩)
    · have s3 := mul_direction_swap t p (point v p 0) (point v p (r - 1))
      simp only [orient] at hnot hhi ⊢
      refine not_lt.1 fun hγ => ?_
      rcases lt_or_ge (t * direction p (point v p (v.size - 1)) (point v p 0)) 0 with he | he
      · rcases hhi with ⟨_, h, _⟩ | ⟨h, _⟩
        · linarith
        · linarith
      · have hα : 0 < t * direction p (point v p (r - 1)) (point v p r) :=
          not_le.1 fun h => hnot (Or.inr ⟨he, Or.inl h⟩)
        have hβ : t * direction p (point v p (r - 1)) (point v p 0) ≤ 0 :=
          not_lt.1 fun h => hnot (Or.inr ⟨he, Or.inr h⟩)
        have hδ : 0 < t * direction p (point v p r) (point v p 0) := by
          rcases hhi with ⟨h, _, _⟩ | ⟨_, h | h⟩
          · linarith
          · linarith
          · exact h
        exact hp (mem_carrier_of_point_cycle (a := r - 1) (by omega) hr (c := 0) (by omega) hα.le
          hδ.le (by linarith) (by linarith))

/-- Each search returns a vertex whose line through `p` supports the polygon, from the side
given by its sign, within `3 * (Nat.log2 v.size + 1)` orientation tests. -/
private theorem search_spec {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size) {p : ℝ × ℝ}
    (hconv : CyclicConvex v) (hp : p ∉ carrier v) (flag : Bool) :
    (∀ x ∈ carrier v, searchSign flag * direction p
        v[(run (answer v p) (build v.size flag 0 v.size (by omega) le_rfl)).1] x ≤ 0) ∧
      (run (answer v p) (build v.size flag 0 v.size (by omega) le_rfl)).2 ≤
        3 * (v.size.log2 + 1) := by
  refine ⟨?_, run_build_count flag (answer v p) _ 0 v.size _ _ ?_⟩
  · have := run_build_spec flag (answer v p) (Bracket v p (searchSign flag))
      (fun r => ∀ hr : r < v.size, ∀ x ∈ carrier v, searchSign flag * direction p v[r] x ≤ 0)
      ?_ ?_ _ 0 v.size (by omega) le_rfl rfl (bracket_root (by omega) p _)
    · exact this (Fin.isLt _)
    · intro lo hi hmid hlt hhi hb
      have key := pick_nodeQueries (p := p) flag (mid := (lo + hi) / 2) (by omega) hmid
      exact ⟨fun hc => ⟨hb.1, key.1 hc⟩,
        fun hc => ⟨fun _ hx => by simp [key.2 hx] at hc, hb.2⟩⟩
    · intro r hr hb _
      exact bracket_leaf hm hconv hp hr hb
  · simpa using (Nat.lt_log2_self (n := v.size)).le

/-- The four geometric conclusions, for any two vertices whose lines through `p` support the
polygon from opposite sides. -/
private theorem tangent_pair {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size) {p : ℝ × ℝ}
    (hconv : CyclicConvex v) (hp : p ∉ carrier v) {f g : Fin v.size}
    (hf : ∀ x ∈ carrier v, direction p v[f] x ≤ 0)
    (hg : ∀ x ∈ carrier v, 0 ≤ direction p v[g] x) :
    Supports v p f ∧ Supports v p g ∧ contactLine v p f ≠ contactLine v p g ∧
      ∀ i : Fin v.size, Supports v p i →
        contactLine v p i = contactLine v p f ∨ contactLine v p i = contactLine v p g := by
  obtain ⟨hind, s, hs, hside⟩ := hconv
  have mem : ∀ i : Fin v.size, v[i] ∈ carrier v := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  have hpv : ∀ i : Fin v.size, p ≠ v[i] := fun i h => hp (h ▸ mem i)
  refine ⟨⟨hpv f, Or.inr hf⟩, ⟨hpv g, Or.inl hg⟩, ?_, ?_⟩
  · intro heq
    have hfg : direction p v[f] v[g] = 0 := by
      have : v[g] ∈ contactLine v p g := direction_self p v[g]
      rw [← heq] at this
      exact this
    have hall : ∀ k : Fin v.size, direction p v[f] v[k] = 0 := by
      intro k
      refine le_antisymm (hf _ (mem k)) (not_lt.1 fun hlt => ?_)
      have e1 := hg _ (mem k)
      have e2 := direction_swap p v[f] v[k]
      exact hp (mem_of_mul_direction_cycle (t := 1) (convex_convexHull ℝ _) (mem k) (mem f) (mem g)
        (by linarith) (by linarith) (by linarith) (by linarith))
    have hpos := mul_direction_cyclicNext_pos hm hind hs hside ⟨0, by omega⟩
    rw [direction_eq_zero_of_line (Ne.symm (hpv f)) (hall _) (hall _) (hall _), mul_zero]
      at hpos
    exact lt_irrefl 0 hpos
  · rintro i ⟨hpi, hmax | hmin⟩
    · right
      apply setOf_direction_eq (Ne.symm hpi) (Ne.symm (hpv g))
      have e1 := hmax _ (mem g)
      have e2 := hg _ (mem i)
      have e3 := direction_swap p v[i] v[g]
      linarith
    · left
      apply setOf_direction_eq (Ne.symm hpi) (Ne.symm (hpv f))
      have e1 := hmin _ (mem f)
      have e2 := hf _ (mem i)
      have e3 := direction_swap p v[i] v[f]
      linarith

/-- **Tangents from an external point take logarithmically many orientation tests.**
For a convex polygon in the plane with `m ≥ 3` genuine vertices in cyclic array order and
an external point, two searches return contact vertices for the two distinct supporting
lines through that point. Every supporting line through a vertex is one of these lines.
The total number of orientation tests is at most `C * (1 + Nat.log2 m)`, for a constant
independent of the polygon and query point. The search families depend only on the array
size; all geometric information enters through signs of `direction` evaluations.

Here a polygon has genuine extreme vertices (`ConvexIndependent`), rather than redundant
collinear boundary samples; either clockwise or counterclockwise order is allowed. The
external point may be collinear with an edge, and the contact vertex need not be unique.
`Search` explicitly refines the vertex interval by midpoint halving.

Sources: T. M. Chan, "Optimal output-sensitive convex hull algorithms in two and three
dimensions", Discrete & Computational Geometry 16 (1996), 361–368, Section 2,
https://doi.org/10.1007/BF02712873 (binary or Fibonacci tangent search); D. M. Mount,
CMSC 754: Computational Geometry, University of Maryland, Spring 2020, Lecture 3,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf
(the two supporting lines through an external point). -/
theorem tangents_logarithmic_orientation_tests :
    ∃ C : Nat, ∃ searches : (m : Nat) → 3 ≤ m → Search m 0 m × Search m 0 m,
      ∀ (v : Array (ℝ × ℝ)) (hm : 3 ≤ v.size) (p : ℝ × ℝ),
        CyclicConvex v → p ∉ carrier v →
        let algorithms := searches v.size hm
        let first := run (answer v p) algorithms.1
        let second := run (answer v p) algorithms.2
        Supports v p first.1 ∧ Supports v p second.1 ∧
          contactLine v p first.1 ≠ contactLine v p second.1 ∧
          (∀ i : Fin v.size, Supports v p i →
            contactLine v p i = contactLine v p first.1 ∨
              contactLine v p i = contactLine v p second.1) ∧
          first.2 + second.2 ≤ C * (1 + v.size.log2) := by
  refine ⟨6, fun m hm => (build m false 0 m (by omega) le_rfl, build m true 0 m (by omega) le_rfl),
    fun v hm p hconv hp => ?_⟩
  dsimp only
  obtain ⟨h1, c1⟩ := search_spec hm hconv hp false
  obtain ⟨h2, c2⟩ := search_spec hm hconv hp true
  simp only [searchSign, one_mul, neg_one_mul, neg_nonpos] at h1 h2
  obtain ⟨s1, s2, s3, s4⟩ := tangent_pair hm hconv hp h1 h2
  exact ⟨s1, s2, s3, s4, by omega⟩

end Cslib.Algorithms.Lean.Geometry.TangentSearch
