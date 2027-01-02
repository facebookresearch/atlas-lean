/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Matching
import MathlibExt.Combinatorics.Enumerative.LindstromGesselViennot
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-!
# The central lozenge of a semiregular hexagon

We put `h = 2n - 1`. A west or south step joins the sites of two matched triangles;
a match at the same site leaves that site unused. The resulting paths go from rank zero
to rank `2h + 1`, where the rank of `(i,j)` is `2h - i - j`. Deleting the marked west
step changes their path matrix by a rank-one matrix. We evaluate the determinant ratio
by two symmetries of polynomials, reflection of coefficients and substitution of `-1-X`.

## Attribution

Source: J. Propp, Twenty open problems in enumeration of matchings (1998), arXiv:math/9801060,
Problem 1. UnsolvedMath record UM-00800330 (`AMR-122-0001`), dataset ulamai/UnsolvedMath v1.8.0, CC
BY 4.0.
-/

namespace MathlibExt.Combinatorics.CentralLozengeOneThirdAMR122Problem0001Wanted

@[expose] public section

/-- **Unit triangles of the triangular lattice.** Let $e_1 = (1, 0)$ and
$e_2 = (1/2, \sqrt{3}/2)$, and write $p(i, j) = i e_1 + j e_2$ for integers $i, j$. A unit
triangle is a triple $(i, j, d)$ of integers $i, j$ and a boolean $d$: for $d$ false it is the
upward triangle $(i, j)$ with vertices $p(i, j)$, $p(i + 1, j)$, $p(i, j + 1)$, and for $d$ true
it is the downward triangle $(i, j)$ with vertices $p(i + 1, j)$, $p(i, j + 1)$, $p(i + 1, j + 1)$.
-/
abbrev LatticeTriangle := ℤ × ℤ × Bool

/-- **Unit triangles of a semiregular hexagon.** Let $e_1 = (1, 0)$, $e_2 = (1/2, \sqrt{3}/2)$ and
$p(i, j) = i e_1 + j e_2$, and call the triangles with vertices $p(i, j), p(i + 1, j), p(i, j + 1)$
and $p(i + 1, j), p(i, j + 1), p(i + 1, j + 1)$ the upward and the downward unit triangle $(i, j)$.
For integers $a, b, c$, the upward unit triangle $(i, j)$ lies in the $a, b, c$ hexagon when
$0 \le j \le b + c - 1$, $-c \le i \le a - 1$ and $0 \le i + j \le a + b - 1$, and the downward
unit triangle $(i, j)$ lies in it when $0 \le j \le b + c - 1$, $-c \le i \le a - 1$ and
$-1 \le i + j \le a + b - 2$.

These are exactly the unit triangles whose three vertices lie in the region of points
$i e_1 + j e_2$ with $0 \le j \le b + c$, $-c \le i \le a$ and $0 \le i + j \le a + b$. For
$a, b, c \ge 0$ this region is the (possibly degenerate) semiregular hexagon with side lengths
$a, b, c, a, b, c$ and vertices $0$, $a e_1$, $a e_1 + b e_2$, $(a - c) e_1 + (b + c) e_2$,
$-c e_1 + (b + c) e_2$ and $-c e_1 + c e_2$. -/
def InHexagon (a b c : ℤ) : LatticeTriangle → Prop
  | (i, j, false) => 0 ≤ j ∧ j ≤ b + c - 1 ∧ -c ≤ i ∧ i ≤ a - 1 ∧ 0 ≤ i + j ∧ i + j ≤ a + b - 1
  | (i, j, true) => 0 ≤ j ∧ j ≤ b + c - 1 ∧ -c ≤ i ∧ i ≤ a - 1 ∧ -1 ≤ i + j ∧ i + j ≤ a + b - 2

/-- **Unit triangles sharing an edge.** The relation between unit triangles $s$ and $t$ that holds
exactly when $s$ is an upward triangle $(i, j)$ and $t$ is one of the downward triangles $(i, j)$,
$(i - 1, j)$ and $(i, j - 1)$. These are the three downward triangles that share an edge with
the upward triangle $(i, j)$; the relation never holds with $s$ downward or $t$ upward. -/
def SharesEdge : LatticeTriangle → LatticeTriangle → Prop
  | (i, j, false), (i', j', true) =>
    (i', j') = (i, j) ∨ (i', j') = (i - 1, j) ∨ (i', j') = (i, j - 1)
  | _, _ => False

/-- **Dual honeycomb graph of a hexagon.** For integers $a, b, c$, the dual graph of the $a, b, c$
hexagon is the simple graph whose vertices are the unit triangles lying in the $a, b, c$ hexagon,
two of them being adjacent when one is an upward unit triangle $(i, j)$ and the other is one of the
downward unit triangles $(i, j)$, $(i - 1, j)$ and $(i, j - 1)$, that is, when they share an edge.

Its perfect matchings are the lozenge tilings of the hexagon (a lozenge is the union of the two
triangles of a matching edge). -/
def hexagonGraph (a b c : ℤ) : SimpleGraph {t : LatticeTriangle // InHexagon a b c t} :=
  SimpleGraph.fromRel fun s t => SharesEdge s.1 t.1

/-- **Propp's central lozenge problem.** Let $e_1 = (1, 0)$ and $e_2 = (1/2, \sqrt{3}/2)$, write
$p(i, j) = i e_1 + j e_2$, and call the triangles with vertices $p(i, j), p(i + 1, j), p(i, j + 1)$
and $p(i + 1, j), p(i, j + 1), p(i + 1, j + 1)$ the upward and the downward unit triangle $(i, j)$.
The statement that for every integer $n \ge 1$, with $a = c = 2n - 1$ and $b = 2n$, in the
semiregular hexagon with side lengths $a, b, c, a, b, c$ and vertices $0$, $a e_1$,
$a e_1 + b e_2$, $(a - c) e_1 + (b + c) e_2$, $-c e_1 + (b + c) e_2$ and $-c e_1 + c e_2$, three
times the number of perfect matchings of the dual honeycomb graph of the hexagon (whose vertices
are the unit triangles inside the hexagon and whose edges join triangles sharing an edge) that
contain the edge joining the upward unit triangle $(0, 2n - 1)$ and the downward unit triangle
$(-1, 2n - 1)$ equals the number of all perfect matchings of that graph.

These two triangles are the innermost ones: the edge they share has the center of the hexagon as
its midpoint. Since perfect matchings of the dual graph are lozenge tilings, the statement says
that the central location is covered by a lozenge in exactly one third of the lozenge tilings. -/
def centralLozengeOneThird : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    3 * Nat.card {M : (hexagonGraph (2 * n - 1) (2 * n) (2 * n - 1)).Subgraph //
        M.IsPerfectMatching ∧ ∀ s t, s.1 = (0, 2 * (n : ℤ) - 1, false) →
          t.1 = (-1, 2 * (n : ℤ) - 1, true) → M.Adj s t} =
      Nat.card {M : (hexagonGraph (2 * n - 1) (2 * n) (2 * n - 1)).Subgraph // M.IsPerfectMatching}

end

open Finset

noncomputable section

/-! ### Paths, with or without the central step -/

private abbrev Site := ℕ × ℤ

private def Block (h : ℕ) (cut : Bool) (k : ℕ) (x : ℤ) : Prop :=
  cut = true ∧ k = h ∧ x = 0

private def Step (h : ℕ) (cut : Bool) (u v : Site) : Prop :=
  v.1 = u.1 + 1 ∧ (v.2 = u.2 ∨ v.2 = u.2 - 1 ∧ ¬Block h cut u.1 u.2)

open scoped Classical in
private def walks (h : ℕ) (cut : Bool) (y : ℤ) : ℕ → ℕ → ℤ → Finset (List Site)
  | 0, k, x => if x = y then {[(k, x)]} else ∅
  | m + 1, k, x =>
    ((walks h cut y m (k + 1) x).image (List.cons (k, x))) ∪
      (if Block h cut k x then ∅ else
        (walks h cut y m (k + 1) (x - 1)).image (List.cons (k, x)))

variable {h k m : ℕ} {cut : Bool} {x y : ℤ} {p : List Site}

private lemma walks_head (hp : p ∈ walks h cut y m k x) : p.head? = some (k, x) := by
  classical
  cases m <;> rw [walks] at hp
  · split at hp <;> simp_all
  · split at hp <;> simp only [mem_union, mem_image, notMem_empty, or_false] at hp
    · obtain ⟨q, _, rfl⟩ := hp
      rfl
    · rcases hp with ⟨q, _, rfl⟩ | ⟨q, _, rfl⟩ <;> rfl

private lemma chain_rank {a b : Site} {q : List Site} (hc : (a :: q).IsChain (Step h cut))
    (he : (a :: q).getLast? = some b) : b.1 = a.1 + q.length := by
  induction q generalizing a with
  | nil => simp at he; simp [he]
  | cons v q ih =>
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at he
    rw [ih hc.2 he, hc.1.1, List.length_cons]
    omega

private lemma mem_walks : p ∈ walks h cut y m k x ↔
    p.head? = some (k, x) ∧ p.getLast? = some (k + m, y) ∧ p.IsChain (Step h cut) := by
  classical
  induction m generalizing k x p with
  | zero =>
    cases p with
    | nil => simp [walks, apply_ite (fun s : Finset (List Site) => [] ∈ s)]
    | cons a q =>
      by_cases ha : a = (k,x)
      · subst a
        cases q with
        | nil => by_cases e : x = y <;> simp [walks, e]
        | cons v q =>
          have bad (hl : ((k,x) :: v :: q).getLast? = some (k,y))
              (hc : ((k,x) :: v :: q).IsChain (Step h cut)) : False := by
            have := chain_rank hc hl
            simp at this
          rw [walks]
          split <;> simp only [mem_singleton, List.cons.injEq, List.cons_ne_nil,
            notMem_empty, List.head?_cons, Nat.add_zero, true_and,
            and_false, false_iff, not_and] <;> exact bad
      · rw [walks]; split <;> simp [ha]
  | succ m ih =>
    rw [walks]
    have e : k + (m + 1) = k + 1 + m := by omega
    cases p with
    | nil => split <;> simp
    | cons a q =>
      by_cases ha : a = (k,x)
      · subst a
        cases q with
        | nil => split <;> simp [ih]
        | cons v q =>
          obtain ⟨l,z⟩ := v
          split <;> simp [List.isChain_cons_cons, Step, *] <;> tauto
      · split <;> simp [ha, Ne.symm ha]

private lemma walks_card_succ (h : ℕ) (cut : Bool) (y : ℤ) (m k : ℕ) (x : ℤ) :
    #(walks h cut y (m + 1) k x) = #(walks h cut y m (k + 1) x) +
      (if cut = true ∧ k = h ∧ x = 0 then 0 else #(walks h cut y m (k + 1) (x - 1))) := by
  classical
  have inj : Function.Injective (List.cons ((k,x) : Site)) := fun _ _ e => (List.cons.inj e).2
  rw [walks]
  by_cases b : Block h cut k x
  · rw [ite_eq_left b, ite_eq_left (show cut = true ∧ k = h ∧ x = 0 from b), union_empty,
      card_image_of_injective _ inj, add_zero]
  rw [ite_eq_right b, ite_eq_right (show ¬(cut = true ∧ k = h ∧ x = 0) from b),
    card_union_of_disjoint, card_image_of_injective _ inj, card_image_of_injective _ inj]
  rw [disjoint_left]
  intro q hq hq'
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
  obtain ⟨p', hp', ep⟩ := mem_image.mp hq'
  have eq := inj ep
  subst p'
  have := (walks_head hp).symm.trans (walks_head hp')
  simp at this
  omega

/-- Extend the lower index by zero on the negative integers. -/
private def bin (m : ℕ) (x : ℤ) : ℚ := if 0 ≤ x then m.choose x.toNat else 0

private lemma bin_zero (x : ℤ) : bin 0 x = if x = 0 then 1 else 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [bin, hx.not_ge, hx.ne]
  · simp [bin]
  · simp [bin, hx.le, hx.ne', Nat.choose_eq_zero_of_lt (show 0 < x.toNat by omega)]

private lemma bin_succ (m : ℕ) (x : ℤ) : bin (m + 1) x = bin m x + bin m (x - 1) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [bin, hx.not_ge, show ¬1 ≤ x by omega]
  · simp [bin]
  · rw [bin, bin, bin, ite_eq_left hx.le, ite_eq_left hx.le, ite_eq_left (by omega),
      show x.toNat = (x - 1).toNat + 1 by omega, Nat.choose_succ_succ', Nat.cast_add, add_comm]

/-- Pascal recursion counts all walks. Before the cut the subtracted term counts a
prefix ending at the marked step and a suffix starting immediately after it. -/
private lemma walks_card (hm : k + m = 2 * h + 1) (cut : Bool) (x y : ℤ) :
    (#(walks h cut y m k x) : ℚ) = bin m (x - y) -
      if cut = true ∧ k ≤ h then bin (h - k) x * bin h (-1 - y) else 0 := by
  induction m generalizing k x with
  | zero =>
    have hk : ¬k ≤ h := by omega
    by_cases e : x = y <;> simp [walks, bin_zero, hk, sub_eq_zero, e]
  | succ m ih =>
    have hk : k + 1 + m = 2 * h + 1 := by omega
    rw [walks_card_succ, Nat.cast_add, bin_succ, sub_right_comm x y 1]
    by_cases b : cut = true ∧ k = h ∧ x = 0
    · obtain ⟨rfl, rfl, rfl⟩ := b
      have e : m = k := by omega
      subst m
      simp [ih hk, bin_zero]
    rw [ite_eq_right b, ih hk, ih hk]
    rcases lt_trichotomy k h with lt | rfl | gt
    · rw [show h - k = h - (k + 1) + 1 by omega, bin_succ _ x]
      cases cut <;> simp [lt.le, show k + 1 ≤ h by omega]
      ring
    · cases cut <;> simp_all [bin_zero]
    · simp [gt.not_ge, show ¬ k + 1 ≤ h by omega]

private def paths (cut : Bool) (i j : Fin h) :=
  walks h cut (j.val - (h : ℤ)) (2 * h + 1) 0 i.val

private def pos (p : List Site) (k : ℕ) : ℤ := (p[k]?.getD (0,0)).2

private def thread (h : ℕ) (f : ℕ → ℤ) : List Site :=
  List.ofFn fun i : Fin (2 * h + 2) => (i.val, f i.val)

private lemma pos_thread (f : ℕ → ℤ) (hk : k ≤ 2 * h + 1) : pos (thread h f) k = f k := by
  have hl : k < (thread h f).length := by simp [thread]; omega
  rw [pos, List.getElem?_eq_getElem hl]
  simp only [thread, List.getElem_ofFn, Option.getD_some]

private lemma mem_thread {f : ℕ → ℤ} {u : Site} :
    u ∈ thread h f ↔ u.1 ≤ 2 * h + 1 ∧ u.2 = f u.1 := by
  obtain ⟨k,x⟩ := u
  simp only [thread, List.mem_ofFn, Prod.mk.injEq]
  constructor
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨by omega, rfl⟩
  · rintro ⟨hk, rfl⟩
    exact ⟨⟨k, by omega⟩, rfl, rfl⟩

private structure Route (cut : Bool) (i j : Fin h) (f : ℕ → ℤ) : Prop where
  start : f 0 = i.val
  finish : f (2 * h + 1) = (j.val : ℤ) - h
  step : ∀ k ≤ 2 * h, Step h cut (k, f k) (k + 1, f (k + 1))

variable {i j : Fin h} {f g : ℕ → ℤ}

private lemma thread_mem (hf : Route cut i j f) : thread h f ∈ paths cut i j := by
  rw [paths, mem_walks, Nat.zero_add, List.head?_eq_getElem?, List.getLast?_eq_getElem?,
    List.isChain_iff_getElem]
  have hl : (thread h f).length = 2 * h + 2 := List.length_ofFn
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem (by omega)]
    simp only [thread, List.getElem_ofFn]
    exact congrArg (fun x : ℤ => some (0, x)) hf.start
  · rw [hl, show 2 * h + 2 - 1 = 2 * h + 1 by omega, List.getElem?_eq_getElem (by omega)]
    simp only [thread, List.getElem_ofFn]
    exact congrArg (fun x : ℤ => some (2 * h + 1, x)) hf.finish
  · intro k hk
    simpa only [thread, List.getElem_ofFn] using hf.step k (by omega)

private lemma route_of_mem (hp : p ∈ paths cut i j) :
    Route cut i j (pos p) ∧ p = thread h (pos p) := by
  obtain ⟨hs, he, hc⟩ := mem_walks.mp hp
  rw [Nat.zero_add] at he
  have hl : p.length = 2 * h + 2 := by
    cases p with
    | nil => simp at hs
    | cons a q =>
      simp only [List.head?_cons, Option.some.injEq] at hs
      subst a
      have := chain_rank hc he
      simp at this
      simp [this]
  rw [List.head?_eq_getElem?] at hs
  rw [List.getLast?_eq_getElem?, hl, show 2 * h + 2 - 1 = 2 * h + 1 by omega] at he
  rw [List.isChain_iff_getElem] at hc
  have hv (k : ℕ) (hk : k < p.length) : p[k] = (k, pos p k) := by
    refine Prod.ext ?_ (by simp [pos, List.getElem?_eq_getElem hk])
    change p[k].1 = k
    induction k with
    | zero => rw [(List.getElem?_eq_some_iff.mp hs).choose_spec]
    | succ k ih => rw [(hc k hk).1, ih (by omega)]
  refine ⟨⟨by simp [pos, hs], by simp [pos, he], ?_⟩, ?_⟩
  · intro k hk
    rw [← hv k (by omega), ← hv (k + 1) (by omega)]
    exact hc k (by omega)
  · apply List.ext_getElem (by simp [thread, hl])
    intro k hk _
    simpa only [thread, List.getElem_ofFn] using hv k hk

private lemma stays_left {r s : Fin h} (hf : Route cut i r f) (hg : Route cut j s g)
    (hij : i < j) (hne : ∀ k ≤ 2 * h + 1, f k ≠ g k) (k : ℕ) (hk : k ≤ 2 * h + 1) :
    f k < g k := by
  induction k with
  | zero => rw [hf.start, hg.start]; exact_mod_cast hij
  | succ k ih =>
    have := ih (by omega)
    have := hne (k + 1) hk
    have := (hf.step k (by omega)).2
    have := (hg.step k (by omega)).2
    simp only at *
    omega

private def systems (h : ℕ) (cut : Bool) : Finset (Fin h → List Site) := by
  classical
  exact (Fintype.piFinset fun i : Fin h => paths cut i i).filter fun F =>
    ∀ i j : Fin h, i ≠ j → Disjoint (F i).toFinset (F j).toFinset

private structure Family (cut : Bool) (F : Fin h → ℕ → ℤ) : Prop where
  route : ∀ i, Route cut i i (F i)
  inj : ∀ k ≤ 2 * h + 1, Function.Injective (fun i => F i k)

private lemma family_of_mem {F : Fin h → List Site} (hF : F ∈ systems h cut) :
    Family cut (fun i => pos (F i)) := by
  classical
  obtain ⟨hp, hd⟩ := mem_filter.mp hF
  have H i := route_of_mem (Fintype.mem_piFinset.mp hp i)
  refine ⟨fun i => (H i).1, ?_⟩
  intro k hk i j he
  by_contra hij
  refine (disjoint_left.mp (hd i j hij)) (a := (k, pos (F i) k)) ?_ ?_
  · rw [List.mem_toFinset]
    rw [(H i).2]
    exact mem_thread.mpr ⟨hk, pos_thread _ hk⟩
  · rw [List.mem_toFinset, (H j).2]
    exact mem_thread.mpr ⟨hk, he⟩

private lemma family_mem {F : Fin h → ℕ → ℤ} (hF : Family cut F) :
    (fun i => thread h (F i)) ∈ systems h cut := by
  classical
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => thread_mem (hF.route i), ?_⟩
  intro i j hij
  rw [disjoint_left]
  intro u hu hv
  obtain ⟨hk, hi⟩ := mem_thread.mp (List.mem_toFinset.mp hu)
  exact hij (hF.inj u.1 hk (hi.symm.trans (mem_thread.mp (List.mem_toFinset.mp hv)).2))

private def network (h : ℕ) : Matrix (Fin h) (Fin h) ℚ :=
  Matrix.of fun i j => (2 * h + 1).choose (h + i.val - j.val)

private def prefixCount (i : Fin h) : ℚ := h.choose i.val
private def suffixCount (j : Fin h) : ℚ := h.choose (h - 1 - j.val)

private def pathMatrix (h : ℕ) (cut : Bool) : Matrix (Fin h) (Fin h) ℚ :=
  Matrix.of fun i j => network h i j - if cut then prefixCount i * suffixCount j else 0

private lemma det_count (h : ℕ) (cut : Bool) :
    (#(systems h cut) : ℚ) = (pathMatrix h cut).det := by
  classical
  apply MetaMathlibExt.lindstrom_gessel_viennot h (Step h cut)
    (fun i => (0, i.val)) (fun j => (2 * h + 1, (j.val : ℤ) - h)) Prod.fst
    (fun u v e => by rw [e.1]; omega) (paths cut)
  · intro i j p
    simp only [paths, mem_walks, Nat.zero_add]
  · intro i j
    rw [pathMatrix, Matrix.of_apply, paths, walks_card (by omega)]
    have he : (i.val : ℤ) - (j.val - (h : ℤ)) = ↑(h + i.val - j.val : ℕ) := by omega
    have he' : -1 - (j.val - (h : ℤ)) = ↑(h - 1 - j.val : ℕ) := by omega
    simp [he, he', bin, network, prefixCount, suffixCount]
  · intro i j r s hij hsr p hp q hq
    obtain ⟨hf, ep⟩ := route_of_mem hp
    obtain ⟨hg, eq⟩ := route_of_mem hq
    by_contra hn
    have hne (k : ℕ) (hk : k ≤ 2 * h + 1) : pos p k ≠ pos q k := by
      intro e
      apply hn
      refine ⟨(k,pos p k), ?_, ?_⟩
      · rw [ep]
        exact mem_thread.mpr ⟨hk, pos_thread _ hk⟩
      · rw [eq]; exact mem_thread.mpr ⟨hk, e⟩
    have := stays_left hf hg hij hne _ le_rfl
    rw [hf.finish, hg.finish] at this
    omega
  · intro F
    simp only [systems, mem_filter, Fintype.mem_piFinset]

/-! ### The matching in rank coordinates

`Up` and `Down` describe the two kinds of triangles above a site. A site in rank zero
has only its upward triangle, and one in the last rank has only its downward triangle.
At all other sites either both are present or neither is.
-/

private def Box (h : ℕ) (u : Site) : Prop :=
  -(h : ℤ) ≤ u.2 ∧ u.2 < h ∧ 0 ≤ (u.1 : ℤ) + u.2 ∧ (u.1 : ℤ) + u.2 ≤ 2 * h

private def Up (h : ℕ) (u : Site) : Prop := Box h u ∧ u.1 ≤ 2 * h
private def Down (h : ℕ) (u : Site) : Prop := Box h u ∧ 0 < u.1 ∧ u.1 ≤ 2 * h + 1

private structure Perfect (h : ℕ) (cut : Bool) (R : Site → Site → Prop) : Prop where
  edge : ∀ {u v}, R u v → Up h u ∧ Down h v ∧ (u = v ∨ Step h cut u v)
  out : ∀ u, Up h u → ∃! v, R u v
  inc : ∀ v, Down h v → ∃! u, R u v

private lemma Route.box (hf : Route cut i j f) (k : ℕ) (hk : k ≤ 2 * h + 1) :
    Box h (k, f k) := by
  have mono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 * h + 1) :
      f b ≤ f a ∧ (a : ℤ) + f a ≤ (b : ℤ) + f b := by
    induction b, hab using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ t _ ih =>
      have := ih (by omega)
      have := (hf.step t (by omega)).2
      simp only at this
      omega
  have := mono 0 k (by omega) hk
  have := mono k _ hk le_rfl
  have := hf.start
  have := hf.finish
  simp only [Box]
  omega

private def Occupied (F : Fin h → ℕ → ℤ) (u : Site) : Prop := ∃ i, F i u.1 = u.2

private def bonds (F : Fin h → ℕ → ℤ) (u v : Site) : Prop :=
  (Up h u ∧ u = v ∧ ¬Occupied F u) ∨
    (u.1 ≤ 2 * h ∧ v.1 = u.1 + 1 ∧ ∃ i, F i u.1 = u.2 ∧ F i v.1 = v.2)

variable {F : Fin h → ℕ → ℤ} {R : Site → Site → Prop} {u v w : Site}

private lemma Family.first (hF : Family cut F) (hu : Up h u) (hu' : u.1 = 0) :
    Occupied F u := by
  have := hu.1
  unfold Box at this
  refine ⟨⟨u.2.toNat, by omega⟩, ?_⟩
  rw [hu', (hF.route _).start]
  dsimp
  omega

private lemma Family.last (hF : Family cut F) (hv : Down h v) (hv' : v.1 = 2 * h + 1) :
    Occupied F v := by
  have := hv.1
  unfold Box at this
  refine ⟨⟨(v.2 + h).toNat, by omega⟩, ?_⟩
  rw [hv', (hF.route _).finish]
  dsimp
  omega

private lemma Family.edge (hF : Family cut F) (e : bonds F u v) :
    Up h u ∧ Down h v ∧ (u = v ∨ Step h cut u v) := by
  rcases e with ⟨hu, rfl, hn⟩ | ⟨hk, hl, i, hu, hv⟩
  · have := hu.2
    have : u.1 ≠ 0 := fun he => hn (hF.first hu he)
    exact ⟨hu, ⟨hu.1, by omega, by omega⟩, Or.inl rfl⟩
  · have ha := (hF.route i).box u.1 (by omega)
    have hb := (hF.route i).box v.1 (by omega)
    rw [hu, Prod.mk.eta] at ha
    rw [hv, Prod.mk.eta] at hb
    refine ⟨⟨ha, hk⟩, ⟨hb, by omega, by omega⟩, Or.inr ?_⟩
    have hs := (hF.route i).step u.1 hk
    rw [← hl, hu, hv, Prod.mk.eta, Prod.mk.eta] at hs
    exact hs

private lemma jump (F : Fin h → ℕ → ℤ) (i : Fin h) (hk : k ≤ 2 * h) :
    bonds F (k, F i k) (k + 1, F i (k + 1)) := Or.inr ⟨hk, rfl, i, rfl, rfl⟩

private lemma Family.perfect (hF : Family cut F) : Perfect h cut (bonds F) := by
  refine ⟨fun e => hF.edge e, ?_, ?_⟩
  · intro u hu
    have hk := hu.2
    by_cases ho : Occupied F u
    · obtain ⟨i, hi⟩ := ho
      refine ⟨(u.1 + 1, F i (u.1 + 1)), Or.inr ⟨hk, rfl, i, hi, rfl⟩, ?_⟩
      rintro v (⟨_, _, hn⟩ | ⟨_, hv, j, hj, hj'⟩)
      · exact (hn ⟨i, hi⟩).elim
      · have := hF.inj u.1 (by omega) (hj.trans hi.symm)
        subst j
        exact Prod.ext hv (by rw [← hj', hv])
    · refine ⟨u, Or.inl ⟨hu, rfl, ho⟩, ?_⟩
      rintro v (⟨_, he, _⟩ | ⟨_, _, i, hi, _⟩)
      · exact he.symm
      · exact (ho ⟨i, hi⟩).elim
  · intro v hv
    obtain ⟨hb, hp, hk⟩ := hv
    by_cases ho : Occupied F v
    · obtain ⟨i, hi⟩ := ho
      refine ⟨(v.1 - 1, F i (v.1 - 1)), Or.inr ⟨by dsimp; omega, by dsimp; omega, i, rfl, hi⟩, ?_⟩
      rintro u (⟨_, rfl, hn⟩ | ⟨_, hu, j, hj, hj'⟩)
      · exact (hn ⟨i, hi⟩).elim
      · have := hF.inj v.1 hk (hj'.trans hi.symm)
        subst j
        have he : u.1 = v.1 - 1 := by omega
        exact Prod.ext he (by rw [← hj, he])
    · have : v.1 ≠ 2 * h + 1 := fun e => ho (hF.last ⟨hb, hp, hk⟩ e)
      refine ⟨v, Or.inl ⟨⟨hb, by omega⟩, rfl, ho⟩, ?_⟩
      rintro u (⟨_, he, _⟩ | ⟨_, _, i, _, hi⟩)
      · exact he
      · exact (ho ⟨i, hi⟩).elim

private lemma Perfect.right (hR : Perfect h cut R) (e : R u v) (e' : R u w) : v = w :=
  (hR.out _ (hR.edge e).1).unique e e'

private lemma Perfect.left (hR : Perfect h cut R) (e : R u v) (e' : R w v) : u = w :=
  (hR.inc _ (hR.edge e).2.1).unique e e'

/-- A matching forces the next step from every occupied site. The previous step
excludes a same-site bond, and rank zero has no downward triangle. -/
private lemma Perfect.routes (hR : Perfect h cut R) :
    ∃ F : Fin h → ℕ → ℤ, Family cut F ∧
      ∀ i k, k ≤ 2 * h → R (k, F i k) (k + 1, F i (k + 1)) := by
  classical
  let next (u : Site) := if hu : Up h u then (hR.out u hu).choose else u
  have hn (u : Site) (hu : Up h u) : R u (next u) := by
    simp only [next, dite_eq_left hu]
    exact (hR.out u hu).choose_spec.1
  let a (i : Fin h) (k : ℕ) := next^[k] (0, (i.val : ℤ))
  have recA (i : Fin h) (k : ℕ) : a i (k + 1) = next (a i k) :=
    Function.iterate_succ_apply' _ _ _
  have inv (i : Fin h) (k : ℕ) (hk : k ≤ 2 * h + 1) :
      (a i k).1 = k ∧ Box h (a i k) ∧ ¬R (a i k) (a i k) := by
    induction k with
    | zero =>
      change (0 : ℕ) = 0 ∧ Box h (0, i.val) ∧ ¬R (0, i.val) (0, i.val)
      refine ⟨rfl, by simp only [Box]; omega, fun e => ?_⟩
      exact (lt_irrefl 0) (hR.edge e).2.1.2.1
    | succ k ih =>
      obtain ⟨ha, hb, hd⟩ := ih (by omega)
      have e : R (a i k) (a i (k + 1)) := by rw [recA]; exact hn _ ⟨hb, by omega⟩
      obtain ⟨_, hv, hs⟩ := hR.edge e
      have ne : a i k ≠ a i (k + 1) := fun eq => hd (eq.symm ▸ e)
      exact ⟨(hs.resolve_left ne).1.trans (by rw [ha]), hv.1, fun ee => ne (hR.left e ee)⟩
  let F (i : Fin h) (k : ℕ) := (a i k).2
  have eq (i : Fin h) (k : ℕ) (hk : k ≤ 2 * h + 1) : (k, F i k) = a i k :=
    Prod.ext (inv i k hk).1.symm rfl
  have he (i : Fin h) (k : ℕ) (hk : k ≤ 2 * h) : R (k, F i k) (k + 1, F i (k + 1)) := by
    rw [eq i _ (by omega), eq i _ (by omega), recA]
    obtain ⟨ha, hb, _⟩ := inv i k (by omega)
    exact hn _ ⟨hb, by omega⟩
  have inj (k : ℕ) (hk : k ≤ 2 * h + 1) : Function.Injective (fun i => F i k) := by
    induction k with
    | zero =>
      intro i j e
      change (i.val : ℤ) = j.val at e
      omega
    | succ k ih =>
      intro i j e
      change F i (k + 1) = F j (k + 1) at e
      have ei := he i k (by omega)
      rw [e] at ei
      have et := hR.left ei (he j k (by omega))
      exact ih (by omega) ((Prod.mk.inj et).2)
  have ends (i : Fin h) : ∃ j : Fin h, Route cut i j (F i) := by
    have hb := (inv i (2 * h + 1) le_rfl).2.1
    rw [← eq i _ le_rfl] at hb
    simp only [Box] at hb
    refine ⟨⟨(F i (2 * h + 1) + h).toNat, by omega⟩, rfl, by dsimp only; omega, ?_⟩
    intro k hk
    exact (hR.edge (he i k hk)).2.2.resolve_left (by simp)
  choose σ hσ using ends
  have hs : StrictMono σ := by
    intro i j hij
    have := stays_left (hσ i) (hσ j) hij (fun k hk e => hij.ne (inj k hk e)) _ le_rfl
    rw [(hσ i).finish, (hσ j).finish] at this
    omega
  rw [hs.eq_id] at hσ
  exact ⟨F, ⟨hσ, inj⟩, he⟩

/-- No additional step can occur off these paths: tracing its tail backwards
would eventually give an unaccounted source. -/
private lemma Perfect.eq_bonds (hR : Perfect h cut R) (hF : Family cut F)
    (he : ∀ i k, k ≤ 2 * h → R (k, F i k) (k + 1, F i (k + 1))) : R = bonds F := by
  have diag (u : Site) (hu : Up h u) (hn : ¬Occupied F u) : R u u := by
    obtain ⟨k,x⟩ := u
    induction k generalizing x with
    | zero => exact (hn (hF.first hu rfl)).elim
    | succ k ih =>
      obtain ⟨v, ev, _⟩ := hR.inc (k + 1, x) ⟨hu.1, by simp, Nat.le_succ_of_le hu.2⟩
      obtain ⟨hv, _, rfl | hs⟩ := hR.edge ev
      · exact ev
      obtain ⟨l,y⟩ := v
      have hl : k = l := Nat.succ.inj hs.1
      subst l
      by_cases ho : Occupied F (k,y)
      · obtain ⟨i, hi⟩ := ho
        have ei := he i k hv.2
        change F i k = y at hi
        rw [hi] at ei
        exact (hn ⟨i, congrArg Prod.snd (hR.right ei ev)⟩).elim
      · have := hR.right ev (ih y hv ho)
        simp at this
  have sub (u v : Site) (e : bonds F u v) : R u v := by
    rcases e with ⟨hu, rfl, hn⟩ | ⟨hk, hl, i, hu, hv⟩
    · exact diag _ hu hn
    · have := he i u.1 hk
      rw [← hl, hu, hv, Prod.mk.eta, Prod.mk.eta] at this
      exact this
  funext u v
  apply propext
  refine ⟨fun e => ?_, sub u v⟩
  obtain ⟨w, ew, _⟩ := hF.perfect.out u (hR.edge e).1
  rwa [hR.right e (sub u w ew)]

private def toBonds (p : ↥(systems h cut)) : {R // Perfect h cut R} :=
  ⟨bonds (fun i => pos (p.val i)), (family_of_mem p.property).perfect⟩

private lemma bonds_bijective (h : ℕ) (cut : Bool) :
    Function.Bijective (toBonds (h := h) (cut := cut)) := by
  classical
  constructor
  · intro p q epq
    have hp := family_of_mem p.property
    have hq := family_of_mem q.property
    have eq (i : Fin h) (k : ℕ) (hk : k ≤ 2 * h + 1) : pos (p.val i) k = pos (q.val i) k := by
      induction k with
      | zero => exact (hp.route i).start.trans (hq.route i).start.symm
      | succ k ih =>
        have e : (toBonds p).val (k, pos (p.val i) k) (k + 1, pos (p.val i) (k + 1)) :=
          jump (k := k) (fun j => pos (p.val j)) i (by omega)
        rw [epq, ih (by omega)] at e
        have et := (toBonds q).property.right e
          (jump (k := k) (fun j => pos (q.val j)) i (by omega))
        exact (Prod.mk.inj et).2
    apply Subtype.ext
    funext i
    have H (p : ↥(systems h cut)) : p.val i = thread h (pos (p.val i)) :=
      (route_of_mem (Fintype.mem_piFinset.mp (mem_filter.mp p.property).1 i)).2
    rw [H p, H q, thread, thread]
    congr 1
    funext k
    rw [eq i k.val (by omega)]
  · rintro ⟨R,hR⟩
    obtain ⟨F, hF, he⟩ := hR.routes
    refine ⟨⟨_, family_mem hF⟩, Subtype.ext ?_⟩
    symm
    apply hR.eq_bonds (family_of_mem (family_mem hF))
    intro i k hk
    rw [pos_thread _ (by omega), pos_thread _ (by omega)]
    exact he i k hk

/-! ### Transfer to the dual honeycomb graph -/

private abbrev graph (h : ℕ) := hexagonGraph h ((h : ℤ) + 1) h
private abbrev Vertex (h : ℕ) := {t // InHexagon h ((h : ℤ) + 1) h t}

private def tri (h : ℕ) (u : Site) (d : Bool) : LatticeTriangle :=
  (u.2, 2 * (h : ℤ) - u.1 - u.2, d)

private lemma tri_inj {d : Bool} (e : tri h u d = tri h v d) : u = v := by
  simp only [tri, Prod.mk.injEq] at e
  exact Prod.ext (by omega) e.1

private lemma up_iff : InHexagon h ((h : ℤ) + 1) h (tri h u false) ↔ Up h u := by
  simp only [tri, InHexagon, Up, Box]
  omega

private lemma down_iff : InHexagon h ((h : ℤ) + 1) h (tri h v true) ↔ Down h v := by
  simp only [tri, InHexagon, Down, Box]
  omega

private lemma vertex_cases (s : Vertex h) :
    (∃ u, Up h u ∧ s.val = tri h u false) ∨ (∃ v, Down h v ∧ s.val = tri h v true) := by
  obtain ⟨⟨x,y,d⟩, hs⟩ := s
  cases d
  · left
    refine ⟨((2 * (h : ℤ) - x - y).toNat,x), ?_⟩
    have hb : InHexagon h ((h : ℤ) + 1) h (x,y,false) := hs
    simp only [InHexagon] at hb
    simp only [Up, Box, tri, Prod.mk.injEq, true_and, and_true]
    omega
  · right
    refine ⟨((2 * (h : ℤ) - x - y).toNat,x), ?_⟩
    have hb : InHexagon h ((h : ℤ) + 1) h (x,y,true) := hs
    simp only [InHexagon] at hb
    simp only [Down, Box, tri, Prod.mk.injEq, true_and, and_true]
    omega

private lemma share_iff : SharesEdge (tri h u false) (tri h v true) ↔ u = v ∨ Step h false u v := by
  simp only [tri, SharesEdge, Step, Block, Bool.false_eq_true, false_and,
    not_false_eq_true, and_true, Prod.ext_iff]
  omega

private def Marked (M : (graph h).Subgraph) : Prop :=
  ∀ s t, s.val = (0, (h : ℤ), false) → t.val = (-1, (h : ℤ), true) → M.Adj s t

private def Allowed (cut : Bool) (M : (graph h).Subgraph) : Prop :=
  M.IsPerfectMatching ∧ (cut = true → ¬Marked M)

private def link (M : (graph h).Subgraph) (u v : Site) : Prop :=
  ∃ s t, s.val = tri h u false ∧ t.val = tri h v true ∧ M.Adj s t

variable {M : (graph h).Subgraph} {s t : Vertex h}

private lemma link_iff (hs : s.val = tri h u false) (ht : t.val = tri h v true) :
    link M u v ↔ M.Adj s t := by
  refine ⟨?_, fun e => ⟨s,t,hs,ht,e⟩⟩
  rintro ⟨s',t',hs',ht',e⟩
  rwa [← (Subtype.ext (hs'.trans hs.symm) : s' = s),
    ← (Subtype.ext (ht'.trans ht.symm) : t' = t)]

private lemma up_adj (e : M.Adj s t) (hs : s.val = tri h u false) :
    ∃ v, t.val = tri h v true := by
  rcases vertex_cases t with ⟨a, _, ha⟩ | ⟨b, _, hb⟩
  · have := M.adj_sub e
    simp [graph, hexagonGraph, SimpleGraph.fromRel_adj, hs, ha, tri, SharesEdge] at this
  · exact ⟨b, hb⟩

private lemma down_adj (e : M.Adj s t) (hs : s.val = tri h v true) :
    ∃ u, t.val = tri h u false := by
  rcases vertex_cases t with ⟨a, _, ha⟩ | ⟨b, _, hb⟩
  · exact ⟨a, ha⟩
  · have := M.adj_sub e
    simp [graph, hexagonGraph, SimpleGraph.fromRel_adj, hs, hb, tri, SharesEdge] at this

private lemma marked_iff (hh : 0 < h) : Marked M ↔ link M (h,0) (h + 1,-1) := by
  have e₁ : tri h (h,0) false = (0, (h : ℤ), false) := by simp [tri]; omega
  have e₂ : tri h (h + 1,-1) true = (-1, (h : ℤ), true) := by simp [tri]; omega
  constructor
  · intro hm
    let a : Vertex h := ⟨_, up_iff.mpr (show Up h (h,0) by simp only [Up, Box]; omega)⟩
    let b : Vertex h := ⟨_, down_iff.mpr (show Down h (h + 1,-1) by simp only [Down, Box]; omega)⟩
    exact ⟨a,b,rfl,rfl,hm a b e₁ e₂⟩
  · intro he a b ha hb
    exact (link_iff (ha.trans e₁.symm) (hb.trans e₂.symm)).mp he

private lemma perfect_link (hh : 0 < h) (hm : Allowed cut M) : Perfect h cut (link M) := by
  have hp := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hm.1
  constructor
  · intro u v e
    obtain ⟨s,t,hs,ht,he⟩ := e
    have hu := up_iff.mp (hs ▸ s.property : InHexagon h ((h : ℤ) + 1) h (tri h u false))
    have hv := down_iff.mp (ht ▸ t.property : InHexagon h ((h : ℤ) + 1) h (tri h v true))
    refine ⟨hu, hv, ?_⟩
    have ha := (SimpleGraph.fromRel_adj _ _ _).mp (M.adj_sub he) |>.2
    change SharesEdge s.val t.val ∨ SharesEdge t.val s.val at ha
    rw [hs, ht, share_iff] at ha
    rcases ha with (eq | ⟨hk, hx | ⟨hx, _⟩⟩) | bad
    · exact Or.inl eq
    · exact Or.inr ⟨hk, Or.inl hx⟩
    · refine Or.inr ⟨hk, Or.inr ⟨hx, ?_⟩⟩
      rintro ⟨hc, hu', hx'⟩
      apply hm.2 hc
      rw [marked_iff hh, ← (show u = (h,0) from Prod.ext hu' hx'),
        ← (show v = (h + 1,-1) from Prod.ext (by dsimp; omega) (by dsimp; omega))]
      exact ⟨s,t,hs,ht,he⟩
    · exact False.elim bad
  · intro u hu
    let a : Vertex h := ⟨_, up_iff.mpr hu⟩
    obtain ⟨b,e,_⟩ := hp a
    obtain ⟨v,hv⟩ := up_adj e (u := u) rfl
    refine ⟨v, ⟨a,b,rfl,hv,e⟩, ?_⟩
    rintro w ⟨s,t,hs,ht,et⟩
    have ea : s = a := Subtype.ext hs
    subst s
    have eb := hm.1.1.eq_of_adj_left et e
    exact tri_inj (ht.symm.trans ((congrArg Subtype.val eb).trans hv))
  · intro v hv
    let b : Vertex h := ⟨_, down_iff.mpr hv⟩
    obtain ⟨a,e,_⟩ := hp b
    obtain ⟨u,hu⟩ := down_adj e (v := v) rfl
    refine ⟨u, ⟨a,b,hu,rfl,e.symm⟩, ?_⟩
    rintro w ⟨s,t,hs,ht,et⟩
    have eb : t = b := Subtype.ext ht
    subst t
    have ea := hm.1.1.eq_of_adj_left et.symm e
    exact tri_inj (hs.symm.trans ((congrArg Subtype.val ea).trans hu))

private def Oriented (R : Site → Site → Prop) (s t : Vertex h) : Prop :=
  ∃ u v, s.val = tri h u false ∧ t.val = tri h v true ∧ R u v

private lemma Perfect.adj (hR : Perfect h cut R) (e : Oriented R s t) : (graph h).Adj s t := by
  obtain ⟨u,v,hs,ht,he⟩ := e
  rw [graph, hexagonGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun eq => ?_, Or.inl ?_⟩
  · subst t
    simp [hs, tri] at ht
  · rw [hs, ht, share_iff]
    rcases (hR.edge he).2.2 with eq | ⟨hk, hx | ⟨hx, _⟩⟩
    · exact Or.inl eq
    · exact Or.inr ⟨hk, Or.inl hx⟩
    · exact Or.inr ⟨hk, Or.inr ⟨hx, by simp [Block]⟩⟩

private def subgraphOf (hR : Perfect h cut R) : (graph h).Subgraph where
  verts := Set.univ
  Adj s t := Oriented R s t ∨ Oriented R t s
  adj_sub := fun e => e.elim hR.adj (fun e => (hR.adj e).symm)
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨fun _ _ => Or.symm⟩

private lemma link_subgraphOf (hR : Perfect h cut R) : link (subgraphOf hR) = R := by
  funext u v
  apply propext
  constructor
  · rintro ⟨s,t,hs,ht,⟨a,b,ha,hb,he⟩ | ⟨a,b,ha,hb,_⟩⟩
    · rwa [tri_inj (hs.symm.trans ha), tri_inj (ht.symm.trans hb)]
    · simp [ht, tri] at ha
  · intro e
    obtain ⟨hu,hv,_⟩ := hR.edge e
    exact ⟨⟨_,up_iff.mpr hu⟩, ⟨_,down_iff.mpr hv⟩, rfl, rfl, Or.inl ⟨u,v,rfl,rfl,e⟩⟩

private lemma allowed_subgraphOf (hh : 0 < h) (hR : Perfect h cut R) :
    Allowed cut (subgraphOf hR) := by
  constructor
  · rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro s
    rcases vertex_cases s with ⟨u,hu,hs⟩ | ⟨v,hv,hs⟩
    · obtain ⟨v,e,_⟩ := hR.out u hu
      let t : Vertex h := ⟨_, down_iff.mpr (hR.edge e).2.1⟩
      refine ⟨t, Or.inl ⟨u,v,hs,rfl,e⟩, ?_⟩
      rintro w (⟨a,b,ha,hb,ew⟩ | ⟨a,b,ha,hb,_⟩)
      · have eq := tri_inj (ha.symm.trans hs)
        subst a
        rw [hR.right ew e] at hb
        exact Subtype.ext hb
      · simp [hs, tri] at hb
    · obtain ⟨u,e,_⟩ := hR.inc v hv
      let t : Vertex h := ⟨_, up_iff.mpr (hR.edge e).1⟩
      refine ⟨t, Or.inr ⟨u,v,rfl,hs,e⟩, ?_⟩
      rintro w (⟨a,b,ha,hb,_⟩ | ⟨a,b,ha,hb,ew⟩)
      · simp [hs, tri] at ha
      · have eq := tri_inj (hb.symm.trans hs)
        subst b
        rw [hR.left ew e] at ha
        exact Subtype.ext ha
  · intro hc hm
    rw [marked_iff hh, link_subgraphOf] at hm
    have := (hR.edge hm).2.2
    simp [Step, Block, hc] at this

private lemma link_injective {N : (graph h).Subgraph} (hm : M.IsPerfectMatching)
    (hn : N.IsPerfectMatching) (eq : link M = link N) : M = N := by
  have aux {A B : (graph h).Subgraph} (e : link A = link B) {a b : Vertex h}
      (ha : A.Adj a b) : B.Adj a b := by
    rcases vertex_cases a with ⟨u,_,hu⟩ | ⟨v,_,hv⟩
    · obtain ⟨v,hv⟩ := up_adj ha hu
      rwa [← link_iff hu hv, ← e, link_iff hu hv]
    · obtain ⟨u,hu⟩ := down_adj ha hv
      exact ((link_iff hu hv).mp (e ▸ (link_iff hu hv).mpr ha.symm : link B u v)).symm
  apply SimpleGraph.Subgraph.ext
  · exact Set.ext fun s => iff_of_true (hm.2 s) (hn.2 s)
  · exact funext fun _ => funext fun _ => propext ⟨aux eq, aux eq.symm⟩

private def matchingEquiv (hh : 0 < h) (cut : Bool) :
    {M : (graph h).Subgraph // Allowed cut M} ≃ ↥(systems h cut) :=
  (Equiv.ofBijective (fun M : {M : (graph h).Subgraph // Allowed cut M} =>
    (⟨link M.val, perfect_link hh M.property⟩ : {R // Perfect h cut R}))
    ⟨fun a b e => Subtype.ext (link_injective a.property.1 b.property.1 (congrArg Subtype.val e)),
      fun ⟨_,hR⟩ => ⟨⟨_, allowed_subgraphOf hh hR⟩, Subtype.ext (link_subgraphOf hR)⟩⟩).trans
    (Equiv.ofBijective _ (bonds_bijective h cut)).symm

private abbrev Matches (h : ℕ) := {M : (graph h).Subgraph // M.IsPerfectMatching}

private def allEquiv (hh : 0 < h) : Matches h ≃ ↥(systems h false) :=
  (Equiv.subtypeEquiv (Equiv.refl _) (p := fun M : (graph h).Subgraph => M.IsPerfectMatching)
    (q := Allowed false) (by simp [Allowed])).trans (matchingEquiv hh false)

private lemma count_split (hh : 0 < h) :
    Nat.card {M : (graph h).Subgraph // M.IsPerfectMatching ∧ Marked M} +
      #(systems h true) = #(systems h false) := by
  classical
  let P (M : Matches h) := Marked M.val
  let : Finite (Matches h) := Finite.of_equiv _ (allEquiv hh).symm
  have all := Nat.card_congr (allEquiv hh)
  have yes := Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun M : (graph h).Subgraph => M.IsPerfectMatching) Marked)
  have no := Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
    (fun M : (graph h).Subgraph => M.IsPerfectMatching) (fun M => ¬Marked M)).trans
      ((Equiv.subtypeEquiv (Equiv.refl _) (q := Allowed true) (by simp [Allowed])).trans
        (matchingEquiv hh true)))
  have split := Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum, all] at split
  change Nat.card {M : Matches h // P M} = _ at yes
  change Nat.card {M : Matches h // ¬ P M} = _ at no
  rw [yes, no] at split
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using split

/-! ### The polynomial system

The rows of the path matrix read consecutive coefficients of `(X+1)^(2h+1) * P`.
On palindromic input it suffices to prescribe half the middle coefficients. This
also gives the coefficient of degree `2h`, one past the last row of the matrix.
-/

open Polynomial Matrix

private abbrev QPoly := Polynomial ℚ

private def pack (x : Fin h → ℚ) : QPoly := ∑ j, C (x j) * X ^ j.val

private lemma pack_coeff (x : Fin h → ℚ) (j : Fin h) : (pack x).coeff j.val = x j := by
  rw [pack, finsetSum_coeff]
  simp [Fin.val_inj]

private lemma pack_deg (x : Fin h → ℚ) : (pack x).natDegree ≤ h - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_C, natDegree_X_pow]
  omega

private lemma pack_ext {P Q : QPoly} (hP : P.natDegree < h) (hQ : Q.natDegree < h)
    (he : ∀ j : Fin h, P.coeff j.val = Q.coeff j.val) : P = Q :=
  (ext_iff_natDegree_le (n := h - 1) (by omega : P.natDegree ≤ h - 1)
    (by omega : Q.natDegree ≤ h - 1)).mpr fun j hj => he ⟨j, by omega⟩

private def low (h : ℕ) (P : QPoly) := pack fun j : Fin h => P.coeff j.val

private lemma low_coeff (P : QPoly) (hk : k < h) : (low h P).coeff k = P.coeff k :=
  pack_coeff (fun j : Fin h => P.coeff j.val) ⟨k,hk⟩

private lemma low_deg (P : QPoly) (hh : 0 < h) : (low h P).natDegree < h :=
  lt_of_le_of_lt (pack_deg _) (by omega)

private lemma low_dvd (h : ℕ) (P : QPoly) : (X : QPoly) ^ h ∣ P - low h P := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [coeff_sub, low_coeff _ hk, sub_self]

private lemma product_coeff (x : Fin h → ℚ) (m d : ℕ) (hd : h - 1 ≤ d) :
    (((X + 1) ^ m * pack x : QPoly).coeff d) =
      ∑ j, (m.choose (d - j.val) : ℚ) * x j := by
  rw [pack, Finset.mul_sum, finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, coeff_mul_X_pow', ite_eq_left (show j.val ≤ d by omega),
    mul_comm _ (C _), coeff_C_mul, coeff_X_add_one_pow, mul_comm]

private lemma middle_coeff (x : Fin h → ℚ) (i : Fin h) :
    (((X + 1) ^ (2 * h + 1) * pack x : QPoly).coeff (h + i.val)) = (network h *ᵥ x) i := by
  rw [product_coeff x _ _ (by omega)]
  rfl

private lemma middle_unique (hinj : Function.Injective (network h).mulVec)
    {P Q : QPoly} (hP : P.natDegree < h) (hQ : Q.natDegree < h)
    (he : ∀ i : Fin h, ((X + 1) ^ (2 * h + 1) * P).coeff (h + i.val) =
      ((X + 1) ^ (2 * h + 1) * Q).coeff (h + i.val)) : P = Q := by
  have repr (A : QPoly) (ha : A.natDegree < h) : pack (fun j : Fin h => A.coeff j.val) = A :=
    pack_ext (low_deg A (by omega : 0 < h)) ha (fun i => low_coeff A i.isLt)
  apply pack_ext hP hQ
  suffices (fun i : Fin h => P.coeff i.val) = fun i => Q.coeff i.val from congrFun this
  apply hinj
  funext i
  rw [← middle_coeff, ← middle_coeff, repr P hP, repr Q hQ, he]

private lemma shift_deg : (X + 1 : QPoly).natDegree = 1 := by simp

private lemma shift_reflect (m : ℕ) : reflect m ((X + 1 : QPoly) ^ m) = (X + 1) ^ m := by
  ext k
  rw [coeff_reflect]
  by_cases hk : k ≤ m
  · rw [revAt_le hk, coeff_X_add_one_pow, coeff_X_add_one_pow, Nat.choose_symm hk]
  · rw [revAt_eq_self_of_lt (by omega)]

private lemma product_reflect {P : QPoly} (hP : P.natDegree ≤ h - 1)
    (hp : reflect (h - 1) P = P) (m : ℕ) :
    reflect (m + (h - 1)) ((X + 1) ^ m * P) = (X + 1) ^ m * P := by
  rw [reflect_mul _ _ (by rw [natDegree_pow, shift_deg, mul_one]) hP, hp, shift_reflect]

private lemma mirror_coeff {P : QPoly} (hp : reflect m P = P) (hk : k ≤ m) :
    P.coeff (m - k) = P.coeff k := by
  rw [← revAt_le hk, ← coeff_reflect, hp]

variable {n : ℕ}

private def doubleUp (hn : h + 1 = 2 * n) (c : Fin n → ℚ) (i : Fin h) : ℚ :=
  c ⟨min i.val (h - 1 - i.val), by omega⟩

private lemma doubleUp_reflect (hn : h + 1 = 2 * n) (c : Fin n → ℚ) :
    reflect (h - 1) (pack (doubleUp hn c)) = pack (doubleUp hn c) := by
  ext k
  rw [coeff_reflect]
  by_cases hk : k < h
  · rw [revAt_le (by omega)]
    have he (l : ℕ) (hl : l < h) : (pack (doubleUp hn c)).coeff l = doubleUp hn c ⟨l,hl⟩ :=
      pack_coeff _ ⟨l,hl⟩
    rw [he _ (by omega), he _ hk]
    unfold doubleUp
    congr 1
    apply Fin.ext
    dsimp only
    omega
  · rw [revAt_eq_self_of_lt (by omega)]

private def halfMap (hn : h + 1 = 2 * n) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun c i := (network h *ᵥ doubleUp hn c) ⟨i.val, by omega⟩
  map_add' c d := by
    have e : doubleUp hn (c + d) = doubleUp hn c + doubleUp hn d := rfl
    funext i
    simp only [e, mulVec_add, Pi.add_apply]
  map_smul' a c := by
    have e : doubleUp hn (a • c) = a • doubleUp hn c := rfl
    funext i
    simp only [e, mulVec_smul, Pi.smul_apply, RingHom.id_apply]

private lemma half_coeff (hn : h + 1 = 2 * n) (c : Fin n → ℚ) (k : ℕ) (hk : k ≤ h) :
    ((X + 1) ^ (2 * h + 1) * pack (doubleUp hn c)).coeff (h + k) =
      halfMap hn c ⟨min k (h - k), by omega⟩ := by
  have hm : min k (h - k) < h := by omega
  change _ = (network h *ᵥ doubleUp hn c) ⟨_, hm⟩
  rw [← middle_coeff]
  dsimp only
  rcases le_total k (h - k) with le | ge
  · rw [min_eq_left le]
  · rw [min_eq_right ge]
    have hsym := product_reflect (pack_deg _) (doubleUp_reflect hn c) (2 * h + 1)
    have he := mirror_coeff hsym (k := h + k) (by omega)
    rwa [show 2 * h + 1 + (h - 1) - (h + k) = h + (h - k) by omega, eq_comm] at he

private lemma solution (hn : h + 1 = 2 * n) (hinj : Function.Injective (network h).mulVec) :
    ∃ x : Fin h → ℚ, reflect (h - 1) (pack x) = pack x ∧
      ∀ k ≤ h, ((X + 1) ^ (2 * h + 1) * pack x).coeff (h + k) = (h.choose k : ℚ) := by
  have inj : Function.Injective (halfMap hn) := by
    intro c d he
    have eq : doubleUp hn c = doubleUp hn d := by
      apply hinj
      funext i
      rw [← middle_coeff, ← middle_coeff, half_coeff hn c _ i.isLt.le,
        half_coeff hn d _ i.isLt.le, he]
    funext i
    have hi : i.val < h := by omega
    have e := congrFun eq ⟨i.val, hi⟩
    simpa only [doubleUp, min_eq_left (show i.val ≤ h - 1 - i.val by omega)] using e
  obtain ⟨c,hc⟩ := LinearMap.injective_iff_surjective.mp inj (fun i => (h.choose i.val : ℚ))
  refine ⟨doubleUp hn c, doubleUp_reflect hn c, ?_⟩
  intro k hk
  rw [half_coeff hn c k hk, hc]
  dsimp only
  rcases le_total k (h - k) with le | ge
  · rw [min_eq_left le]
  · rw [min_eq_right ge, Nat.choose_symm hk]

/-! ### Substitution of `-1-X`

Separate the low and high terms of the difference between the target and the product.
Substitution exchanges the two large powers up to sign. Uniqueness of the middle
coefficients therefore forces the low remainder to be invariant under substitution.
-/

private def Decomp (h : ℕ) (A B P : QPoly) : Prop :=
  X ^ h * (X + 1) ^ h = A + X ^ (2 * h + 1) * B + (X + 1) ^ (2 * h + 1) * P

private lemma factor_deg {P Q : QPoly} (hh : 0 < h) (hd : P.natDegree < k + h)
    (he : P = X ^ k * Q) : Q.natDegree < h := by
  by_cases hq : Q = 0
  · simpa [hq] using hh
  · rw [he, natDegree_mul (by simp) hq, natDegree_X_pow] at hd
    omega

private lemma decomp_exists {P : QPoly} (hd : P.natDegree < h)
    (he : ∀ k ≤ h, ((X + 1) ^ (2 * h + 1) * P).coeff (h + k) = (h.choose k : ℚ)) :
    ∃ A B, A.natDegree < h ∧ B.natDegree < h ∧ Decomp h A B P := by
  have hh : 0 < h := by omega
  let D : QPoly := X ^ h * (X + 1) ^ h - (X + 1) ^ (2 * h + 1) * P
  let A := low h D
  have ha : A.natDegree < h := low_deg D hh
  have hdv : X ^ (2 * h + 1) ∣ D - A := by
    rw [X_pow_dvd_iff]
    intro k hk
    rw [coeff_sub]
    by_cases hlt : k < h
    · exact sub_eq_zero.mpr (low_coeff D hlt).symm
    rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < k), sub_zero]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hlt)
    unfold D
    rw [coeff_sub, coeff_X_pow_mul', ite_eq_left (by omega),
      Nat.add_sub_cancel_left, coeff_X_add_one_pow, he _ (by omega), sub_self]
  obtain ⟨B,hb⟩ := hdv
  refine ⟨A, B, ha, factor_deg hh ?_ hb, ?_⟩
  · have dp := natDegree_mul_le (p := (X + 1 : QPoly) ^ (2 * h + 1)) (q := P)
    have dt := natDegree_mul_le (p := (X : QPoly) ^ h) (q := (X + 1) ^ h)
    rw [natDegree_pow, shift_deg] at dp
    rw [natDegree_X_pow, natDegree_pow, shift_deg] at dt
    have dD : D.natDegree ≤ 3 * h := (natDegree_sub_le _ _).trans (by omega)
    exact lt_of_le_of_lt (natDegree_sub_le D A) (by omega)
  · unfold Decomp
    unfold D at hb
    linear_combination hb

private lemma Decomp.middle {A B P : QPoly} (he : Decomp h A B P) (ha : A.natDegree < h)
    (i : Fin h) : ((X + 1) ^ (2 * h + 1) * P).coeff (h + i.val) = (h.choose i.val : ℚ) := by
  have e := congrArg (fun Q : QPoly => Q.coeff (h + i.val)) he
  rw [coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel_left, coeff_X_add_one_pow,
    coeff_add, coeff_add, coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < h + i.val),
    coeff_X_pow_mul', ite_eq_right (by omega), zero_add, zero_add] at e
  exact e.symm

private lemma Decomp.unique_low {A B P A' B' P' : QPoly}
    (he : Decomp h A B P) (he' : Decomp h A' B' P')
    (hinj : Function.Injective (network h).mulVec)
    (ha : A.natDegree < h) (ha' : A'.natDegree < h)
    (hp : P.natDegree < h) (hp' : P'.natDegree < h) : A = A' := by
  have eq := middle_unique hinj hp hp' fun i => (he.middle ha i).trans (he'.middle ha' i).symm
  subst P'
  unfold Decomp at he he'
  have e := add_right_cancel (he.symm.trans he')
  apply pack_ext ha ha'
  intro j
  have ec := congrArg (fun Q : QPoly => Q.coeff j.val) e
  rwa [coeff_add, coeff_add, coeff_X_pow_mul', coeff_X_pow_mul', ite_eq_right (by omega),
    ite_eq_right (by omega), add_zero, add_zero] at ec

private def flipX : QPoly := -(X + 1)

private lemma flip_deg (P : QPoly) : (P.comp flipX).natDegree = P.natDegree := by
  rw [natDegree_comp, flipX, natDegree_neg, shift_deg, mul_one]

private lemma Decomp.flip {A B P : QPoly} (he : Decomp h A B P) (ho : Odd h) :
    Decomp h (A.comp flipX) (-(P.comp flipX)) (-(B.comp flipX)) := by
  have odd : Odd (2 * h + 1) := ⟨h,rfl⟩
  have e := congrArg (fun Q : QPoly => Q.comp flipX) he
  simp only [mul_comp, add_comp, pow_comp, X_comp, one_comp, show flipX + 1 = -X by
    unfold flipX; ring] at e
  have f (m : ℕ) (o : Odd m) : flipX ^ m = -(X + 1) ^ m := o.neg_pow _
  rw [f h ho, f _ odd, ho.neg_pow, odd.neg_pow] at e
  unfold Decomp
  linear_combination e

private lemma invariant_low {A B P : QPoly} (he : Decomp h A B P)
    (hinj : Function.Injective (network h).mulVec) (ho : Odd h)
    (ha : A.natDegree < h) (hb : B.natDegree < h) (hp : P.natDegree < h) : A = A.comp flipX :=
  he.unique_low (he.flip ho) hinj ha (by rwa [flip_deg]) hp (by rwa [natDegree_neg, flip_deg])

/-! ### Evaluating the central coefficient

Write `W = (X+1)^h * P`, `V = (X+1) * W`, and `L` for the part of `V` below degree
`h`. The middle coefficient of `V` is twice the coefficient we need. Evaluating `L`
at `-1` also recovers that coefficient: all lower terms cancel in pairs.
-/

private lemma low_eval (W : QPoly) (ho : Odd h) (hh : 0 < h) :
    (low h ((X + 1) * W)).eval (-1) = W.coeff (h - 1) := by
  let L := low h ((X + 1) * W)
  let U := low h W
  have hv : X ^ h ∣ (X + 1) * U - L := by
    have dv := low_dvd h ((X + 1) * W)
    have du := (low_dvd h W).mul_left (X + 1)
    convert dvd_sub dv du using 1
    unfold U L
    ring
  obtain ⟨Q,hq⟩ := hv
  have dU : U.natDegree < h := low_deg _ hh
  have dL : L.natDegree < h := low_deg _ hh
  have dQ : Q.natDegree < 1 := by
    apply factor_deg (by decide : 0 < 1) _ hq
    have dm := natDegree_mul_le (p := (X + 1 : QPoly)) (q := U)
    rw [shift_deg] at dm
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (by omega)
  have hc := congrArg (fun P : QPoly => P.coeff h) hq
  rw [coeff_sub, coeff_eq_zero_of_natDegree_lt dL, sub_zero, add_mul, one_mul, coeff_add,
    coeff_eq_zero_of_natDegree_lt dU, add_zero, coeff_X_pow_mul', ite_eq_left le_rfl,
    Nat.sub_self] at hc
  have e : (X * U).coeff h = W.coeff (h - 1) := by
    rw [mul_comm, ← Nat.sub_add_cancel hh, coeff_mul_X, Nat.add_sub_cancel]
    exact low_coeff _ (by omega)
  rw [e] at hc
  have he := congrArg (fun P : QPoly => P.eval (-1)) hq
  rw [eval_sub, eval_mul, eval_add, eval_X, eval_one, neg_add_cancel, zero_mul, zero_sub,
    eval_mul, eval_pow, eval_X, ho.neg_one_pow, neg_one_mul, neg_inj] at he
  rw [eval_eq_sum_range' dQ] at he
  simpa [L, hc] using he

private lemma twice_middle {P : QPoly} (hh : 0 < h) (hd : P.natDegree < h)
    (hp : reflect (h - 1) P = P) :
    ((X + 1) * ((X + 1) ^ h * P)).coeff h = 2 * ((X + 1) ^ h * P).coeff (h - 1) := by
  let W := (X + 1) ^ h * P
  have hsym := product_reflect (h := h) (by omega : P.natDegree ≤ h - 1) hp h
  have he := mirror_coeff hsym (k := h) (by omega)
  rw [Nat.add_sub_cancel_left] at he
  have e : (X * W).coeff h = W.coeff (h - 1) := by
    rw [mul_comm, ← Nat.sub_add_cancel hh, coeff_mul_X, Nat.add_sub_cancel]
  rw [add_mul, one_mul, coeff_add, e, two_mul, he]

private lemma low_flip {A L Q : QPoly} (ho : Odd h) (hl : L.natDegree < h)
    (hq : Q.natDegree < h) (ha : A = A.comp flipX)
    (he : A + (X + 1) ^ h * L = X ^ h * Q) : Q = L.comp flipX := by
  have hf := congrArg (fun P : QPoly => P.comp flipX) he
  rw [add_comp, mul_comp, pow_comp, add_comp, X_comp, one_comp, mul_comp, pow_comp,
    X_comp, ← ha, show flipX + 1 = -X by unfold flipX; ring, ho.neg_pow,
    show flipX ^ h = -(X + 1) ^ h from ho.neg_pow _] at hf
  have cop : IsCoprime (X + 1 : QPoly) X := ⟨1,-1, by ring⟩
  have dv : (X + 1) ^ h ∣ Q - L.comp flipX := by
    apply (cop.pow (m := h) (n := h)).dvd_of_dvd_mul_left
    refine ⟨L - Q.comp flipX, ?_⟩
    linear_combination hf - he
  by_contra hn
  have d := natDegree_le_of_dvd dv (sub_ne_zero.mpr hn)
  rw [natDegree_pow, shift_deg, mul_one] at d
  have := d.trans (natDegree_sub_le Q (L.comp flipX))
  rw [flip_deg] at this
  omega

private lemma central_coeff {P : QPoly} (hinj : Function.Injective (network h).mulVec)
    (ho : Odd h) (hd : P.natDegree < h) (hp : reflect (h - 1) P = P)
    (he : ∀ k ≤ h, ((X + 1) ^ (2 * h + 1) * P).coeff (h + k) = (h.choose k : ℚ)) :
    3 * ((X + 1) ^ h * P).coeff (h - 1) = 1 := by
  have hh : 0 < h := by omega
  obtain ⟨A,B,ha,hb,dec⟩ := decomp_exists hd he
  have hA := invariant_low dec hinj ho ha hb hd
  let W := (X + 1) ^ h * P
  let V := (X + 1) * W
  let L := low h V
  have hl : L.natDegree < h := low_deg _ hh
  obtain ⟨H,hH⟩ := low_dvd h V
  have eq : A + (X + 1) ^ h * L = X ^ h * ((X + 1) ^ h - X ^ (h + 1) * B - (X + 1) ^ h * H) := by
    have prod : (X + 1) ^ (2 * h + 1) * P = (X + 1) ^ h * V := by
      unfold V W
      rw [two_mul, pow_succ, pow_add]
      ring
    unfold Decomp at dec
    rw [prod, show 2 * h + 1 = h + (h + 1) by omega, pow_add X] at dec
    change V - L = X ^ h * H at hH
    linear_combination -dec - (X + 1) ^ h * hH
  let Q := (X + 1 : QPoly) ^ h - X ^ (h + 1) * B - (X + 1) ^ h * H
  have hq : Q.natDegree < h := by
    apply factor_deg hh _ eq
    have d := natDegree_mul_le (p := (X + 1 : QPoly) ^ h) (q := L)
    rw [natDegree_pow, shift_deg, mul_one] at d
    exact lt_of_le_of_lt (natDegree_add_le _ _) (by omega)
  have q0 : Q.eval 0 = W.coeff (h - 1) := by
    rw [low_flip ho hl hq hA eq, eval_comp, flipX, eval_neg, eval_add, eval_X, eval_one, zero_add]
    exact low_eval W ho hh
  have h0 := congrArg (fun T : QPoly => T.coeff h) hH
  rw [coeff_sub, coeff_eq_zero_of_natDegree_lt hl, sub_zero, coeff_X_pow_mul',
    ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero] at h0
  have hc : H.eval 0 = 2 * W.coeff (h - 1) := h0.symm.trans (twice_middle hh hd hp)
  simp only [Q, eval_sub, eval_pow, eval_add, eval_X, eval_one, zero_add, one_pow,
    eval_mul, zero_pow (Nat.succ_ne_zero h), zero_mul, sub_zero, one_mul, hc] at q0
  change 3 * W.coeff (h - 1) = 1
  linarith

/-! ### The rank-one change of determinant -/

private lemma network_eq (h : ℕ) : pathMatrix h false = network h := by
  ext i j
  simp [pathMatrix]

private lemma cut_det (hn : h + 1 = 2 * n) (hd : (network h).det ≠ 0) :
    3 * (pathMatrix h true).det = 2 * (network h).det := by
  have hinj := mulVec_injective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det (network h)).mpr (isUnit_iff_ne_zero.mpr hd))
  obtain ⟨x,hx,he⟩ := solution hn hinj
  have hu : network h *ᵥ x = prefixCount := by
    funext i
    rw [← middle_coeff, he _ i.isLt.le]
    rfl
  have hdeg : (pack x).natDegree < h := lt_of_le_of_lt (pack_deg _) (by omega)
  have hp := central_coeff hinj (show Odd h from ⟨n - 1, by omega⟩) hdeg hx he
  rw [product_coeff x h _ le_rfl] at hp
  let U := replicateCol Unit x
  let V := replicateRow Unit (fun j : Fin h => -suffixCount j)
  have eq : pathMatrix h true = network h * (1 + U * V) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc]
    have hcol : network h * U = replicateCol Unit prefixCount := by
      ext i j
      exact congrFun hu i
    rw [hcol]
    ext i j
    simp [pathMatrix, Matrix.mul_apply, V, sub_eq_add_neg]
  rw [eq, det_mul, det_one_add_mul_comm U V, det_unique (1 + V * U : Matrix Unit Unit ℚ)]
  have eval : (1 + V * U : Matrix Unit Unit ℚ) default default =
      1 - ∑ j : Fin h, (h.choose (h - 1 - j.val) : ℚ) * x j := by
    simp [V, U, Matrix.mul_apply, suffixCount, sub_eq_add_neg]
  rw [eval]
  linear_combination -(network h).det * hp

private lemma count_hexagon (hn : h + 1 = 2 * n) :
    3 * Nat.card {M : (graph h).Subgraph // M.IsPerfectMatching ∧ Marked M} =
      Nat.card (Matches h) := by
  have hh : 0 < h := by omega
  rw [Nat.card_congr (allEquiv hh), Nat.card_eq_fintype_card (α := ↥(systems h false)),
    Fintype.card_coe]
  have hs := count_split hh
  have hd := det_count h false
  rw [network_eq] at hd
  by_cases hz : (network h).det = 0
  · rw [hz, Nat.cast_eq_zero] at hd
    omega
  have he := cut_det hn hz
  rw [← det_count, ← hd] at he
  have e : 3 * #(systems h true) = 2 * #(systems h false) := by exact_mod_cast he
  omega

/--
**The central lozenge lies in one third of the tilings.** Let $e_1 = (1, 0)$ and
$e_2 = (1/2, \sqrt{3}/2)$, write $p(i, j) = i e_1 + j e_2$, and call the triangles with vertices
$p(i, j), p(i + 1, j), p(i, j + 1)$ and $p(i + 1, j), p(i, j + 1), p(i + 1, j + 1)$ the upward and
the downward unit triangle $(i, j)$. For every integer $n \ge 1$, let $a = c = 2n - 1$ and
$b = 2n$, and consider the semiregular hexagon with side lengths $a, b, c, a, b, c$ and vertices
$0$, $a e_1$, $a e_1 + b e_2$, $(a - c) e_1 + (b + c) e_2$, $-c e_1 + (b + c) e_2$ and
$-c e_1 + c e_2$, and its dual honeycomb graph, whose vertices are the unit triangles inside the
hexagon and whose edges join triangles sharing an edge. Three times the number of perfect
matchings of this graph that contain the edge joining the upward unit triangle $(0, 2n - 1)$ and
the downward unit triangle $(-1, 2n - 1)$ equals the number of all its perfect matchings. These two
triangles are the innermost ones, so, since perfect matchings of the dual graph are lozenge
tilings, the central location of the hexagon is covered by a lozenge in exactly one third of its
lozenge tilings.

Resolved true by Ciucu and Krattenthaler and, independently, by Helfgott and Gessel.

Source: J. Propp, Twenty open problems in enumeration of matchings (1998),
arXiv:math/9801060, Problem 1; resolution: M. Ciucu and C. Krattenthaler, The number of centered
lozenge tilings of a symmetric hexagon, J. Combin. Theory Ser. A 86 (1999), 103-126; H. Helfgott and
I. M. Gessel, Enumeration of tilings of diamonds and hexagons with defects, Electron. J. Combin. 6
(1999), R16; as recorded by J. Propp, Enumeration of matchings: problems and progress, in New
Perspectives in Algebraic Combinatorics, MSRI Publ. 38 (1999), arXiv:math/9904150, Propp's progress
note on Problem 1;
Ciucu-Krattenthaler count the rhombus tilings of the hexagon with sides a, a, b, a, a, b containing
the central unit rhombus (a, b of opposite parity), https://arxiv.org/abs/math/9904150.
-/
public theorem centralLozengeOneThird_holds : centralLozengeOneThird := by
  intro n hn
  let h := 2 * n - 1
  have he : 2 * (n : ℤ) - 1 = h := by unfold h; omega
  have hb : 2 * (n : ℤ) = (h : ℤ) + 1 := by omega
  rw [he, hb]
  exact count_hexagon (h := h) (n := n) (by unfold h; omega)

end

end MathlibExt.Combinatorics.CentralLozengeOneThirdAMR122Problem0001Wanted
