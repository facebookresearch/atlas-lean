/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Cyclic neighbors of an icosahedron vertex

Choose any pole. Its five neighbors form a cyclic list, and their antipodes and the two
poles complete the vertex set. Incidence is defined by maximization of a linear functional,
not by prescribing a list of edges or faces.
-/

open Set
open scoped goldenRatio

@[expose] public noncomputable section

namespace CyclicSolid

/-- Three real coordinates. Squared Euclidean length is computed as `dotProduct v v`,
not with the supremum norm on the function space. -/
abbrev V := Fin 3 → ℝ

/-- The common squared Euclidean radius $1+\varphi^2$. -/
abbrev q : ℝ := 1 + φ ^ 2

local notation "e" => (fun b : Bool => cond b (-1 : ℝ) 1)

/-- The $i$-th cyclic coordinate shift of $(\pm 1,\pm\varphi,0)$ with independent signs.
Each `true` selects the negative sign. -/
def pt (i : Fin 3) (b c : Bool) : V :=
  ![![e b, e c * φ, 0], ![0, e b, e c * φ], ![e c * φ, 0, e b]] i

/-- The icosahedral vertex set obtained from all three shifts and all four sign choices. -/
def verts : Set V := range (fun z : Fin 3 × Bool × Bool => pt z.1 z.2.1 z.2.2)

/-- A cyclic list of five neighbors of a pole $x$, together with their inner products and
the chord identity for the two vertices at cyclic distance two from each neighbor. -/
structure RingAt (x : V) where
  /-- The cyclic list, with index arithmetic modulo five. -/
  a : Fin 5 → V
  /-- Each entry is a vertex. -/
  member : ∀ i, a i ∈ verts
  /-- The inner product of the pole with each neighbor is the golden ratio. -/
  first : ∀ i, x ⬝ᵥ a i = φ
  /-- Every neighbor has squared radius $q$. -/
  norm : ∀ i, a i ⬝ᵥ a i = q
  /-- A step in either direction gives product $\varphi$, two steps give $-\varphi$. -/
  law : ∀ i j, i ≠ j →
    ((j - i = 1 ∨ j - i = -1) → a i ⬝ᵥ a j = φ) ∧
    ((j - i = 2 ∨ j - i = -2) → a i ⬝ᵥ a j = -φ) ∧
    (a i ⬝ᵥ a j = φ ∨ a i ⬝ᵥ a j = -φ)
  /-- The sum of the two vertices two steps away is $\varphi(x-a_i)$. -/
  chord : ∀ i, a (i + 2) + a (i - 2) = φ • (x - a i)

variable {x : V}

/-- The pole at `none` and its five neighbors at `some i`. -/
def half (d : RingAt x) : Option (Fin 5) → V
  | none => x
  | some i => d.a i

/-- All twelve labels: `false` gives a point of `half` and `true` its antipode. -/
def full (d : RingAt x) (i : Bool × Option (Fin 5)) : V :=
  if i.1 then -half d i.2 else half d i.2

/-- For a nonempty set of vertices, `IsExposed` means that the set consists of exactly
all vertices maximizing one real linear functional. The empty set is exposed by convention. -/
abbrev exposed (S : Set V) : Prop := IsExposed ℝ verts S

private lemma negClosed {v : V} (hv : v ∈ verts) : -v ∈ verts := by
  obtain ⟨⟨i, b, c⟩, rfl⟩ := hv
  refine ⟨(i, !b, !c), ?_⟩
  have he (a : Bool) : e (!a) = -e a := by cases a <;> norm_num
  simp only [pt, he]
  funext j
  fin_cases i <;> fin_cases j <;> simp

-- A supporting plane through x cannot also contain an antipode or a negative-product partner.
private lemma contact {S : Set V} (hS : exposed S) (proper : ¬verts ⊆ S)
    {y : V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (d : RingAt x) (hall : range (full d) = verts) : x ⬝ᵥ y = φ := by
  obtain ⟨L, hL⟩ := hS ⟨x, hx⟩
  rw [hL] at hx hy proper
  have eq : L y = L x := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  have pos : 0 < L x := by
    by_contra! hn
    apply proper
    intro v hv
    have lo := hx.2 _ (negClosed hv)
    rw [map_neg] at lo
    exact ⟨hv, fun w hw => (hx.2 w hw).trans (by linarith)⟩
  obtain ⟨⟨b, i⟩, rfl⟩ := (show y ∈ range (full d) by rw [hall]; exact hy.1)
  rcases i with _ | i <;> cases b
  · exact (hne rfl).elim
  · change L (-x) = L x at eq
    rw [map_neg] at eq
    linarith
  · exact d.first i
  · change L (-d.a i) = L x at eq
    rw [map_neg] at eq
    have chord := congrArg L (d.chord i)
    rw [map_add, map_smul, map_sub, smul_eq_mul] at chord
    have hφ := mul_lt_mul_of_pos_right Real.one_lt_goldenRatio pos
    nlinarith [hx.2 _ (d.member (i + 2)), hx.2 _ (d.member (i - 2))]

private def p : V := ![1, φ, 0]

private def u : Fin 5 → V :=
  ![![-1, φ, 0], ![0, 1, φ], ![φ, 0, 1], ![φ, 0, -1], ![0, 1, -φ]]

private def reflect (b c : Bool) (v : V) : V := ![e b * v 0, e c * v 1, v 2]

private def rot (i : Fin 3) (v : V) : V := ![v, ![v 2, v 0, v 1], ![v 1, v 2, v 0]] i

private lemma rotClosed (i : Fin 3) {v : V} (hv : v ∈ verts) : rot i v ∈ verts := by
  obtain ⟨⟨j, b, c⟩, rfl⟩ := hv
  refine ⟨(i + j, b, c), ?_⟩
  fin_cases i <;> fin_cases j <;> rfl

private lemma reflectClosed (b c : Bool) {v : V} (hv : v ∈ verts) : reflect b c v ∈ verts := by
  obtain ⟨⟨i, s, t⟩, rfl⟩ := hv
  have he (a b : Bool) : e (xor a b) = e a * e b := by cases a <;> cases b <;> norm_num
  fin_cases i
  · refine ⟨(0, xor b s, xor c t), ?_⟩
    simp only [pt, reflect, he]
    funext j
    fin_cases j <;> simp
  · refine ⟨(1, xor c s, t), ?_⟩
    simp only [pt, reflect, he]
    funext j
    fin_cases j <;> simp
  · refine ⟨(2, s, xor b t), ?_⟩
    simp only [pt, reflect, he]
    funext j
    fin_cases j <;> simp

-- Coordinate signs followed by a cyclic permutation take the base pole to any vertex.
private lemma sym (hx : x ∈ verts) :
    ∃ T : V →ₗ[ℝ] V, T p = x ∧ MapsTo T verts verts ∧ ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b := by
  obtain ⟨⟨i, b, c⟩, rfl⟩ := hx
  let T : V →ₗ[ℝ] V := {
    toFun := fun v => rot i (reflect b c v)
    map_add' := by
      intro v w
      funext k
      fin_cases i <;> fin_cases k <;> simp [rot, reflect, mul_add]
    map_smul' := by
      intro r v
      funext k
      fin_cases i <;> fin_cases k <;> simp [rot, reflect, mul_left_comm] }
  refine ⟨T, ?_, fun v hv => rotClosed i (reflectClosed b c hv), ?_⟩
  · change rot i (reflect b c p) = pt i b c
    fin_cases i <;> simp [rot, reflect, p, pt]
  · intro v w
    change rot i (reflect b c v) ⬝ᵥ rot i (reflect b c w) = _
    fin_cases i <;> cases b <;> cases c <;>
      simp [rot, reflect, dotProduct, Fin.sum_univ_three] <;> ring

private lemma belt (i : Fin 5) : u i ∈ verts ∧ p ⬝ᵥ u i = φ ∧ u i ⬝ᵥ u i = q ∧
    u (i + 2) + u (i - 2) = φ • (p - u i) := by
  have hm : φ * φ = φ + 1 := by rw [← sq, Real.goldenRatio_sq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases i
    · exact ⟨(0, true, false), by simp [pt, u]⟩
    · exact ⟨(1, false, false), by simp [pt, u]⟩
    · exact ⟨(2, false, false), by simp [pt, u]⟩
    · exact ⟨(2, true, false), by simp [pt, u]⟩
    · exact ⟨(1, false, true), by simp [pt, u]⟩
  · fin_cases i <;> simp [p, u, dotProduct, Fin.sum_univ_three, hm]
  · fin_cases i <;> simp [u, q, dotProduct, Fin.sum_univ_three, hm, add_comm]
  · funext j
    fin_cases i <;> fin_cases j <;> norm_num [p, u] <;> nlinarith [Real.goldenRatio_sq]

private lemma dots (i j : Fin 5) (h : i ≠ j) :
    ((j - i = 1 ∨ j - i = -1) → u i ⬝ᵥ u j = φ) ∧
    ((j - i = 2 ∨ j - i = -2) → u i ⬝ᵥ u j = -φ) ∧
    (u i ⬝ᵥ u j = φ ∨ u i ⬝ᵥ u j = -φ) := by
  have eq : φ * φ + -1 = φ := by linarith [Real.goldenRatio_sq]
  have eq' : 1 + -(φ * φ) = -φ := by linarith [Real.goldenRatio_sq]
  fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
  all_goals norm_num [u, dotProduct, Fin.sum_univ_three]
  all_goals simp (config := { decide := true }) [eq, eq']

private lemma make (hx : x ∈ verts) : x ⬝ᵥ x = q ∧ Nonempty (RingAt x) := by
  obtain ⟨T, rfl, maps, iso⟩ := sym hx
  refine ⟨?_, ⟨⟨fun i => T (u i), fun i => maps (belt i).1, ?_, ?_, ?_, ?_⟩⟩⟩
  · rw [iso]
    simp [p, dotProduct, Fin.sum_univ_three, q, ← sq]
  · exact fun i => (iso _ _).trans (belt i).2.1
  · exact fun i => (iso _ _).trans (belt i).2.2.1
  · intro i j h
    rw [iso]
    exact dots i j h
  · intro i
    rw [← map_add, (belt i).2.2.2, map_smul, map_sub]

private lemma count (hx : x ∈ verts) (d : RingAt x) :
    Function.Injective (full d) ∧ range (full d) = verts ∧ verts.ncard = 12 := by
  have hq := (make hx).1
  have hg := Real.goldenRatio_pos
  have eq : q = φ + 2 := by rw [q, Real.goldenRatio_sq]; ring
  have norm (i) : half d i ⬝ᵥ half d i = q := by
    cases i
    · exact hq
    · exact d.norm _
  have mem (i) : half d i ∈ verts := by
    cases i
    · exact hx
    · exact d.member _
  have different (i j) (h : i ≠ j) : half d i ⬝ᵥ half d j = φ ∨ half d i ⬝ᵥ half d j = -φ := by
    cases i <;> cases j
    · exact (h rfl).elim
    · exact Or.inl (d.first _)
    · rw [dotProduct_comm]
      exact Or.inl (d.first _)
    · exact (d.law _ _ (fun a => h (congrArg some a))).2.2
  have inj : Function.Injective (full d) := by
    rintro ⟨b, i⟩ ⟨c, j⟩ h
    have he : full d (b, i) ⬝ᵥ full d (c, j) = q := by
      rw [← h]
      cases b <;> simp [full, neg_dotProduct, dotProduct_neg, norm]
    by_cases hij : i = j
    · subst j
      cases b <;> cases c <;>
        simp [full, neg_dotProduct, dotProduct_neg, norm] at he ⊢ <;> linarith
    · rcases different _ _ hij with u | u <;> cases b <;> cases c <;>
        simp [full, neg_dotProduct, dotProduct_neg, u] at he <;> linarith
  have sub : range (full d) ⊆ verts := by
    rintro _ ⟨⟨b, i⟩, rfl⟩
    cases b
    · exact mem i
    · exact negClosed (mem i)
  have card : (range (full d)).ncard = 12 := by rw [ncard_range_of_injective inj]; simp
  have size : verts.ncard ≤ 12 := by
    rw [verts, ← image_univ]
    exact (ncard_image_le (finite_univ)).trans (by simp)
  have eqs := eq_of_subset_of_ncard_le sub (size.trans card.ge) (finite_range _)
  exact ⟨inj, eqs, eqs ▸ card⟩

private lemma maxDot {y : V} (hx : x ∈ verts) (hy : y ∈ verts) (hne : x ≠ y) : x ⬝ᵥ y ≤ φ := by
  obtain ⟨hxx, ⟨d⟩⟩ := make hx
  obtain ⟨⟨b, i⟩, rfl⟩ := (show y ∈ range (full d) by rw [(count hx d).2.1]; exact hy)
  cases b <;> cases i <;> simp [full, half, d.first, dotProduct_neg, hxx, q] at hne ⊢ <;>
    linarith [Real.goldenRatio_pos]

-- The sum of the selected vertices exposes them: their score exceeds every other score by
-- at least q − φ = 2, regardless of how many vertices are selected.
private lemma expose {S : Set V} (sub : S ⊆ verts) (pairs : S.Pairwise (fun v w => v ⬝ᵥ w = φ)) :
    exposed S := by
  classical
  have fin : S.Finite := (finite_range _).subset sub
  let s := fin.toFinset
  have mem (v : V) : v ∈ s ↔ v ∈ S := fin.mem_toFinset
  let L : StrongDual ℝ V := LinearMap.toContinuousLinearMap (dotProductEquiv ℝ (Fin 3) (∑ v ∈ s, v))
  have score (v : V) : L v = ∑ w ∈ s, w ⬝ᵥ v := sum_dotProduct s (fun w => w) v
  have peak (v : V) (hv : v ∈ S) : L v = (∑ _w ∈ s, φ) + 2 := by
    rw [score]
    calc
      _ = ∑ w ∈ s, (φ + if w = v then 2 else 0) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        by_cases h : w = v
        · subst w
          rw [(make (sub hv)).1, q, Real.goldenRatio_sq, ite_eq_left rfl]
          ring
        · rw [pairs ((mem w).mp hw) hv h, ite_eq_right h, add_zero]
      _ = _ := by rw [Finset.sum_add_distrib]; simp [mem, hv]
  have below (v : V) (hv : v ∈ verts) (out : v ∉ S) : L v ≤ ∑ _w ∈ s, φ := by
    rw [score]
    refine Finset.sum_le_sum fun w hw => ?_
    have hw' := (mem w).mp hw
    exact maxDot (sub hw') hv fun h => out (h ▸ hw')
  rintro ⟨a, ha⟩
  refine ⟨L, ?_⟩
  ext v
  constructor
  · intro hv
    refine ⟨sub hv, fun w hw => ?_⟩
    rw [peak v hv]
    by_cases h : w ∈ S
    · exact (peak w h).le
    · linarith [below w hw h]
  · rintro ⟨hv, hmax⟩
    by_contra h
    linarith [below v hv h, hmax a (sub ha), peak a ha]

private lemma exposed_iff {S : Set V} (sub : S ⊆ verts) (card : S.ncard ≤ 3) :
    exposed S ↔ S.Pairwise (fun v w => v ⬝ᵥ w = φ) := by
  refine ⟨?_, expose sub⟩
  intro h v hv w hw ne
  obtain ⟨d⟩ := (make (sub hv)).2
  obtain ⟨_, hall, size⟩ := count (sub hv) d
  refine contact h ?_ hv hw ne d hall
  intro hs
  rw [Subset.antisymm sub hs, size] at card
  omega

/-- **Cyclic vertex model of the regular icosahedron.** Take the three cyclic coordinate
shifts of $(\pm1,\pm\varphi,0)$ with independent signs, where $\varphi=(1+\sqrt 5)/2$.
Every vertex $x$ has squared Euclidean norm $q=1+\varphi^2$ and is exposed. There are
twelve vertices. For every choice of $x$ as pole, they are $x,-x$ and $a_i,-a_i$ without
repetition, where $i$ runs modulo five. Each $x\cdot a_i=\varphi$. For distinct indices,
$a_i\cdot a_j$ is $\varphi$ at separation $\pm1$ and $-\varphi$ at separation $\pm2$.

A pair of distinct vertices is an edge exactly when its inner product is $\varphi$.
Three distinct vertices form a triangular face exactly when all three products are
$\varphi$. Here an edge or triangular face is specified by the full set of vertices
maximizing a supporting linear functional. The source credit is for the coordinates,
not the cyclic order or incidence tests.

Source: [B. Howard, J. Millson, A. Snowden and R. Vakil, *A description of the outer
automorphism of S₆, and the invariants of six points in projective space* (2007 preprint,
§1.3, p. 2, published in Journal of Combinatorial Theory, Series A 115 (2008),
1296–1303)][howard2007outer] (not read; unverified) -/
theorem model (x : V) (hx : x ∈ verts) :
    x ⬝ᵥ x = q ∧ exposed {x} ∧ verts.ncard = 12 ∧
    (∃ d : RingAt x, Function.Injective (full d) ∧ range (full d) = verts) ∧
    (∀ y ∈ verts, x ≠ y → (exposed {x, y} ↔ x ⬝ᵥ y = φ)) ∧
    ∀ y ∈ verts, ∀ z ∈ verts, x ≠ y → x ≠ z → y ≠ z →
      (exposed {x, y, z} ↔ x ⬝ᵥ y = φ ∧ x ⬝ᵥ z = φ ∧ y ⬝ᵥ z = φ) := by
  obtain ⟨hxx, ⟨d⟩⟩ := make hx
  obtain ⟨inj, hall, size⟩ := count hx d
  have : Std.Symm (fun v w : V => v ⬝ᵥ w = φ) := by
    constructor
    intro v w h
    exact (dotProduct_comm w v).trans h
  refine ⟨hxx, expose (singleton_subset_iff.mpr hx) (pairwise_singleton _ _), size,
    ⟨d, inj, hall⟩, ?_, ?_⟩
  · intro y hy hxy
    have sub : ({x, y} : Set V) ⊆ verts := insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
    rw [exposed_iff sub (by rw [ncard_pair hxy]; decide), pairwise_pair_of_symm]
    simp [hxy]
  · intro y hy z hz hxy hxz hyz
    have sub : ({x, y, z} : Set V) ⊆ verts :=
      insert_subset_iff.mpr ⟨hx, insert_subset_iff.mpr ⟨hy, singleton_subset_iff.mpr hz⟩⟩
    have h : x ∉ ({y, z} : Set V) := by simp [hxy, hxz]
    have small : ({x, y, z} : Set V).ncard ≤ 3 := by
      rw [ncard_insert_of_notMem h, ncard_pair hyz]
    rw [exposed_iff sub small, pairwise_insert_of_symm_of_notMem h, pairwise_pair_of_symm]
    simp [hyz, and_comm, and_assoc]

end CyclicSolid
