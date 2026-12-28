/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Convex.MinimalFace
public import MathlibExt.Combinatorics.MatchingPolytope
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The face spanned by two matchings

Each edge-bearing component of the symmetric difference supplies one coordinate of a cube.
Coordinates on common and unused edges are fixed. At two incident difference edges their
sum is one, so the same mixing parameter propagates through a component. Conversely every
independent choice of sides on components produces a matching.

The conversion between edge-label independent sets and matching subgraphs follows the
common-vertex argument and the edge-generated subgraph construction in
`MathlibExt.Combinatorics.MatchingPolytope`. All faces use its original ambient polytope.
-/
namespace SimpleGraph.MatchingFace
open Set Function
open MathlibExt.Combinatorics.MatchingPolytopeWanted
noncomputable section
local instance instInvertibleTwoReal : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
variable {V E : Type*}

/-- **Edge labels used by a subgraph.** The labels are edges of the ambient graph, so
incidence vectors have the same coordinates as the matching polytope.

Source: N. Abreu, L. Costa, C. H. do Nascimento and L. Patuzzi, *On the vertex degrees of the
skeleton of the matching polytope of a graph*, arXiv:1701.06210v2 (2017),
[§1, p. 2](https://arxiv.org/pdf/1701.06210v2#page=2), characteristic vectors. -/
@[expose] public def labels {G : SimpleGraph V} (M : G.Subgraph) : Set G.edgeSet :=
    {e | e.val ∈ M.edgeSet}

/-- **Edge-supported difference graph.** In the line graph, keep just those edge labels
belonging to exactly one of the two sets. Isolated ambient vertices and common edges
contribute no components; a single differing edge contributes one.

Source: N. Abreu, L. Costa, C. H. do Nascimento and L. Patuzzi, *On the vertex degrees of the
skeleton of the matching polytope of a graph*, arXiv:1701.06210v2 (2017),
[Theorems 1.1–1.2, p. 3](https://arxiv.org/pdf/1701.06210v2#page=3), symmetric difference of
matchings. -/
@[expose] public def difference (H : SimpleGraph E) (A B : Set E) := H.induce {e | ¬(e ∈ A ↔ e ∈ B)}

private abbrev D (A B : Set E) := {e : E // ¬(e ∈ A ↔ e ∈ B)}

private abbrev C (H : SimpleGraph E) (A B : Set E) := (difference H A B).ConnectedComponent

private abbrev cls (H : SimpleGraph E) {A B : Set E} (i : D A B) : C H A B :=
    (difference H A B).connectedComponentMk i

open Classical in
private def flag (A : Set E) (e : E) : ℝ := if e ∈ A then 1 else 0

private lemma flag_eq {G : SimpleGraph V} (M : G.Subgraph) : flag
    (labels M) = edgeIncidence G M := rfl

open Classical in
/-- **Affine component mixing map.** A differing label on the first side takes its component
parameter, and one on the second side takes one minus that parameter. On all other labels
the common incidence coordinate is retained. For matchings the graph used here is the line graph.

Source: N. Abreu, L. Costa, C. H. do Nascimento and L. Patuzzi, *On the vertex degrees of the
skeleton of the matching polytope of a graph*, arXiv:1701.06210v2 (2017),
[Theorem 1.1, p. 3](https://arxiv.org/pdf/1701.06210v2#page=3); cube parametrization derived here.
-/
public def mix (H : SimpleGraph E) (A B : Set E) :
    ((difference H A B).ConnectedComponent → ℝ) →ᵃ[ℝ] (E → ℝ) where
  toFun t e := if h : ¬(e ∈ A ↔ e ∈ B) then
    let c := (difference H A B).connectedComponentMk ⟨e, h⟩
    if e ∈ A then t c else 1 - t c
    else if e ∈ A then 1 else 0
  linear :=
    { toFun := fun t e => if h : ¬(e ∈ A ↔ e ∈ B) then
        let c := (difference H A B).connectedComponentMk ⟨e, h⟩
        if e ∈ A then t c else - t c
        else 0
      map_add' := by
        intro x y; funext e
        by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> simp [ha, hb, Pi.add_apply, add_comm]
      map_smul' := by
        intro c x; funext e
        by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> simp [ha, hb, Pi.smul_apply] }
  map_vadd' := by
    intro x t; funext e
    by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> simp [ha, hb, vadd_eq_add]; ring

open Classical in
private lemma active (H : SimpleGraph E) {A B : Set E} (t : C H A B → ℝ) (i : D A B) :
    mix H A B t i = (if i.val ∈ A then t (cls H i) else 1 - t (cls H i)) := by
  change (if h : ¬(i.val ∈ A ↔ i.val ∈ B) then _ else _) = _; rw [dite_eq_left i.property]; rfl

private lemma fixed (H : SimpleGraph E) {A B : Set E} (t : C H A B → ℝ) {i : E} (same :
    i ∈ A ↔ i ∈ B) : mix H A B t i = flag A i := by
  classical change (if h : ¬(i ∈ A ↔ i ∈ B) then _ else _) = _
  rw [dite_eq_right (not_not.mpr same)]; rfl

private lemma endpointA (H : SimpleGraph E) (A B : Set E) : mix H A B 1 = flag A := by
  funext i; by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [mix, flag, a, b]

private lemma endpointB (H : SimpleGraph E) (A B : Set E) : mix H A B 0 = flag B := by
  funext i; by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [mix, flag, a, b]

/-- **Component parameters are unique.** Every component contains a differing label, so
one such coordinate recovers its parameter, possibly after subtracting it from one.

Source: N. Abreu, L. Costa, C. H. do Nascimento and L. Patuzzi, *On the vertex degrees of the
skeleton of the matching polytope of a graph*, arXiv:1701.06210v2 (2017),
[§1, p. 3](https://arxiv.org/pdf/1701.06210v2#page=3); injectivity of the component construction. -/
public theorem mix_injective (H : SimpleGraph E) (A B : Set E) : Injective (mix H A B) := by
  intro s t he; funext c; induction c using ConnectedComponent.ind with
  | h i =>
    have h := congrFun he i.val; rw [active H s i, active H t i] at h; split_ifs at h <;> linarith

private lemma stable {G : SimpleGraph V} {M : G.Subgraph} (hm : M.IsMatching) {e f : G.edgeSet}
    (he : e ∈ labels M) (hf : f ∈ labels M) : ¬G.lineGraph.Adj e f := by
  rintro ⟨ne, v, hv, hw⟩
  obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.mp hv; obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hw
  change e.val ∈ M.edgeSet at he; change f.val ∈ M.edgeSet at hf; rw [ha] at he; rw [hb] at hf
  have eq : a = b := hm.eq_of_adj_left he hf
  exact ne (Subtype.ext (ha.trans (eq ▸ hb.symm)))

private lemma realize {G : SimpleGraph V} (A : Set G.edgeSet) (ok : ∀
    {e f}, e ∈ A → f ∈ A → ¬G.lineGraph.Adj e f) : ∃ M : G.Subgraph, M.IsMatching ∧ labels M =
      A := by
  let R (u v : V) := ∃ h : G.Adj u v, (⟨s(u, v), h⟩ : G.edgeSet) ∈ A
  have symm : Std.Symm R := ⟨fun u v ⟨h, m⟩ => ⟨h.symm, (show (⟨s(v, u), h.symm⟩ : G.edgeSet) =
    ⟨s(u, v), h⟩ from Subtype.ext Sym2.eq_swap).symm ▸ m⟩⟩
  let M : G.Subgraph :=
    { verts := {u | ∃ v, R u v}
      Adj := R
      adj_sub := fun ⟨h, _⟩ => h
      edge_vert := fun h => ⟨_, h⟩
      symm := symm }
  refine ⟨M, ?_, ?_⟩
  · rintro u ⟨v, hv⟩; refine ⟨v, hv, ?_⟩; rintro z ⟨hz, mz⟩; obtain ⟨h, m⟩ := hv
    have eq : (⟨s(u, z), hz⟩ : G.edgeSet) = ⟨s(u, v), h⟩ := by
      by_contra ne
      exact ok mz m (lineGraph_adj_iff_exists.mpr ⟨ne, u, Sym2.mem_mk_left .., Sym2.mem_mk_left ..⟩)
    exact Sym2.congr_right.mp (congrArg Subtype.val eq)
  · ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨fun ⟨_, m⟩ => m, fun m => ⟨he, m⟩⟩

private lemma region_bounds {G : SimpleGraph V} {x : G.edgeSet → ℝ} (hx :
    x ∈ matchingPolytope G) : (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ ∀ e f, G.lineGraph.Adj e f → x e + x f ≤
      1 := by
  classical
  apply convexHull_min (t := {v : G.edgeSet → ℝ | (∀ e, 0 ≤ v e ∧ v e ≤ 1) ∧
    ∀ e f, G.lineGraph.Adj e f → v e + v f ≤ 1}) _ _ hx
  · rintro _ ⟨M, hM, rfl⟩
    change (∀ e, 0 ≤ flag (labels M) e ∧ flag (labels M) e ≤ 1) ∧ _; constructor
    · intro e; unfold flag; split_ifs <;> norm_num
    · intro e f adj
      change flag (labels M) e + flag (labels M) f ≤ 1
      by_cases me : e ∈ labels M <;> by_cases mf : f ∈ labels M
      · exact (stable hM me mf adj).elim
      all_goals norm_num [flag, me, mf]
  · intro x hx y hy a b ha hb sum; constructor
    · intro e
      change 0 ≤ a * x e + b * y e ∧ a * x e + b * y e ≤ 1
      obtain ⟨p, q⟩ := hx.1 e
      obtain ⟨r, s⟩ := hy.1 e
      refine ⟨by positivity, ?_⟩
      nlinarith [mul_nonneg ha (sub_nonneg.mpr q), mul_nonneg hb (sub_nonneg.mpr s)]
    · intro e f adj
      change a * x e + b * y e + (a * x f + b * y f) ≤ 1
      nlinarith [mul_nonneg ha (sub_nonneg.mpr (hx.2 e f adj)), mul_nonneg hb (sub_nonneg.mpr
        (hy.2 e f adj))]

private def box (I : Type*) := Set.univ.pi (fun _ : I => Icc (0 : ℝ) 1)

private def corners (I : Type*) := Set.univ.pi (fun _ : I => ({0, 1} : Set ℝ))

private lemma hull_box (I : Type*) [Finite I] : convexHull ℝ (corners I) = box I := by
  unfold corners box
  rw [convexHull_pi]; congr 1; funext i; rw [convexHull_pair, segment_eq_Icc (by norm_num)]

private lemma flip {G : SimpleGraph V} {M N : G.Subgraph} (hm : M.IsMatching) (hn :
    N.IsMatching) {e f : D (labels M) (labels N)} (adj : (difference G.lineGraph (labels M)
      (labels N)).Adj e f) : e.val ∈ labels M ↔ f.val ∉ labels M := by
  have p := e.property
  have q := f.property
  have a := fun me mf => stable hm me mf adj; have b := fun ne nf => stable hn ne nf adj; tauto

private lemma coord_mem {H : SimpleGraph E} {A B : Set E} {t : C H A B → ℝ} (t01 : t ∈ corners
    (C H A B)) (e : E) : mix H A B t e = 0 ∨ mix H A B t e = 1 := by
  by_cases d : ¬(e ∈ A ↔ e ∈ B)
  · let i : D A B := ⟨e, d⟩
    have v : t (cls H i) = 0 ∨ t (cls H i) = 1 := t01 _ (mem_univ _)
    rw [active H t i]; split_ifs <;> rcases v with h | h <;> norm_num [h]
  · rw [fixed H t (not_not.mp d)]; unfold flag; split_ifs <;> simp

private lemma sum_flip {G : SimpleGraph V} {M N : G.Subgraph} (hm : M.IsMatching) (hn :
    N.IsMatching) {e f : D (labels M) (labels N)} (h : (difference G.lineGraph (labels M)
      (labels N)).Adj e f) (t : C G.lineGraph (labels M) (labels N) →
        ℝ) : mix G.lineGraph _ _ t e + mix G.lineGraph _ _ t f = 1 := by
  rw [active _ t e, active _ t f]
  have op := flip hm hn h
  have same : cls G.lineGraph e = cls G.lineGraph f := ConnectedComponent.sound h.reachable
  rw [same]; split_ifs <;> first | tauto | ring

private lemma agree_one {H : SimpleGraph E} {A B : Set E} {t : C H A B → ℝ} {i : E} (one :
    mix H A B t i = 1) : i ∈ A ∨ i ∈ B := by
  by_contra! none
  rw [fixed H t (by simp [none.1, none.2]), flag, ite_eq_right none.1] at one; norm_num at one

private lemma corner_mem {G : SimpleGraph V} {M N : G.Subgraph} (hm : M.IsMatching) (hn :
    N.IsMatching) {t : C G.lineGraph (labels M) (labels N) →
      ℝ} (t01 : t ∈ corners _) : mix G.lineGraph _ _ t ∈ matchingPolytope G := by
  let A := labels M
  let B := labels N; let x := mix G.lineGraph A B t; let K : Set G.edgeSet := {e | x e = 1}
  have ok {e f : G.edgeSet} (xe : e ∈ K) (xf : f ∈ K) (adj : G.lineGraph.Adj e f) : False := by
    change x e = 1 at xe; change x f = 1 at xf; have p := agree_one xe; have q := agree_one xf
    have d : ¬(e ∈ A ↔ e ∈ B) := by
      intro eq; have both : e ∈ A ∧ e ∈ B := by tauto
      exact q.elim (fun mf => stable hm both.1 mf adj) (fun nf => stable hn both.2 nf adj)
    have d' : ¬(f ∈ A ↔ f ∈ B) := by
      intro eq; have both : f ∈ A ∧ f ∈ B := by tauto
      exact p.elim (fun me => stable hm me both.1 adj) (fun ne => stable hn ne both.2 adj)
    have sum := sum_flip hm hn (e := ⟨e, d⟩) (f := ⟨f, d'⟩) adj t
    change x e + x f = 1 at sum; linarith
  obtain ⟨L, hl, lk⟩ := realize K ok
  apply subset_convexHull ℝ _
  refine ⟨L, hl, ?_⟩; rw [← flag_eq, lk]; funext e; rcases coord_mem t01 e with z | o
  · have notin : e ∉ K := by change ¬ x e = 1; change x e = 0 at z; linarith
    simpa [flag, notin] using z
  · have mem : e ∈ K := o; simpa [flag, mem] using o

private lemma region_mem [Finite V] {G : SimpleGraph V} {M N : G.Subgraph} (hm : M.IsMatching)
    (hn : N.IsMatching) {t : C G.lineGraph (labels M) (labels N) →
      ℝ} (t01 : t ∈ box _) : mix G.lineGraph _ _ t ∈ matchingPolytope G := by
  let F := mix G.lineGraph (labels M) (labels N)
  have mem : F t ∈ F '' convexHull ℝ (corners _) :=
    ⟨t, (hull_box (C G.lineGraph (labels M) (labels N))).symm ▸ t01, rfl⟩
  rw [F.image_convexHull] at mem
  apply convexHull_min _ (convex_convexHull ..) mem
  rintro _ ⟨u, hu, rfl⟩; exact corner_mem hm hn hu

private def tight {G : SimpleGraph V} (A B : Set G.edgeSet) : Set (G.edgeSet → ℝ) :=
    {x | x ∈ matchingPolytope G ∧ (∀ e, (e ∈ A ↔ e ∈ B) → x e = flag A e) ∧
      ∀ e f : D A B, (difference G.lineGraph A B).Adj e f → x e + x f = 1}

private lemma tight_convex {G : SimpleGraph V} (A B : Set G.edgeSet) : Convex ℝ (tight A B) := by
  intro x hx y hy a b ha hb sum; refine ⟨(convex_convexHull ..) hx.1 hy.1 ha hb sum, ?_, ?_⟩
  · intro e same
    change a * x e + b * y e = _; rw [hx.2.1 e same, hy.2.1 e same, ← add_mul, sum, one_mul]
  · intro e f adj
    change a * x e + b * y e + (a * x f + b * y f) = 1
    linear_combination a * (hx.2.2 e f adj) + b * (hy.2.2 e f adj) + sum

private lemma tight_extreme {G : SimpleGraph V} (A B : Set G.edgeSet) : IsExtreme ℝ
    (matchingPolytope G) (tight A B) := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro x hx y hy z hz hzxy
  obtain ⟨a, b, ha, hb, sum, rfl⟩ := hzxy; have X := region_bounds hx; have Y := region_bounds hy
  have atMax {u v k : ℝ} (hu : u ≤ k) (hv : v ≤ k) (eq : a * u + b * v = k) : u = k := by
    apply le_antisymm hu
    by_contra! bad
    nlinarith [mul_pos ha (sub_pos.mpr bad), mul_nonneg hb.le (sub_nonneg.mpr hv), congrArg
      (·*k) sum]
  refine ⟨hx, ?_, ?_⟩
  · intro e same
    have eq := hz.2.1 e same; change a * x e + b * y e = flag A e at eq; by_cases mem : e ∈ A
    · simp only [flag, ite_eq_left mem] at eq ⊢; exact atMax (X.1 e).2 (Y.1 e).2 eq
    · simp only [flag, ite_eq_right mem] at eq ⊢
      by_contra bad
      have hp : 0 < x e := lt_of_le_of_ne (X.1 e).1 (Ne.symm bad)
      nlinarith [mul_pos ha hp, mul_nonneg hb.le (Y.1 e).1]
  · intro e f adj
    apply atMax (X.2 e f adj) (Y.2 e f adj)
    have eq := hz.2.2 e f adj
    change a * x e + b * y e + (a * x f + b * y f) = 1 at eq
    linarith only [eq, mul_add a (x e) (x f), mul_add b (y e) (y f)]

private lemma in_tight [Finite V] {G : SimpleGraph V} {M N : G.Subgraph} (hm : M.IsMatching)
    (hn : N.IsMatching) {t : C G.lineGraph (labels M) (labels N) →
      ℝ} (ht : t ∈ box _) : mix G.lineGraph _ _ t ∈ tight (labels M) (labels N) :=
        ⟨region_mem hm hn ht, fun _ h => fixed _ _ h, fun _ _ h => sum_flip hm hn h t⟩

private lemma constant_walk {W : Type*} {H : SimpleGraph W} {f : W → ℝ} (same : ∀
    {a b}, H.Adj a b → f a = f b) {u v : W} (p : H.Walk u v) : f u = f v := by
  induction p with
  | nil => rfl
  | cons h _ ih =>
    exact (same h).trans ih

private lemma recover {G : SimpleGraph V} {M N : G.Subgraph} (hm : M.IsMatching) (hn :
    N.IsMatching) {x : G.edgeSet → ℝ} (hx : x ∈ tight (labels M) (labels N)) : x ∈ mix G.lineGraph
      (labels M) (labels N) '' box _ := by
  classical
  let A := labels M; let B := labels N; let H := difference G.lineGraph A B
  let f (e : D A B) := if e.val ∈ A then x e else 1 - x e
  -- A tight incident pair has opposite bits: the normalized parameter is constant on it.
  have cs {e j : D A B} (h : H.Adj e j) : f e = f j := by
    have h' := hx.2.2 _ _ h; have op : e.val ∈ A ↔ j.val ∉ A := flip hm hn h
    unfold f; split_ifs <;> first | tauto | linarith
  let t : H.ConnectedComponent → ℝ := ConnectedComponent.lift f (fun _ _ p _ => constant_walk cs p)
  have get (e : D A B) : t (cls G.lineGraph e) = f e := rfl
  refine ⟨t, ?_, ?_⟩
  · intro c _; induction c using ConnectedComponent.ind with
    | h e =>
      change 0 ≤ f e ∧ f e ≤ 1
      have bound := (region_bounds hx.1).1 e; unfold f; split_ifs <;> constructor <;> linarith
  · funext e; by_cases d : ¬(e ∈ A ↔ e ∈ B)
    · let i : D A B := ⟨e, d⟩; rw [active G.lineGraph t i, get]; unfold f; split_ifs <;> ring
    · rw [fixed _ t (not_not.mp d), hx.2.1 _ (not_not.mp d)]

/-- **The face of the matching polytope spanned by two matchings.** Use the existing
minimal convex face at the midpoint of their incidence vectors: a convex extreme subset
contains this midpoint if and only if it contains both endpoints in the polytope.

Source: N. Abreu, L. Costa, C. H. do Nascimento and L. Patuzzi, *On the vertex degrees of the
skeleton of the matching polytope of a graph*, arXiv:1701.06210v2 (2017),
[Theorem 1.1, p. 3](https://arxiv.org/pdf/1701.06210v2#page=3); minimal-face formulation derived
here. -/
@[expose] public def face {G : SimpleGraph V} (M N : G.Subgraph) :=
    (matchingPolytope G).minimalConvexFace ((2:ℝ)⁻¹ • (edgeIncidence G M + edgeIncidence G N))

private lemma midpoint_mix {H : SimpleGraph E} {A B : Set E} (t : C H A B → ℝ) : midpoint ℝ
    (mix H A B t) (mix H A B (1 - t)) = midpoint ℝ (flag A) (flag B) := by
  rw [← endpointA H A B, ← endpointB H A B, ← AffineMap.map_midpoint, ← AffineMap.map_midpoint]
  congr 1; rw [midpoint_eq_smul_add, midpoint_eq_smul_add]; congr 1; abel

private lemma midpoint_tight [Finite V] {G : SimpleGraph V} {M N : G.Subgraph} (hm :
    M.IsMatching) (hn : N.IsMatching) : midpoint ℝ (edgeIncidence G M) (edgeIncidence G N) ∈ tight
      (labels M) (labels N) := by
  rw [← flag_eq, ← flag_eq, ← endpointA G.lineGraph (labels M) (labels N), ← endpointB G.lineGraph
    (labels M) (labels N)]
  apply (tight_convex _ _).midpoint_mem <;> apply in_tight hm hn <;> intro c _ <;> constructor <;>
    norm_num

/-- **Minimal face as the affine image of a cube.** Exactly one parameter in `[0,1]` is
free per connected component of the edge-supported symmetric difference. All choices occur,
independently. For identical matchings the index type is empty and this is a single point.

Source: N. Abreu, L. Costa, C. H. do Nascimento and L. Patuzzi, *On the vertex degrees of the
skeleton of the matching polytope of a graph*, arXiv:1701.06210v2 (2017),
[Theorems 1.1–1.2, p. 3](https://arxiv.org/pdf/1701.06210v2#page=3); full face and cube statement
derived here. -/
public theorem face_eq_cube [Finite V] {G : SimpleGraph V} {M N : G.Subgraph} (hm :
    M.IsMatching) (hn : N.IsMatching) : face M N = mix G.lineGraph (labels M) (labels N) ''
      (Set.univ.pi (fun _ => Icc (0 : ℝ) 1)) := by
  let A := labels M
  let B := labels N
  let P := matchingPolytope G; let mid := midpoint ℝ (edgeIncidence G M) (edgeIncidence G N)
  have fac : face M N = P.minimalConvexFace mid := by
    simp only [face, mid, P, midpoint_eq_smul_add, invOf_eq_inv]
  rw [fac]
  have hmid := midpoint_tight hm hn
  have ext : IsExtreme ℝ P (P.minimalConvexFace mid) :=
    isExtreme_minimalConvexFace (convex_convexHull ..) hmid.1
  apply Subset.antisymm
  · exact (minimalConvexFace_subset (tight_convex _ _) (tight_extreme _ _) hmid).trans
      (fun _ hx => recover hm hn hx)
  -- Reflect any cube point around the common midpoint; extremality forces it into the face.
  · rintro _ ⟨t, ht, rfl⟩; have flipBox : 1 - t ∈ box _ := by
      intro i _
      have bd := ht i (mem_univ _)
      change 0 ≤ 1 - t i ∧ 1 - t i ≤ 1; exact ⟨by linarith [bd.2], by linarith [bd.1]⟩
    apply ext.left_mem_of_mem_openSegment (region_mem hm hn ht) (region_mem hm hn flipBox)
      (P.mem_minimalConvexFace mid)
    rw [show mid = midpoint ℝ (mix G.lineGraph A B t) (mix G.lineGraph A B (1 - t)) from
      (midpoint_mix t).symm]
    exact midpoint_mem_openSegment ..

/-- **Tight constraints cutting out the face.** Within the matching polytope, fix the
common edges to one and unused edges to zero. At every incident pair of differing edges,
their total must equal one. Those conditions are sufficient as well as necessary.

Source: N. Abreu, L. Costa, C. H. do Nascimento and L. Patuzzi, *On the vertex degrees of the
skeleton of the matching polytope of a graph*, arXiv:1701.06210v2 (2017),
[§1, pp. 2–3](https://arxiv.org/pdf/1701.06210v2#page=2); face equations derived here. -/
public theorem mem_face_iff [Finite V] {G : SimpleGraph V} {M N : G.Subgraph} (hm :
    M.IsMatching) (hn : N.IsMatching) (x : G.edgeSet → ℝ) : x ∈ face M N ↔
      x ∈ matchingPolytope G ∧ (∀ e, (e ∈ labels M ↔ e ∈ labels N) → x e = edgeIncidence G M e) ∧
        ∀ e f : {i // ¬(i ∈ labels M ↔ i ∈ labels N)}, (difference G.lineGraph (labels M)
          (labels N)).Adj e f → x e + x f = 1 := by
  change x ∈ face M N ↔ x ∈ tight (labels M) (labels N)
  rw [face_eq_cube hm hn]; exact ⟨fun ⟨_, ht, hx⟩ => hx ▸ in_tight hm hn ht, recover hm hn⟩

private lemma box_direction (I : Type*) [Finite I] : (affineSpan ℝ (box I)).direction = ⊤ := by
  classical
  let _ := Fintype.ofFinite I
  let S := affineSpan ℝ (box I)
  have z : (0 : I → ℝ) ∈ S := subset_affineSpan _ _ (fun _ _ => ⟨le_rfl, zero_le_one⟩)
  apply top_unique; intro x _; rw [← Finset.univ_sum_single x]; apply Submodule.sum_mem; intro i _
  have one : Pi.single i (1:ℝ) ∈ S := by
    apply subset_affineSpan; intro j _; by_cases eq : i = j <;> simp [eq, Ne.symm]
  have b := S.vsub_mem_direction one z
  rw [vsub_eq_sub, sub_zero] at b
  convert S.direction.smul_mem (x i) b using 1; funext j; by_cases eq : i = j <;> simp [eq, Ne.symm]

/-- **Dimension of the face of two matchings.** The real dimension of the direction of its
affine span is the number of components of the edge-supported difference. No isolated
ambient vertices are counted, and there is no subtraction of one.

Source: N. Abreu, L. Costa, C. H. do Nascimento and L. Patuzzi, *On the vertex degrees of the
skeleton of the matching polytope of a graph*, arXiv:1701.06210v2 (2017),
[Theorem 1.1, p. 3](https://arxiv.org/pdf/1701.06210v2#page=3); dimension formula derived from the
cube. -/
public theorem face_dimension [Finite V] {G : SimpleGraph V} {M N : G.Subgraph} (hm :
    M.IsMatching) (hn : N.IsMatching) : Module.finrank ℝ (affineSpan ℝ (face M N)).direction =
      Nat.card (difference G.lineGraph (labels M) (labels N)).ConnectedComponent := by
  let I := C G.lineGraph (labels M) (labels N)
  let _ := Fintype.ofFinite I; let F := mix G.lineGraph (labels M) (labels N)
  have eq : face M N = F '' box I := face_eq_cube hm hn
  rw [eq, ← AffineSubspace.map_span, AffineSubspace.map_direction, box_direction,
    Submodule.map_top, LinearMap.finrank_range_of_inj (F.linear_injective_iff.mpr
      (mix_injective ..)), Module.finrank_pi, Nat.card_eq_fintype_card]

private lemma extreme_image {I J : Type*} (F : (I → ℝ) →ᵃ[ℝ] (J → ℝ)) (inj : Injective F) (S :
    Set (I → ℝ)) : (F '' S).extremePoints ℝ = F '' S.extremePoints ℝ := by
  ext y; constructor
  · intro hy
    obtain ⟨t, ht, rfl⟩ := hy.1
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    intro x hx z hz line
    apply inj
    apply hy.2 (mem_image_of_mem F hx) (mem_image_of_mem F hz)
    rw [← image_openSegment]; exact mem_image_of_mem F line
  · rintro ⟨t, ht, rfl⟩
    refine ⟨mem_image_of_mem F ht.1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ line
    rw [← image_openSegment] at line
    obtain ⟨s, hs, eq⟩ := line; exact congrArg F (ht.2 hx hz (inj eq ▸ hs))

/-- **Vertices of the minimal matching face.** The extreme points are exactly the images
of zero-one parameters. Each chooses all edges of one matching or of the other on every
component, independently; common edges stay in every vertex.

Source: N. Abreu, L. Costa, C. H. do Nascimento and L. Patuzzi, *On the vertex degrees of the
skeleton of the matching polytope of a graph*, arXiv:1701.06210v2 (2017),
[§1, pp. 2–3](https://arxiv.org/pdf/1701.06210v2#page=3); all componentwise recombinations derived
here. -/
public theorem face_vertices [Finite V] {G : SimpleGraph V} {M N : G.Subgraph} (hm :
    M.IsMatching) (hn : N.IsMatching) : (face M N).extremePoints ℝ =
      mix G.lineGraph (labels M) (labels N) '' (Set.univ.pi fun _ => ({0, 1} : Set ℝ)) := by
  rw [face_eq_cube hm hn, extreme_image _ (mix_injective ..), extremePoints_pi]
  simp only [Set.extremePoints_Icc zero_le_one]

open Classical in
private def boolCorner (I : Type*) : (I → Bool) ≃ corners I where
  toFun f := ⟨fun i => if f i then 1 else 0, fun i _ => by cases eq : f i <;> simp [eq]⟩
  invFun p i := decide (p.val i = 1)
  left_inv f := by funext i; cases eq : f i <;> simp [eq]
  right_inv p := by
    apply Subtype.ext
    funext i
    have h : p.val i = 0 ∨ p.val i = 1 := p.property _ (mem_univ _)
    rcases h with h | h <;> simp [h]

/-- **Number of vertices of the minimal face.** If `c` edge-bearing components differ,
there are exactly `2^c` extreme points. In particular identical endpoints yield one vertex,
not an empty face.

Source: N. Abreu, L. Costa, C. H. do Nascimento and L. Patuzzi, *On the vertex degrees of the
skeleton of the matching polytope of a graph*, arXiv:1701.06210v2 (2017),
[Theorem 1.1, p. 3](https://arxiv.org/pdf/1701.06210v2#page=3); full vertex count derived here. -/
public theorem vertex_count [Finite V] {G : SimpleGraph V} {M N : G.Subgraph} (hm :
    M.IsMatching) (hn : N.IsMatching) : Nat.card ((face M N).extremePoints ℝ) =
      2 ^ Nat.card (difference G.lineGraph (labels M) (labels N)).ConnectedComponent := by
  rw [face_vertices hm hn]
  let I := C G.lineGraph (labels M) (labels N)
  let F := mix G.lineGraph (labels M) (labels N)
  change Nat.card (F '' corners I) = _
  rw [← Nat.card_congr (Equiv.Set.imageOfInjOn F _ (mix_injective ..).injOn), ← Nat.card_congr
    (boolCorner I), Nat.card_fun]
  simp [I]

/-- **Matching-polytope adjacency by connected symmetric difference.** Two incidence
vectors span a one-dimensional minimal face exactly when the differing edges are connected
through shared endpoints. The empty difference is not connected, so no separate distinctness
hypothesis is needed. This is a criterion for polytope adjacency, not for shortest paths.

Source: N. Abreu, L. Costa, C. H. do Nascimento and L. Patuzzi, *On the vertex degrees of the
skeleton of the matching polytope of a graph*, arXiv:1701.06210v2 (2017),
[Thms. 1.1–1.2, p. 3](https://arxiv.org/pdf/1701.06210v2#page=3). -/
public theorem adjacent_iff [Finite V] {G : SimpleGraph V} {M N : G.Subgraph} (hm :
    M.IsMatching) (hn : N.IsMatching) : Module.finrank ℝ (affineSpan ℝ (face M N)).direction = 1 ↔
      (difference G.lineGraph (labels M) (labels N)).Connected := by
  rw [face_dimension hm hn, card_connectedComponent_eq_one_iff]

private lemma point_mem {G : SimpleGraph V} {M : G.Subgraph} (hm : M.IsMatching) :
    edgeIncidence G M ∈ matchingPolytope G := subset_convexHull ℝ _ ⟨M, hm, rfl⟩

private lemma face_ext {G : SimpleGraph V} {M N : G.Subgraph} (hm : M.IsMatching) (hn :
    N.IsMatching) : IsExtreme ℝ (matchingPolytope G) (face M N) := by
  apply isExtreme_minimalConvexFace (convex_convexHull ..)
  rw [← invOf_eq_inv, ← midpoint_eq_smul_add]
  exact (convex_convexHull ..).midpoint_mem (point_mem hm) (point_mem hn)

private lemma box_segment (I : Type*) [Nonempty I] [Subsingleton I] : box I = segment ℝ 1 0 := by
  apply Subset.antisymm
  · intro t ht
    obtain ⟨i⟩ := ‹Nonempty I›
    have h := ht i (mem_univ _)
    refine ⟨t i, 1 - t i, h.1, sub_nonneg.mpr h.2, by ring, ?_⟩
    funext j; have eq := Subsingleton.elim j i; subst j; simp
  · rintro _ ⟨a, b, ha, _, hab, rfl⟩ i _
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, mul_one,
      mul_zero, add_zero, mem_Icc]
    constructor <;> linarith

/-- **The segment itself is a polytope edge.** For distinct incidence vectors the closed
segment joining them is an extreme subset of the matching polytope if and only if the
difference is connected through edge incidences. This uses geometric extremality in the
ambient matching polytope, not a combinatorial definition of adjacency.

Source: N. Abreu, L. Costa, C. H. do Nascimento and L. Patuzzi, *On the vertex degrees of the
skeleton of the matching polytope of a graph*, arXiv:1701.06210v2 (2017),
[Theorem 1.1, p. 3](https://arxiv.org/pdf/1701.06210v2#page=3), adjacency in the skeleton. -/
public theorem segment_extreme_iff [Finite V] {G : SimpleGraph V} {M N : G.Subgraph} (hm :
    M.IsMatching) (hn : N.IsMatching)
      (distinct : edgeIncidence G M ≠ edgeIncidence G N) : IsExtreme ℝ (matchingPolytope G)
        (segment ℝ (edgeIncidence G M) (edgeIncidence G N)) ↔
          (difference G.lineGraph (labels M) (labels N)).Connected := by
  let x := edgeIncidence G M
  let y := edgeIncidence G N
  let I := C G.lineGraph (labels M) (labels N)
  let F := mix G.lineGraph (labels M) (labels N)
  have fx : F 1 = x := endpointA ..; have fy : F 0 = y := endpointB ..
  have seg := image_segment ℝ F 1 0; rw [fx, fy] at seg
  have feq : face M N = F '' box I := face_eq_cube hm hn
  constructor
  · intro h; have le : face M N ⊆ segment ℝ x y := by
      apply minimalConvexFace_subset (convex_segment ..) h
      rw [← invOf_eq_inv, ← midpoint_eq_smul_add]; exact midpoint_mem_segment ..
    have rev : segment ℝ x y ⊆ face M N := by
      rw [← seg, feq]
      apply image_mono
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩ i _
      change 0 ≤ a * 1 + b * 0 ∧ a * 1 + b * 0 ≤ 1; constructor <;> linarith
    apply (adjacent_iff hm hn).mp
    rw [le.antisymm rev, direction_affineSpan, vectorSpan_segment, finrank_span_singleton]
    exact sub_ne_zero.mpr distinct.symm
  · intro h
    let _ : Subsingleton I := h.preconnected.subsingleton_connectedComponent
    let _ : Nonempty I := h.nonempty.map (difference G.lineGraph (labels M)
      (labels N)).connectedComponentMk
    have eq : face M N = segment ℝ x y := by rw [feq, box_segment I, seg]
    exact eq ▸ face_ext hm hn

/-- **Count edge-bearing components from two finite edge sets.** Form the induced line
graph on their symmetric difference and count its connected components. This calculation
uses adjacency tests and finite reachability, without constructing real vectors or faces.

Source: N. Abreu, L. Costa, C. H. do Nascimento and L. Patuzzi, *On the vertex degrees of the
skeleton of the matching polytope of a graph*, arXiv:1701.06210v2 (2017),
[Theorems 1.1–1.2, p. 3](https://arxiv.org/pdf/1701.06210v2#page=3); finite component counter. -/
@[expose] public def componentCount [Fintype V] [DecidableEq V] (G :
    SimpleGraph V) [DecidableRel G.Adj] (A B : Finset G.edgeSet) : ℕ := by
  let S := {e : G.edgeSet | ¬(e ∈ A ↔ e ∈ B)}
  let _ : DecidablePred (· ∈ S) := fun e => inferInstanceAs (Decidable (¬(e ∈ A ↔ e ∈ B)))
  let _ : DecidableRel G.lineGraph.Adj := fun e f => decidable_of_iff _ (lineGraph_adj_iff_exists
    (e₁ := e) (e₂ := f)).symm
  exact Fintype.card (G.lineGraph.induce S).ConnectedComponent

/-- **Correctness of the discrete face dimension counter.** If the two supplied finite
sets are precisely the labels of two matchings, the computed number is the affine dimension
of their minimal face. A count of one therefore recognizes a polytope edge.

Source: N. Abreu, L. Costa, C. H. do Nascimento and L. Patuzzi, *On the vertex degrees of the
skeleton of the matching polytope of a graph*, arXiv:1701.06210v2 (2017),
[Theorem 1.1, p. 3](https://arxiv.org/pdf/1701.06210v2#page=3); counted-component refinement derived
here. -/
public theorem componentCount_eq [Fintype V] [DecidableEq V] {G :
    SimpleGraph V} [DecidableRel G.Adj] (A B : Finset G.edgeSet) {M N : G.Subgraph}
      (hm : M.IsMatching) (hn : N.IsMatching) (ha : (A : Set G.edgeSet) =
        labels M) (hb : (B : Set G.edgeSet) = labels N) : componentCount G A B =
          Module.finrank ℝ (affineSpan ℝ (face M N)).direction := by
  rw [face_dimension hm hn, ← ha, ← hb]
  let S := {e : G.edgeSet | ¬(e ∈ A ↔ e ∈ B)}
  let _ : DecidablePred (· ∈ S) := fun e => inferInstanceAs (Decidable (¬(e ∈ A ↔ e ∈ B)))
  let _ : DecidableRel G.lineGraph.Adj := fun e f => decidable_of_iff _ (lineGraph_adj_iff_exists
    (e₁ := e) (e₂ := f)).symm
  let H := G.lineGraph.induce S
  change Fintype.card H.ConnectedComponent = Nat.card H.ConnectedComponent
  exact Nat.card_eq_fintype_card.symm

open scoped symmDiff

private abbrev delta {G : SimpleGraph V} (M N : G.Subgraph) := M.spanningCoe ∆ N.spanningCoe

private lemma diff_adj {G : SimpleGraph V} {M N : G.Subgraph} {u v : V} :
    (delta M N).Adj u v ↔ ¬(M.Adj u v ↔ N.Adj u v) := by
  simp only [delta, symmDiff_def, sup_adj, sdiff_adj, Subgraph.spanningCoe_adj]; tauto

private lemma edge_label {G : SimpleGraph V} {M N : G.Subgraph} {u v : V} (h :
    (delta M N).Adj u v) : ∃ e : D (labels M) (labels N), e.val.val = s(u, v) := by
  have diff := diff_adj.mp h; have hg : G.Adj u v := by
    by_cases m : M.Adj u v
    · exact M.adj_sub m
    · exact N.adj_sub (by tauto)
  exact ⟨⟨⟨s(u, v), hg⟩, diff⟩, rfl⟩

private lemma endpoint_reach {G : SimpleGraph V} {M N : G.Subgraph} (e : D (labels M)
    (labels N)) {u v : V} (hu : u ∈ e.val.val) (hv : v ∈ e.val.val) : (delta M N).Reachable u v :=
      by
  by_cases eq : u = v; · exact eq ▸ Reachable.rfl
  obtain ⟨a, pa⟩ := Sym2.mem_iff_exists.mp hu
  rw [pa, Sym2.mem_iff] at hv; have av : v = a := hv.resolve_left (Ne.symm eq); subst a
  apply Adj.reachable
  apply diff_adj.mpr
  have q := e.property
  change ¬(e.val.val ∈ M.edgeSet ↔ e.val.val ∈ N.edgeSet) at q; rw [pa] at q; exact q

private lemma chain_edges {G : SimpleGraph V} {M N : G.Subgraph} {e f : D (labels M)
    (labels N)} {u : V} (a : u ∈ e.val.val) (b : u ∈ f.val.val) : (difference G.lineGraph
      (labels M) (labels N)).Reachable e f := by
  by_cases eq : e = f; · exact eq ▸ Reachable.rfl
  apply Adj.reachable; exact lineGraph_adj_iff_exists.mpr ⟨fun h => eq (Subtype.ext h), u, a, b⟩

private lemma vertex_to_edges {G : SimpleGraph V} {M N : G.Subgraph} {u v : V} (p :
    (delta M N).Walk u v) (e f : D (labels M) (labels N)) (ue : u ∈ e.val.val)
      (vf : v ∈ f.val.val) : (difference G.lineGraph (labels M) (labels N)).Reachable e f := by
  induction p generalizing e with
  | nil => exact chain_edges ue vf
  | cons h _ ih =>
    obtain ⟨i, hi⟩ := edge_label h
    exact (chain_edges ue (hi ▸ Sym2.mem_mk_left ..)).trans (ih i (hi ▸ Sym2.mem_mk_right ..) vf)

private lemma edges_to_vertex {G : SimpleGraph V} {M N : G.Subgraph} {e f : D (labels M)
    (labels N)} (p : (difference G.lineGraph (labels M) (labels N)).Walk e f) {u v : V}
      (ue : u ∈ e.val.val) (vf : v ∈ f.val.val) : (delta M N).Reachable u v := by
  induction p generalizing u with
  | nil => exact endpoint_reach _ ue vf
  | cons h _ ih =>
    obtain ⟨_, x, hx, hy⟩ := lineGraph_adj_iff_exists.mp h
    exact (endpoint_reach _ ue hx).trans (ih hy vf)

private lemma endpoint_support {G : SimpleGraph V} {M N : G.Subgraph} {u : V} : u ∈
    (delta M N).support ↔ ∃ e : D (labels M) (labels N), u ∈ e.val.val := by
  rw [mem_support]; constructor
  · rintro ⟨v, h⟩; obtain ⟨e, eq⟩ := edge_label h; exact ⟨e, eq ▸ Sym2.mem_mk_left ..⟩
  · rintro ⟨e, mem⟩
    obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp mem
    refine ⟨v, diff_adj.mpr ?_⟩
    have q := e.property
    change ¬(e.val.val ∈ M.edgeSet ↔ e.val.val ∈ N.edgeSet) at q; rw [hv] at q; exact q

private lemma some_end {G : SimpleGraph V} {M N : G.Subgraph} (e : D (labels M) (labels N)) :
    ∃ x, x ∈ e.val.val := by
  generalize e.val.val = t
  induction t using Sym2.ind with
  | _ u v => exact ⟨u, Sym2.mem_mk_left ..⟩

/-- **Adjacency on the original vertex labels.** The segment has one-dimensional minimal
face exactly when the edge symmetric difference is nonempty and all vertices incident to its
edges are mutually reachable in that difference. Isolated vertices of the ambient graph
are not included in the connectivity requirement.

Source: N. Abreu, L. Costa, C. H. do Nascimento and L. Patuzzi, *On the vertex degrees of the
skeleton of the matching polytope of a graph*, arXiv:1701.06210v2 (2017),
[Theorem 1.1, p. 3](https://arxiv.org/pdf/1701.06210v2#page=3), connected symmetric difference. -/
public theorem adjacent_iff_support [Finite V] {G : SimpleGraph V} {M N : G.Subgraph} (hm :
    M.IsMatching) (hn : N.IsMatching) : Module.finrank ℝ (affineSpan ℝ (face M N)).direction = 1 ↔
    let H := M.spanningCoe ∆ N.spanningCoe
    H.support.Nonempty ∧ ∀ u ∈ H.support, ∀ v ∈ H.support, H.Reachable u v := by
  rw [adjacent_iff hm hn]; constructor
  · intro h
    obtain ⟨e⟩ := h.nonempty
    obtain ⟨u, hu⟩ := some_end e
    refine ⟨⟨u, endpoint_support.mpr ⟨e, hu⟩⟩, ?_⟩
    intro x hx y hy
    obtain ⟨i, hi⟩ := endpoint_support.mp hx
    obtain ⟨j, hj⟩ := endpoint_support.mp hy
    obtain ⟨p⟩ := h.preconnected i j; exact edges_to_vertex p hi hj
  · rintro ⟨⟨u, hu⟩, h⟩
    obtain ⟨e, _⟩ := endpoint_support.mp hu
    rw [connected_iff]
    refine ⟨?_, ⟨e⟩⟩
    intro i j
    obtain ⟨x, hx⟩ := some_end i
    obtain ⟨y, hy⟩ := some_end j
    obtain ⟨p⟩ := h x (endpoint_support.mpr ⟨i, hx⟩) y (endpoint_support.mpr ⟨j, hy⟩)
    exact vertex_to_edges p i j hx hy

/-- **Alternation of the connected difference.** In fact every symmetric-difference
component alternates relative to the first matching: of two different difference edges at
one vertex, exactly one belongs to the first matching. Consequently branching cannot occur.

Source: N. Abreu, L. Costa, C. H. do Nascimento and L. Patuzzi, *On the vertex degrees of the
skeleton of the matching polytope of a graph*, arXiv:1701.06210v2 (2017),
[Theorem 1.2 and the note after it, p. 3](https://arxiv.org/pdf/1701.06210v2#page=3). -/
public theorem alternating {G : SimpleGraph V} {M N : G.Subgraph} (hm : M.IsMatching) (hn :
    N.IsMatching) : (M.spanningCoe ∆ N.spanningCoe).IsAlternating M.spanningCoe := by
  intro u v w ne uv uw
  have p := diff_adj.mp uv; have q := diff_adj.mp uw; change M.Adj u v ↔ ¬M.Adj u w
  have a (m : M.Adj u v) (m' : M.Adj u w) := ne (hm.eq_of_adj_left m m')
  have b (n : N.Adj u v) (n' : N.Adj u w) := ne (hn.eq_of_adj_left n n'); tauto

/-- **Incidence vectors are genuine polytope vertices.** A matching gives an extreme point,
not merely a generator in a convex-hull presentation. In a nontrivial convex decomposition
every zero or one coordinate forces the same coordinate on both sides.

Source: N. Abreu, L. Costa, C. H. do Nascimento and L. Patuzzi, *On the vertex degrees of the
skeleton of the matching polytope of a graph*, arXiv:1701.06210v2 (2017),
[§1, pp. 2–3](https://arxiv.org/pdf/1701.06210v2#page=3), vertices of the matching polytope. -/
public theorem incidence_extreme {G : SimpleGraph V} {M : G.Subgraph} (hm : M.IsMatching) :
    edgeIncidence G M ∈ (matchingPolytope G).extremePoints ℝ := by
  refine ⟨point_mem hm, ?_⟩; intro x hx y hy line; obtain ⟨a, b, ha, hb, sum, eq⟩ := line; funext e
  have X := (region_bounds hx).1 e; have Y := (region_bounds hy).1 e; have val := congrFun eq e
  change a * x e + b * y e = flag (labels M) e at val; change x e = flag (labels M) e
  by_cases mem : e ∈ labels M
  · simp only [flag, ite_eq_left mem] at val ⊢
    apply le_antisymm X.2
    by_contra! bad; nlinarith [mul_pos ha (sub_pos.mpr bad), mul_nonneg hb.le (sub_nonneg.mpr Y.2)]
  · simp only [flag, ite_eq_right mem] at val ⊢
    by_contra ne
    have hp := lt_of_le_of_ne X.1 (Ne.symm ne); nlinarith [mul_pos ha hp, mul_nonneg hb.le Y.1]

end
end SimpleGraph.MatchingFace
