/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.VertexTransitive
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.Ring

/-!
# Graph magnitude and projection onto a separator

All distances may be infinite. Calculations take place over rational functions in a formal
variable, rather than at a numerical similarity parameter that might make the matrix singular.
-/

namespace SimpleGraph.Magnitude

open Matrix Finset
variable {V : Type*} (G : SimpleGraph V)

private noncomputable def decay {R : Type*} [MonoidWithZero R] (q : R) (d : ℕ∞) : R :=
  if d = ⊤ then 0 else q ^ d.toNat
private lemma decay_add {R : Type*} [MonoidWithZero R] (q : R) (d e : ℕ∞) :
    decay q (d + e) = decay q d * decay q e := by
  induction d using ENat.recTopCoe <;> induction e using ENat.recTopCoe <;>
    simp [decay, ← Nat.cast_add, pow_add]

/-- **Graph similarity matrix.** The entry at two vertices is $q^{d(x, y)}$ when they
are in the same component, and zero otherwise, including when $q=1$. The entries are
defined before specializing the coefficient ring or assuming the vertex set is finite.

Source: Tom Leinster, [*The magnitude of a graph*, §2, p. 4](https://arxiv.org/pdf/1401.4623v2#page=4). -/
public noncomputable def similarity {R : Type*} [MonoidWithZero R] (q : R) : Matrix V V R :=
  .of fun x y => decay q (G.edist x y)

/-- **Similarity at a known finite distance.** If the extended graph distance equals a
natural number $n$, the similarity entry is exactly $q^n$, in any coefficient monoid with zero.

Source: Leinster, [§2, p. 4](https://arxiv.org/pdf/1401.4623v2#page=4), for the entries of the graph similarity matrix. -/
public theorem similarity_of_edist {R : Type*} [MonoidWithZero R] (q : R) {x y : V} {n : ℕ}
    (h : G.edist x y = n) : similarity G q x y = q ^ n := by simp [similarity, decay, h]

private abbrev Q := RatFunc ℚ
private noncomputable abbrev K := similarity G (RatFunc.X : Q)
private lemma symm (x y : V) : K G x y = K G y x :=
  congrArg (decay (RatFunc.X : Q)) (G.edist_comm (u := x) (v := y))
private lemma kernel_top {x y : V} (eq : G.edist x y = ⊤) : K G x y = 0 := by
  simp [K, similarity, decay, eq]

private lemma map_decay {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (q : R) (d : ℕ∞) :
    f (decay q d) = decay (f q) d := by classical unfold decay; split <;> simp
private lemma zero_decay (d : ℕ∞) : decay (0 : ℚ) d = if d = 0 then 1 else 0 := by
  induction d using ENat.recTopCoe with
  | top => simp [decay]
  | coe n => cases n <;> simp [decay]

/-- **Every submatrix on distinct sampled vertices is nonsingular.** With the formal
parameter in $\mathbb Q(q)$ the similarity matrix restricted to any finite injective
family of vertices has nonzero determinant, even in an infinite ambient graph.

Sources:
- Leinster, [*The magnitude of a graph*, §2, before Definition 2.1, p. 4](https://arxiv.org/pdf/1401.4623v2#page=4),
  specializes at zero to obtain the identity matrix. The same argument works on any finite
  injective sample, without requiring a finite ambient graph.
- In the real-scale setting, Leinster, [*The magnitude of metric spaces*, Proposition 2.2.6(i),
  p. 13](https://arxiv.org/pdf/1012.5857v3#page=13), proves invertibility for all but finitely many positive scales.
  This is distinct from invertibility over the field of rational functions. -/
public theorem det_submatrix_ne_zero {U : Type*} [Fintype U] [DecidableEq U] (e : U ↪ V) :
    ((similarity G (RatFunc.X : RatFunc ℚ)).submatrix e e).det ≠ 0 := by
  classical
  let P := (similarity G (Polynomial.X : Polynomial ℚ)).submatrix e e
  have maps {R : Type} [CommRing R] (f : Polynomial ℚ →+* R) :
      P.map f = (similarity G (f Polynomial.X)).submatrix e e := by
    ext i j; exact map_decay f Polynomial.X _
  have constant : P.map (Polynomial.evalRingHom (0 : ℚ)) = 1 := by
    rw [maps]; ext i j; simp [similarity, zero_decay, Matrix.one_apply, e.injective.eq_iff]
  have nonzero : P.det ≠ 0 := by
    intro z; have h := (Polynomial.evalRingHom (0 : ℚ)).map_det P
    change _ = (P.map _).det at h; rw [constant, z, map_zero, det_one] at h; exact zero_ne_one h
  let f := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  have embed : f Polynomial.X = RatFunc.X := rfl
  rw [← embed, ← maps]; change (f.mapMatrix P).det ≠ 0
  rw [← f.map_det]; exact RatFunc.algebraMap_ne_zero nonzero

variable [Fintype V]

/-- **Magnitude weighting.** This rational-function vector gives the unique assignment
of vertex weights whose similarity-weighted sum as seen from each vertex is one.

Source: Leinster, [§2, weighting equations and Lemma 2.3, pp. 4–5](https://arxiv.org/pdf/1401.4623v2#page=5). -/
public noncomputable def weighting : V → RatFunc ℚ := by
  classical exact (K G)⁻¹ *ᵥ 1

/-- **Magnitude of a finite graph.** Sum its vertex weights over $\mathbb Q(q)$; equivalently
this sums all entries of the inverse similarity matrix. No connectivity is assumed.

Source: Leinster, [Definition 2.1 and Lemma 2.3, pp. 4–5](https://arxiv.org/pdf/1401.4623v2#page=4). -/
@[expose] public noncomputable def magnitude : RatFunc ℚ := ∑ x, weighting G x

/-- **Weighting equations determine every vertex weight.** A candidate weighting is the
magnitude weighting exactly when all its row sums against the similarity matrix are one.

Source: Leinster, [Lemma 2.3, p. 5](https://arxiv.org/pdf/1401.4623v2#page=5). -/
public theorem weighting_iff (f : V → RatFunc ℚ) :
    f = weighting G ↔ ∀ x, ∑ y, similarity G RatFunc.X x y * f y = 1 := by
  classical
  have unit : IsUnit (K G).det :=
    isUnit_iff_ne_zero.mpr (det_submatrix_ne_zero G (Function.Embedding.refl V))
  have eq : K G *ᵥ weighting G = 1 := by
    rw [weighting, mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
  constructor
  · rintro rfl x; exact congrFun eq x
  · intro h; apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr unit)
    exact (funext h).trans eq.symm

variable (S : Finset V)
-- A finite set with the ambient distance, which need not equal its induced graph distance.
private noncomputable def wSub : S → Q := by
  classical exact ((K G).submatrix (Subtype.val : S → V) (Subtype.val : S → V))⁻¹ *ᵥ 1
private noncomputable def wt (x : V) : Q := by
  classical exact if h : x ∈ S then wSub G S ⟨x, h⟩ else 0
private noncomputable def pot (f : V → Q) (x : V) := ∑ y, K G x y * f y
omit [Fintype V] in
private lemma wt_off {x : V} (h : x ∉ S) : wt G S x = 0 := by simp [wt, h]
private lemma sum_restrict (f : V → Q) (off : ∀ x ∉ S, f x = 0) : (∑ i : S, f i) = ∑ x, f x := by
  rw [Finset.sum_coe_sort]; exact sum_subset (subset_univ _) (fun j _ hj => off j hj)
omit [Fintype V] in
private lemma wSub_eq : ((K G).submatrix (Subtype.val : S → V) (Subtype.val : S → V)) *ᵥ
    wSub G S = 1 := by
  classical
  let N := (K G).submatrix (Subtype.val : S → V) (Subtype.val : S → V)
  have unit : IsUnit N.det :=
    isUnit_iff_ne_zero.mpr (det_submatrix_ne_zero G (Function.Embedding.subtype _))
  rw [wSub, mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]

private lemma wt_eq_one {x : V} (hx : x ∈ S) : pot G (wt G S) x = 1 := by
  classical
  have eq := congrFun (wSub_eq G S) ⟨x, hx⟩
  change ∑ j : S, K G x j * wSub G S j = 1 at eq
  unfold pot
  rw [← sum_restrict S (fun j => K G x j * wt G S j)
    (fun j hj => by rw [wt_off G S hj, mul_zero])]
  simpa only [wt, dite_eq_left (Subtype.prop _)] using eq

private lemma wt_total (A : Finset V) (x : V) :
    pot G (wt G A) x = ∑ v : A, K G x v * wSub G A v := by
  unfold pot; rw [← sum_restrict A (fun j => K G x j * wt G A j)
    (fun j hj => by rw [wt_off G A hj, mul_zero])]; simp [wt]

private lemma reproduce {A C : Finset V} (sub : C ⊆ A) (x : V) (z : C → Q)
    (h : ∀ v ∈ A, K G x v = ∑ u : C, z u * K G u v) : pot G (wt G A) x = ∑ u, z u := by
  classical
  rw [wt_total]; simp_rw [h _ (Subtype.prop _), Finset.sum_mul]; rw [sum_comm]
  apply sum_congr rfl; intro u _
  simp only [mul_assoc, ← mul_sum, ← wt_total, wt_eq_one G A (sub u.prop), mul_one]

omit [Fintype V] in
private lemma interpolate (C : Finset V) (x : V) :
    ∃ z : C → Q, ∀ v : C, K G x v = ∑ u : C, z u * K G u v := by
  classical
  let N := (K G).submatrix (Subtype.val : C → V) (Subtype.val : C → V)
  have unit : IsUnit N.det :=
    isUnit_iff_ne_zero.mpr (det_submatrix_ne_zero G (Function.Embedding.subtype _))
  let f (v : C) := K G x v
  refine ⟨N⁻¹ *ᵥ f, fun v => ?_⟩
  have h : N *ᵥ (N⁻¹ *ᵥ f) = f := by rw [mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
  change f v = _; rw [← congrFun h v]; apply sum_congr rfl; intro u _
  change K G v u * _ = _ * K G u v; rw [symm G (v:V) u, mul_comm]

private lemma gate_weights [DecidableEq V] (A B : Finset V) (cover : A ∪ B = univ)
    (gates : ∀ b ∈ B, (∀ a ∈ A, K G a b = 0) ∨ ∃ c ∈ A ∩ B,
      ∀ a ∈ A, K G a b = K G a c * K G c b) :
    weighting G = wt G A + wt G B - wt G (A ∩ B) := by
  classical
  let C := A ∩ B
  have ca : C ⊆ A := inter_subset_left; have cb : C ⊆ B := inter_subset_right
  have left (a : V) (ha : a ∈ A) : pot G (wt G B) a = pot G (wt G C) a := by
    obtain ⟨z, h⟩ := interpolate G C a
    have formula (b : V) (hb : b ∈ B) : K G a b = ∑ u : C, z u * K G u b := by
      rcases gates b hb with none | ⟨c, hc, hg⟩
      · simp only [none _ ha, none _ (ca (Subtype.prop _)), mul_zero, sum_const_zero]
      · rw [hg a ha, h ⟨c, hc⟩, sum_mul]; apply sum_congr rfl; intro u _
        rw [hg u (ca u.prop), mul_assoc]
    rw [reproduce G cb a z formula,
      reproduce G (Subset.rfl : C ⊆ C) a z (fun v hv => formula v (cb hv))]
  have right (b : V) (hb : b ∈ B) : pot G (wt G A) b = pot G (wt G C) b := by
    rcases gates b hb with none | ⟨c, hc, hg⟩
    · rw [wt_total, wt_total]
      simp only [symm G b, none _ (Subtype.prop _), none _ (ca (Subtype.prop _)),
        zero_mul, sum_const_zero]
    · have fact (T : Finset V) (sub : T ⊆ A) (ct : c ∈ T) : pot G (wt G T) b = K G c b := by
        rw [wt_total]; calc
          _ = K G c b * ∑ v : T, K G c v * wSub G T v := by
            rw [mul_sum]; apply sum_congr rfl; intro v _
            rw [symm G b v, hg v (sub v.prop), symm G (v : V) c]; ring
          _ = _ := by rw [← wt_total, wt_eq_one G T ct, mul_one]
      rw [fact A Subset.rfl (ca hc), fact C ca hc]
  symm; apply (weighting_iff G _).mpr; intro x
  change (∑ y, K G x y * ((wt G A y + wt G B y) - wt G C y)) = 1
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  change pot G (wt G A) x + pot G (wt G B) x - pot G (wt G C) x = 1
  have mem : x ∈ A ∪ B := cover ▸ mem_univ _
  rcases mem_union.mp mem with h | h
  · rw [left x h, wt_eq_one G A h]; ring
  · rw [right x h, wt_eq_one G B h]; ring

/-- **Isometric induced subgraph.** Between vertices of the given set, the induced graph
has the same extended shortest-path distances as the ambient graph. This means existence
of an internal shortest route for each pair of vertices reachable in the ambient graph, not that
every shortest route stays in the set; disconnected pairs stay disconnected.

Source: Leinster, [Definition 4.2, p. 10](https://arxiv.org/pdf/1401.4623v2#page=10),
where this property is called convexity. -/
public def IsometricSet (A : Finset V) : Prop := ∀ x y : A,
  (G.induce (A : Set V)).edist x y = G.edist x.val y.val

omit [Fintype V] in
private lemma induced_wt (A : Finset V) (iso : IsometricSet G A) :
    wSub G A = weighting (G.induce (A : Set V)) := by
  classical
  have eq : (K G).submatrix (Subtype.val : A → V) (Subtype.val : A → V) =
      K (G.induce (A : Set V)) := by
    ext x y; exact congrArg (decay _) (iso x y).symm
  apply (weighting_iff _ _).mpr; intro x
  change (K (G.induce (A : Set V)) *ᵥ wSub G A) x = 1
  rw [← eq]; exact congrFun (wSub_eq G A) x

private lemma induced_total (A : Finset V) (iso : IsometricSet G A) :
    ∑ v, wt G A v = magnitude (G.induce (A : Set V)) := by
  rw [← sum_restrict A _ (fun _ => wt_off G A), magnitude, ← induced_wt G A iso]; simp [wt]

section Separation
variable [DecidableEq V] (A B : Finset V)

/-- **Induced graph decomposition.** All vertices are in one of the two sets and each
edge has both ends together in at least one set. In particular there is no edge directly
from the exclusive part of one set to the exclusive part of the other.

Source: Leinster, [§4, Lemmas 4.3–4.4, pp. 10–11](https://arxiv.org/pdf/1401.4623v2#page=10),
using the two induced subgraphs for the union. -/
@[expose] public def Decomposes : Prop := A ∪ B = univ ∧
  ∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)

private lemma shore (h : Decomposes G A B) (iso : IsometricSet G (A ∩ B)) : IsometricSet G A := by
  let D := G.induce (A : Set V)
  have smaller (u v : ↥(A ∩ B)) :
      D.edist ⟨u.val, (mem_inter.mp u.prop).1⟩ ⟨v.val, (mem_inter.mp v.prop).1⟩ ≤
      G.edist u.val v.val := by
    rw [← iso u v]
    exact (G.induceHomOfLE (s := (↑(A ∩ B) : Set V)) (s' := A)
      (fun _ hx => (mem_inter.mp hx).1)).toHom.edist_le u v
  have bound {x y : V} (p : G.Walk x y) (hy : y ∈ A) :
      (∀ hx : x ∈ A, D.edist ⟨x, hx⟩ ⟨y, hy⟩ ≤ p.length) ∧
      (x ∉ A → ∃ c : ↥(A ∩ B),
        G.edist x c + D.edist ⟨c.val, (mem_inter.mp c.prop).1⟩ ⟨y, hy⟩ ≤ p.length) := by
    induction p with
    | nil => exact ⟨fun _ => by simp, fun no => (no hy).elim⟩
    | @cons x z y e p ih =>
      have tail := ih hy
      have step : G.edist x z = 1 := edist_eq_one_iff_adj.mpr e
      have len : ((p.cons e).length : ℕ∞) = 1 + p.length := by simp [add_comm]
      constructor
      · intro hx; by_cases hz : z ∈ A
        · have edge : D.Adj ⟨x, hx⟩ ⟨z, hz⟩ := e
          exact (D.edist_triangle (v := ⟨z, hz⟩)).trans
            (len ▸ add_le_add (edist_eq_one_iff_adj.mpr edge).le (tail.1 hz))
        · obtain ⟨c, hc⟩ := tail.2 hz
          have xb := ((h.2 _ _ e).resolve_left (fun u => hz u.2)).1
          let u : ↥(A ∩ B) := ⟨x, mem_inter.mpr ⟨hx, xb⟩⟩
          have first := (smaller u c).trans (G.edist_triangle (v := z)); rw [step] at first
          calc
            _ ≤ D.edist ⟨x, hx⟩ ⟨c.val, (mem_inter.mp c.prop).1⟩ + _ := D.edist_triangle
            _ ≤ (1 + G.edist z c) + _ := add_le_add first le_rfl
            _ ≤ _ := by rw [add_assoc, len]; exact add_le_add le_rfl hc
      · intro hx; by_cases hz : z ∈ A
        · have zb := ((h.2 _ _ e).resolve_left (fun u => hx u.1)).2
          refine ⟨⟨z, mem_inter.mpr ⟨hz, zb⟩⟩, ?_⟩; change G.edist x z + _ ≤ _
          rw [step, len]; exact add_le_add le_rfl (tail.1 hz)
        · obtain ⟨c, hc⟩ := tail.2 hz; refine ⟨c, ?_⟩
          calc
            _ ≤ (G.edist x z + G.edist z c) + _ := add_le_add G.edist_triangle le_rfl
            _ ≤ _ := by rw [step, add_assoc, len]; exact add_le_add le_rfl hc
  intro x y; apply le_antisymm
  · apply le_iInf; intro p; exact (bound p y.prop).1 x.prop
  · exact (SimpleGraph.Embedding.induce (G := G) (A : Set V)).toHom.edist_le x y

/-- **Isometry of the two pieces.** When two induced subgraphs cover the vertices and
edges and their intersection is isometric in the whole graph, each piece is isometric
in the whole graph. Infinite distances between components are included.

Source: Leinster, [Lemma 4.3, p. 10](https://arxiv.org/pdf/1401.4623v2#page=10). -/
public theorem isometric_pieces (h : Decomposes G A B) (iso : IsometricSet G (A ∩ B)) :
    IsometricSet G A ∧ IsometricSet G B := by
  refine ⟨shore G A B h iso, shore G B A ⟨?_, fun x y e => (h.2 x y e).symm⟩ ?_⟩
  · rw [union_comm, h.1]
  · rwa [inter_comm]

private lemma meets {a b : V} (h : Decomposes G A B) (p : G.Walk a b) (ha : a ∈ A) (hb : b ∈ B) :
    ∃ c ∈ A ∩ B, G.edist a c + G.edist c b ≤ p.length := by
  induction p with
  | nil => exact ⟨_, mem_inter.mpr ⟨ha, hb⟩, by simp⟩
  | @cons a z b e p ih =>
    by_cases hz : z ∈ A
    · obtain ⟨c, hc, bd⟩ := ih hz hb; refine ⟨c, hc, ?_⟩
      calc
        _ ≤ (G.edist a z + G.edist z c) + G.edist c b := add_le_add G.edist_triangle le_rfl
        _ ≤ _ := by
          rw [edist_eq_one_iff_adj.mpr e, add_assoc, Walk.length_cons, Nat.cast_add]
          simpa [add_comm] using (add_le_add (le_refl (1 : ℕ∞)) bd)
    · have ab := ((h.2 _ _ e).resolve_left (fun u => hz u.2)).1
      exact ⟨a, mem_inter.mpr ⟨ha, ab⟩, by simpa using (p.cons e).edist_le⟩

/-- **Projection to the common vertices.** Every vertex of the second piece that can
reach the intersection has a gate there: its distance to each common vertex is the sum
of its distance to the gate and the gate's distance to that common vertex. A component
missing the intersection needs no projection. Distances here are ambient; on isometric
pieces they coincide with the intrinsic ones.

Source: Leinster, [Definition 4.6, p. 11](https://arxiv.org/pdf/1401.4623v2#page=11). -/
public def Projects : Prop := ∀ b ∈ B, (∃ c ∈ A ∩ B, G.Reachable b c) →
  ∃ g ∈ A ∩ B, ∀ c ∈ A ∩ B, G.edist c b = G.edist c g + G.edist g b

private lemma gate_cross (h : Decomposes G A B) (proj : Projects G A B) (b : V) (hb : b ∈ B) :
    (∀ a ∈ A, K G a b = 0) ∨ ∃ g ∈ A ∩ B, ∀ a ∈ A, K G a b = K G a g * K G g b := by
  by_cases touch : ∃ c ∈ A ∩ B, G.Reachable b c
  · obtain ⟨g, hg, split⟩ := proj b hb touch; right; refine ⟨g, hg, fun a ha => ?_⟩
    have eq : G.edist a b = G.edist a g + G.edist g b := by
      apply le_antisymm G.edist_triangle
      by_cases r : G.Reachable a b
      · obtain ⟨p, len⟩ := r.exists_walk_length_eq_edist
        obtain ⟨c, hc, le⟩ := meets G A B h p ha hb
        rw [len, split c hc, ← add_assoc] at le
        exact (add_le_add (G.edist_triangle (u := a) (v := c) (w := g)) le_rfl).trans le
      · simp [edist_eq_top_of_not_reachable r]
    exact (congrArg (decay (RatFunc.X : Q)) eq).trans (decay_add ..)
  · left; intro a ha; apply kernel_top; apply edist_eq_top_of_not_reachable
    rintro ⟨p⟩; obtain ⟨c, hc, le⟩ := meets G A B h p ha hb
    apply touch; refine ⟨c, hc, ?_⟩; apply Reachable.symm; apply reachable_of_edist_ne_top
    intro bad; simp [bad] at le

/-- **Magnitude inclusion-exclusion across a projecting intersection.** If two induced
subgraphs cover a finite graph, their intersection is isometric, and the second projects
to the intersection, then the magnitude of their union is the sum of the two intrinsic
graph magnitudes minus the intrinsic magnitude of their intersection. Empty intersections,
disconnected graphs and vertices with no gate in their component are all allowed.

Sources:
- Leinster, [*The magnitude of a graph* (2019)](https://doi.org/10.1017/s0305004117000810),
  [Theorem 4.9 and its proof, pp. 12–13](https://arxiv.org/pdf/1401.4623v2#page=12), gives the graph result with
  projection required only on the second side.
- Leinster, [*The magnitude of metric spaces*, Definition 2.3.1 and Proposition 2.3.2,
  p. 15](https://arxiv.org/pdf/1012.5857v3#page=15), gives the earlier metric-space weighting and magnitude identities
  when both sides project. -/
public theorem inclusion_exclusion (h : Decomposes G A B) (iso : IsometricSet G (A ∩ B))
    (proj : Projects G A B) : magnitude G = magnitude (G.induce (A : Set V)) +
      magnitude (G.induce (B : Set V)) - magnitude (G.induce (↑(A ∩ B) : Set V)) := by
  obtain ⟨ia, ib⟩ := isometric_pieces G A B h iso
  change (∑ v, weighting G v) = _
  rw [gate_weights G A B h.1 (gate_cross G A B h proj)]
  simp only [Pi.add_apply, Pi.sub_apply, sum_sub_distrib, sum_add_distrib,
    induced_total G A ia, induced_total G B ib, induced_total G (A ∩ B) iso]

/-- **Gluing individual vertex weights.** Under the projecting-union hypotheses, the
weighting of the union is the sum of the intrinsic weightings of the two pieces, extended
by zero, minus the similarly extended weighting of the overlap. This determines each
vertex weight, not just their sum.

Sources:
- Leinster, [*The magnitude of a graph* (2019)](https://doi.org/10.1017/s0305004117000810),
  [Theorem 4.9 and its proof, pp. 12–13](https://arxiv.org/pdf/1401.4623v2#page=12), gives the graph result with
  projection required only on the second side.
- Leinster, [*The magnitude of metric spaces*, Definition 2.3.1 and Proposition 2.3.2,
  p. 15](https://arxiv.org/pdf/1012.5857v3#page=15), gives the earlier metric-space weighting and magnitude identities
  when both sides project. -/
public theorem weighting_union (h : Decomposes G A B) (iso : IsometricSet G (A ∩ B))
    (proj : Projects G A B) (v : V) :
    weighting G v = (if hv : v ∈ A then weighting (G.induce (A : Set V)) ⟨v, hv⟩ else 0) +
      (if hv : v ∈ B then weighting (G.induce (B : Set V)) ⟨v, hv⟩ else 0) -
      (if hv : v ∈ A ∩ B then weighting (G.induce (↑(A ∩ B) : Set V)) ⟨v, hv⟩ else 0) := by
  obtain ⟨ia, ib⟩ := isometric_pieces G A B h iso
  simpa only [Pi.add_apply, Pi.sub_apply, wt, induced_wt G A ia, induced_wt G B ib,
    induced_wt G (A ∩ B) iso] using congrFun (gate_weights G A B h.1 (gate_cross G A B h proj)) v

end Separation

/-- **Magnitude is invariant under graph isomorphism.** Relabeling the vertices preserves
the rational function, including for graphs with more than one connected component.

Source: Leinster, [§2, Definition 2.1, p. 4](https://arxiv.org/pdf/1401.4623v2#page=4),
for the graph invariant. -/
public theorem iso_eq {W : Type*} [Fintype W] (H : SimpleGraph W) (e : G ≃g H) :
    magnitude G = magnitude H := by
  have weights : (fun v => weighting H (e v)) = weighting G := by
    apply (weighting_iff G _).mpr; intro x
    have eq := (weighting_iff H _).mp rfl (e x)
    rw [← e.toEquiv.sum_comp] at eq
    change (∑ i, similarity H RatFunc.X (e x) (e i) * weighting H (e i)) = 1 at eq
    simpa only [similarity, Matrix.of_apply, e.edist_eq] using eq
  unfold magnitude; rw [← weights]; exact e.toEquiv.sum_comp _

/-- **Magnitude multiplies under the Cartesian product.** For arbitrary finite graphs,
including disconnected or empty factors, the magnitude of their box product is the
product of the two rational functions.

Sources: Leinster, [*The magnitude of a graph*, Lemma 3.6, p. 7](https://arxiv.org/pdf/1401.4623v2#page=7), for the
Cartesian graph product; [*The magnitude of metric spaces*, Proposition 1.4.3, p. 8](https://arxiv.org/pdf/1012.5857v3#page=8),
for the tensor-product identity. -/
public theorem box_product {W : Type*} [Fintype W] (H : SimpleGraph W) :
    magnitude (G.boxProd H) = magnitude G * magnitude H := by
  have weights : (fun z : V × W => weighting G z.1 * weighting H z.2) =
      weighting (G.boxProd H) := by
    apply (weighting_iff _ _).mpr; rintro ⟨x, y⟩
    rw [Fintype.sum_prod_type]
    have term (i j) : similarity (G.boxProd H) RatFunc.X (x, y) (i, j) *
        (weighting G i * weighting H j) =
        K G x i * weighting G i * (K H y j * weighting H j) := by
      change decay _ ((G.boxProd H).edist (x, y) (i, j)) * _ = _
      rw [edist_boxProd, decay_add]; change K G x i * K H y j * _ = _; ring
    simp only [term, ← mul_sum, (weighting_iff H _).mp rfl y, mul_one, (weighting_iff G _).mp rfl x]
  simp only [magnitude, ← weights, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]

/-- **Magnitude from a constant similarity row sum.** If the distance generating
polynomial of every vertex is the same rational function $r$, every weight is $1/r$ and
the magnitude is $|V|/r$. This includes Speyer's formula for vertex-transitive graphs;
automorphism transitivity is not required. A nonempty graph has nonzero common sum.

Source: Leinster, [Lemma 3.2 (Speyer), p. 6](https://arxiv.org/pdf/1401.4623v2#page=6),
for the vertex-transitive case. -/
public theorem constant_row_sum [Nonempty V] {r : RatFunc ℚ}
    (rows : ∀ v, ∑ w, similarity G RatFunc.X v w = r) :
    r ≠ 0 ∧ (∀ v, weighting G v = r⁻¹) ∧ magnitude G = Fintype.card V / r := by
  classical
  have ne : r ≠ 0 := by
    intro bad
    have K1 : K G *ᵥ (1 : V → Q) = 0 := by
      ext v; simpa [Matrix.mulVec, dotProduct, bad] using rows v
    have inj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det (K G)).mpr
      (isUnit_iff_ne_zero.mpr (det_submatrix_ne_zero G (Function.Embedding.refl V))))
    exact one_ne_zero (inj (K1.trans (Matrix.mulVec_zero _).symm))
  have w : (fun _ : V => r⁻¹) = weighting G := by
    apply (weighting_iff G _).mpr; intro v; rw [← sum_mul, rows, mul_inv_cancel₀ ne]
  exact ⟨ne, fun v => congrFun w.symm v, by simp [magnitude, ← w, div_eq_mul_inv]⟩

/-- **Magnitude of a complete graph.** On $n$ vertices the magnitude is
$n/(1+(n-1)q)$, using natural subtraction in the denominator so the same formula gives
zero for the empty graph.

Sources: Leinster, [*The magnitude of a graph*, Example 3.3(i), p. 6](https://arxiv.org/pdf/1401.4623v2#page=6), and
[*The magnitude of metric spaces*, Example 2.1.6, p. 11](https://arxiv.org/pdf/1012.5857v3#page=11), for the
real-scale complete-graph formula. -/
public theorem complete : magnitude (⊤ : SimpleGraph V) =
    (Fintype.card V : RatFunc ℚ) / (1 + ((Fintype.card V - 1 : ℕ) : RatFunc ℚ) * RatFunc.X) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl empty => simp [magnitude]
  | inr ne =>
    apply (constant_row_sum _ ?_).2.2
    intro v
    have term (u : V) : K (⊤ : SimpleGraph V) v u = if u = v then 1 else RatFunc.X := by
      by_cases eq : u = v <;> simp [K, similarity, decay, edist_top, eq, Ne.symm]
    change ∑ u, K (⊤ : SimpleGraph V) v u = _
    rw [← add_sum_erase _ _ (mem_univ v)]; simp only [term, ite_true]
    have eq : (∑ u ∈ univ.erase v, (if u = v then (1 : Q) else RatFunc.X)) =
        ∑ _u ∈ univ.erase v, RatFunc.X :=
      sum_congr rfl fun u hu => ite_eq_right (ne_of_mem_erase hu)
    rw [eq]; simp [card_erase_of_mem]

omit [Fintype V] in
private lemma edge_isometry [DecidableEq V] {u v : V} (edge : G.Adj u v) :
    IsometricSet G {u, v} := by
  intro x y
  by_cases eq : x = y
  · subst y; simp
  have xy : G.Adj x.val y.val := by
    have nx : x.val ≠ y.val := fun h => eq (Subtype.ext h)
    rcases mem_insert.mp x.prop with a | a <;> rcases mem_insert.mp y.prop with b | b
    · exact (nx (a.trans b.symm)).elim
    · simpa [a, mem_singleton.mp b] using edge
    · simpa [mem_singleton.mp a, b] using edge.symm
    · exact (nx ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)).elim
  rw [edist_eq_one_iff_adj.mpr xy,
    edist_eq_one_iff_adj.mpr (show (G.induce (↑({u, v} : Finset V) : Set V)).Adj x y from xy)]

private lemma bip_gate {U : Type*} {H : SimpleGraph U} (color : H.Coloring Bool) {x u v : U}
    (edge : H.Adj u v) (reach : H.Reachable x u) :
    H.edist v x = 1 + H.edist u x ∨ H.edist u x = 1 + H.edist v x := by
  obtain ⟨p, hp⟩ := reach.exists_walk_length_eq_dist
  have rv := reach.trans edge.reachable; obtain ⟨r, hr⟩ := rv.exists_walk_length_eq_dist
  have different : H.dist x u ≠ H.dist x v := by
    intro eq; have same := (color.even_length_iff_congr p).symm.trans
      ((show Even p.length ↔ Even r.length by rw [hp, hr, eq]).trans
        (color.even_length_iff_congr r))
    have ne := color.valid edge
    cases a : color x <;> cases b : color u <;> cases c : color v <;> simp_all
  have tri := edge.diff_dist_adj (u := x)
  have cap := edge.reachable.dist_triangle_right x
  rw [dist_eq_one_iff_adj.mpr edge] at cap
  rw [H.edist_comm (u := v), H.edist_comm (u := u),
    ← rv.coe_dist_eq_edist, ← reach.coe_dist_eq_edist]
  have d : H.dist x v = 1 + H.dist x u ∨ H.dist x u = 1 + H.dist x v := by omega
  exact d.imp (fun h => by exact_mod_cast h) (fun h => by exact_mod_cast h)

/-- **Gluing along an edge with a bipartite piece.** If the two induced pieces cover all vertices
and edges and share exactly the two endpoints of an edge and the second piece is bipartite, its
correction to inclusion-exclusion is $2/(1+q)$. The first piece need not be bipartite.

Source: Leinster, [Example 4.7 and Corollary 4.14, pp. 12, 14](https://arxiv.org/pdf/1401.4623v2#page=14). -/
public theorem edge_gluing [DecidableEq V] (A B : Finset V) (h : Decomposes G A B)
    {u v : V} (edge : G.Adj u v) (pair : A ∩ B = {u, v})
    (bip : (G.induce (B : Set V)).IsBipartite) :
    magnitude G = magnitude (G.induce (A : Set V)) +
      magnitude (G.induce (B : Set V)) - 2 / (1 + RatFunc.X) := by
  classical
  have iso : IsometricSet G (A ∩ B) := pair ▸ edge_isometry G edge
  have ib := (isometric_pieces G A B h iso).2
  have hu : u ∈ A ∩ B := pair ▸ mem_insert_self ..
  have hv : v ∈ A ∩ B := pair ▸ mem_insert_of_mem (mem_singleton_self _)
  let u' : B := ⟨u, (mem_inter.mp hu).2⟩; let v' : B := ⟨v, (mem_inter.mp hv).2⟩
  have proj : Projects G A B := by
    rintro b hb ⟨c, hc, rc⟩; let b' : B := ⟨b, hb⟩
    have r : (G.induce (B : Set V)).Reachable b' u' := by
      apply reachable_of_edist_ne_top; rw [ib]; apply edist_ne_top_iff_reachable.mpr
      rcases (show c = u ∨ c = v by simpa [pair] using hc) with rfl | rfl
      · exact rc
      · exact rc.trans edge.symm.reachable
    let col := recolorOfEquiv _ finTwoEquiv bip.some
    have split := bip_gate col (show (G.induce (B : Set V)).Adj u' v' from edge) r
    change (G.induce (B : Set V)).edist v' b' = 1 + (G.induce (B : Set V)).edist u' b' ∨ _ at split
    rw [ib v' b', ib u' b'] at split
    rcases split with near | near
    · refine ⟨u, hu, fun c hc => ?_⟩
      rcases (show c = u ∨ c = v by simpa [pair] using hc) with rfl | rfl
      · simp
      · simpa [edist_eq_one_iff_adj.mpr edge.symm] using near
    · refine ⟨v, hv, fun c hc => ?_⟩
      rcases (show c = u ∨ c = v by simpa [pair] using hc) with rfl | rfl
      · simpa [edist_eq_one_iff_adj.mpr edge] using near
      · simp
  rw [inclusion_exclusion G A B h iso proj]; congr 1
  have top : G.induce (↑(A ∩ B) : Set V) = ⊤ := by
    ext x y; change G.Adj x.val y.val ↔ x ≠ y
    refine ⟨fun e eq => e.ne (congrArg Subtype.val eq), ?_⟩
    intro ne; have diff : x.val ≠ y.val := fun h => ne (Subtype.ext h)
    have side (t : V) (ht : t ∈ A ∩ B) : t = u ∨ t = v := by simpa [pair] using ht
    have hx := side _ x.prop; have hy := side _ y.prop
    rcases hx with a | a <;> rcases hy with b | b <;> simp_all [edge.symm]
  rw [top, complete]; have size : Fintype.card ↥(↑(A ∩ B) : Set V) = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      pair, card_pair edge.ne]
  rw [size]; norm_num

/-- **Magnitude of a one-vertex union.** If the two induced pieces contain all vertices
and edges and meet in precisely one vertex, their magnitudes add with correction one.
Neither piece needs to be connected.

Sources:
- Leinster, [*The magnitude of a graph*, Corollary 4.10, p. 13](https://arxiv.org/pdf/1401.4623v2#page=13), gives the
  graph formula for a one-point join.
- Leinster, [*The magnitude of metric spaces*, Corollary 2.3.3, p. 15](https://arxiv.org/pdf/1012.5857v3#page=15), gives
  its metric predecessor when cross distances add at the common point. -/
public theorem vertex_gluing [DecidableEq V] (A B : Finset V) (h : Decomposes G A B) (v : V)
    (meet : A ∩ B = {v}) : magnitude G = magnitude (G.induce (A : Set V)) +
      magnitude (G.induce (B : Set V)) - 1 := by
  classical
  have only (x : V) (hx : x ∈ A ∩ B) : x = v := by simpa [meet] using hx
  have one : Subsingleton ↥(↑(A ∩ B) : Set V) :=
    ⟨fun x y => Subtype.ext ((only _ x.prop).trans (only _ y.prop).symm)⟩
  have iso : IsometricSet G (A ∩ B) := by intro x y; rw [one.elim x y]; simp
  have proj : Projects G A B := by
    intro b _ _; refine ⟨v, meet ▸ mem_singleton_self _, fun c hc => ?_⟩; rw [only c hc]; simp
  rw [inclusion_exclusion G A B h iso proj]; congr 1
  have top : G.induce (↑(A ∩ B) : Set V) = ⊤ := Subsingleton.elim ..
  rw [top, complete]; have size : Fintype.card ↥(↑(A ∩ B) : Set V) = 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, meet, card_singleton]
  rw [size]; norm_num

/-- **Weights collected at a gate.** Let $C$ be an isometric induced subgraph. Assign each
ambient vertex a gate in $C$ through which its distances to $C$ factor, or no gate if
its component misses $C$. The intrinsic weight of a vertex of $C$ is the sum of ambient
weights projecting to it, discounted by their distance to it.

Source: Leinster, [Lemma 4.8, equation (5), p. 12](https://arxiv.org/pdf/1401.4623v2#page=12). -/
public theorem projection_weight [DecidableEq V] (C : Finset V) (iso : IsometricSet G C)
    (gate : V → Option ↥C) (absent : ∀ b, gate b = none → ∀ c : C, G.edist c b = ⊤)
    (through : ∀ b g, gate b = some g → ∀ c : C, G.edist c b = G.edist c g + G.edist g b)
    (u : C) : weighting (G.induce (C : Set V)) u =
      ∑ b, if gate b = some u then similarity G RatFunc.X u b * weighting G b else 0 := by
  classical
  let f (v : C) := ∑ b, if gate b = some v then K G v b * weighting G b else 0
  suffices f = weighting (G.induce (C : Set V)) from congrFun this.symm u
  apply (weighting_iff _ _).mpr; intro x
  have entry (v : C) : similarity (G.induce (C : Set V)) RatFunc.X x v = K G x v :=
    congrArg (decay _) (iso x v)
  simp only [entry, f, mul_sum]; rw [sum_comm]
  apply Eq.trans _ ((weighting_iff G _).mp rfl x)
  apply sum_congr rfl; intro b _; cases h : gate b with
  | none => simp [kernel_top G (absent b h x)]
  | some g =>
    have fac : K G x b = K G x g * K G g b :=
      (congrArg (decay (RatFunc.X : Q)) (through b g h x)).trans (decay_add ..)
    simp [fac, mul_ite, ← mul_assoc]

/-- **Speyer's magnitude formula for vertex-transitive graphs.** Given any vertex $v$,
dividing the vertex count by the sum of the similarities to $v$ gives the magnitude.
Vertices outside its component contribute zero.

Sources: Leinster, [*The magnitude of a graph*, Lemma 3.2 (Speyer), p. 6](https://arxiv.org/pdf/1401.4623v2#page=6),
identifies the graph formula as the special case of Speyer's homogeneous-space formula in
[*The magnitude of metric spaces*, Proposition 2.1.5, p. 11](https://arxiv.org/pdf/1012.5857v3#page=11). -/
public theorem vertex_transitive (tr : G.IsVertexTransitive) (v : V) :
    magnitude G = Fintype.card V / ∑ y, similarity G (RatFunc.X : RatFunc ℚ) v y := by
  have : Nonempty V := ⟨v⟩
  apply (constant_row_sum G ?_).2.2
  intro x; obtain ⟨e, rfl⟩ := tr v x
  rw [← e.toEquiv.sum_comp (fun j => similarity G (RatFunc.X : RatFunc ℚ) (e v) j)]
  apply sum_congr rfl; intro y _; exact congrArg (decay _) (e.edist_eq v y)

section Subgraphs
variable (A B : G.Subgraph)

private def identify (T : G.Subgraph) (S : Finset V) (vertices : ∀ v, v ∈ S ↔ v ∈ T.verts)
    (full : ∀ x y, x ∈ T.verts → y ∈ T.verts → G.Adj x y → T.Adj x y) :
    G.induce (S : Set V) ≃g T.coe where
  toEquiv := Equiv.subtypeEquivRight vertices
  map_rel_iff' := by
    intro x y; exact ⟨T.adj_sub, full x y ((vertices _).mp x.prop) ((vertices _).mp y.prop)⟩

open Classical in
/-- **Leinster's magnitude inclusion-exclusion theorem for subgraphs.** Let two subgraphs
(not assumed induced) have union the entire finite graph. Suppose their intersection
preserves extended distances in the ambient graph. Within the second subgraph every
vertex connected to the intersection must project to a gate in it. Then the three
intrinsic subgraph magnitudes give the magnitude of the union by inclusion-exclusion.

Sources:
- Leinster, [*The magnitude of a graph* (2019)](https://doi.org/10.1017/s0305004117000810),
  [Theorem 4.9 and its proof, pp. 12–13](https://arxiv.org/pdf/1401.4623v2#page=12), gives the graph result with
  projection required only on the second side.
- Leinster, [*The magnitude of metric spaces*, Definition 2.3.1 and Proposition 2.3.2,
  p. 15](https://arxiv.org/pdf/1012.5857v3#page=15), gives the earlier metric-space weighting and magnitude identities
  when both sides project. -/
public theorem subgraph_inclusion_exclusion (cover : A ⊔ B = ⊤)
    (convex : ∀ x y : (A ⊓ B).verts, (A ⊓ B).coe.edist x y = G.edist x.val y.val)
    (project : let inc (x : (A ⊓ B).verts) : B.verts := ⟨x.val, x.prop.2⟩
      ∀ b : B.verts, (∃ c, B.coe.Reachable b (inc c)) → ∃ g, ∀ c,
        B.coe.edist (inc c) b = B.coe.edist (inc c) (inc g) + B.coe.edist (inc g) b) :
    magnitude G = magnitude A.coe + magnitude B.coe - magnitude (A ⊓ B).coe := by
  classical
  let L := A.verts.toFinset; let R := B.verts.toFinset; let C := A ⊓ B
  have lmem (v : V) : v ∈ L ↔ v ∈ A.verts := Set.mem_toFinset
  have rmem (v : V) : v ∈ R ↔ v ∈ B.verts := Set.mem_toFinset
  have cmem (v : V) : v ∈ L ∩ R ↔ v ∈ C.verts := by
    change _ ↔ v ∈ A.verts ∧ v ∈ B.verts; simp [L, R]
  have edges {x y : V} (e : G.Adj x y) : A.Adj x y ∨ B.Adj x y :=
    show (A ⊔ B).Adj x y from cover ▸ e
  have common (x y : V) (hx : x ∈ C.verts) (hy : y ∈ C.verts) (e : G.Adj x y) : C.Adj x y :=
    (edist_eq_one_iff_adj (G := C.coe)).mp
      ((convex ⟨x, hx⟩ ⟨y, hy⟩).trans (edist_eq_one_iff_adj.mpr e))
  let lc := identify G A L lmem (fun x y hx hy e => (edges e).elim id (fun b =>
    (common x y ⟨hx, B.edge_vert b⟩ ⟨hy, B.edge_vert b.symm⟩ e).1))
  let rc := identify G B R rmem (fun x y hx hy e => (edges e).elim (fun a =>
    (common x y ⟨A.edge_vert a, hx⟩ ⟨A.edge_vert a.symm, hy⟩ e).2) id)
  let cc := identify G C (L ∩ R) cmem common
  have dec : Decomposes G L R := by
    constructor
    · apply eq_univ_of_forall; intro x; have mem : x ∈ (A ⊔ B).verts := cover ▸ Set.mem_univ _
      exact mem_union.mpr ((show x ∈ A.verts ∨ x ∈ B.verts from mem).imp (lmem x).mpr (rmem x).mpr)
    · intro x y e; rcases edges e with h | h
      · exact .inl ⟨(lmem x).mpr (A.edge_vert h), (lmem y).mpr (A.edge_vert h.symm)⟩
      · exact .inr ⟨(rmem x).mpr (B.edge_vert h), (rmem y).mpr (B.edge_vert h.symm)⟩
  have iso : IsometricSet G (L ∩ R) := fun x y =>
    (cc.edist_eq x y).symm.trans (convex (cc x) (cc y))
  have ir := (isometric_pieces G L R dec iso).2
  have right (x y : B.verts) : B.coe.edist x y = G.edist x.val y.val :=
    (rc.symm.edist_eq x y).symm.trans (ir (rc.symm x) (rc.symm y))
  have gates : Projects G L R := by
    rintro b hb ⟨c, hc, reach⟩
    let b' : B.verts := ⟨b, (rmem b).mp hb⟩; let c' : C.verts := ⟨c, (cmem c).mp hc⟩
    have r : B.coe.Reachable b' ⟨c'.val, c'.prop.2⟩ :=
      edist_ne_top_iff_reachable.mp ((right _ _).trans_ne (edist_ne_top_iff_reachable.mpr reach))
    obtain ⟨g, hg⟩ := project b' ⟨c', r⟩
    refine ⟨g.val, (cmem _).mpr g.prop, fun v hv => ?_⟩
    have eq := hg (⟨v, (cmem _).mp hv⟩ : C.verts); simpa only [right] using eq
  rw [inclusion_exclusion G L R dec iso gates, iso_eq _ _ lc, iso_eq _ _ rc, iso_eq _ _ cc]

end Subgraphs
end SimpleGraph.Magnitude
