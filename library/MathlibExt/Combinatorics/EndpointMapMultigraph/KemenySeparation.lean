/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.CommuteTime
public import MathlibExt.Combinatorics.EndpointMapMultigraph.FiniteMultigraph
-- Reuse the reachable-pair potential and the degree-weighted endpoint sum.
import all MathlibExt.Combinatorics.EndpointMapMultigraph.ThomsonPrinciple
import all MathlibExt.Combinatorics.EndpointMapMultigraph.Conductance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kemeny's constant at a separating vertex

The stationary target distribution weights vertices by incident conductance, not uniformly.
Parallel edges have separate conductances. Hitting a target at which the walk starts costs zero.
-/

namespace EndpointMapMultigraph.OneSeparation
open Finset Matrix
variable (G : FiniteMultigraph) (w : G.Edge → ℝ)
private noncomputable abbrev D := weightedDegree G.end₁ G.end₂ w
private noncomputable abbrev L := laplacian G.end₁ G.end₂ w
private noncomputable abbrev R := effectiveResistance G.end₁ G.end₂ w
private abbrev Conn := (underlyingGraph G.end₁ G.end₂).Connected
private abbrev Loopless := ∀ e, G.end₁ e ≠ G.end₂ e
private abbrev Pos := ∀ e, 0 < w e

/-- **Resistance moment of a vertex.** Sum the effective resistance to the chosen vertex
against the unnormalized weighted degrees. With unit weights this is the ordinary degree moment.

Source: Faught, Kempton and Knudson, [*A 1-Separation Formula for the Graph Kemeny Constant and Braess Edges*, Definition 1.2, p. 3](https://arxiv.org/pdf/2108.01061v1#page=3), for unit conductances. -/
public noncomputable def moment (v : G.Vertex) : ℝ :=
  ∑ x, weightedDegree G.end₁ G.end₂ w x * effectiveResistance G.end₁ G.end₂ w x v

/-- **Kemeny's resistance expression.** Sum the resistance moments against weighted degree,
and divide by four times the total edge conductance. In a connected positive loopless network
of positive total conductance this equals the stationary mean hitting time from any start.

Source: Faught, Kempton and Knudson, [§1.1, Lemma 1.1, p. 2](https://arxiv.org/pdf/2108.01061v1#page=2), crediting Palacios and Renom for the resistance expression. -/
public noncomputable def kemeny : ℝ := (∑ x, weightedDegree G.end₁ G.end₂ w x * moment G w x) /
  (4 * ∑ e, w e)

private lemma voltage (hw : Pos G w) (hl : Loopless G) (hc : Conn G) (a b : G.Vertex) :
    ∃ p : G.Vertex → ℝ, L G w *ᵥ p = Pi.single a 1 - Pi.single b 1 :=
  exists_laplacian_mulVec_of_reachable G.end₁ G.end₂ hw hl (hc a b)

private lemma zero_R (x : G.Vertex) : R G w x x = 0 := by
  have emp : {q | ∃ p : G.Vertex → ℝ, p x = 0 ∧ p x = 1 ∧ q = p ⬝ᵥ (L G w *ᵥ p)} = ∅ := by
    ext q; simp_all
  simp [R, effectiveResistance, effectiveConductance, emp]
private lemma drop_of (hw : Pos G w) {a b : G.Vertex} {p : G.Vertex → ℝ}
    (eq : L G w *ᵥ p = Pi.single a 1 - Pi.single b 1) : R G w a b = p a - p b := by
  by_cases h : a = b
  · subst b; rw [zero_R, sub_self]
  · exact (effectiveResistance_eq_sub_of_laplacian_mulVec _ _ (fun e => (hw e).le) h eq).1
private lemma sym_R (hw : Pos G w) (hl : Loopless G) (hc : Conn G) (a b : G.Vertex) :
    R G w a b = R G w b a := by
  obtain ⟨p, h⟩ := voltage G w hw hl hc a b
  have rev : L G w *ᵥ (-p) = Pi.single b 1 - Pi.single a 1 := by rw [mulVec_neg, h, neg_sub]
  rw [drop_of G w hw h, drop_of G w hw rev]; simp only [Pi.neg_apply]; ring
private lemma energy_sym (x y : G.Vertex → ℝ) : x ⬝ᵥ (L G w *ᵥ y) = y ⬝ᵥ (L G w *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, laplacian_transpose, dotProduct_comm]
private lemma polarization (hw : Pos G w) (hl : Loopless G) (hc : Conn G) {a b : G.Vertex}
    {p : G.Vertex → ℝ} (hp : L G w *ᵥ p = Pi.single a 1 - Pi.single b 1) (x : G.Vertex) :
    2 * (p x - p b) = R G w a b + R G w x b - R G w a x := by
  obtain ⟨q, hq⟩ := voltage G w hw hl hc x b
  have diff : L G w *ᵥ (p - q) = Pi.single a 1 - Pi.single x 1 := by rw [mulVec_sub, hp, hq]; abel
  have reciprocity := energy_sym G w p q
  rw [hp, hq] at reciprocity; simp only [dotProduct_sub, dotProduct_single, mul_one] at reciprocity
  rw [drop_of G w hw hp, drop_of G w hw hq, drop_of G w hw diff]; simp only [Pi.sub_apply]; linarith

/-- **Hitting time from resistance moments.** If $h$ solves the network's first-step equations
for hitting $b$ in a finite connected loopless network with positive conductances, then
$2h(a)=2m R(a,b)+\mu(b)-\mu(a)$, where $m$ is total conductance. This
includes the diagonal $h(b)=0$; there is no first-return contribution.

Sources:
- H. Xu and S.-T. Yau, [*An explicit formula of hitting times for random walks on graphs*, (3), p. 1, and Theorem 3.1, (20), p. 6](https://arxiv.org/pdf/1312.0065#page=6), state and prove Tetali's resistance formula for unit resistors.
- Faught, Kempton and Knudson, [Lemma 1.1 and Definition 1.2, pp. 2–3](https://arxiv.org/pdf/2108.01061v1#page=2), give the simple-graph resistance statistics. Here degree is weighted degree and parallel conductances are summed. -/
public theorem hitting_moment {w : G.Edge → ℝ} (hw : ∀ e, 0 < w e) (hl : ∀ e, G.end₁ e ≠ G.end₂ e)
    (hc : (underlyingGraph G.end₁ G.end₂).Connected) (a b : G.Vertex) {h : G.Vertex → ℝ}
    (hit : IsHittingTimeSolution G.end₁ G.end₂ w hw hc b h) : 2 * h a =
      2 * (∑ e, w e) * effectiveResistance G.end₁ G.end₂ w a b + moment G w b - moment G w a := by
  obtain ⟨p, hp⟩ := voltage G w hw hl hc a b
  let v := p - p b • (1 : G.Vertex → ℝ)
  have hv : L G w *ᵥ v = Pi.single a 1 - Pi.single b 1 := by
    dsimp [v]; rw [mulVec_sub, mulVec_smul, laplacian_mulVec_one, hp, smul_zero, sub_zero]
  have val := hitting_time_identity G.end₁ G.end₂ hw hc hit hv (show v b = 0 by simp [v])
  rw [val, mul_sum]; change _ = 2 * (∑ e, w e) * R G w a b + _ - _
  have step (x : G.Vertex) : 2 * (D G w x * v x) =
      D G w x * R G w a b + D G w x * R G w x b - D G w x * R G w x a := by
    have t := congrArg (fun z => D G w x * z) (polarization G w hw hl hc hp x)
    rw [sym_R G w hw hl hc a x] at t; dsimp [v]; simp only [mul_one]; linarith only [t]
  change ∑ x, 2 * (D G w x * v x) = _; simp_rw [step]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_weightedDegree]; rfl

/-- **Stationary random-target interpretation.** In a positive connected loopless network of
positive total conductance, `kemeny` is the sum of the mean first-hitting times from any fixed
start against stationary probabilities $d(z)/(2m)$. The target is allowed to be the start.

Source: Faught et al., [§1–1.1, pp. 1–2, Lemma 1.1](https://arxiv.org/pdf/2108.01061v1#page=2); the zero-on-target convention is the first-visit convention. -/
public theorem random_target {w : G.Edge → ℝ} (hw : ∀ e, 0 < w e) (hl : ∀ e, G.end₁ e ≠ G.end₂ e)
    (hc : (underlyingGraph G.end₁ G.end₂).Connected) (hm : 0 < ∑ e, w e) (a : G.Vertex)
    (h : G.Vertex → G.Vertex → ℝ) (hh : ∀ z, IsHittingTimeSolution G.end₁ G.end₂ w hw hc z (h z)) :
    ∑ z, weightedDegree G.end₁ G.end₂ w z / (2*∑ e, w e) * h z a = kemeny G w := by
  let m := ∑ e, w e
  have step (z : G.Vertex) : D G w z / (2 * m) * h z a =
      (2 * m * (D G w z * R G w z a) + D G w z * moment G w z -
        D G w z * moment G w a) / (4 * m) := by
    have t := hitting_moment G hw hl hc a z (hh z)
    change 2 * h z a = 2 * m * R G w a z + moment G w z - moment G w a at t
    rw [sym_R G w hw hl hc a z] at t
    have nn : m ≠ 0 := hm.ne'; field_simp; nlinarith only [congrArg (fun v => D G w z * v) t]
  change ∑ z, D G w z / (2 * m) * h z a = _; simp_rw [step]
  rw [← sum_div, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, sum_weightedDegree]
  change (2 * m * moment G w a + _ - 2 * m * moment G w a) / (4 * m) = _
  unfold kemeny; dsimp only [m]; ring

variable (H : FiniteMultigraph) (r : G.Vertex) (t : H.Vertex)

/-- **Second-summand inclusion at a joint vertex.** Keep every vertex of the first network;
insert the second network's vertices other than its root, sending that root to the first root.

Source: Faught et al., [Definition 1.3, p. 3](https://arxiv.org/pdf/2108.01061v1#page=3). -/
@[expose] public def includeRight (b : H.Vertex) : G.Vertex ⊕ {j : H.Vertex // j ≠ t} :=
  if h : b = t then Sum.inl r else Sum.inr ⟨b, h⟩

/-- **One-vertex sum of edge-indexed networks.** The edge set is the disjoint sum of the
original edge sets, and only the two selected vertices are identified. Parallel edges remain
distinct. Conductances on the sum are supplied by `Sum.elim` from the two edge functions.

Source: Faught et al., [Definition 1.3, p. 3](https://arxiv.org/pdf/2108.01061v1#page=3), for simple graphs. -/
public abbrev glue : FiniteMultigraph where
  Vertex := G.Vertex ⊕ {j : H.Vertex // j ≠ t}
  Edge := G.Edge ⊕ H.Edge
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  vertexDecEq := inferInstance
  edgeDecEq := inferInstance
  end₁ := Sum.elim (Sum.inl ∘ G.end₁) (includeRight G H r t ∘ H.end₁)
  end₂ := Sum.elim (Sum.inl ∘ G.end₂) (includeRight G H r t ∘ H.end₂)

/-- **Retractions of a joint network.** Project a vertex onto each summand: in its own network
it stays put and in the other network it maps to the joint. The joint projects to $(r,t)$.

Source: Faught et al., [Definition 1.3 and Proposition 1.4, p. 3](https://arxiv.org/pdf/2108.01061v1#page=3). -/
@[expose] public def project : (glue G H r t).Vertex → G.Vertex × H.Vertex :=
  Sum.elim (fun x => (x, t)) (fun y => (r, y.val))
private abbrev JG := glue G H r t
private abbrev inc := includeRight G H r t
private abbrev proj := project G H r t
private lemma piR (y : H.Vertex) : proj G H r t (inc G H r t y) = (r, y) := by
  by_cases h : y = t <;> simp [proj, project, inc, includeRight, h]
private lemma injR : Function.Injective (inc G H r t) := by
  intro a b eq; have h := congrArg (proj G H r t) eq
  simpa only [piR, Prod.mk.injEq, true_and] using h

/-- **Looplessness under a one-vertex sum.** Gluing at one vertex cannot identify the two
ends of an edge within a summand.

Source: Faught et al., [Definition 1.3, p. 3](https://arxiv.org/pdf/2108.01061v1#page=3). -/
public theorem glue_loopless (l : ∀ e, G.end₁ e ≠ G.end₂ e) (s : ∀ e, H.end₁ e ≠ H.end₂ e) :
    ∀ e, (glue G H r t).end₁ e ≠ (glue G H r t).end₂ e := by
  rintro (e | e) eq
  · exact l e (Sum.inl.inj eq)
  · exact s e (injR G H r t eq)

/-- **Connectivity under a one-vertex sum.** The connected walks in each component reach
the common vertex, giving connectivity of the combined network.

Source: Faught et al., [Definition 1.3, p. 3](https://arxiv.org/pdf/2108.01061v1#page=3). -/
public theorem glue_connected (c : (underlyingGraph G.end₁ G.end₂).Connected)
    (d : (underlyingGraph H.end₁ H.end₂).Connected) :
    (underlyingGraph (glue G H r t).end₁ (glue G H r t).end₂).Connected := by
  let K := JG G H r t
  let left : underlyingGraph G.end₁ G.end₂ →g underlyingGraph K.end₁ K.end₂ :=
    ⟨Sum.inl, by
      intro u v h; obtain ⟨ne, e, p⟩ := (underlyingGraph_adj ..).mp h
      apply (underlyingGraph_adj ..).mpr; refine ⟨fun eq => ne (Sum.inl.inj eq), Sum.inl e, ?_⟩
      rcases p with ⟨p, q⟩ | ⟨p, q⟩
      · exact Or.inl ⟨congrArg _ p, congrArg _ q⟩
      · exact Or.inr ⟨congrArg _ p, congrArg _ q⟩⟩
  let right : underlyingGraph H.end₁ H.end₂ →g underlyingGraph K.end₁ K.end₂ :=
    ⟨inc G H r t, by
      intro u v h; obtain ⟨ne, e, p⟩ := (underlyingGraph_adj ..).mp h
      apply (underlyingGraph_adj ..).mpr; refine ⟨fun eq => ne (injR G H r t eq), Sum.inr e, ?_⟩
      rcases p with ⟨p, q⟩ | ⟨p, q⟩
      · exact Or.inl ⟨congrArg (inc G H r t) p, congrArg (inc G H r t) q⟩
      · exact Or.inr ⟨congrArg (inc G H r t) p, congrArg (inc G H r t) q⟩⟩
  apply (underlyingGraph K.end₁ K.end₂).connected_iff_exists_forall_reachable.mpr
  refine ⟨Sum.inl r, ?_⟩
  rintro (x | y)
  · exact (c r x).map left
  · have h := (d t y.val).map right
    change (underlyingGraph K.end₁ K.end₂).Reachable (inc G H r t t) (inc G H r t y.val) at h
    simpa [inc, includeRight, y.prop] using h

private lemma energy_edges (x y : G.Vertex → ℝ) : x ⬝ᵥ (L G w *ᵥ y) = ∑ e,
    w e * (x (G.end₁ e) - x (G.end₂ e)) * (y (G.end₁ e) - y (G.end₂ e)) := by
  unfold L laplacian
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal, vecMul_orientedIncidence_apply]; apply sum_congr rfl
  intro e _; ring

private lemma energy_paste (v : H.Edge → ℝ) (x : (JG G H r t).Vertex → ℝ)
    (a : G.Vertex → ℝ) (b : H.Vertex → ℝ) :
    x ⬝ᵥ (L (JG G H r t) (Sum.elim w v) *ᵥ fun i => a (proj G H r t i).1 + b (proj G H r t i).2) =
      (x ∘ Sum.inl) ⬝ᵥ (L G w *ᵥ a) + (x ∘ inc G H r t) ⬝ᵥ (L H v *ᵥ b) := by
  rw [energy_edges (JG G H r t) (Sum.elim w v), energy_edges G w, energy_edges H v]
  change ∑ e : G.Edge ⊕ H.Edge, _ = _; rw [Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl; intro e _; change w e * (x (Sum.inl (G.end₁ e)) - x (Sum.inl (G.end₂ e))) *
      ((a (G.end₁ e) + b t) - (a (G.end₂ e) + b t)) = _
    simp only [add_sub_add_right_eq_sub, Function.comp_apply]
  · apply sum_congr rfl; intro e _
    change v e * (x (inc G H r t (H.end₁ e)) - x (inc G H r t (H.end₂ e)))*
      ((a (proj G H r t (inc G H r t (H.end₁ e))).1 + b (proj G H r t (inc G H r t (H.end₁ e))).2) -
       (a (proj G H r t (inc G H r t (H.end₂ e))).1 +
        b (proj G H r t (inc G H r t (H.end₂ e))).2)) = _
    simp only [piR, Function.comp_apply]; ring

/-- **Effective resistance across a separating vertex.**
Assume both summands are connected and loopless, with positive conductances.
For any two vertices of the glued
network, their resistance is the sum of the resistances between their projections into the
two summands. This gives both the series law across the joint and invariance on a single side.

Source: Faught et al., [§1.1, Proposition 1.4 and §2, proof of Theorem 2.1, pp. 3–4](https://arxiv.org/pdf/2108.01061v1#page=3), crediting Barrett, Evans and Francis for the cut-vertex theorem on unit resistors. -/
public theorem resistance_glue (v : H.Edge → ℝ) (hw : ∀ e, 0 < w e) (hv : ∀ e, 0 < v e)
    (lg : ∀ e, G.end₁ e ≠ G.end₂ e) (lh : ∀ e, H.end₁ e ≠ H.end₂ e)
    (cg : (underlyingGraph G.end₁ G.end₂).Connected)
    (ch : (underlyingGraph H.end₁ H.end₂).Connected)
    (s z : (glue G H r t).Vertex) :
    let K := glue G H r t; let p := project G H r t
    effectiveResistance K.end₁ K.end₂ (Sum.elim w v) s z =
      effectiveResistance G.end₁ G.end₂ w (p s).1 (p z).1 +
      effectiveResistance H.end₁ H.end₂ v (p s).2 (p z).2 := by
  let p := proj G H r t; let K := JG G H r t; let i := inc G H r t
  obtain ⟨a, ha⟩ := voltage G w hw lg cg (p s).1 (p z).1
  obtain ⟨b, hb⟩ := voltage H v hv lh ch (p s).2 (p z).2
  let u (k : K.Vertex) := a (p k).1 + b (p k).2
  have weak (x : K.Vertex → ℝ) : x ⬝ᵥ (L K (Sum.elim w v) *ᵥ u) = x s - x z := by
    rw [energy_paste G w H r t v x a b, ha, hb]
    simp only [dotProduct_sub, dotProduct_single, mul_one, Function.comp_apply]
    have glueVal (k : K.Vertex) : x (Sum.inl (p k).1) + x (i (p k).2) = x k + x (Sum.inl r) := by
      rcases k with k | k
      · change x (Sum.inl k) + x (inc G H r t t) = _; simp [inc, includeRight]
      · change x (Sum.inl r) + x (inc G H r t k.val) = _; simp [inc, includeRight, k.prop, add_comm]
    change x (Sum.inl (p s).1) - x (Sum.inl (p z).1) + (x (i (p s).2) - x (i (p z).2)) = _
    linarith only [glueVal s, glueVal z]
  have sol : L K (Sum.elim w v) *ᵥ u = Pi.single s 1 - Pi.single z 1 := by
    funext j; have val := weak (Pi.single j 1); rw [single_dotProduct, one_mul] at val
    simpa [Pi.single_apply, eq_comm] using val
  have pos : Pos K (Sum.elim w v) := by
    rintro (e | e)
    · exact hw e
    · exact hv e
  change R K (Sum.elim w v) s z = R G w _ _ + R H v _ _
  rw [drop_of K _ pos sol, drop_of G w hw ha, drop_of H v hv hb]; dsimp only [u]; ring

private noncomputable def total (f : G.Vertex → ℝ) := ∑ x, D G w x * f x
private lemma total_edges (f : G.Vertex → ℝ) :
    total G w f = ∑ e, w e * (f (G.end₁ e) + f (G.end₂ e)) :=
  sum_mul_weightedDegree G.end₁ G.end₂ w f
private lemma total_glue (v : H.Edge → ℝ) (f : (JG G H r t).Vertex → ℝ) :
    total (JG G H r t) (Sum.elim w v) f =
      total G w (f ∘ Sum.inl) + total H v (f ∘ inc G H r t) := by
  rw [total_edges, total_edges, total_edges]; exact Fintype.sum_sum_type ..
private lemma total_const (b : ℝ) : total G w (fun _ => b) = 2 * (∑ e, w e) * b := by
  unfold total; rw [← sum_mul, sum_weightedDegree]
private lemma total_add (f g : G.Vertex → ℝ) :
    total G w (fun i => f i + g i) = total G w f + total G w g := by
  simp [total, mul_add, sum_add_distrib]
private lemma total_scale (b : ℝ) (f : G.Vertex → ℝ) :
    total G w (fun i => b * f i) = b * total G w f := by
  unfold total; rw [mul_sum]; apply sum_congr rfl; intro i _; ring

/-- **Transfer of a resistance moment through the joint.**
Assume both summands are connected and loopless, with positive conductances.
The moment at a vertex of the
sum equals the two projected moments, plus the resistance from each projected vertex to its
own root times the volume of the opposite network. At the joint the moments simply add.

Source: Faught et al., [§2, Lemma 2.2, p. 5](https://arxiv.org/pdf/2108.01061v1#page=5), for transfer of a rooted moment along one-vertex sums. -/
public theorem moment_glue (v : H.Edge → ℝ) (hw : ∀ e, 0 < w e) (hv : ∀ e, 0 < v e)
    (lg : ∀ e, G.end₁ e ≠ G.end₂ e) (lh : ∀ e, H.end₁ e ≠ H.end₂ e)
    (cg : (underlyingGraph G.end₁ G.end₂).Connected)
    (ch : (underlyingGraph H.end₁ H.end₂).Connected)
    (x : (glue G H r t).Vertex) :
    let p := project G H r t x
    moment (glue G H r t) (Sum.elim w v) x = moment G w p.1 + moment H v p.2 +
      2 * (∑ e, v e) * effectiveResistance G.end₁ G.end₂ w r p.1 +
      2 * (∑ e, w e) * effectiveResistance H.end₁ H.end₂ v t p.2 := by
  let K := JG G H r t; let p := proj G H r t
  change total K _ (fun y => R K _ y x) = _
  rw [total_glue]; have res := resistance_glue G w H r t v hw hv lg lh cg ch
  have l (a : G.Vertex) : R K (Sum.elim w v) (Sum.inl a) x =
      R G w a (p x).1 + R H v t (p x).2 := res _ _
  have q (b : H.Vertex) : R K (Sum.elim w v) (inc G H r t b) x =
      R G w r (p x).1 + R H v b (p x).2 := by
    have e := res (inc G H r t b) x
    change _ = R G w (proj G H r t (inc G H r t b)).1 _ +
      R H v (proj G H r t (inc G H r t b)).2 _ at e
    simpa only [piR] using e
  change total G w (fun a => R K _ (.inl a) x) + total H v (fun b => R K _ (inc G H r t b) x) = _
  simp_rw [l, q]; rw [total_add, total_add, total_const, total_const]
  change (moment G w (p x).1 + _) + (_ + moment H v (p x).2) = _; ring

/-- **Kemeny's one-separation formula.** Put $m_i$ equal to the total edge conductance
of side $i$. The constant of the glued walk is the weighted average of $K_1+\mu_2(t)$ and
$K_2+\mu_1(r)$ with weights $m_1,m_2$. Each summand is connected and loopless with strictly
positive edge weights and positive total conductance. Unit weights give ordinary edge counts.

Source: Nolan Faught, Mark Kempton and Adam Knudson, [Theorem 2.1, pp. 3–4](https://arxiv.org/pdf/2108.01061v1#page=3), for simple graphs with unit conductances. -/
public theorem kemeny_glue (v : H.Edge → ℝ) (hw : ∀ e, 0 < w e) (hv : ∀ e, 0 < v e)
    (lg : ∀ e, G.end₁ e ≠ G.end₂ e) (lh : ∀ e, H.end₁ e ≠ H.end₂ e)
    (cg : (underlyingGraph G.end₁ G.end₂).Connected)
    (ch : (underlyingGraph H.end₁ H.end₂).Connected)
    (mg : 0 < ∑ e, w e) (mh : 0 < ∑ e, v e) :
    let m := ∑ e, w e; let n := ∑ e, v e
    kemeny (glue G H r t) (Sum.elim w v) =
      (m * (kemeny G w + moment H v t) + n * (kemeny H v + moment G w r)) / (m + n) := by
  let m := ∑ e, w e; let n := ∑ e, v e; let K := JG G H r t; let u := Sum.elim w v
  have edge_total : (∑ e : K.Edge, u e) = m + n := Fintype.sum_sum_type ..
  have mom := moment_glue G w H r t v hw hv lg lh cg ch
  have left (x : G.Vertex) : moment K u (Sum.inl x) =
      moment G w x + moment H v t + 2 * n * R G w x r := by
    have eq := mom (Sum.inl x)
    change _ = moment G w x + moment H v t + 2 * n * R G w r x + 2 * m * R H v t t at eq
    rw [zero_R, sym_R G w hw lg cg r x] at eq; simpa only [mul_zero, add_zero] using eq
  have right (y : H.Vertex) : moment K u (inc G H r t y) =
      moment G w r + moment H v y + 2 * m * R H v y t := by
    have eq := mom (inc G H r t y); dsimp only at eq
    change _ = moment G w (proj G H r t (inc G H r t y)).1 +
      moment H v (proj G H r t (inc G H r t y)).2 +
      2 * n * R G w r (proj G H r t (inc G H r t y)).1 +
      2 * m * R H v t (proj G H r t (inc G H r t y)).2 at eq
    rw [piR] at eq; simp only [zero_R, mul_zero, add_zero] at eq
    rw [sym_R H v hv lh ch y t]; exact eq
  change total K u (moment K u) / (4*∑ e : K.Edge, u e) = _; rw [edge_total, total_glue]
  change (total G w (fun x => moment K u (.inl x)) +
    total H v (fun y => moment K u (inc G H r t y))) / _ = _
  simp_rw [left, right]
  rw [total_add, total_add, total_add, total_add, total_const, total_const,
    total_scale, total_scale]
  change ((total G w (moment G w) + 2 * m * moment H v t + 2 * n * moment G w r)+
    (2 * n * moment G w r + total H v (moment H v) + 2 * m * moment H v t)) / (4 * (m + n)) =
    (m * (total G w (moment G w) / (4 * m) + moment H v t) +
      n * (total H v (moment H v) / (4 * n) + moment G w r)) / (m + n)
  have m0 : m ≠ 0 := mg.ne'; have n0 : n ≠ 0 := mh.ne'; have sum0 : m + n ≠ 0 := (add_pos mg mh).ne'
  field_simp; ring

/-- **Root moment from hitting times in both directions.** In stationary units, the mean time
from the root to a random target is $K$, and the mean time from a random start to the root is
$\mu(r)-K$. Thus a single hitting-time table certifies both quantities needed for attachment.

Source: Faught et al., [Lemma 1.1 and Definition 1.2, pp. 2–3](https://arxiv.org/pdf/2108.01061v1#page=2), for the resistance formulas; the reverse hitting-time expression combines them with the commute-time identity. -/
public theorem target_profile (hw : ∀ e, 0 < w e) (hl : ∀ e, G.end₁ e ≠ G.end₂ e)
    (hc : (underlyingGraph G.end₁ G.end₂).Connected) (hm : 0 < ∑ e, w e) (a : G.Vertex)
    (h : G.Vertex → G.Vertex → ℝ) (hh : ∀ z, IsHittingTimeSolution G.end₁ G.end₂ w hw hc z (h z)) :
    moment G w a = kemeny G w + ∑ z, weightedDegree G.end₁ G.end₂ w z / (2*∑ e, w e) * h a z := by
  rw [← random_target G hw hl hc hm a h hh, ← sum_add_distrib]; unfold moment
  apply sum_congr rfl; intro z _
  have eq := commute_time_identity G.end₁ G.end₂ hw hl hc (hh z) (hh a)
  change h a z + h z a = 2 * (∑ e, w e) * R G w z a at eq
  rw [← mul_add]; rw [add_comm (h z a), eq]; field_simp

private lemma hit_nonneg (hw : Pos G w) (hc : Conn G) (a : G.Vertex)
    (h : G.Vertex → ℝ) (hh : IsHittingTimeSolution G.end₁ G.end₂ w hw hc a h) (z : G.Vertex) :
    0 ≤ h z := by
  classical
  obtain ⟨b, _, least⟩ := exists_min_image univ h ⟨a, mem_univ a⟩
  suffices hb : 0 ≤ h b from hb.trans (least z (mem_univ _))
  by_contra! neg
  have ba : b ≠ a := fun eq => by rw [eq, hh.1] at neg; exact lt_irrefl _ neg
  have step := hh.2 b ba
  have dnn := weightedDegree_nonneg G.end₁ G.end₂ (fun e => (hw e).le) b
  rcases eq_or_lt_of_le dnn with zero | pos
  · rw [← zero, div_zero, add_zero] at step; linarith
  · have bound : D G w b * h b ≤ neighbourSum G.end₁ G.end₂ w h b := by
      unfold D weightedDegree neighbourSum; rw [sum_mul]; apply sum_le_sum; intro e _
      have p := mul_le_mul_of_nonneg_left (least (G.end₁ e) (mem_univ _)) (hw e).le
      have q := mul_le_mul_of_nonneg_left (least (G.end₂ e) (mem_univ _)) (hw e).le
      split_ifs <;> linarith
    have low : h b ≤ neighbourSum G.end₁ G.end₂ w h b / D G w b :=
      (le_div_iff₀ pos).mpr (by rw [mul_comm]; exact bound)
    linarith

/-- **Moment dominates the Kemeny constant.** The difference is nonnegative for each choice
of root in a finite connected positive network with an edge.

Sources:
- L. Ciardo, [*The Braess’ Paradox for Pendant Twins*, (6)–(7), proof of Proposition 3.2, pp. 9–10](https://arxiv.org/pdf/1909.12549#page=10), gives the inequality for unit weights after converting from two-forest counts.
- Faught, Kempton and Knudson, [proof of Corollary 4.3, p. 10](https://arxiv.org/pdf/2108.01061v1#page=10), use this comparison for the sign of the edge-addition correction. Here the weights are positive conductances. -/
public theorem kemeny_le_moment (hw : ∀ e, 0 < w e) (hl : ∀ e, G.end₁ e ≠ G.end₂ e)
    (hc : (underlyingGraph G.end₁ G.end₂).Connected) (hm : 0 < ∑ e, w e) (a : G.Vertex) :
    kemeny G w ≤ moment G w a := by
  choose h hh using exists_isHittingTimeSolution G.end₁ G.end₂ hw hl hc
  rw [target_profile G w hw hl hc hm a h hh]; apply le_add_of_nonneg_right
  exact sum_nonneg fun z _ => mul_nonneg
    (div_nonneg (weightedDegree_nonneg _ _ (fun e => (hw e).le) _)
      (mul_pos (by norm_num) hm).le)
    (hit_nonneg G w hw hc a _ (hh a) z)

/-- **Change in Kemeny's constant for an attachment replacement.** Let a fixed rooted base
network have mass $m$, constant $K_0$ and root moment $\mu_0$. Let the old attachment have
mass $n$, constant $K$ and root moment $\mu$, and the new attachment have mass $n+\ell$,
constant $K'$ and root moment $\mu'$. All three finite networks are connected, loopless, and
have positive conductances and positive total mass. Set $A=\mu'-\mu$, $B=K'-\mu$ and $C=K'-K$.
If $\Delta$ is the new glued constant minus the old one, then
$$
\Delta(m+n)(m+n+\ell)=\ell m(\mu_0-K_0)+Am^2+((A+C)n+B\ell)m+C(n^2+\ell n).
$$
The attachment types may change; $\ell$ need not be positive.

Source: Faught et al., [§4, Theorem 4.2, p. 10](https://arxiv.org/pdf/2108.01061v1#page=10), for adding a set of edges in an unweighted attachment. -/
public theorem replacement (v : H.Edge → ℝ) (F : FiniteMultigraph) (u : F.Vertex) (q : F.Edge → ℝ)
    (hw : ∀ e, 0 < w e) (hv : ∀ e, 0 < v e) (hq : ∀ e, 0 < q e)
    (lg : ∀ e, G.end₁ e ≠ G.end₂ e) (lh : ∀ e, H.end₁ e ≠ H.end₂ e) (lf : ∀ e, F.end₁ e ≠ F.end₂ e)
    (cg : (underlyingGraph G.end₁ G.end₂).Connected)
    (ch : (underlyingGraph H.end₁ H.end₂).Connected)
    (cf : (underlyingGraph F.end₁ F.end₂).Connected)
    (mg : 0 < ∑ e, w e) (mh : 0 < ∑ e, v e) (mf : 0 < ∑ e, q e) :
    let m := ∑ e, w e; let n := ∑ e, v e; let l := (∑ e, q e) - n
    let A := moment F q u - moment H v t; let B := kemeny F q - moment H v t
    let C := kemeny F q - kemeny H v
    (kemeny (glue G F r u) (Sum.elim w q) - kemeny (glue G H r t) (Sum.elim w v)) *
      (m + n) * (m + n + l) =
      l * m * (moment G w r - kemeny G w) + A * m ^ 2 + ((A + C) * n + B * l) * m +
        C * (n ^ 2 + l * n) := by
  dsimp only
  rw [kemeny_glue G w F r u q hw hq lg lf cg cf mg mf,
    kemeny_glue G w H r t v hw hv lg lh cg ch mg mh]
  have a := (add_pos mg mh).ne'; have b := (add_pos mg mf).ne'
  field_simp; ring

end EndpointMapMultigraph.OneSeparation
