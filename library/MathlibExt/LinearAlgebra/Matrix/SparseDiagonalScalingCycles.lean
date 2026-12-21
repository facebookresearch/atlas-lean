/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Algebra.Torsor.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Positive diagonal scaling on a sparse support

Transport the entry ratios multiplicatively along a support forest. The unique tree path and
a non-tree edge make a fundamental cycle. Its product tests the remaining scaling equation.
-/

namespace Matrix

open SimpleGraph
open scoped NNReal

variable {ι κ : Type*}

/-- **Bipartite support graph.** The vertices are all rows and all columns, including isolates.
Row $i$ is adjacent to column $j$ precisely when the nonnegative entry $A_{ij}$ is nonzero. -/
@[expose] public def scalingSupport (A : Matrix ι κ ℝ≥0) : SimpleGraph (ι ⊕ κ) where
  Adj
    | .inl i, .inr j | .inr j, .inl i => A i j ≠ 0
    | _, _ => False
  symm := ⟨by rintro (i | j) (k | l) <;> exact id⟩
  loopless := ⟨by rintro (i | j) <;> exact id⟩

/-- **Positive row and column scaling.** A solution consists of positive multipliers $r_i,s_j$
with $B_{ij}=r_i A_{ij}s_j$ at every entry. A unit of the nonnegative reals is strictly positive. -/
@[ext] public structure PositiveScaling (A B : Matrix ι κ ℝ≥0) where
  /-- The positive factor multiplying each row. -/
  row : ι → (ℝ≥0)ˣ
  /-- The positive factor multiplying each column. -/
  col : κ → (ℝ≥0)ˣ
  entry : ∀ i j, B i j = (row i : ℝ≥0) * A i j * (col j : ℝ≥0)

namespace ScalingCycles

private noncomputable def unit (x : ℝ≥0) : (ℝ≥0)ˣ := if h : x = 0 then 1 else Units.mk0 x h
private lemma val_unit {x : ℝ≥0} (h : x ≠ 0) : (unit x : ℝ≥0) = x := by simp [unit, h]

end ScalingCycles

/-- **Directed entry ratio.** For matrices $A,B$ with nonnegative real entries, first replace
each zero entry by one. From row $i$ to column $j$ the ratio is then $B_{ij}/A_{ij}$, and from
column $j$ to row $i$ it is the reciprocal; between two rows or between two columns it is one. -/
public noncomputable def scalingRatio (A B : Matrix ι κ ℝ≥0) : (ι ⊕ κ) → (ι ⊕ κ) → (ℝ≥0)ˣ
  | .inl i, .inr j => ScalingCycles.unit (B i j) / ScalingCycles.unit (A i j)
  | .inr j, .inl i => (ScalingCycles.unit (B i j) / ScalingCycles.unit (A i j))⁻¹
  | _, _ => 1

/-- **Product of directed ratios along a walk.** For a walk in any graph on the rows and
columns, this is the product of the directed ratios of its steps in walk order. The empty
product is one. -/
@[expose] public noncomputable def scalingWalkProduct (A B : Matrix ι κ ℝ≥0)
    {F : SimpleGraph (ι ⊕ κ)} {u v : ι ⊕ κ} : F.Walk u v → (ℝ≥0)ˣ
  | .nil => 1
  | .cons (v := t) _ p => scalingRatio A B u t * scalingWalkProduct A B p

namespace ScalingCycles

variable {A B : Matrix ι κ ℝ≥0} {F : SimpleGraph (ι ⊕ κ)}

private lemma rev_edge (u v : ι ⊕ κ) : scalingRatio A B v u = (scalingRatio A B u v)⁻¹ := by
  cases u <;> cases v <;> simp [scalingRatio]

private lemma prod_concat {u v w : ι ⊕ κ} (p : F.Walk u v) (h : F.Adj v w) :
    scalingWalkProduct A B (p.concat h) = scalingWalkProduct A B p * scalingRatio A B v w := by
  induction p with
  | nil => simp [Walk.concat_nil, scalingWalkProduct]
  | cons _ p ih => rw [Walk.concat_cons, scalingWalkProduct, scalingWalkProduct, ih, mul_assoc]

private abbrev Fits (F : SimpleGraph (ι ⊕ κ)) (A B : Matrix ι κ ℝ≥0) (f : (ι ⊕ κ) → (ℝ≥0)ˣ) :=
  ∀ ⦃u v⦄, F.Adj u v → f v = f u * scalingRatio A B u v

private lemma transport {f : (ι ⊕ κ) → (ℝ≥0)ˣ} (hf : Fits F A B f) {u v} (p : F.Walk u v) :
    f v = f u * scalingWalkProduct A B p := by
  induction p with
  | nil => simp [scalingWalkProduct]
  | cons h p ih => rw [ih, hf h, scalingWalkProduct, mul_assoc]

private noncomputable def fromRoot (F : SimpleGraph (ι ⊕ κ)) (A B : Matrix ι κ ℝ≥0)
    (r v : ι ⊕ κ) : (ℝ≥0)ˣ := by
  classical exact if h : F.Reachable r v then scalingWalkProduct A B h.some.toPath.val else 1

private lemma tree_edge (hF : F.IsAcyclic) {r u v} (hu : F.Reachable r u) (a : F.Adj u v) :
    fromRoot F A B r v = fromRoot F A B r u * scalingRatio A B u v := by
  classical
  have hv := hu.trans a.reachable
  rw [fromRoot, dite_eq_left hv, fromRoot, dite_eq_left hu]
  let p := hu.some.toPath; let q := hv.some.toPath
  change scalingWalkProduct A B q.val = scalingWalkProduct A B p.val * _
  by_cases hc : u ∈ q.val.support
  · rw [hF.path_concat p.property q.property a hc, prod_concat]
  · have hc' := hF.mem_support_of_ne_mem_support_of_adj_of_isPath p.property q.property a hc
    rw [hF.path_concat q.property p.property a.symm hc', prod_concat, rev_edge v u]; group

private noncomputable def roots (F : SimpleGraph (ι ⊕ κ)) (v : ι ⊕ κ) :=
  (F.connectedComponentMk v).out

private lemma root_reachable (v : ι ⊕ κ) : F.Reachable (roots F v) v :=
  ConnectedComponent.exact (F.connectedComponentMk v).out_eq

private lemma forest_fits (hF : F.IsAcyclic) :
    Fits F A B (fun v => fromRoot F A B (roots F v) v) := by
  intro u v a
  have h : roots F u = roots F v := congrArg Quot.out (ConnectedComponent.sound a.reachable)
  dsimp only; rw [← h]; exact tree_edge hF (root_reachable u) a

private abbrev Pot (s : PositiveScaling A B) : (ι ⊕ κ) → (ℝ≥0)ˣ :=
  Sum.elim (fun i => (s.row i)⁻¹) s.col

private theorem fits_iff (f : (ι ⊕ κ) → (ℝ≥0)ˣ) (hs : ∀ i j, A i j = 0 ↔ B i j = 0) :
    Fits (scalingSupport A) A B f ↔ ∀ i j,
      B i j = ((f (.inl i))⁻¹ : (ℝ≥0)ˣ).val * A i j * (f (.inr j)).val := by
  have test (i j) (h : A i j ≠ 0) :
      f (.inr j) = f (.inl i) * scalingRatio A B (.inl i) (.inr j) ↔
      B i j = ((f (.inl i))⁻¹ : (ℝ≥0)ˣ).val * A i j * (f (.inr j)).val := by
    change _ = _ * (unit (B i j) / unit (A i j)) ↔ _
    have hB := (hs i j).not.mp h
    have eqv : f (.inr j) = f (.inl i) * (unit (B i j) / unit (A i j)) ↔
        unit (B i j) = (f (.inl i))⁻¹ * unit (A i j) * f (.inr j) := by
      constructor
      · intro e; rw [e]; simp [div_eq_mul_inv, mul_comm, mul_left_comm]
      · intro e; rw [e, div_eq_mul_inv]; symm
        calc
          _ = (f (.inl i) * (f (.inl i))⁻¹) * (unit (A i j) * (unit (A i j))⁻¹) * f (.inr j) :=
            by simp only [mul_assoc, mul_left_comm, mul_comm]
          _ = _ := by simp
    rw [eqv, Units.ext_iff]; simp only [Units.val_mul, val_unit hB, val_unit h]
  constructor
  · intro hf i j; by_cases h : A i j = 0
    · rw [h, (hs i j).mp h]; simp
    · exact (test i j h).mp (hf (show (scalingSupport A).Adj (.inl i) (.inr j) from h))
  · intro hf u v a; cases u with
    | inl i => cases v with
      | inl k => exact False.elim a
      | inr j => exact (test i j a).mpr (hf i j)
    | inr j => cases v with
      | inr l => exact False.elim a
      | inl i => have h := (test i j a).mpr (hf i j); rw [h, rev_edge (.inl i) (.inr j)]; group

private lemma same (s : PositiveScaling A B) (i j) : A i j = 0 ↔ B i j = 0 := by
  rw [s.entry]; simp [(s.row i).ne_zero, (s.col j).ne_zero]

private lemma pot_fits (s : PositiveScaling A B) : Fits (scalingSupport A) A B (Pot s) := by
  apply (fits_iff _ (same s)).mpr
  intro i j; simpa [Pot] using s.entry i j

private theorem all_edges (f : (ι ⊕ κ) → (ℝ≥0)ˣ)
    (h : ∀ i j, A i j ≠ 0 → f (.inr j) = f (.inl i) * scalingRatio A B (.inl i) (.inr j)) :
    Fits (scalingSupport A) A B f := by
  rintro (i | j) (k | l) a
  · exact False.elim a
  · exact h _ _ a
  · rw [h _ _ a, rev_edge (.inl k) (.inr j)]; group
  · exact False.elim a

end ScalingCycles

open ScalingCycles

/-- **Reconstruction of a scaling from a forest.** Let $A,B$ have the same support. Let $F$ be
an acyclic graph on the rows and columns with the same connected components as the support
graph of $A$. Suppose that for every nonzero $A_{ij}$ whose row and column are not adjacent in
$F$, the product of the directed ratios along the $F$-path from row $i$ to column $j$, followed
by the step from column $j$ back to row $i$, is one. Choose a root in each component and
multiply the directed ratios along the path from the root to each vertex, so that a root has
value one. The reciprocal of this value at each row and the value at each column are the row
and column factors of the scaling. -/
public noncomputable def positiveScalingFromForest (A B : Matrix ι κ ℝ≥0)
    (hs : ∀ i j, A i j = 0 ↔ B i j = 0) (F : SimpleGraph (ι ⊕ κ))
    (hf : F.IsAcyclic) (hc : F.Reachable = (scalingSupport A).Reachable)
    (test : ∀ i j, A i j ≠ 0 → ¬F.Adj (.inl i) (.inr j) → ∀ p : F.Path (.inl i) (.inr j),
      scalingWalkProduct A B p.val * scalingRatio A B (.inr j) (.inl i) = 1) :
    PositiveScaling A B := by
  classical
  let f := fun v => fromRoot F A B (roots F v) v
  have ft : Fits F A B f := forest_fits hf
  have hh : Fits (scalingSupport A) A B f := by
    apply all_edges; intro i j a
    by_cases tree : F.Adj (.inl i) (.inr j)
    · exact ft tree
    · have hr : F.Reachable (.inl i) (.inr j) := hc ▸
        (show (scalingSupport A).Adj (.inl i) (.inr j) from a).reachable
      let p := hr.some.toPath
      have hp := test i j a tree p
      rw [rev_edge (.inl i) (.inr j), mul_inv_eq_one] at hp
      exact (transport ft p.val).trans (congrArg (f (.inl i) * ·) hp)
  exact ⟨fun i => (f (.inl i))⁻¹, fun j => f (.inr j), (fits_iff f hs).mp hh⟩

/-- **Fundamental-cycle criterion for positive diagonal scaling.** Let $A,B$ have the same
support and nonnegative entries. Choose any spanning forest $F$ of the bipartite support
graph. For each occupied edge outside $F$, follow the unique forest path from its row to its
column, then return along that edge. Positive factors $B_{ij}=r_i A_{ij}s_j$ exist exactly
when every such cycle has product one, multiplying $B_{ij}/A_{ij}$ on row-to-column steps
and $A_{ij}/B_{ij}$ on column-to-row steps. Isolated vertices are allowed.

Source: M. Idel, *A review of matrix scaling and Sinkhorn's normal form for matrices and
positive maps*, [arXiv:1609.06349v1](https://arxiv.org/pdf/1609.06349v1#page=22), (22), p. 22,
and §8.1, p. 51, credits Mosteller and Berger–Kelley for invariance of cross-products and
cycle products, respectively; those works were not read separately. The sparse converse and
spanning-forest reconstruction are derived here. -/
public theorem positiveScaling_iff_fundamental_cycles (A B : Matrix ι κ ℝ≥0)
    (hs : ∀ i j, A i j = 0 ↔ B i j = 0) (F : SimpleGraph (ι ⊕ κ)) (hle : F ≤ scalingSupport A)
    (hf : F.IsAcyclic) (hc : F.Reachable = (scalingSupport A).Reachable) :
    Nonempty (PositiveScaling A B) ↔ ∀ i j, A i j ≠ 0 → ¬F.Adj (.inl i) (.inr j) →
      ∀ p : F.Path (.inl i) (.inr j),
        scalingWalkProduct A B p.val * scalingRatio A B (.inr j) (.inl i) = 1 := by
  classical
  constructor
  · rintro ⟨s⟩ i j a _ p
    have hG := pot_fits s
    have ht := transport (A := A) (B := B) (fun {_ _} h => hG (hle h)) p.val
    have he := hG (show (scalingSupport A).Adj (.inl i) (.inr j) from a)
    rw [he] at ht
    have h := mul_left_cancel ht
    rw [← h, rev_edge (.inl i) (.inr j), mul_inv_cancel]
  · exact fun test => ⟨positiveScalingFromForest A B hs F hf hc test⟩

/-- **Directed ratios on an occupied edge.** When $A_{ij}$ and $B_{ij}$ are both nonzero, the
directed ratios from row $i$ to column $j$ and back are $B_{ij}/A_{ij}$ and its reciprocal. -/
public theorem scalingRatio_values (A B : Matrix ι κ ℝ≥0) {i j} (ha : A i j ≠ 0) (hb : B i j ≠ 0) :
    (scalingRatio A B (.inl i) (.inr j)).val = B i j / A i j ∧
      (scalingRatio A B (.inr j) (.inl i)).val = (B i j / A i j)⁻¹ := by
  simp [scalingRatio, Units.val_div_eq_div_val, val_unit ha, val_unit hb]

namespace PositiveScaling

variable {A B : Matrix ι κ ℝ≥0}

/-- **Component rescaling of diagonal factors.** Multiply every row factor in a support
component by that component's positive parameter and divide every column factor there by the
same parameter. This also acts on isolated rows and columns. -/
@[expose] public noncomputable def gauge (g : (scalingSupport A).ConnectedComponent → (ℝ≥0)ˣ)
    (s : PositiveScaling A B) : PositiveScaling A B where
  row i := g ((scalingSupport A).connectedComponentMk (.inl i)) * s.row i
  col j := (g ((scalingSupport A).connectedComponentMk (.inr j)))⁻¹ * s.col j
  entry i j := by
    rw [s.entry, Units.val_mul, Units.val_mul]
    by_cases a : A i j = 0
    · simp [a]
    · have adj : (scalingSupport A).Adj (.inl i) (.inr j) := a
      have eq := ConnectedComponent.sound adj.reachable
      rw [eq]; simp [mul_assoc, mul_comm, mul_left_comm]

private noncomputable def difference (s t : PositiveScaling A B) :
    (scalingSupport A).ConnectedComponent → (ℝ≥0)ˣ :=
  ConnectedComponent.lift (fun v => Pot t v / Pot s v) (by
    intro v w p _
    rw [transport (pot_fits t) p, transport (pot_fits s) p]
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm])

private lemma gauge_diff (s t : PositiveScaling A B) : gauge (difference s t) t = s := by
  apply PositiveScaling.ext <;> funext i
  · change ((t.row i)⁻¹ / (s.row i)⁻¹) * t.row i = s.row i
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  · change (t.col i / s.col i)⁻¹ * t.col i = s.col i
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]

private lemma diff_gauge (g : (scalingSupport A).ConnectedComponent → (ℝ≥0)ˣ)
    (s : PositiveScaling A B) : difference (gauge g s) s = g := by
  funext c; induction c using ConnectedComponent.ind with | h v =>
    cases v with
    | inl i => change (s.row i)⁻¹ / (_ * s.row i)⁻¹ = _; simp [div_eq_mul_inv, mul_left_comm]
    | inr j => change s.col j / (_⁻¹ * s.col j) = _; simp [div_eq_mul_inv, mul_comm, mul_left_comm]

/-- **Torsor of positive diagonal scalings.** If a solution exists, the group of positive
multipliers indexed by support components acts freely and transitively on all solutions. The
action is component rescaling: rows acquire the parameter and columns its inverse. -/
@[instance_reducible] public noncomputable def componentTorsor [Nonempty (PositiveScaling A B)] :
    Torsor ((scalingSupport A).ConnectedComponent → (ℝ≥0)ˣ) (PositiveScaling A B) where
  smul := gauge
  one_smul s := by
    apply PositiveScaling.ext <;> funext i
    · change 1 * s.row i = _; simp
    · change (1 : (ℝ≥0)ˣ)⁻¹ * s.col i = _; simp
  mul_smul g h s := by
    apply PositiveScaling.ext <;> funext i
    · change (g _ * h _) * s.row i = g _ * (h _ * s.row i); rw [mul_assoc]
    · change (g _ * h _)⁻¹ * s.col i = (g _)⁻¹ * ((h _)⁻¹ * s.col i)
      simp [mul_assoc, mul_left_comm]
  sdiv := difference
  sdiv_smul' := gauge_diff
  smul_sdiv' := diff_gauge

/-- **Unique component parameter between two scalings.** For any two solutions $s,t$, exactly
one assignment of positive parameters to all support components takes $s$ to $t$ by multiplying
the row factors and dividing the column factors. -/
public theorem existsUnique_gauge (s t : PositiveScaling A B) :
    ∃! g : (scalingSupport A).ConnectedComponent → (ℝ≥0)ˣ, gauge g s = t := by
  refine ⟨difference t s, gauge_diff t s, fun g h => ?_⟩
  rw [← h, diff_gauge]

end PositiveScaling
end Matrix
