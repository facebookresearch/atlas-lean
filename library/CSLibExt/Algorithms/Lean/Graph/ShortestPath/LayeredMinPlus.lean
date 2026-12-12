/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.MatrixPower
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The (min,+) product as shortest distances in a layered graph

For two square matrices over the integers with $+\infty$, the first matrix gives the weights
from layer 0 to layer 1 and the second gives the weights from layer 1 to layer 2. There are
$n$ vertices in each layer. Infinite weights denote absent edges, including every diagonal
entry. The digraph is acyclic, and the distances from layer 0 to layer 2 give the (min,+)
product, with infinite distance for unreachable pairs. If $n=0$, there are no vertices.

## References

* Virginia Vassilevska Williams and R. Ryan Williams, *Subcubic Equivalences Between Path,
  Matrix, and Triangle Problems*, Journal of the ACM 65(5), Article 27, 2018, pp. 27:1–27:38.
  The proof of Theorem 5.1 (p. 27:22) uses the analogous three-layer construction for
  undirected APSP, shifting weights to rule out longer detours. Here the edges are directed
  and need no shift.
* Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein,
  *Introduction to Algorithms*, 3rd ed., MIT Press, 2009, §25.1, equations (25.2)–(25.3),
  for the bounded shortest-path and min-plus matrix power interpretation.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Matrix

open FloydWarshall
open scoped BigOperators

/-- **Weights of the three-layer product graph.** For $n\times n$ min-plus matrices $A,B$
over $\mathbb Z\cup\{+\infty\}$, index the $3n$ vertices by $(\ell,i)$ with $\ell\in\{0,1,2\}$
and $i\in\{0,\ldots,n-1\}$ via `finProdFinEquiv`. The weight from $(0,i)$ to $(1,j)$ is
$A_{ij}$ and the weight from $(1,j)$ to $(2,k)$ is $B_{jk}$. All other weights, including
the diagonal, are $+\infty$. A weight of $+\infty$ denotes an absent edge. -/
@[expose] public def layeredWeight {n : Nat}
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop Int))) (u v : Fin (3 * n)) : WithTop Int :=
  let x : Fin 3 × Fin n := finProdFinEquiv.symm u
  let y : Fin 3 × Fin n := finProdFinEquiv.symm v
  if x.1 = 0 ∧ y.1 = 1 then MinTropical.untrop (A x.2 y.2)
  else if x.1 = 1 ∧ y.1 = 2 then MinTropical.untrop (B x.2 y.2)
  else ⊤

private lemma layeredWeight_blocks {n : Nat}
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop Int))) (x y : Fin 3 × Fin n) :
    layeredWeight A B (finProdFinEquiv x) (finProdFinEquiv y) =
      if x.1 = 0 ∧ y.1 = 1 then MinTropical.untrop (A x.2 y.2)
      else if x.1 = 1 ∧ y.1 = 2 then MinTropical.untrop (B x.2 y.2)
      else ⊤ := by
  simp only [layeredWeight, Equiv.symm_apply_apply]

private def layer {n : Nat} (v : Fin (3 * n)) : Nat :=
  (finProdFinEquiv.symm v : Fin 3 × Fin n).1.val

private lemma layer_step {n : Nat}
    {A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop Int))} {u v : Fin (3 * n)}
    (h : layeredWeight A B u v ≠ ⊤) : layer u + 1 = layer v := by
  have hblocks :
      ((finProdFinEquiv.symm u : Fin 3 × Fin n).1 = 0 ∧
        (finProdFinEquiv.symm v : Fin 3 × Fin n).1 = 1) ∨
      ((finProdFinEquiv.symm u : Fin 3 × Fin n).1 = 1 ∧
        (finProdFinEquiv.symm v : Fin 3 × Fin n).1 = 2) := by
    by_contra hne
    exact h (by
      simp only [layeredWeight, ite_eq_right (not_or.mp hne).1, ite_eq_right (not_or.mp hne).2])
  rcases hblocks with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [layer, layer, hu, hv] <;> decide

private lemma layer_add_length {n : Nat}
    {A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop Int))} {u v : Fin (3 * n)}
    {p : List (Fin (3 * n))} (hp : IsWeightedPath (layeredWeight A B) u v p) :
    layer u + (p.length - 1) = layer v := by
  have hc := isWeightedPath_iff.mp hp
  clear hp
  induction hc using List.IsChainFromTo.head_induction_on with
  | h_refl => simp
  | @h_head a b c chain hab hb ih =>
    have hstep := layer_step hab
    have hpos := hb.length_pos
    calc
      layer a + ((a :: chain).length - 1) = layer b + (chain.length - 1) := by
        simp only [List.length_cons]
        omega
      _ = layer c := ih

private def padded {n : Nat} (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop Int))) :
    Matrix (Fin (3 * n)) (Fin (3 * n)) (MinTropical (WithTop Int)) :=
  Matrix.of fun u v => if u = v then 1 else MinTropical.trop (layeredWeight A B u v)

private lemma padded_square {n : Nat}
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop Int))) (i k : Fin n) :
    (padded A B ^ 2) (finProdFinEquiv (0, i)) (finProdFinEquiv (2, k)) = (A * B) i k := by
  rw [pow_two, Matrix.mul_apply, Matrix.mul_apply]
  calc
    _ = ∑ x : Fin 3 × Fin n,
        padded A B (finProdFinEquiv (0, i)) (finProdFinEquiv x) *
          padded A B (finProdFinEquiv x) (finProdFinEquiv (2, k)) :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun x => by rw [Equiv.apply_symm_apply])
    _ = _ := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_three]
      simp (config := { decide := true }) [padded, layeredWeight_blocks, Prod.ext_iff,
        MinTropical.trop_top]

private lemma triple_of_bounded_chain {α : Type*} {R : α → α → Prop} {u v : α}
    {p : List α} (hp : p.IsChainFromTo R u v) (hne : u ≠ v) (hskip : ¬ R u v)
    (hlen : p.length - 1 ≤ 2) : ∃ x, p = [u, x, v] ∧ R u x ∧ R x v := by
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · exact (hp.ne_nil rfl).elim
  · exact (hne (hp.head_eq.symm.trans hp.getLast_eq)).elim
  · obtain ⟨hab, rfl, rfl⟩ := List.isChainFromTo_pair_iff.mp hp
    exact (hskip hab).elim
  · have ht : tail = [] := by
      simp only [List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst tail
    have ha : a = u := hp.head_eq
    have hc : c = v := hp.getLast_eq
    subst a c
    exact ⟨b, rfl, by simpa [List.isChain_cons_cons] using hp.isChain⟩

private lemma boundedPath_transfer {n : Nat}
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop Int))) (i k : Fin n)
    (p : List (Fin (3 * n))) :
    let u := finProdFinEquiv (0, i)
    let v := finProdFinEquiv (2, k)
    let w := layeredWeight A B
    let W := fun x y => MinTropical.untrop (padded A B x y)
    ((IsWeightedPath W u v p ∧ p.length - 1 ≤ 2) →
      IsWeightedPath w u v p ∧ pathWeight w p = pathWeight W p) ∧
    (IsWeightedPath w u v p →
      IsWeightedPath W u v p ∧ p.length - 1 ≤ 2 ∧ pathWeight w p = pathWeight W p) := by
  let u : Fin (3 * n) := finProdFinEquiv (0, i)
  let v : Fin (3 * n) := finProdFinEquiv (2, k)
  let w := layeredWeight A B
  let W := fun x y => MinTropical.untrop (padded A B x y)
  change ((IsWeightedPath W u v p ∧ p.length - 1 ≤ 2) →
      IsWeightedPath w u v p ∧ pathWeight w p = pathWeight W p) ∧
    (IsWeightedPath w u v p →
      IsWeightedPath W u v p ∧ p.length - 1 ≤ 2 ∧ pathWeight w p = pathWeight W p)
  have hu : layer u = 0 := by simp [u, layer]
  have hv : layer v = 2 := by simp [v, layer]
  have hne : u ≠ v := by
    intro heq
    rw [heq, hv] at hu
    omega
  have hskip : w u v = ⊤ := by
    by_contra h
    have hs := layer_step h
    omega
  have hoff {x y : Fin (3 * n)} (h : x ≠ y) : W x y = w x y := by
    simp [W, w, padded, h]
  have hskipW : W u v = ⊤ := (hoff hne).trans hskip
  have hlength (hp : IsWeightedPath w u v p) : p.length - 1 ≤ 2 := by
    have hs := layer_add_length hp
    omega
  rw [isWeightedPath_iff, isWeightedPath_iff]
  constructor
  · rintro ⟨hp, hlen⟩
    obtain ⟨x, rfl, hux, hxv⟩ := triple_of_bounded_chain hp hne (by simp [hskipW]) hlen
    have hux' : u ≠ x := fun heq => hxv (heq ▸ hskipW)
    have hxv' : x ≠ v := fun heq => hux (heq.symm ▸ hskipW)
    rw [hoff hux'] at hux
    rw [hoff hxv'] at hxv
    have hchain : ([u, x, v] : List (Fin (3 * n))).IsChainFromTo
        (fun a b => w a b ≠ ⊤) u v :=
      (List.isChainFromTo_singleton.cons (b := v) (a := x) hxv).cons hux
    exact ⟨hchain, by simp only [pathWeight_triple, hoff hux', hoff hxv']⟩
  · intro hp
    have hlen := hlength (isWeightedPath_iff.mpr hp)
    obtain ⟨x, rfl, hux, hxv⟩ := triple_of_bounded_chain hp hne (by simp [hskip]) hlen
    have hux' : u ≠ x := fun heq => hxv (heq ▸ hskip)
    have hxv' : x ≠ v := fun heq => hux (heq.symm ▸ hskip)
    rw [← hoff hux'] at hux
    rw [← hoff hxv'] at hxv
    have hchain : ([u, x, v] : List (Fin (3 * n))).IsChainFromTo
        (fun a b => W a b ≠ ⊤) u v :=
      (List.isChainFromTo_singleton.cons (b := v) (a := x) hxv).cons hux
    exact ⟨hchain, hlen, by simp only [pathWeight_triple, hoff hux', hoff hxv']⟩

/-- **The (min,+) product as shortest distances in a layered graph.** For arbitrary
$n\times n$ matrices $A,B$ over $\mathbb Z\cup\{+\infty\}$, use the three-layer digraph
`layeredWeight A B` with $3n$ vertices. Only the $0\to1$ and $1\to2$ blocks have edges,
weighted by $A$ and $B$ respectively; infinite entries are absent edges. Every closed
finite-weight path has at most one vertex, so there are no cycles and in particular no
negative cycles. For every $i,k$, the unrestricted shortest-path distance from $(0,i)$ to
$(2,k)$ is $(A\star B)_{ik}=\min_j(A_{ij}+B_{jk})$, with value $+\infty$ if unreachable.
This reduces the product to all-pairs shortest distances on $3n$ vertices. There is no
positivity assumption, and for $n=0$ there are no endpoints to query.

This is the directed, unshifted analogue of the construction in Virginia Vassilevska Williams
and R. Ryan Williams, *Subcubic Equivalences Between Path, Matrix, and Triangle Problems*,
proof of Theorem 5.1 (p. 27:22). The bounded-path interpretation follows Cormen, Leiserson,
Rivest, and Stein, *Introduction to Algorithms*, 3rd ed., §25.1, equations (25.2)–(25.3). -/
public theorem layeredMinPlus_spec {n : Nat}
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop Int))) :
    (∀ v p, IsWeightedPath (layeredWeight A B) v v p → p.length ≤ 1) ∧
    (∀ p, ¬IsNegativeCycle (layeredWeight A B) p) ∧
    ∀ i k, IsStageShortestPathWeight (layeredWeight A B) (3 * n)
      (finProdFinEquiv (0, i)) (finProdFinEquiv (2, k)) (MinTropical.untrop ((A * B) i k)) := by
  have hclosed v p (hp : IsWeightedPath (layeredWeight A B) v v p) : p.length ≤ 1 := by
    have hs := layer_add_length hp
    omega
  refine ⟨hclosed, ?_, ?_⟩
  · intro p hcycle
    obtain ⟨v, hp, hlen⟩ := hcycle.exists_closed_path
    have hle := hclosed v p hp
    omega
  · intro i k
    have hdiag (v : Fin (3 * n)) : MinTropical.untrop (padded A B v v) = 0 := by
      simp [padded]
    have h := matrix_pow_edgeBounded (padded A B) hdiag 2
      (finProdFinEquiv (0, i)) (finProdFinEquiv (2, k))
    rw [padded_square, isEdgeBoundedShortestPathWeight_iff] at h
    apply isStageShortestPathWeight_full_iff.mpr
    refine ⟨?_, h.2.imp_right ?_⟩
    · intro p hp
      obtain ⟨hp', hlen, heq⟩ := (boundedPath_transfer A B i k p).2 hp
      rw [heq]
      exact h.1 p hp' hlen
    · rintro ⟨p, hp, hlen, hd⟩
      obtain ⟨hp', heq⟩ := (boundedPath_transfer A B i k p).1 ⟨hp, hlen⟩
      exact ⟨p, hp', heq.trans hd⟩

end Cslib.Algorithms.Lean.Matrix
