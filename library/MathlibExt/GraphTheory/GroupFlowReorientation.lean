/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Reorienting abelian-group flows

Work with an edge-indexed multigraph: parallel edges have separate labels and separate
coordinates. Two orderings of the same endpoints agree or are opposite independently on each
edge. In the latter case the sign change of the coordinate cancels the change of orientation
in the vertex balance.
-/

public section

namespace SimpleGraph.EdgeIndexedMultigraph

variable {V E A : Type*}

/-- **Orientation of a loopless multigraph.** Each labelled edge is assigned a tail and a head
whose unordered pair is its given pair of endpoints. Parallel edges are ordered independently.

Source: Z. Dvořák, B. Mohar and R. Šámal, *Exponentially Many Nowhere-Zero $\mathbb Z_3$-,
$\mathbb Z_4$-, and $\mathbb Z_6$-Flows*,
[§1, pp. 1–2](https://arxiv.org/pdf/1708.09579v2#page=1), in the loopless case. -/
structure EdgeOrientation (G : SimpleGraph.EdgeIndexedMultigraph V E) where
  /-- The endpoint from which the edge is directed. -/
  tail : E → V
  /-- The endpoint toward which the edge is directed. -/
  head : E → V
  /-- The ordering retains both endpoints of the original edge. -/
  ends_eq : ∀ e, G.ends e = s(tail e, head e)

namespace EdgeOrientation

variable {G : SimpleGraph.EdgeIndexedMultigraph V E}

/-- **Reversal of selected edge orientations.**
For a finite set $R$ of labelled edges, swap the head and tail of each edge in $R$ and leave
all other edges unchanged. Neither the full edge set nor the vertex set needs to be finite.

Source: Z. Dvořák, B. Mohar and R. Šámal, *Exponentially Many Nowhere-Zero $\mathbb Z_3$-,
$\mathbb Z_4$-, and $\mathbb Z_6$-Flows*,
[§1, pp. 1–2](https://arxiv.org/pdf/1708.09579v2#page=1), applied to the selected edges. -/
@[expose] def reverseOn [DecidableEq E] (o : EdgeOrientation G) (R : Finset E) :
    EdgeOrientation G where
  tail e := if e ∈ R then o.head e else o.tail e
  head e := if e ∈ R then o.tail e else o.head e
  ends_eq e := by
    by_cases h : e ∈ R
    · simpa [h, Sym2.eq_swap] using o.ends_eq e
    · simpa [h] using o.ends_eq e

variable [Fintype E] [DecidableEq V] [AddCommGroup A]

/-- **Abelian-group flow.**
Fix an orientation of a loopless multigraph with finitely many labelled edges. A labelling by an
additive abelian group is a flow if at every vertex the sum of the outgoing labels equals the sum
of the incoming labels. Parallel edges contribute separate summands.

Source: Z. Dvořák, B. Mohar and R. Šámal, *Exponentially Many Nowhere-Zero $\mathbb Z_3$-,
$\mathbb Z_4$-, and $\mathbb Z_6$-Flows*,
[§1, p. 1](https://arxiv.org/pdf/1708.09579v2#page=1). -/
@[expose] def IsGroupFlow (o : EdgeOrientation G) (f : E → A) : Prop :=
  ∀ v, ∑ e ∈ Finset.univ.filter (fun e ↦ o.tail e = v), f e =
    ∑ e ∈ Finset.univ.filter (fun e ↦ o.head e = v), f e

/-- **Nowhere-zero abelian-group flow.**
Fix an orientation of a loopless multigraph with finitely many labelled edges. A labelling by an
additive abelian group is a nowhere-zero flow if every edge has a nonzero label and, at every
vertex, the sum of the outgoing labels equals the sum of the incoming labels.

Source: Z. Dvořák, B. Mohar and R. Šámal, *Exponentially Many Nowhere-Zero $\mathbb Z_3$-,
$\mathbb Z_4$-, and $\mathbb Z_6$-Flows*,
[§1, p. 1](https://arxiv.org/pdf/1708.09579v2#page=1). -/
@[expose] def IsNowhereZeroFlow (o : EdgeOrientation G) (f : E → A) : Prop :=
  o.IsGroupFlow f ∧ ∀ e, f e ≠ 0

private abbrev signed (o p : EdgeOrientation G) (f : E → A) (e : E) : A :=
  if o.tail e = p.tail e then f e else -f e

omit [Fintype E] in
private theorem signed_signed (o p : EdgeOrientation G) (f : E → A) :
    signed p o (signed o p f) = f := by
  funext e
  by_cases h : o.tail e = p.tail e <;> simp [signed, h, eq_comm]

private theorem signed_flow (o p : EdgeOrientation G) {f : E → A} (hf : o.IsGroupFlow f) :
    p.IsGroupFlow (signed o p f) := by
  intro v
  have contribution (e : E) :
      (if p.tail e = v then signed o p f e else 0) - (if p.head e = v then signed o p f e else 0) =
      (if o.tail e = v then f e else 0) - (if o.head e = v then f e else 0) := by
    have ends := Sym2.eq_iff.mp ((o.ends_eq e).symm.trans (p.ends_eq e))
    rcases ends with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · simp [signed, ht, hh]
    · have hne : o.tail e ≠ p.tail e := fun h ↦ G.loopless e (p.tail e) (by rw [o.ends_eq, h, hh])
      simp only [signed, ite_eq_right hne]
      by_cases h₁ : o.tail e = v <;> by_cases h₂ : o.head e = v <;>
        simp [← ht, ← hh, h₁, h₂, sub_eq_add_neg, add_comm]
  have heq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ ↦ contribution e)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_filter] at heq
  apply sub_eq_zero.mp
  rw [heq, hf v, sub_self]

omit [Fintype E] in
private theorem signed_nonzero (o p : EdgeOrientation G) {f : E → A} (hf : ∀ e, f e ≠ 0) :
    ∀ e, signed o p f e ≠ 0 := by
  intro e
  by_cases h : o.tail e = p.tail e <;> simp [signed, h, hf e]

/-- **Bijection of group flows between orientations.**
For any two orientations of a loopless multigraph with finitely many labelled edges, negate the
label on each edge whose direction changes and keep the other labels. This gives a bijection
between the flows for the two orientations, for any additive abelian coefficient group.

Source: Z. Dvořák, B. Mohar and R. Šámal, *Exponentially Many Nowhere-Zero $\mathbb Z_3$-,
$\mathbb Z_4$-, and $\mathbb Z_6$-Flows*,
[§1, pp. 1–2](https://arxiv.org/pdf/1708.09579v2#page=1).
The source allows loops and notes that reversing one edge and negating its label preserves
conservation. Here the bijection is proved for arbitrary changes of orientation on a loopless
multigraph. -/
def groupFlowEquiv (o p : EdgeOrientation G) (A : Type*) [AddCommGroup A] :
    {f : E → A // o.IsGroupFlow f} ≃ {f : E → A // p.IsGroupFlow f} where
  toFun f := ⟨signed o p f.val, signed_flow o p f.prop⟩
  invFun f := ⟨signed p o f.val, signed_flow p o f.prop⟩
  left_inv f := Subtype.ext (signed_signed o p f.val)
  right_inv f := Subtype.ext (signed_signed p o f.val)

/-- **Bijection of nowhere-zero flows between orientations.**
For any two orientations of a loopless multigraph with finitely many labelled edges, negate the
label on each edge whose direction changes and keep the other labels. This gives a bijection
between the nowhere-zero flows for the two orientations, for any additive abelian coefficient group.

Source: Z. Dvořák, B. Mohar and R. Šámal, *Exponentially Many Nowhere-Zero $\mathbb Z_3$-,
$\mathbb Z_4$-, and $\mathbb Z_6$-Flows*,
[§1, pp. 1–2](https://arxiv.org/pdf/1708.09579v2#page=1).
The source allows loops and notes that reversing one edge and negating its label preserves
conservation. Here the bijection is proved for arbitrary changes of orientation on a loopless
multigraph. -/
def nowhereZeroFlowEquiv (o p : EdgeOrientation G) (A : Type*) [AddCommGroup A] :
    {f : E → A // o.IsNowhereZeroFlow f} ≃ {f : E → A // p.IsNowhereZeroFlow f} where
  toFun f := ⟨signed o p f.val, signed_flow o p f.prop.1, signed_nonzero o p f.prop.2⟩
  invFun f := ⟨signed p o f.val, signed_flow p o f.prop.1, signed_nonzero p o f.prop.2⟩
  left_inv f := Subtype.ext (signed_signed o p f.val)
  right_inv f := Subtype.ext (signed_signed p o f.val)

/-- **Effect of reversing a set of edges on flow labels.** In a loopless multigraph with finitely
many labelled edges, reverse exactly the edges of $R$. For flows over an additive abelian group,
the orientation bijection sends the label $f(e)$ to $-f(e)$ when $e\in R$ and to $f(e)$ when
$e\notin R$. Its restriction to nowhere-zero flows acts by the same rule.

Source: Z. Dvořák, B. Mohar and R. Šámal, *Exponentially Many Nowhere-Zero $\mathbb Z_3$-,
$\mathbb Z_4$-, and $\mathbb Z_6$-Flows*,
[§1, pp. 1–2](https://arxiv.org/pdf/1708.09579v2#page=1).
The source allows loops and notes that reversing one edge and negating its label preserves
conservation. Here the bijection is proved for arbitrary changes of orientation on a loopless
multigraph. -/
theorem reverseOn_flow_apply [DecidableEq E] (o : EdgeOrientation G) (R : Finset E)
    (A : Type*) [AddCommGroup A] :
    (∀ (f : {f : E → A // o.IsGroupFlow f}) e,
      (o.groupFlowEquiv (o.reverseOn R) A f).val e = if e ∈ R then -f.val e else f.val e) ∧
    (∀ (f : {f : E → A // o.IsNowhereZeroFlow f}) e,
      (o.nowhereZeroFlowEquiv (o.reverseOn R) A f).val e =
        if e ∈ R then -f.val e else f.val e) := by
  have label (f : E → A) (e : E) : signed o (o.reverseOn R) f e = if e ∈ R then -f e else f e := by
    have ne : o.tail e ≠ o.head e := fun h ↦ G.loopless e _ (by rw [o.ends_eq, h])
    by_cases h : e ∈ R <;> simp [signed, reverseOn, h, ne]
  exact ⟨fun f e ↦ label f.val e, fun f e ↦ label f.val e⟩

end EdgeOrientation
end SimpleGraph.EdgeIndexedMultigraph
