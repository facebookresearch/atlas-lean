/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/Order/CountableDenseLinearOrder.lean` (Mathlib), the proof of
`Order.iso_of_countable_dense` adapted in `exists_orderIso_apply_eq`.
Copyright (c) 2020 David Wärn. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: David Wärn
-/

module

public import MathlibExt.GroupTheory.Permutation.Betweenness
public import MathlibExt.GroupTheory.Permutation.HighlyHomogeneous
public import MathlibExt.GroupTheory.Permutation.PointwiseTopology
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.CountableDenseLinearOrder

@[expose] public section

/-!
# Cameron betweenness group

The rational-order betweenness automorphism group is closed in the pointwise topology
and highly homogeneous.
-/

namespace MetaMathlibExt.CameronBetweennessGroupWanted

/-- Let $L$ be a nonempty countable dense linear order without endpoints. For any natural
number $k$ and order embeddings $s,t$ of the first $k$ natural numbers into $L$, there is an
order automorphism $F$ of $L$ with $F(s(i)) = t(i)$ for every $i < k$.

The proof adapts Mathlib's `Order.iso_of_countable_dense` by starting the back-and-forth
construction at the prescribed pairs rather than the empty map. -/
private theorem exists_orderIso_apply_eq {L : Type*} [ord : LinearOrder L] [count : Countable L]
    [dense : DenselyOrdered L] [noMin : NoMinOrder L] [noMax : NoMaxOrder L] [ne : Nonempty L]
    {k : ℕ} (s t : Fin k ↪o L) : ∃ F : L ≃o L, ∀ i, F (s i) = t i := by
  cases nonempty_encodable L
  let f₀ : Order.PartialIso L L := ⟨Finset.univ.image fun i => (s i, t i), by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (s.strictMono.cmp_map_eq i j).trans (t.strictMono.cmp_map_eq i j).symm⟩
  let D : L ⊕ L → Order.Cofinal (Order.PartialIso L L) :=
    Sum.elim (Order.PartialIso.definedAtLeft L) (Order.PartialIso.definedAtRight L)
  let I := Order.idealOfCofinals f₀ D
  -- Any two pairs in the union occur together in a single partial isomorphism.
  have hcmp {a b a' b' : L} (h : ∃ f ∈ I, (a, b) ∈ f.val) (h' : ∃ f ∈ I, (a', b') ∈ f.val) :
      cmp a a' = cmp b b' := by
    obtain ⟨f, hf, hab⟩ := h
    obtain ⟨g, hg, hab'⟩ := h'
    obtain ⟨m, _, fm, gm⟩ := I.directed _ hf _ hg
    exact m.prop (a, b) (fm hab) (a', b') (gm hab')
  let F a := Order.PartialIso.funOfIdeal a I (Order.cofinal_meets_idealOfCofinals _ D (.inl a))
  let G b := Order.PartialIso.invOfIdeal b I (Order.cofinal_meets_idealOfCofinals _ D (.inr b))
  refine ⟨OrderIso.ofCmpEqCmp (fun a => (F a).1) (fun b => (G b).1)
    (fun a b => hcmp (F a).2 (G b).2), fun i => ?_⟩
  have h := hcmp (F (s i)).2
    ⟨f₀, Order.mem_idealOfCofinals _ _, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  exact (eq_iff_eq_of_cmp_eq_cmp h).mp rfl

/-- **The betweenness group of the rationals is closed and highly homogeneous.** Let $G$ be the
group of permutations $\sigma$ of $\mathbb{Q}$ preserving strict betweenness in both directions:
for all $a, b, c \in \mathbb{Q}$, $b$ lies strictly between $a$ and $c$ (that is, $a < b < c$ or
$c < b < a$) if and only if $\sigma(b)$ lies strictly between $\sigma(a)$ and $\sigma(c)$. Then
$G$ is closed in the topology of pointwise convergence on the permutations of $\mathbb{Q}$, where
$\mathbb{Q}$ carries the discrete topology, and $G$ is highly homogeneous: for every natural
number $k$ it has a single orbit on the $k$-element subsets of $\mathbb{Q}$.

Source: Daniele A. Gewurz and Francesca Merola, "Sequences realized as Parker vectors
of oligomorphic permutation groups," Journal of Integer Sequences 6,
`https://cs.uwaterloo.ca/journals/JIS/VOL6/Gewurz/gewurz22.tex`, lines 331–359. Live
and bundled source-file SHA-256 `aa62fa83a5a0944c6903374ab69e7ab8d597622de49c86684e44b75f76baca21`;
exact lines 331–359 SHA-256 under LF joining without a terminal LF
`81f32b07c6496d97cbe329c5facf9480104f4afa49b8dfc347b1fd6b1e4f93c4`. The source
identifies `B` (also `∂C*`) as the rational-order permutations preserving or reversing
order and calls Cameron's five representatives closed and highly homogeneous, glossed
as one orbit on `k`-sets for all `k`. The source cites Peter J. Cameron, "Transitivity
of permutation groups on unordered sets," Math. Z. 148 (1976), 127–139. Interpretation
boundary: only the `B` representative is asserted, not exhaustive classification,
uniqueness, or conjugacy.

Proves `Wanted` entry `betweennessAutSubgroup_isClosed_and_highlyHomogeneous`.
-/
theorem betweennessAutSubgroup_isClosed_and_highlyHomogeneous :
    @IsClosed (Equiv.Perm ℚ) (Equiv.Perm.pointwiseTopology (α := ℚ))
      ↑(betweennessAutSubgroup ℚ) ∧
    IsHighlyHomogeneous (betweennessAutSubgroup ℚ) := by
  constructor
  · let permTopology : TopologicalSpace (Equiv.Perm ℚ) := Equiv.Perm.pointwiseTopology
    let ratTopology : TopologicalSpace ℚ := ⊥
    have discrete : DiscreteTopology ℚ := discreteTopology_bot ℚ
    have eval (a : ℚ) : Continuous fun σ : Equiv.Perm ℚ => σ a :=
      (continuous_apply a).comp continuous_induced_dom
    change IsClosed {σ : Equiv.Perm ℚ | ∀ a b c, isBetween ℚ a b c ↔ isBetween ℚ (σ a) (σ b) (σ c)}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
      (isClosed_discrete {p : ℚ × ℚ × ℚ | isBetween ℚ a b c ↔ isBetween ℚ p.1 p.2.1 p.2.2}).preimage
        ((eval a).prodMk ((eval b).prodMk (eval c)))
  · refine fun k => ⟨fun x y => ?_⟩
    obtain ⟨F, hF⟩ := exists_orderIso_apply_eq (x.val.orderEmbOfFin x.prop)
      (y.val.orderEmbOfFin y.prop)
    refine ⟨⟨F.toEquiv, fun a b c => by simp [isBetween]⟩, Subtype.ext ?_⟩
    change x.val.image F = y.val
    rw [← x.val.image_orderEmbOfFin_univ x.prop, ← y.val.image_orderEmbOfFin_univ y.prop,
      Finset.image_image]
    exact Finset.image_congr fun i _ => hF i

end MetaMathlibExt.CameronBetweennessGroupWanted
