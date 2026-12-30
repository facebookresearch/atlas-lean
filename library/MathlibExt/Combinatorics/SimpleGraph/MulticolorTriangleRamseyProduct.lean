/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.MulticolorTriangleRamsey
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import MathlibExt.Combinatorics.Ramsey
import Mathlib.Data.Sym.Sym2

/-!
# Product colorings and multicolor triangle Ramsey numbers

Take an edge coloring of the complete graph on `V` and one of the complete graph on `W`, with
disjoint palettes. Color an edge of the complete graph on `V × W` by its first coordinates when
these differ, and by its second coordinates otherwise. The projections send every color class to
a color class of one of the two factors, so a monochromatic clique of the product gives one of
the same size in a factor. For triangles this yields `(R_k(3) - 1) (R_l(3) - 1) < R_{k+l}(3)`.
When a palette grows recursively, one block of new colors at a time, the bounds multiply.

## References

* D. Conlon and A. Ferber, *Lower bounds for multicolor Ramsey numbers*, Adv. Math. 378 (2021),
  107528, read as <https://arxiv.org/abs/2009.10458v3>, §1, pp. 1–2.
* S. P. Radziszowski, *Small Ramsey Numbers*, Electron. J. Combin., Dynamic Survey DS1.18 (2026),
  §6.2, item (p), p. 59.
* Xu X., Xie Z., G. Exoo and S. P. Radziszowski, *Constructive Lower Bounds on Classical
  Multicolor Ramsey Numbers*, Electron. J. Combin. 11 (2004), #R35, §2, (7), pp. 4–5.
-/

@[expose] public section

namespace SimpleGraph

open Finset

variable {V W K L : Type*}

private theorem CliqueFree.of_hom {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) {t : ℕ}
    (h : H.CliqueFree t) : G.CliqueFree t := by
  contrapose h
  let g := f.comp (topEmbeddingOfNotCliqueFree h).toHom
  exact IsContained.not_cliqueFree ⟨⟨g, g.injective_of_top_hom⟩⟩

namespace TopEdgeLabeling

/-- **Product of two edge colorings.** Let $C$ color the edges of the complete graph on $V$ with
colors in $K$, and let $D$ color those of the complete graph on $W$ with colors in $L$. The product
coloring of the complete graph on $V\times W$ has the disjoint union of $K$ and $L$ as its palette.
An edge whose ends have different first coordinates gets the color that $C$ gives to these
coordinates. An edge whose ends share their first coordinate gets the color that $D$ gives to the
second coordinates. So each vertex of the first graph is replaced by a copy of the second.

Source: D. Conlon and A. Ferber,
[*Lower bounds for multicolor Ramsey numbers*](https://arxiv.org/abs/2009.10458v3),
arXiv:2009.10458v3, §1, p. 1, where this blow-up proves an inequality credited to H. Lefmann. -/
def lexProduct [DecidableEq V] (C : TopEdgeLabeling V K) (D : TopEdgeLabeling W L) :
    TopEdgeLabeling (V × W) (K ⊕ L) :=
  EdgeLabeling.mk
    (fun x y h ↦ if h₁ : x.1 = y.1 then .inr (D.get x.2 y.2 fun h₂ ↦ h (Prod.ext h₁ h₂))
      else .inl (C.get x.1 y.1 h₁))
    (fun x y h ↦ by grind [EdgeLabeling.get_comm])

/-- **Product colorings create no monochromatic clique.** If no color class of $C$ and no color
class of $D$ contains a complete graph on $t$ vertices, then no color class of the product coloring
of $C$ and $D$ contains one.

Source: D. Conlon and A. Ferber,
[*Lower bounds for multicolor Ramsey numbers*](https://arxiv.org/abs/2009.10458v3),
arXiv:2009.10458v3, §1, p. 1. -/
theorem cliqueFree_labelGraph_lexProduct [DecidableEq V] {C : TopEdgeLabeling V K}
    {D : TopEdgeLabeling W L} {t : ℕ} (hC : ∀ i, (C.labelGraph i).CliqueFree t)
    (hD : ∀ i, (D.labelGraph i).CliqueFree t) (i : K ⊕ L) :
    ((C.lexProduct D).labelGraph i).CliqueFree t := by
  cases i with
  | inl i =>
    refine (hC i).of_hom ⟨Prod.fst, fun {x y} h ↦ ?_⟩
    obtain ⟨_, h⟩ := (labelGraph_adj x y).mp h
    rw [lexProduct, EdgeLabeling.get_mk] at h
    split_ifs at h with h₁
    exact (labelGraph_adj _ _).mpr ⟨h₁, Sum.inl.inj h⟩
  | inr i =>
    refine (hD i).of_hom ⟨Prod.snd, fun {x y} h ↦ ?_⟩
    obtain ⟨_, h⟩ := (labelGraph_adj x y).mp h
    rw [lexProduct, EdgeLabeling.get_mk] at h
    split_ifs at h with h₁
    exact (labelGraph_adj _ _).mpr ⟨_, Sum.inr.inj h⟩

end TopEdgeLabeling

-- By the finite Ramsey theorem for pairs, some order forces a monochromatic triangle.
private theorem exists_order_forcing_triangle (k : ℕ) :
    {n : ℕ | ∀ C : TopEdgeLabeling (Fin n) (Fin k),
      ∃ color : Fin k, ¬ (C.labelGraph color).CliqueFree 3}.Nonempty := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact ⟨2, fun C ↦ (C.get 0 1 (by decide)).elim0⟩
  obtain ⟨N, hN⟩ := MathlibExt.Combinatorics.Ramsey.ramsey_two_uniform (k := 3) hk
  refine ⟨N, fun C ↦ ?_⟩
  let ends (e : (⊤ : SimpleGraph (Fin N)).edgeSet) : Finset (Fin N) := e.val.toFinset
  have hends : Function.Injective ends := fun e e' h ↦ Subtype.ext <| Sym2.ext fun z ↦ by
    rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset]
    exact Finset.ext_iff.mp h z
  obtain ⟨S, hS, i, hi⟩ := hN (Function.extend ends C fun _ ↦ ⟨0, hk⟩)
  refine ⟨i, fun h ↦ h S ⟨fun x hx y hy hxy ↦ ?_, hS⟩⟩
  refine (TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, ?_⟩
  rw [← hi (ends ⟨s(x, y), hxy⟩) (mem_powersetCard.mpr ?_)]
  · exact (hends.extend_apply (fun e ↦ C e) _ _).symm
  · simp only [ends, Sym2.toFinset_mk_eq]
    exact ⟨insert_subset hx (singleton_subset_iff.mpr hy), card_pair hxy⟩

/-- **A triangle-free coloring bounds the Ramsey number.** Let $V$ and $K$ be finite sets. If the
edges of the complete graph on $V$ can be colored with colors in $K$ without a monochromatic
triangle, then $|V| < R_{|K|}(3)$, where $R_k(3)$ is the multicolor triangle Ramsey number. The
palette may be empty.

Source: S. P. Radziszowski,
[*Small Ramsey Numbers*](https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS1),
Electron. J. Combin., Dynamic Survey DS1.18 (2026), §1, p. 5, for the definition of the number. The
step from the least forcing order to every larger order is proved here. -/
theorem card_lt_multicolorTriangleRamseyNumber [Fintype V] [Fintype K] {C : TopEdgeLabeling V K}
    (hC : ∀ i, (C.labelGraph i).CliqueFree 3) :
    Fintype.card V < multicolorTriangleRamseyNumber (Fintype.card K) := by
  by_contra! h
  obtain ⟨f⟩ : Nonempty (Fin (multicolorTriangleRamseyNumber (Fintype.card K)) ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let e := Fintype.equivFin K
  obtain ⟨i, hi⟩ := Nat.sInf_mem (exists_order_forcing_triangle (Fintype.card K))
    ((C.pullback f).compRight e)
  refine hi ((hC (e.symm i)).of_hom ⟨f, fun {x y} hxy ↦ ?_⟩)
  obtain ⟨_, hc⟩ := (TopEdgeLabeling.labelGraph_adj x y).mp hxy
  exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨_, e.eq_symm_apply.mpr hc⟩

/-- **Orders below the multicolor triangle Ramsey number.** For natural numbers $n$ and $k$,
$n < R_k(3)$ if and only if the edges of the complete graph on $n$ vertices can be colored with $k$
colors without a monochromatic triangle.

Source: S. P. Radziszowski,
[*Small Ramsey Numbers*](https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS1),
Electron. J. Combin., Dynamic Survey DS1.18 (2026), §1, p. 5, for the definition of the number. -/
theorem lt_multicolorTriangleRamseyNumber_iff {n k : ℕ} :
    n < multicolorTriangleRamseyNumber k ↔
      ∃ C : TopEdgeLabeling (Fin n) (Fin k), ∀ i, (C.labelGraph i).CliqueFree 3 :=
  ⟨fun h ↦ by simpa using Nat.notMem_of_lt_sInf h,
    fun ⟨_, hC⟩ ↦ by simpa using card_lt_multicolorTriangleRamseyNumber hC⟩

private theorem sub_one_lt_multicolorTriangleRamseyNumber (k : ℕ) :
    multicolorTriangleRamseyNumber k - 1 < multicolorTriangleRamseyNumber k :=
  Nat.sub_one_lt (Nat.ne_zero_of_lt (lt_multicolorTriangleRamseyNumber_iff.mpr
    ⟨fun e ↦ e.val.out.1.elim0, fun _ ↦ cliqueFree_of_card_lt (by simp)⟩))

/-- **Product lower bound for multicolor triangle Ramsey numbers.** For all natural numbers $k$
and $l$, $(R_k(3)-1)(R_l(3)-1) < R_{k+l}(3)$, where $R_k(3)$ is the multicolor triangle Ramsey
number. The product of a $k$-coloring on $R_k(3)-1$ vertices and an $l$-coloring on $R_l(3)-1$
vertices, both without a monochromatic triangle, is a $(k+l)$-coloring without one.

Source: D. Conlon and A. Ferber,
[*Lower bounds for multicolor Ramsey numbers*](https://arxiv.org/abs/2009.10458v3),
arXiv:2009.10458v3, §1, p. 1; S. P. Radziszowski,
[*Small Ramsey Numbers*](https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS1),
Electron. J. Combin., Dynamic Survey DS1.18 (2026), §6.2, item (p), p. 59. Both state it for
cliques of any fixed size; this is the case of triangles, with empty palettes allowed. -/
theorem mul_lt_multicolorTriangleRamseyNumber_add (k l : ℕ) :
    (multicolorTriangleRamseyNumber k - 1) * (multicolorTriangleRamseyNumber l - 1) <
      multicolorTriangleRamseyNumber (k + l) := by
  obtain ⟨C, hC⟩ :=
    lt_multicolorTriangleRamseyNumber_iff.mp (sub_one_lt_multicolorTriangleRamseyNumber k)
  obtain ⟨D, hD⟩ :=
    lt_multicolorTriangleRamseyNumber_iff.mp (sub_one_lt_multicolorTriangleRamseyNumber l)
  simpa using card_lt_multicolorTriangleRamseyNumber
    (TopEdgeLabeling.cliqueFree_labelGraph_lexProduct hC hD)

/-- **Ramsey lower bound at the recursive palette sizes.** Let palette sizes $p_0,p_1,p_2,\dots$
grow by the recursion $p_{j+1}=p_j+s_j$, so that step $j$ adds a block of $s_j$ new colors. Then for
every natural number $m$,

$$(R_{p_0}(3)-1)\prod_{j<m}(R_{s_j}(3)-1) < R_{p_m}(3),$$

where $R_k(3)$ is the multicolor triangle Ramsey number. Empty palettes and empty blocks are
allowed: they contribute the factor $R_0(3)-1=1$.

Source: D. Conlon and A. Ferber,
[*Lower bounds for multicolor Ramsey numbers*](https://arxiv.org/abs/2009.10458v3),
arXiv:2009.10458v3, §1, pp. 1–2, who iterate the product bound from four colors in blocks of three.
The form with arbitrary first palette and blocks is derived here in the same way. -/
theorem multicolorTriangleRamseyNumber_recursivePalette_lower {p s : ℕ → ℕ}
    (hp : ∀ j, p (j + 1) = p j + s j) (m : ℕ) :
    (multicolorTriangleRamseyNumber (p 0) - 1) *
        ∏ j ∈ range m, (multicolorTriangleRamseyNumber (s j) - 1) <
      multicolorTriangleRamseyNumber (p m) := by
  induction m with
  | zero => simpa using sub_one_lt_multicolorTriangleRamseyNumber (p 0)
  | succ m ih =>
    rw [prod_range_succ, ← mul_assoc, hp]
    exact (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt ih)).trans_lt
      (mul_lt_multicolorTriangleRamseyNumber_add _ _)

end SimpleGraph
