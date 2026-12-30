/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import MathlibExt.GroupTheory.SpecialLinearGrowth.Growth
public import MathlibExt.GroupTheory.SpecialLinearGrowth.Exponent

/-!
# Product growth in special linear groups

The short-word power bounds apply above a field size depending only on
the dimension, for dimensions at least two. Bound the group order by
the number of matrices to absorb the smaller fields into the bounded
cardinality case of the uniform exponent argument. In dimensions zero
and one the group is trivial.
-/

namespace MetaMathlibExt

@[expose] public section

open scoped Pointwise

/-- **Product theorem for special linear groups.** Let $n$ be a natural number. For every real
$\varepsilon$ with $0 < \varepsilon < 1$ there is a real $\delta > 0$ such that the following
holds for every finite field $k$: if $A$ is a subset of $\mathrm{SL}(n, k)$ with $A^{-1} = A$ and
$1 \in A$ that generates $\mathrm{SL}(n, k)$, then $|A|^{1+\delta} \le |A^3|$ or
$|\mathrm{SL}(n, k)|^{1-\varepsilon} \le |A|$, where $A^3 = \{abc : a, b, c \in A\}$. Thus
$\delta$ depends only on $n$ and $\varepsilon$.

Sources: S. Machado, *Topics in Geometric Group Theory* lecture notes,
<https://sites.google.com/view/simonmachado/teaching>, Theorem 1.9;
originals B. Breuillard, B. Green, T. Tao, *Approximate subgroups of linear
groups*, Geom. Funct. Anal. 21 (2011), and L. Pyber, E. Szabó, *Growth in
finite simple groups of Lie type*, J. Amer. Math. Soc. 29 (2016). -/
theorem product_theorem_special_linear {n : ℕ} :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (k : Type*) [Field k] [Fintype k] [DecidableEq k]
          (A : Finset (Matrix.SpecialLinearGroup (Fin n) k))
          (_hsymm : A⁻¹ = A)
          (_hone : 1 ∈ A)
          (_hgen : Subgroup.closure (A : Set (Matrix.SpecialLinearGroup (Fin n) k)) = ⊤),
          Real.rpow (Finset.card A : ℝ) (1 + δ)
            ≤ (Finset.card (A ^ 3) : ℝ) ∨
            Real.rpow (Fintype.card (Matrix.SpecialLinearGroup (Fin n) k) : ℝ) (1 - ε)
              ≤ (Finset.card A : ℝ) := by
  intro ε he _
  by_cases hn : 2 ≤ n
  · obtain ⟨δ,hδ,all⟩ := SpecialLinearGrowth.uniform_exponent n (n + 1)
      (SpecialLinearGrowth.wallPower n) (SpecialLinearGrowth.powerLength n)
      (SpecialLinearGrowth.degree n ^ (n * n))
      (SpecialLinearGrowth.wallCost n (SpecialLinearGrowth.countCost n))
      (SpecialLinearGrowth.orbitCost n (SpecialLinearGrowth.countCost n))
      (by omega) (SpecialLinearGrowth.powerLength_ge n) ε he
    refine ⟨δ,hδ,?_⟩
    intro k _ _ _ A symm one gen
    apply all _ A symm one gen
    intro big
    apply SpecialLinearGrowth.power_bound hn _ A symm one gen
    by_contra! small
    let f (x : Matrix.SpecialLinearGroup (Fin n) k) (i : Fin n × Fin n) := x.val i.1 i.2
    have inj : Function.Injective f := fun _ _ e =>
      Matrix.SpecialLinearGroup.ext _ _ fun i j => congrFun e (i,j)
    have bound := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin] at bound
    exact big.not_ge (A.card_le_univ.trans (bound.trans (Nat.pow_le_pow_left small _)))
  have sub : Subsingleton (Fin n) := by
    refine ⟨fun i j => Fin.ext ?_⟩
    omega
  refine ⟨1, one_pos, ?_⟩
  intro k _ _ _ A _ one _
  right
  have pos : (1 : ℝ) ≤ A.card := by exact_mod_cast Finset.card_pos.mpr ⟨1,one⟩
  have sz : Fintype.card (Matrix.SpecialLinearGroup (Fin n) k) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨1, fun _ => Subsingleton.elim _ _⟩
  change (Fintype.card (Matrix.SpecialLinearGroup (Fin n) k) : ℝ) ^ (1 - ε) ≤ _
  simpa only [sz, Nat.cast_one, Real.one_rpow] using pos

end

end MetaMathlibExt
