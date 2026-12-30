/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Basic.Complex.Basic
public import MathlibExt.Algebra.Category.LieModuleCat.Basic
import Mathlib.Tactic.Module

/-!
# Representations of $\mathfrak{sl}_2$ by three operators

A representation of the complex Lie algebra $\mathfrak{sl}_2(\mathbb C)$ on a complex vector space
$V$ is the same as three endomorphisms $E, F, H$ of $V$ with $[H, E] = 2E$, $[H, F] = -2F$ and
$[E, F] = H$; for a Lie module, these are the actions of the basis matrices $e$, $f$ and $h$.

## Main declarations

* `sl2RepresentationEquiv`: Lie algebra homomorphisms from `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`
  to `Module.End ℂ V` are equivalent to triples `(E, F, H)` satisfying the three relations. Here
  `e`, `f` and `h` are the elementary basis elements `single 0 1`, `single 1 0` and
  `singleSubSingle 0 1` at `1` (rows and columns are numbered from `0`).
* `sl2RepresentationEquiv_spec`: the two directions of the equivalence, and the action of an
  object of `LieModuleCat` over `sl (Fin 2) ℂ` through its three operators.
-/

public section

namespace MathlibExt.LieAlgebra

open _root_.LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

-- Every matrix of `sl (Fin 2) ℂ` is a combination of `e`, `f` and `h`.
private theorem sl2_decompose (x : sl (Fin 2) ℂ) :
    x = x.1 0 1 • single (0 : Fin 2) 1 (by decide) (1 : ℂ) +
      x.1 1 0 • single (1 : Fin 2) 0 (by decide) (1 : ℂ) +
      x.1 0 0 • singleSubSingle (0 : Fin 2) 1 (1 : ℂ) := by
  have h11 : x.1 1 1 = -x.1 0 0 := eq_neg_of_add_eq_zero_right
    (by simpa [Matrix.trace_fin_two] using LinearMap.mem_ker.mp x.2)
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h11]

-- The brackets of `e`, `f` and `h` in `sl (Fin 2) ℂ`.
private theorem sl2_lie_h_e : ⁅singleSubSingle (0 : Fin 2) 1 (1 : ℂ),
    single (0 : Fin 2) 1 (by decide) (1 : ℂ)⁆ =
      (2 : ℂ) • single (0 : Fin 2) 1 (by decide) (1 : ℂ) := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num

private theorem sl2_lie_h_f : ⁅singleSubSingle (0 : Fin 2) 1 (1 : ℂ),
    single (1 : Fin 2) 0 (by decide) (1 : ℂ)⁆ =
      -((2 : ℂ) • single (1 : Fin 2) 0 (by decide) (1 : ℂ)) := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num

private theorem sl2_lie_e_f : ⁅single (0 : Fin 2) 1 (by decide) (1 : ℂ),
    single (1 : Fin 2) 0 (by decide) (1 : ℂ)⁆ = singleSubSingle (0 : Fin 2) 1 (1 : ℂ) := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

-- The representation attached to three operators satisfying the relations.
private noncomputable def ofOperators (E F H : Module.End ℂ V) (hHE : ⁅H, E⁆ = (2 : ℂ) • E)
    (hHF : ⁅H, F⁆ = -((2 : ℂ) • F)) (hEF : ⁅E, F⁆ = H) : sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V where
  toFun x := x.1 0 1 • E + x.1 1 0 • F + x.1 0 0 • H
  map_add' x y := by
    change (x.1 + y.1) 0 1 • E + (x.1 + y.1) 1 0 • F + (x.1 + y.1) 0 0 • H = _
    simp only [Matrix.add_apply, add_smul]
    abel
  map_smul' c x := by
    change (c • x.1) 0 1 • E + (c • x.1) 1 0 • F + (c • x.1) 0 0 • H =
      c • (x.1 0 1 • E + x.1 1 0 • F + x.1 0 0 • H)
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, smul_add]
  map_lie' {x y} := by
    have hx : x.1 1 1 = -x.1 0 0 := eq_neg_of_add_eq_zero_right
      (by simpa [Matrix.trace_fin_two] using LinearMap.mem_ker.mp x.2)
    have hy : y.1 1 1 = -y.1 0 0 := eq_neg_of_add_eq_zero_right
      (by simpa [Matrix.trace_fin_two] using LinearMap.mem_ker.mp y.2)
    have hEH : ⁅E, H⁆ = -((2 : ℂ) • E) := by rw [← lie_skew, hHE]
    have hFH : ⁅F, H⁆ = (2 : ℂ) • F := by rw [← lie_skew, hHF, neg_neg]
    have hFE : ⁅F, E⁆ = -H := by rw [← lie_skew, hEF]
    simp only [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hx, hy,
      lie_add, add_lie, lie_smul, smul_lie, lie_self, hHE, hHF, hEF, hEH, hFH, hFE]
    module

-- The three relations are those of `IsSl2Triple H E F` without its condition `H ≠ 0`, which the
-- page does not impose: the zero triple gives the zero representation.
/-- **A representation of $\mathfrak{sl}_2$ by three operators.** Let $\mathfrak{sl}_2(\mathbb C)$
be the complex Lie algebra of traceless $2 \times 2$ complex matrices with bracket
$[a, b] = ab - ba$, and let $e$ and $f$ be the matrix units in positions $(1, 2)$ and $(2, 1)$ and
$h = \operatorname{diag}(1, -1)$. For a complex vector space $V$, a representation of
$\mathfrak{sl}_2(\mathbb C)$ on $V$, that is, a homomorphism of complex Lie algebras $\rho$ from
$\mathfrak{sl}_2(\mathbb C)$ to the Lie algebra of endomorphisms of $V$ with bracket
$[A, B] = AB - BA$, corresponds exactly to a triple $(E, F, H)$ of endomorphisms of $V$ with

$$[H, E] = 2E, \qquad [H, F] = -2F, \qquad [E, F] = H.$$

The triple of $\rho$ is $(\rho(e), \rho(f), \rho(h))$. Conversely, the representation of such a
triple sends a traceless matrix with entries $x_{ij}$ to $x_{12} E + x_{21} F + x_{11} H$. The
zero triple is allowed, and gives the zero representation.

Source: as defined on the repository page [A representation of the complex Lie algebra
$\mathfrak{sl}_2$ in three operators](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/RepresentationTheory/lie-and-topological-representations/representations-of-the-lie-algebra-sl/finite-dimensional-modules/the-three-operators.md),
which credits [B. Conrad, *Representations of $\mathfrak{sl}_2$* (§1, p. 1)][conradsl2reps]
(not read; unverified), [A. Kirillov, Jr., *Introduction to Lie Groups and Lie Algebras* (§4.8,
(4.5), p. 62; §5.1, Example 5.3, Theorem 5.4 and Corollary 5.5, p. 72)][kirillovliegroups]
(not read; unverified) and [J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*
(Chapter I, §8.28, p. 86)][milne2013lag] (not read; unverified). -/
noncomputable def sl2RepresentationEquiv (V : Type*) [AddCommGroup V] [Module ℂ V] :
    (sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) ≃
      {t : Module.End ℂ V × Module.End ℂ V × Module.End ℂ V //
        ⁅t.2.2, t.1⁆ = (2 : ℂ) • t.1 ∧ ⁅t.2.2, t.2.1⁆ = -((2 : ℂ) • t.2.1) ∧
          ⁅t.1, t.2.1⁆ = t.2.2} where
  toFun ρ := ⟨(ρ (single 0 1 (by decide) 1), ρ (single 1 0 (by decide) 1),
      ρ (singleSubSingle 0 1 1)), by
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [← LieHom.map_lie, sl2_lie_h_e, map_smul]
    · rw [← LieHom.map_lie, sl2_lie_h_f, map_neg, map_smul]
    · rw [← LieHom.map_lie, sl2_lie_e_f]⟩
  invFun t := ofOperators t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2
  left_inv ρ := by
    refine LieHom.ext fun x => ?_
    conv_rhs => rw [sl2_decompose x]
    simp only [map_add, map_smul]
    rfl
  right_inv t := by
    obtain ⟨⟨E, F, H⟩, hrel⟩ := t
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [ofOperators]

universe u

/-- **The three operators of a representation of $\mathfrak{sl}_2$, unfolded.** Let
$\mathfrak{sl}_2(\mathbb C)$ be the complex Lie algebra of traceless $2 \times 2$ complex matrices
with bracket $[a, b] = ab - ba$, let $e$ and $f$ be the matrix units in positions $(1, 2)$ and
$(2, 1)$, and let $h = \operatorname{diag}(1, -1)$. For a traceless matrix $x$, write $x_{ij}$ for
its entries.
1. For a complex vector space $V$ and a representation $\rho$ of $\mathfrak{sl}_2(\mathbb C)$ on
   $V$, the triple of $\rho$ is $(\rho(e), \rho(f), \rho(h))$.
2. For a triple $(E, F, H)$ of endomorphisms of the vector space $V$ with $[H, E] = 2E$,
   $[H, F] = -2F$ and $[E, F] = H$, the representation of the triple sends $x$ to
   $x_{12} E + x_{21} F + x_{11} H$.
3. For a Lie module $M$ over $\mathfrak{sl}_2(\mathbb C)$, that is, an object of the category of
   Lie modules, every traceless matrix $x$ acts on every $m \in M$ by
   $[x, m] = x_{12} [e, m] + x_{21} [f, m] + x_{11} [h, m]$, so the action of $M$ is specified by
   the three operators $m \mapsto [e, m]$, $m \mapsto [f, m]$ and $m \mapsto [h, m]$.

Source: derived here. -/
theorem sl2RepresentationEquiv_spec :
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (ρ : sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V),
      (sl2RepresentationEquiv V ρ).1 = (ρ (single 0 1 (by decide) 1),
        ρ (single 1 0 (by decide) 1), ρ (singleSubSingle 0 1 1))) ∧
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V]
      (t : {t : Module.End ℂ V × Module.End ℂ V × Module.End ℂ V //
        ⁅t.2.2, t.1⁆ = (2 : ℂ) • t.1 ∧ ⁅t.2.2, t.2.1⁆ = -((2 : ℂ) • t.2.1) ∧
          ⁅t.1, t.2.1⁆ = t.2.2})
      (x : sl (Fin 2) ℂ),
      (sl2RepresentationEquiv V).symm t x =
        x.1 0 1 • t.1.1 + x.1 1 0 • t.1.2.1 + x.1 0 0 • t.1.2.2) ∧
    (∀ (M : LieModuleCat.{u} ℂ (sl (Fin 2) ℂ)) (x : sl (Fin 2) ℂ) (m : M),
      ⁅x, m⁆ = x.1 0 1 • ⁅single (0 : Fin 2) 1 (by decide) (1 : ℂ), m⁆ +
        x.1 1 0 • ⁅single (1 : Fin 2) 0 (by decide) (1 : ℂ), m⁆ +
        x.1 0 0 • ⁅singleSubSingle (0 : Fin 2) 1 (1 : ℂ), m⁆) := by
  refine ⟨fun V _ _ ρ => ?_, fun V _ _ t x => ?_, fun M x m => ?_⟩
  · unfold sl2RepresentationEquiv
    rfl
  · unfold sl2RepresentationEquiv ofOperators
    rfl
  · conv_lhs => rw [sl2_decompose x]
    simp only [add_lie, smul_lie]

end MathlibExt.LieAlgebra
