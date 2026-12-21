/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real

/-!
# Quasimorphisms and their defect

The defect of a real-valued function on a group measures its failure to be a homomorphism,
and the quasimorphisms, the functions of finite defect, form the real vector space `Q(G)`.
The defect is subadditive, and the defect of `c • f` is at most `|c|` times the defect of `f`;
these bounds show that the quasimorphisms form a submodule of `G → ℝ`.

Sources: D. Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009),
https://math.uchicago.edu/~dannyc/books/scl/scl.pdf, Chapter 2, Definition 2.15;
R. Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs,
vol. 227, American Mathematical Society (2017), https://doi.org/10.1090/surv/227,
Chapter 2, Definition 2.7 (see also https://arxiv.org/abs/1610.08339v2), for the defect, the
quasimorphisms and the real vector space `Q(G)`; the subadditivity and scaling bounds are derived
here.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.QuasimorphismDefectWanted

open scoped ENNReal

/-- **Defect of a real-valued function on a group.** For a group `G` and a function
`φ : G → ℝ`, the defect is `D(φ) = sup_{g, h ∈ G} |φ(g * h) - φ g - φ h|`, taken in `ℝ≥0∞`
so the supremum always exists (it is `∞` exactly when the failure of `φ` to be a homomorphism
is unbounded).

Sources: D. Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009),
https://math.uchicago.edu/~dannyc/books/scl/scl.pdf, Chapter 2, Definition 2.15 (the least uniform
bound for a quasimorphism; here the extended supremum is defined for every real-valued function on
the group); R. Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and
Monographs, vol. 227, American Mathematical Society (2017), https://doi.org/10.1090/surv/227,
Chapter 2, Definition 2.7 (see also https://arxiv.org/abs/1610.08339v2). -/
noncomputable def quasimorphismDefect {G : Type*} [Group G] (φ : G → ℝ) : ℝ≥0∞ :=
  ⨆ (g : G) (h : G), ENNReal.ofReal |φ (g * h) - φ g - φ h|

/-- **(Real) quasimorphism on a group.** A function `φ : G → ℝ` is a quasimorphism when its
defect is finite, `D(φ) < ∞`, that is, when its failure to be a homomorphism is uniformly
bounded.

Sources: D. Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009),
https://math.uchicago.edu/~dannyc/books/scl/scl.pdf, Chapter 2, Definition 2.15;
R. Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs,
vol. 227, American Mathematical Society (2017), https://doi.org/10.1090/surv/227, Chapter 2,
Definition 2.7 (see also https://arxiv.org/abs/1610.08339v2). -/
def IsQuasimorphism {G : Type*} [Group G] (φ : G → ℝ) : Prop :=
  quasimorphismDefect φ < ∞

end MathlibExt.GroupTheory.QuasimorphismDefectWanted

end

namespace MathlibExt.GroupTheory.QuasimorphismDefectWanted

open scoped ENNReal

private theorem le_quasimorphismDefect {G : Type*} [Group G] (φ : G → ℝ) (g h : G) :
    ENNReal.ofReal |φ (g * h) - φ g - φ h| ≤ quasimorphismDefect φ :=
  le_iSup₂ (f := fun g h => ENNReal.ofReal |φ (g * h) - φ g - φ h|) g h

private theorem quasimorphismDefect_zero {G : Type*} [Group G] :
    quasimorphismDefect (0 : G → ℝ) = 0 := by
  simp [quasimorphismDefect]

private theorem quasimorphismDefect_add_le {G : Type*} [Group G] (φ ψ : G → ℝ) :
    quasimorphismDefect (φ + ψ) ≤ quasimorphismDefect φ + quasimorphismDefect ψ := by
  refine iSup₂_le fun g h => ?_
  have hsplit : (φ + ψ) (g * h) - (φ + ψ) g - (φ + ψ) h =
      (φ (g * h) - φ g - φ h) + (ψ (g * h) - ψ g - ψ h) := by
    simp only [Pi.add_apply]
    ring
  calc ENNReal.ofReal |(φ + ψ) (g * h) - (φ + ψ) g - (φ + ψ) h|
      ≤ ENNReal.ofReal (|φ (g * h) - φ g - φ h| + |ψ (g * h) - ψ g - ψ h|) := by
        rw [hsplit]
        exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = ENNReal.ofReal |φ (g * h) - φ g - φ h| + ENNReal.ofReal |ψ (g * h) - ψ g - ψ h| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ quasimorphismDefect φ + quasimorphismDefect ψ :=
        add_le_add (le_quasimorphismDefect φ g h) (le_quasimorphismDefect ψ g h)

private theorem quasimorphismDefect_smul_le {G : Type*} [Group G] (c : ℝ) (φ : G → ℝ) :
    quasimorphismDefect (c • φ) ≤ ENNReal.ofReal |c| * quasimorphismDefect φ := by
  refine iSup₂_le fun g h => ?_
  have hsplit : (c • φ) (g * h) - (c • φ) g - (c • φ) h = c * (φ (g * h) - φ g - φ h) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsplit, abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]
  exact mul_le_mul_right (le_quasimorphismDefect φ g h) _

/-- **`Q(G)`, the real vector space of quasimorphisms.** For a group `G`, `Q(G)` is the real
vector space (submodule of `G → ℝ`) consisting of all quasimorphisms on `G`.

Sources: D. Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009),
https://math.uchicago.edu/~dannyc/books/scl/scl.pdf, Chapter 2, Definition 2.15;
R. Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs,
vol. 227, American Mathematical Society (2017), https://doi.org/10.1090/surv/227, Chapter 2,
Definition 2.7 (see also https://arxiv.org/abs/1610.08339v2). -/
public def quasimorphismSpace (G : Type*) [Group G] :
    { Q : Submodule ℝ (G → ℝ) // ∀ φ, φ ∈ Q ↔ IsQuasimorphism φ } :=
  ⟨{ carrier := {φ | IsQuasimorphism φ}
     add_mem' := fun {φ ψ} hφ hψ =>
       (quasimorphismDefect_add_le φ ψ).trans_lt (ENNReal.add_lt_top.2 ⟨hφ, hψ⟩)
     zero_mem' := by
       change quasimorphismDefect (0 : G → ℝ) < ∞
       rw [quasimorphismDefect_zero]
       exact ENNReal.zero_lt_top
     smul_mem' := fun c φ hφ =>
       (quasimorphismDefect_smul_le c φ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ) },
    fun _ => Iff.rfl⟩

end MathlibExt.GroupTheory.QuasimorphismDefectWanted
