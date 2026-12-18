/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofinalComparison
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRefinementTransitivity
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive
meta import Mathlib.Tactic.Abel
meta import Lean.Elab.Tactic.Omega

/-!
# Original product and finite-defect back-maps and their choice homotopies

The cofinal cokernel inverse is descended from two original product maps. A
change of monotone upper schedule gives an explicit finite transported
homotopy before taking cokernels, and an actual native short-complex homotopy.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Original degree-zero back-map.**

Here $C$ is preadditive with countable products and $B:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For an inverse sequence $B$ in a preadditive category with countable products,
monotone $s,t$ and $n\le s(t(n))$, put $\beta_t:(s\circ t)^*B\to B$ for
the original bonding transformation. The map is $R_t^{s^*B};P(\beta_t)$.

Source: derived here.
-/
def cofinalProductBack (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (h : ∀ n, n ≤ s (t n)) (B : ℕᵒᵖ ⥤ C) :
    sequentialProduct (hs.functor.op ⋙ B) ⟶ sequentialProduct B :=
  productRestriction ht.functor.op (hs.functor.op ⋙ B) ≫
    sequentialProductMap (towerRefinement B id (s ∘ t) monotone_id (hs.comp ht) h)

/-- **Original finite-defect back-map.**

Here $C$ is preadditive with countable products and $B:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For $C,B,s,t,h$ as above, the degree-one product map is
$Q_t^{s^*B};P(\beta_t)$. It retains the actual finite sums and bonding maps.

Source: derived here.
-/
def cofinalDefectBack (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (h : ∀ n, n ≤ s (t n)) (B : ℕᵒᵖ ⥤ C) :
    sequentialProduct (hs.functor.op ⋙ B) ⟶ sequentialProduct B :=
  defectRestriction t ht (hs.functor.op ⋙ B) ≫
    sequentialProductMap (towerRefinement B id (s ∘ t) monotone_id (hs.comp ht) h)

/-- **The original two back-maps form the difference square.**

Here $C$ is preadditive with countable products and $B:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For $C,B,s,t,h$ as above,
$D_{s^*B};Q_{\mathrm{back},t}=R_{\mathrm{back},t};D_B$.

Source: derived here.
-/
theorem difference_cofinalDefectBack (s t : ℕ → ℕ) (hs : Monotone s)
    (ht : Monotone t) (h : ∀ n, n ≤ s (t n)) (B : ℕᵒᵖ ⥤ C) :
    sequentialDifference (hs.functor.op ⋙ B) ≫ cofinalDefectBack s t hs ht h B =
      cofinalProductBack s t hs ht h B ≫ sequentialDifference B := by
  let β := towerRefinement B id (s ∘ t) monotone_id (hs.comp ht) h
  change sequentialDifference (hs.functor.op ⋙ B) ≫
      (defectRestriction t ht (hs.functor.op ⋙ B) ≫ sequentialProductMap β) =
    (productRestriction ht.functor.op (hs.functor.op ⋙ B) ≫ sequentialProductMap β) ≫
      sequentialDifference B
  calc
    sequentialDifference (hs.functor.op ⋙ B) ≫
        (defectRestriction t ht (hs.functor.op ⋙ B) ≫ sequentialProductMap β) =
        productRestriction ht.functor.op (hs.functor.op ⋙ B) ≫
          (sequentialDifference ((hs.comp ht).functor.op ⋙ B) ≫
            sequentialProductMap β) := by
      rw [← Category.assoc, difference_defectRestriction, Category.assoc]
    _ = productRestriction ht.functor.op (hs.functor.op ⋙ B) ≫
        (sequentialProductMap β ≫ sequentialDifference B) := by
      rw [← sequentialDifference_naturality]
    _ = (productRestriction ht.functor.op (hs.functor.op ⋙ B) ≫
        sequentialProductMap β) ≫ sequentialDifference B := (Category.assoc _ _ _).symm

/-- **Original back coefficients factor through an ordered upper schedule.**

Here $C$ is preadditive with countable products and $B:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For monotone $s,t,u$, $t\le u$, and $n\le s(t(n)),s(u(n))$, the original
transformation $u^*(s^*B)\to t^*(s^*B)\to B$ equals $\beta_u$.

Source: derived here.
-/
theorem cofinalBackCoefficient_factor (s t u : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (h : ∀ n, t n ≤ u n) (htB : ∀ n, n ≤ s (t n))
    (huB : ∀ n, n ≤ s (u n)) (B : ℕᵒᵖ ⥤ C) :
    towerRefinement (hs.functor.op ⋙ B) t u ht hu h ≫
        towerRefinement B id (s ∘ t) monotone_id (hs.comp ht) htB =
      towerRefinement B id (s ∘ u) monotone_id (hs.comp hu) huB := by
  ext n : 1
  simp only [NatTrans.comp_app, towerRefinement_app, bonding_subsequence]
  exact bonding_comp B n.unop (s (t n.unop)) (s (u n.unop))
    (htB n.unop) (hs (h n.unop))

/-- **Finite homotopy between two ordered original back schedules.**

Here $C$ is preadditive with countable products and $B:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For $C,B,s,t,u$ and bounds above with $t\le u$, the actual homotopy map is
$H_{t,u}^{s^*B};P(\beta_t):P(s^*B)\to P(B)$.

Source: derived here.
-/
def cofinalBackOrderedHomotopy (s t u : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (h : ∀ n, t n ≤ u n) (htB : ∀ n, n ≤ s (t n))
    (B : ℕᵒᵖ ⥤ C) : sequentialProduct (hs.functor.op ⋙ B) ⟶ sequentialProduct B :=
  refinementHomotopy (hs.functor.op ⋙ B) t u ht hu h ≫
    sequentialProductMap (towerRefinement B id (s ∘ t) monotone_id (hs.comp ht) htB)

/-- **Degree-zero equation of the ordered back homotopy.**

Here $C$ is preadditive with countable products and $B:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For $C,B,s,t,u,h,h_t,h_u$ as above,
$D_{s^*B};H_{\mathrm{back}}=R_{\mathrm{back},u}-R_{\mathrm{back},t}$.

Source: derived here.
-/
theorem cofinalBackOrderedHomotopy_left (s t u : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (h : ∀ n, t n ≤ u n) (htB : ∀ n, n ≤ s (t n))
    (huB : ∀ n, n ≤ s (u n)) (B : ℕᵒᵖ ⥤ C) :
    sequentialDifference (hs.functor.op ⋙ B) ≫
        cofinalBackOrderedHomotopy s t u hs ht hu h htB B =
      cofinalProductBack s u hs hu huB B - cofinalProductBack s t hs ht htB B := by
  rw [cofinalBackOrderedHomotopy, ← Category.assoc, refinementHomotopy_left,
    Preadditive.sub_comp]
  simp only [cofinalProductBack, Category.assoc, sequentialProductMap_comp,
    cofinalBackCoefficient_factor s t u hs ht hu h htB huB B]

/-- **Degree-one equation of the ordered back homotopy.**

Here $C$ is preadditive with countable products and $B:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For $C,B,s,t,u,h,h_t,h_u$ as above,
$H_{\mathrm{back}};D_B=Q_{\mathrm{back},u}-Q_{\mathrm{back},t}$.

Source: derived here.
-/
theorem cofinalBackOrderedHomotopy_right (s t u : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (h : ∀ n, t n ≤ u n) (htB : ∀ n, n ≤ s (t n))
    (huB : ∀ n, n ≤ s (u n)) (B : ℕᵒᵖ ⥤ C) :
    cofinalBackOrderedHomotopy s t u hs ht hu h htB B ≫ sequentialDifference B =
      cofinalDefectBack s u hs hu huB B - cofinalDefectBack s t hs ht htB B := by
  rw [cofinalBackOrderedHomotopy, Category.assoc, sequentialDifference_naturality,
    ← Category.assoc, refinementHomotopy_right, Preadditive.sub_comp]
  simp only [cofinalDefectBack, Category.assoc, sequentialProductMap_comp,
    cofinalBackCoefficient_factor s t u hs ht hu h htB huB B]

/-- **A common maximum is an actual upper back schedule.**
For monotone $s$ and arbitrary $t,u$ with $n\le s(t(n))$, the schedule
$v(n)=\max(t(n),u(n))$ satisfies $n\le s(v(n))$.

Source: derived here.
-/
theorem cofinalBackMax_bound (s t u : ℕ → ℕ) (hs : Monotone s)
    (htB : ∀ n, n ≤ s (t n)) : ∀ n, n ≤ s (max (t n) (u n)) :=
  fun n => (htB n).trans (hs (le_max_left _ _))

/-- **Actual finite homotopy between arbitrary original back choices.**

Here $C$ is preadditive with countable products and $B:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For monotone $s,t,u$ with $n\le s(t(n)),s(u(n))$, let
$v=\max(t,u)$. The original map $K_{t,u}=H_{t,v}^{\mathrm{back}}
-H_{u,v}^{\mathrm{back}}$ compares the two actual product back-maps.

Source: derived here.
-/
def cofinalBackChoiceHomotopy (s t u : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (htB : ∀ n, n ≤ s (t n)) (huB : ∀ n, n ≤ s (u n))
    (B : ℕᵒᵖ ⥤ C) : sequentialProduct (hs.functor.op ⋙ B) ⟶ sequentialProduct B :=
  cofinalBackOrderedHomotopy s t (fun n => max (t n) (u n)) hs ht
      (fun _ _ h => max_le_max (ht h) (hu h)) (fun _ => le_max_left _ _) htB B -
    cofinalBackOrderedHomotopy s u (fun n => max (t n) (u n)) hs hu
      (fun _ _ h => max_le_max (ht h) (hu h)) (fun _ => le_max_right _ _) huB B

/-- **Degree-zero equation for arbitrary back choices.**

Here $C$ is preadditive with countable products and $B:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For $C,B,s,t,u,h_t,h_u$ above,
$D_{s^*B};K_{t,u}=R_{\mathrm{back},u}-R_{\mathrm{back},t}$.

Source: derived here.
-/
theorem cofinalBackChoiceHomotopy_left (s t u : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (htB : ∀ n, n ≤ s (t n)) (huB : ∀ n, n ≤ s (u n)) (B : ℕᵒᵖ ⥤ C) :
    sequentialDifference (hs.functor.op ⋙ B) ≫
        cofinalBackChoiceHomotopy s t u hs ht hu htB huB B =
      cofinalProductBack s u hs hu huB B - cofinalProductBack s t hs ht htB B := by
  have hv : Monotone (fun n => max (t n) (u n)) :=
    fun _ _ h => max_le_max (ht h) (hu h)
  have hB := cofinalBackMax_bound s t u hs htB
  rw [cofinalBackChoiceHomotopy, Preadditive.comp_sub,
    cofinalBackOrderedHomotopy_left s t _ hs ht hv (fun _ => le_max_left _ _) htB hB,
    cofinalBackOrderedHomotopy_left s u _ hs hu hv (fun _ => le_max_right _ _) huB hB]
  abel

/-- **Degree-one equation for arbitrary back choices.**

Here $C$ is preadditive with countable products and $B:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For $C,B,s,t,u,h_t,h_u$ above,
$K_{t,u};D_B=Q_{\mathrm{back},u}-Q_{\mathrm{back},t}$.

Source: derived here.
-/
theorem cofinalBackChoiceHomotopy_right (s t u : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (htB : ∀ n, n ≤ s (t n)) (huB : ∀ n, n ≤ s (u n)) (B : ℕᵒᵖ ⥤ C) :
    cofinalBackChoiceHomotopy s t u hs ht hu htB huB B ≫ sequentialDifference B =
      cofinalDefectBack s u hs hu huB B - cofinalDefectBack s t hs ht htB B := by
  have hv : Monotone (fun n => max (t n) (u n)) :=
    fun _ _ h => max_le_max (ht h) (hu h)
  have hB := cofinalBackMax_bound s t u hs htB
  rw [cofinalBackChoiceHomotopy, Preadditive.sub_comp,
    cofinalBackOrderedHomotopy_right s t _ hs ht hv (fun _ => le_max_left _ _) htB hB,
    cofinalBackOrderedHomotopy_right s u _ hs hu hv (fun _ => le_max_right _ _) huB hB]
  abel

/-- **The identity back-choice retains the original product.**

Here $C$ is preadditive with countable products and $B:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For an inverse sequence $B$ in $C$, the original choices $s=t=\mathrm{id}$
give $R_{\mathrm{back}}=1_{P(B)}$.

Source: derived here.
-/
theorem cofinalProductBack_id (B : ℕᵒᵖ ⥤ C) :
    cofinalProductBack id id monotone_id monotone_id (fun _ => le_rfl) B = 𝟙 _ := by
  simp only [cofinalProductBack, productRestriction_id, towerRefinement_id,
    sequentialProductMap_id, Category.id_comp]

/-- **The identity back-choice retains the original defect product.**

Here $C$ is preadditive with countable products and $B:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For $B$ in $C$, the original choices $s=t=\mathrm{id}$ give
$Q_{\mathrm{back}}=1_{P(B)}$.

Source: derived here.
-/
theorem cofinalDefectBack_id (B : ℕᵒᵖ ⥤ C) :
    cofinalDefectBack id id monotone_id monotone_id (fun _ => le_rfl) B = 𝟙 _ := by
  simp only [cofinalDefectBack, defectRestriction_id, towerRefinement_id,
    sequentialProductMap_id, Category.id_comp]

/-- **The successor back-choice has the original shifted product coordinate.**

Here $C$ is preadditive with countable products and $B:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For $B$ in $C$ and $t(n)=n+1$, the degree-zero back-map satisfies
$R_{\mathrm{back}};\pi_n=\pi_{n+1};B(n+1\to n)$.

Source: derived here.
-/
theorem cofinalProductBack_succ_π (B : ℕᵒᵖ ⥤ C) (n : ℕ) :
    cofinalProductBack id (fun n => n + 1) monotone_id
        (fun _ _ h => Nat.add_le_add_right h 1) (fun n => Nat.le_succ n) B ≫
      Pi.π (fun n : ℕ => B.obj (op n)) n =
    Pi.π (fun n : ℕ => B.obj (op n)) (n + 1) ≫ B.map (homOfLE (Nat.le_succ n)).op := by
  let ht : Monotone (fun n : ℕ => n + 1) := fun _ _ h => Nat.add_le_add_right h 1
  let β := towerRefinement B id (fun n => n + 1) monotone_id ht (fun n => Nat.le_succ n)
  change (productRestriction ht.functor.op B ≫ sequentialProductMap β) ≫
    Pi.π (fun n : ℕ => B.obj (op n)) n = _
  calc
    (productRestriction ht.functor.op B ≫ sequentialProductMap β) ≫
        Pi.π (fun n : ℕ => B.obj (op n)) n =
        productRestriction ht.functor.op B ≫
          (sequentialProductMap β ≫ Pi.π (fun n : ℕ => B.obj (op n)) n) :=
      Category.assoc _ _ _
    _ = productRestriction ht.functor.op B ≫
        (Pi.π (fun n : ℕ => (ht.functor.op ⋙ B).obj (op n)) n ≫ β.app (op n)) := by
      rw [sequentialProductMap_π]
    _ = (productRestriction ht.functor.op B ≫
        Pi.π (fun n : ℕ => (ht.functor.op ⋙ B).obj (op n)) n) ≫ β.app (op n) :=
      (Category.assoc _ _ _).symm
    _ = Pi.π (fun n : ℕ => B.obj (op n)) (n + 1) ≫
        B.map (homOfLE (Nat.le_succ n)).op := by
      simp only [productRestriction_π, towerRefinement_app, bonding]

/-- **The successor back-choice has the original shifted defect coordinate.**

Here $C$ is preadditive with countable products and $B:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For $B$ in $C$ and $t(n)=n+1$, the degree-one back-map satisfies
$Q_{\mathrm{back}};\pi_n=\pi_{n+1};B(n+1\to n)$.

Source: derived here.
-/
theorem cofinalDefectBack_succ_π (B : ℕᵒᵖ ⥤ C) (n : ℕ) :
    cofinalDefectBack id (fun n => n + 1) monotone_id
        (fun _ _ h => Nat.add_le_add_right h 1) (fun n => Nat.le_succ n) B ≫
      Pi.π (fun n : ℕ => B.obj (op n)) n =
    Pi.π (fun n : ℕ => B.obj (op n)) (n + 1) ≫ B.map (homOfLE (Nat.le_succ n)).op := by
  let ht : Monotone (fun n : ℕ => n + 1) := fun _ _ h => Nat.add_le_add_right h 1
  let β := towerRefinement B id (fun n => n + 1) monotone_id ht (fun n => Nat.le_succ n)
  change (defectRestriction (fun n => n + 1) ht B ≫ sequentialProductMap β) ≫
    Pi.π (fun n : ℕ => B.obj (op n)) n = _
  have hgap : n + 1 + 1 - (n + 1) = 1 := by omega
  calc
    (defectRestriction (fun n => n + 1) ht B ≫ sequentialProductMap β) ≫
        Pi.π (fun n : ℕ => B.obj (op n)) n =
        defectRestriction (fun n => n + 1) ht B ≫
          (sequentialProductMap β ≫ Pi.π (fun n : ℕ => B.obj (op n)) n) :=
      Category.assoc _ _ _
    _ = defectRestriction (fun n => n + 1) ht B ≫
        (Pi.π (fun n : ℕ => (ht.functor.op ⋙ B).obj (op n)) n ≫ β.app (op n)) := by
      rw [sequentialProductMap_π]
    _ = (defectRestriction (fun n => n + 1) ht B ≫
        Pi.π (fun n : ℕ => (ht.functor.op ⋙ B).obj (op n)) n) ≫ β.app (op n) :=
      (Category.assoc _ _ _).symm
    _ = intervalSum B (n + 1) 1 ≫ β.app (op n) := by rw [defectRestriction_π, hgap]
    _ = Pi.π (fun n : ℕ => B.obj (op n)) (n + 1) ≫
        B.map (homOfLE (Nat.le_succ n)).op := by
      simp only [intervalSum_one, towerRefinement_app, bonding]

section Cokernels

variable [HasCokernels C]

/-- **The original degree-one back-map descends to the known cokernel inverse.**

Here $C$ is preadditive with countable products and $B:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence. Cokernels in $C$ are also assumed.
For $C,B,s,t,h$ with cokernels,
$\pi_{s^*B};\operatorname{back}_{s,t}=Q_{\mathrm{back},t};\pi_B$.

Source: derived here.
-/
theorem cofinalDefectBack_projection (s t : ℕ → ℕ) (hs : Monotone s)
    (ht : Monotone t) (h : ∀ n, n ≤ s (t n)) (B : ℕᵒᵖ ⥤ C) :
    sequentialLimOneπ (hs.functor.op ⋙ B) ≫ cofinalLimOneBack s t hs ht h B =
      cofinalDefectBack s t hs ht h B ≫ sequentialLimOneπ B := by
  simpa only [cofinalDefectBack, Category.assoc] using
    cofinalLimOneBack_projection s t hs ht h B

/-- **Native original short-complex morphism of the two back-maps.**

Here $C$ is preadditive with countable products and $B:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence. Cokernels in $C$ are also assumed.
For $C,B,s,t,h$ with cokernels, the original three-term product/difference/cokernel
diagrams have components $R_{\mathrm{back},t},Q_{\mathrm{back},t}$ and
$\operatorname{back}_{s,t}$, with both squares proved from the original maps.

Source: derived here.
-/
def cofinalBackShortComplexMap (s t : ℕ → ℕ) (hs : Monotone s)
    (ht : Monotone t) (h : ∀ n, n ≤ s (t n)) (B : ℕᵒᵖ ⥤ C) :
    ShortComplex.mk (sequentialDifference (hs.functor.op ⋙ B))
        (sequentialLimOneπ (hs.functor.op ⋙ B))
        (sequentialDifference_comp_limOneπ (hs.functor.op ⋙ B)) ⟶
      ShortComplex.mk (sequentialDifference B) (sequentialLimOneπ B)
        (sequentialDifference_comp_limOneπ B) :=
  ShortComplex.homMk (cofinalProductBack s t hs ht h B)
    (cofinalDefectBack s t hs ht h B) (cofinalLimOneBack s t hs ht h B)
    (difference_cofinalDefectBack s t hs ht h B).symm
    (cofinalDefectBack_projection s t hs ht h B).symm

/-- **Native original short-complex homotopy between back choices.**

Here $C$ is preadditive with countable products and $B:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence. Cokernels in $C$ are also assumed.
For $C,B,s,t,u,h_t,h_u$ with cokernels, the two actual maps are homotopic.
The native $h_1$ is the finite map $K_{t,u}$; the other three fields are zero.

Source: derived here.
-/
def cofinalBackShortComplexChoiceHomotopy (s t u : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (htB : ∀ n, n ≤ s (t n)) (huB : ∀ n, n ≤ s (u n)) (B : ℕᵒᵖ ⥤ C) :
    ShortComplex.Homotopy (cofinalBackShortComplexMap s u hs hu huB B)
      (cofinalBackShortComplexMap s t hs ht htB B) where
  h₀ := 0
  h₀_f := zero_comp
  h₁ := cofinalBackChoiceHomotopy s t u hs ht hu htB huB B
  h₂ := 0
  h₃ := 0
  g_h₃ := comp_zero
  comm₁ := by
    change cofinalProductBack s u hs hu huB B =
      sequentialDifference (hs.functor.op ⋙ B) ≫
        cofinalBackChoiceHomotopy s t u hs ht hu htB huB B + 0 +
          cofinalProductBack s t hs ht htB B
    rw [cofinalBackChoiceHomotopy_left]
    abel
  comm₂ := by
    change cofinalDefectBack s u hs hu huB B =
      sequentialLimOneπ (hs.functor.op ⋙ B) ≫ 0 +
        cofinalBackChoiceHomotopy s t u hs ht hu htB huB B ≫ sequentialDifference B +
          cofinalDefectBack s t hs ht htB B
    rw [comp_zero, zero_add, cofinalBackChoiceHomotopy_right]
    abel
  comm₃ := by
    change cofinalLimOneBack s u hs hu huB B = 0 + 0 ≫ sequentialLimOneπ B +
      cofinalLimOneBack s t hs ht htB B
    simp only [zero_comp, zero_add]
    exact (cofinalLimOneBack_choice s t u hs ht hu
      (fun n => ⟨t n, htB n⟩) htB huB B).symm

end Cokernels

end CategoryTheory.Limits.SequentialSubsequence
