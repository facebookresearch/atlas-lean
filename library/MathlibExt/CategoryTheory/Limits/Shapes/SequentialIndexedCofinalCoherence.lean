/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialIndexedCofinalCoefficient

/-!
# Composition, original coefficients and further resampling of indexed comparisons

The actual indexed transfer composes when the intermediate resampling agrees.
Ordinary source and target coefficients commute with it. A further monotone
resampling gives the same map through the original finite-defect composition,
coefficient naturality and actual back-choice invariance.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
    [HasCokernels C]

/-- **Original source coefficients commute with the indexed transfer.**

Here $C$ is preadditive with countable products and cokernels; $A,B,D$ and their primed versions
are inverse sequences in $C$.
For $C$, inverse sequences $A',A,B$, monotone $r,s,t$ with $n\le s(t(n))$,
$a:A'\to A$ and an actual $f:r^*A\to s^*B$,
$\lambda_{r^*a;f}=L^1(a);\lambda_f$.

Source: derived here.
-/
theorem indexedCofinalLimOneMap_precompose (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (h : ∀ n, n ≤ s (t n)) {A' A B : ℕᵒᵖ ⥤ C} (a : A' ⟶ A)
    (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    indexedCofinalLimOneMap r s t hr hs ht h
        (Functor.whiskerLeft hr.functor.op a ≫ f) =
      sequentialLimOneMap a ≫ indexedCofinalLimOneMap r s t hr hs ht h f := by
  change limOneRestriction r hr A' ≫
      sequentialLimOneMap (Functor.whiskerLeft hr.functor.op a ≫ f) ≫
        cofinalLimOneBack s t hs ht h B =
    sequentialLimOneMap a ≫
      (limOneRestriction r hr A ≫ sequentialLimOneMap f ≫ cofinalLimOneBack s t hs ht h B)
  calc
    limOneRestriction r hr A' ≫
        sequentialLimOneMap (Functor.whiskerLeft hr.functor.op a ≫ f) ≫
          cofinalLimOneBack s t hs ht h B =
        (limOneRestriction r hr A' ≫
          sequentialLimOneMap (Functor.whiskerLeft hr.functor.op a)) ≫
            (sequentialLimOneMap f ≫ cofinalLimOneBack s t hs ht h B) := by
      rw [sequentialLimOneMap_comp]
      simp only [Category.assoc]
    _ = (sequentialLimOneMap a ≫ limOneRestriction r hr A) ≫
        (sequentialLimOneMap f ≫ cofinalLimOneBack s t hs ht h B) := by
      rw [← limOneRestriction_naturality]
    _ = sequentialLimOneMap a ≫
        (limOneRestriction r hr A ≫ sequentialLimOneMap f ≫
          cofinalLimOneBack s t hs ht h B) := by simp only [Category.assoc]

/-- **Original target coefficients commute with the indexed transfer.**

Here $C$ is preadditive with countable products and cokernels; $A,B,D$ and their primed versions
are inverse sequences in $C$.
For $C,A,B,B',r,s,t,h$, $b:B\to B'$ and $f:r^*A\to s^*B$,
$\lambda_{f;s^*b}=\lambda_f;L^1(b)$.

Source: derived here.
-/
theorem indexedCofinalLimOneMap_postcompose (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (h : ∀ n, n ≤ s (t n)) {A B B' : ℕᵒᵖ ⥤ C} (b : B ⟶ B')
    (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    indexedCofinalLimOneMap r s t hr hs ht h
        (f ≫ Functor.whiskerLeft hs.functor.op b) =
      indexedCofinalLimOneMap r s t hr hs ht h f ≫ sequentialLimOneMap b := by
  simp only [indexedCofinalLimOneMap, sequentialLimOneMap_comp, Category.assoc]
  rw [cofinalLimOneBack_naturality s t hs ht (fun n => ⟨t n, h n⟩) h b]

/-- **A given original coefficient square induces the transferred square.**

Here $C$ is preadditive with countable products and cokernels; $A,B,D$ and their primed versions
are inverse sequences in $C$.
For $a:A\to A'$, $b:B\to B'$ and actual indexed maps $f:r^*A\to s^*B$,
$f':r^*A'\to s^*B'$, the primitive equality $r^*a;f'=f;s^*b$ implies
$L^1(a);\lambda_{f'}=\lambda_f;L^1(b)$. The input is the original tower square.

Source: derived here.
-/
theorem indexedCofinalLimOneMap_coefficient_square (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (h : ∀ n, n ≤ s (t n)) {A A' B B' : ℕᵒᵖ ⥤ C}
    (a : A ⟶ A') (b : B ⟶ B')
    (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B)
    (f' : hr.functor.op ⋙ A' ⟶ hs.functor.op ⋙ B')
    (w : Functor.whiskerLeft hr.functor.op a ≫ f' =
      f ≫ Functor.whiskerLeft hs.functor.op b) :
    sequentialLimOneMap a ≫ indexedCofinalLimOneMap r s t hr hs ht h f' =
      indexedCofinalLimOneMap r s t hr hs ht h f ≫ sequentialLimOneMap b := by
  rw [← indexedCofinalLimOneMap_precompose, w, indexedCofinalLimOneMap_postcompose]

/-- **Actual indexed maps compose through the matching resampled tower.**

Here $C$ is preadditive with countable products and cokernels; $A,B,D$ and their primed versions
are inverse sequences in $C$.
For $f:r^*A\to s^*B$, $g:s^*B\to u^*D$, and original upper back-schedules
$t$ for $s$ and $v$ for $u$,
$\lambda_f;\lambda_g=\lambda_{f;g}$ on the original cokernels.

Source: derived here.
-/
theorem indexedCofinalLimOneMap_comp (r s u t v : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (hu : Monotone u)
    (ht : Monotone t) (hv : Monotone v)
    (htB : ∀ n, n ≤ s (t n)) (hvD : ∀ n, n ≤ u (v n))
    {A B D : ℕᵒᵖ ⥤ C} (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B)
    (g : hs.functor.op ⋙ B ⟶ hu.functor.op ⋙ D) :
    indexedCofinalLimOneMap r s t hr hs ht htB f ≫
        indexedCofinalLimOneMap s u v hs hu hv hvD g =
      indexedCofinalLimOneMap r u v hr hu hv hvD (f ≫ g) := by
  simp only [indexedCofinalLimOneMap, sequentialLimOneMap_comp]
  calc
    (limOneRestriction r hr A ≫ sequentialLimOneMap f ≫ cofinalLimOneBack s t hs ht htB B) ≫
        (limOneRestriction s hs B ≫ sequentialLimOneMap g ≫ cofinalLimOneBack u v hu hv hvD D) =
        limOneRestriction r hr A ≫ sequentialLimOneMap f ≫
          (cofinalLimOneBack s t hs ht htB B ≫ limOneRestriction s hs B) ≫
            sequentialLimOneMap g ≫ cofinalLimOneBack u v hu hv hvD D := by
      simp only [Category.assoc]
    _ = limOneRestriction r hr A ≫ sequentialLimOneMap f ≫ sequentialLimOneMap g ≫
        cofinalLimOneBack u v hu hv hvD D := by
      rw [cofinalLimOneBack_right, Category.id_comp]

/-- **Identity indexed coefficients recover the original identity.**

Here $C$ is preadditive with countable products and cokernels; $A,B,D$ and their primed versions
are inverse sequences in $C$.
For monotone $r,t$ with $n\le r(t(n))$ and inverse sequence $A$,
the actual identity of $r^*A$ transfers to $1_{L^1(A)}$.

Source: derived here.
-/
theorem indexedCofinalLimOneMap_id (r t : ℕ → ℕ) (hr : Monotone r)
    (ht : Monotone t) (h : ∀ n, n ≤ r (t n)) (A : ℕᵒᵖ ⥤ C) :
    indexedCofinalLimOneMap r r t hr hr ht h (𝟙 (hr.functor.op ⋙ A)) =
      𝟙 (sequentialLimOne A) := by
  simpa only [Functor.whiskerLeft_id', sequentialLimOneMap_id] using
    indexedCofinalLimOneMap_recovery r t hr ht h (𝟙 A)

/-- **Further resampling of a target back-map is its original composite back-map.**

Here $C$ is preadditive with countable products and cokernels; $A,B,D$ and their primed versions
are inverse sequences in $C$.
For monotone $s,v,u$ with $n\le s(v(u(n)))$ and inverse sequence $B$,
$\lambda_v^{s^*B};\operatorname{back}_{s\circ v,u}^B
=\operatorname{back}_{s,v\circ u}^B$ on the actual cokernels.

Source: derived here.
-/
theorem cofinalLimOneBack_resample (s v u : ℕ → ℕ)
    (hs : Monotone s) (hv : Monotone v) (hu : Monotone u)
    (h : ∀ n, n ≤ s (v (u n))) (B : ℕᵒᵖ ⥤ C) :
    limOneRestriction v hv (hs.functor.op ⋙ B) ≫
        cofinalLimOneBack (s ∘ v) u (hs.comp hv) hu h B =
      cofinalLimOneBack s (v ∘ u) hs (hv.comp hu) h B := by
  rw [cofinalLimOneBack, cofinalLimOneBack, ← Category.assoc, limOneRestriction_comp]

/-- **The original indexed transfer is unchanged by further monotone resampling.**

Here $C$ is preadditive with countable products and cokernels; $A,B,D$ and their primed versions
are inverse sequences in $C$.
For $f:r^*A\to s^*B$, monotone $v$ and a target back-schedule $u$ satisfying
$n\le s(v(u(n)))$, the actual map of $v^*f$ on $(r\circ v)^*A,(s\circ v)^*B$
equals the original map of $f$ with any upper target back-schedule $t$.

Source: derived here.
-/
theorem indexedCofinalLimOneMap_resample (r s v t u : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (hv : Monotone v)
    (ht : Monotone t) (hu : Monotone u)
    (htB : ∀ n, n ≤ s (t n)) (huB : ∀ n, n ≤ s (v (u n)))
    {A B : ℕᵒᵖ ⥤ C} (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    indexedCofinalLimOneMap (r ∘ v) (s ∘ v) u (hr.comp hv) (hs.comp hv) hu huB
        (Functor.whiskerLeft hv.functor.op f) =
      indexedCofinalLimOneMap r s t hr hs ht htB f := by
  calc
    indexedCofinalLimOneMap (r ∘ v) (s ∘ v) u (hr.comp hv) (hs.comp hv) hu huB
        (Functor.whiskerLeft hv.functor.op f) =
        (limOneRestriction r hr A ≫ limOneRestriction v hv (hr.functor.op ⋙ A)) ≫
          sequentialLimOneMap (Functor.whiskerLeft hv.functor.op f) ≫
            cofinalLimOneBack (s ∘ v) u (hs.comp hv) hu huB B := by
      rw [indexedCofinalLimOneMap, limOneRestriction_comp]
    _ = limOneRestriction r hr A ≫
        ((limOneRestriction v hv (hr.functor.op ⋙ A) ≫
          sequentialLimOneMap (Functor.whiskerLeft hv.functor.op f)) ≫
            cofinalLimOneBack (s ∘ v) u (hs.comp hv) hu huB B) := by
      simp only [Category.assoc]
    _ = limOneRestriction r hr A ≫
        (sequentialLimOneMap f ≫ limOneRestriction v hv (hs.functor.op ⋙ B)) ≫
          cofinalLimOneBack (s ∘ v) u (hs.comp hv) hu huB B := by
      rw [← limOneRestriction_naturality]
      simp only [Category.assoc]
    _ = limOneRestriction r hr A ≫ sequentialLimOneMap f ≫
        cofinalLimOneBack s (v ∘ u) hs (hv.comp hu) huB B := by
      simp only [Category.assoc]
      rw [cofinalLimOneBack_resample]
    _ = indexedCofinalLimOneMap r s t hr hs ht htB f := by
      exact indexedCofinalLimOneMap_choice r s (v ∘ u) t hr hs (hv.comp hu) ht huB htB f

end CategoryTheory.Limits.SequentialSubsequence
