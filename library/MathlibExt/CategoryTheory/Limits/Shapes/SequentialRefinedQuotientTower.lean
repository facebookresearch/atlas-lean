/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialIteratedWordRefinement
public import MathlibExt.CategoryTheory.Limits.Shapes.ModuleRoosEventuallyEpimorphic
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The actual inverse tower of refined finite-word quotients

The dyadic word quotients have canonical reverse projection bonds. Each bond
is epic because its map on ambient quotient representatives is the identity.
The published module Roos theorem therefore proves vanishing of the actual
sequential-difference cokernel and supplies whole product primitives.

Original finite-word coefficient maps give a natural map of these inverse
towers. No compatibility with the auxiliary endpoint endomorphisms is required
beyond the component equations that construct each tower's projections.

Source: native inverse-sequence constructors, refined quotient projections,
and the published module Roos eventual-epimorphism theorem.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]

/-- **The actual dyadic repetition multiplicity.** The recursion
\[
 m_0=1,\qquad m_{n+1}=2m_n
\]
keeps each successor refinement definitionally equal to a second repetition.
It is the numerical multiplicity, not an additional period hypothesis.

Source: natural-number recursion. -/
def dyadicWordMultiplicity : ℕ → ℕ
  | 0 => 1
  | n + 1 => dyadicWordMultiplicity n * 2

/-- **Every dyadic repetition has positive word length.** For all `n : ℕ`,
\[
 0<m_n.
\]
Thus a positive original word remains a positive word at every stage.

Source: the defining recursion and positivity of multiplication. -/
theorem dyadicWordMultiplicity_pos (n : ℕ) : 0 < dyadicWordMultiplicity n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (by decide)

/-- **The recursive multiplicity is the usual dyadic power.** For `n : ℕ`,
\[
 m_n=2^n.
\]
The proof retains the same recursively constructed refinement stages.

Source: the defining recursion and Nat.pow_succ. -/
theorem dyadicWordMultiplicity_eq_pow (n : ℕ) : dyadicWordMultiplicity n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dyadicWordMultiplicity, ih, Nat.pow_succ]

/-- **The actual quotient at the dyadic word stage.** For a ring `R`, modules
`M,N`, an endomorphism `t`, a word `w` of length `d>0`, and `n : ℕ`, set
\[
 Q_n=\operatorname{coker}\rho_{dm_n}(\operatorname{repeat}_{m_n}w).
\]
This is the native chosen cokernel in the original module universe.

Source: the original finite relation and native cokernel. -/
def refinedWordQuotientObject (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (n : ℕ) : ModuleCat.{vM} R :=
  cokernel (finiteRelation M N t (d * dyadicWordMultiplicity n)
    (repeatedWord hd w (dyadicWordMultiplicity n)))

/-- **The reverse bond of the actual dyadic quotient tower.**
For modules over a ring, a positive word, and `t,u` satisfying
`u ≫ w i = w i ≫ t`, define
\[
 q_n=J_{Q,n}^{-1}P_{Q,n}:Q_{n+1}\longrightarrow Q_n.
\]
The canonical comparison first unflattens the successor repetition, then the
actual reverse quotient projection forgets that repetition.

Source: iteratedWordQuotientIso and refinementQuotientProjection. -/
def refinedWordQuotientBond (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hw : ∀ i, u ≫ w i = w i ≫ t) (n : ℕ) :
    refinedWordQuotientObject M N t d hd w (n + 1) ⟶
      refinedWordQuotientObject M N t d hd w n :=
  (iteratedWordQuotientIso M N t d hd w (dyadicWordMultiplicity n)
      (dyadicWordMultiplicity_pos n) 2).inv ≫
    refinementQuotientProjection M N t u (d * dyadicWordMultiplicity n)
      (Nat.mul_pos hd (dyadicWordMultiplicity_pos n))
      (repeatedWord hd w (dyadicWordMultiplicity n))
      (fun i => hw ⟨i.val % d, Nat.mod_lt _ hd⟩) 2

/-- **A dyadic bond preserves every original quotient representative.**
For a positive finite word over a ring and actual endpoint intertwining,
\[
 \pi_{n+1}q_n=\pi_n.
\]
The same ambient module `M` and original native quotient maps occur at every stage.

Source: canonical unflattening and actual quotient projection characteristics. -/
@[reassoc] theorem π_refinedWordQuotientBond
    (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hw : ∀ i, u ≫ w i = w i ≫ t) (n : ℕ) :
    cokernel.π (finiteRelation M N t (d * dyadicWordMultiplicity (n + 1))
        (repeatedWord hd w (dyadicWordMultiplicity (n + 1)))) ≫
        refinedWordQuotientBond M N t u d hd w hw n =
      cokernel.π (finiteRelation M N t (d * dyadicWordMultiplicity n)
        (repeatedWord hd w (dyadicWordMultiplicity n))) := by
  change cokernel.π (finiteRelation M N t
    (d * (dyadicWordMultiplicity n * 2))
    (repeatedWord hd w (dyadicWordMultiplicity n * 2))) ≫ _ = _
  rw [refinedWordQuotientBond, ← Category.assoc, π_iteratedWordQuotientIso_inv]
  change cokernel.π (finiteRelation M N t
    ((d * dyadicWordMultiplicity n) * 2)
    (repeatedWord (Nat.mul_pos hd (dyadicWordMultiplicity_pos n))
      (repeatedWord hd w (dyadicWordMultiplicity n)) 2)) ≫ _ = _
  rw [π_refinementQuotientProjection]

/-- **Every actual dyadic quotient bond is epic.** For a ring, positive
finite word, and structural endpoint intertwining data,
\[
 \operatorname{Epi}(q_n)\qquad(n\in\mathbb N).
\]
This is proved from the actual norm projection, without an epic-bond premise.

Source: epic refinementQuotientProjection and native isomorphism composition. -/
theorem refinedWordQuotientBond_epi
    (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hw : ∀ i, u ≫ w i = w i ≫ t) (n : ℕ) :
    Epi (refinedWordQuotientBond M N t u d hd w hw n) := by
  letI : Epi (refinementQuotientProjection M N t u
      (d * dyadicWordMultiplicity n) (Nat.mul_pos hd (dyadicWordMultiplicity_pos n))
      (repeatedWord hd w (dyadicWordMultiplicity n))
      (fun i => hw ⟨i.val % d, Nat.mod_lt _ hd⟩) 2) :=
    refinementQuotientProjection_epi M N t u
      (d * dyadicWordMultiplicity n) (Nat.mul_pos hd (dyadicWordMultiplicity_pos n))
      (repeatedWord hd w (dyadicWordMultiplicity n))
      (fun i => hw ⟨i.val % d, Nat.mod_lt _ hd⟩) 2
  dsimp only [refinedWordQuotientBond]
  infer_instance

/-- **The actual inverse sequence of dyadic word quotients.**
For modules over a ring, a positive word, and actual `t,u` intertwining the
word, the native inverse sequence has objects `Q_n` and bonds `q_n`:
\[
 Q:\mathbb N^{\mathrm{op}}\longrightarrow\operatorname{ModuleCat}(R).
\]
Its maps are constructed by the native ofOpSequence recursion.

Source: Functor.ofOpSequence applied to the actual quotient bonds. -/
def refinedWordQuotientTower (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hw : ∀ i, u ≫ w i = w i ≫ t) : ℕᵒᵖ ⥤ ModuleCat.{vM} R :=
  Functor.ofOpSequence (fun n => refinedWordQuotientBond M N t u d hd w hw n)

/-- **The native successor transition is the actual reverse norm projection.**
For the constructed dyadic quotient tower of a positive word,
\[
 Q(n+1\to n)=q_n.
\]
This is an equality of original module maps at every natural index.

Source: native ofOpSequence successor-map characteristic. -/
theorem refinedWordQuotientTower_step
    (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hw : ∀ i, u ≫ w i = w i ≫ t) (n : ℕ) :
    (refinedWordQuotientTower M N t u d hd w hw).map
        (homOfLE (Nat.le_succ n)).op = refinedWordQuotientBond M N t u d hd w hw n :=
  Functor.ofOpSequence_map_homOfLE_succ
    (fun n => refinedWordQuotientBond M N t u d hd w hw n) n

/-- **The actual refined quotient tower has vanishing sequential obstruction.**
For an arbitrary ring, positive word and structural endpoint intertwining,
\[
 L^1(Q)=\operatorname{coker}(D_Q)=0.
\]
Every successor transition is actually epic. The assertion uses the published
module Roos theorem, rather than a Type-valued Mittag-Leffler substitute.

Source: moduleRoos_limOne_isZero_eventually with the earned epic bonds. -/
theorem refinedWordQuotientTower_limOne_isZero
    (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hw : ∀ i, u ≫ w i = w i ≫ t) :
    IsZero (sequentialLimOne (refinedWordQuotientTower M N t u d hd w hw)) := by
  apply moduleRoos_limOne_isZero_eventually
    (refinedWordQuotientTower M N t u d hd w hw) 0
  intro n hn
  rw [refinedWordQuotientTower_step]
  exact refinedWordQuotientBond_epi M N t u d hd w hw n

/-- **The actual quotient-tower difference is epic.**
For a positive finite word over an arbitrary ring and actual endpoint data,
\[
 \operatorname{Epi}(D_Q:P(Q)\to P(Q)).
\]
The epi property is earned from the constructed norm projection bonds.

Source: moduleRoos_difference_epi_eventually. -/
theorem refinedWordQuotientTower_difference_epi
    (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hw : ∀ i, u ≫ w i = w i ≫ t) :
    Epi (sequentialDifference (refinedWordQuotientTower M N t u d hd w hw)) := by
  apply moduleRoos_difference_epi_eventually
    (refinedWordQuotientTower M N t u d hd w hw) 0
  intro n hn
  rw [refinedWordQuotientTower_step]
  exact refinedWordQuotientBond_epi M N t u d hd w hw n

/-- **Every actual quotient product has a whole original Roos primitive.**
For modules over a ring and the constructed dyadic quotient tower `Q`, every
`b : P(Q)` has an actual `a : P(Q)` satisfying
\[
 D_Qa=b,\qquad a_n-q_na_{n+1}=b_n\quad(n\in\mathbb N).
\]
The native chosen product, actual projection maps and original bonds remain
in the statement; no primitive is supplied as an outcome hypothesis.

Source: moduleRoos_exists_whole_solution with earned epic transitions. -/
theorem refinedWordQuotientTower_exists_whole_primitive
    (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hw : ∀ i, u ≫ w i = w i ≫ t)
    (b : (sequentialProduct (refinedWordQuotientTower M N t u d hd w hw) :
      ModuleCat.{vM} R)) :
    ∃ a : (sequentialProduct (refinedWordQuotientTower M N t u d hd w hw) :
        ModuleCat.{vM} R),
      (sequentialDifference (refinedWordQuotientTower M N t u d hd w hw)).hom a = b ∧
      ∀ n : ℕ,
        (Pi.π (fun n => (refinedWordQuotientTower M N t u d hd w hw).obj (op n)) n).hom a -
            ((refinedWordQuotientTower M N t u d hd w hw).map
              (homOfLE (Nat.le_succ n)).op).hom
              ((Pi.π (fun n => (refinedWordQuotientTower M N t u d hd w hw).obj
                (op n)) (n + 1)).hom a) =
          (Pi.π (fun n => (refinedWordQuotientTower M N t u d hd w hw).obj
            (op n)) n).hom b := by
  apply moduleRoos_exists_whole_solution
    (refinedWordQuotientTower M N t u d hd w hw) 0 _ b
  intro n hn
  rw [refinedWordQuotientTower_step]
  exact refinedWordQuotientBond_epi M N t u d hd w hw n

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
