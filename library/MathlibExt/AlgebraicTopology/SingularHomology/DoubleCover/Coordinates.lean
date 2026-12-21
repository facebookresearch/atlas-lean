/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.DoubleSimplex
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Products
import MathlibExt.Topology.Covering.SingularTransfer

/-!
# Ordered lifts and signed chains of a double cover

The ordering is used only in one degree at a time: the choice of the first lift of a
simplex need not restrict to the first lift of any of its faces.

## References

* Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.H, Example 3H.3, printed pp. 329–330.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex
open scoped Simplicial

universe u

namespace DoubleCover.Exchange

variable {E X : TopCat.{u}} {p : E ⟶ X} (c : DoubleCover.Exchange p)
variable {R : Type*} [Ring R] (V : ModuleCat.{u} R)

abbrev chains (Y : TopCat.{u}) := (TopCat.toSSet.obj Y).chainComplex V
abbrev projectChains (p : E ⟶ X) := SSet.chainComplexMap (TopCat.toSSet.map p) V
abbrev swapChains := SSet.chainComplexMap (TopCat.toSSet.map c.exchangeMap) V

private abbrev I {Y : TopCat.{u}} {n : ℕ} (x : simplex Y n) : V ⟶ (chains V Y).X n :=
  (TopCat.toSSet.obj Y).ιChainComplex x

private def chosen {n : ℕ} (s : simplex X n) : simplex E n := (c.exists_simplex_lift s).choose

private lemma pr_chosen {n : ℕ} (s : simplex X n) : project p (c.chosen s) = s :=
  (c.exists_simplex_lift s).choose_spec

private def liftMap (n : ℕ) : (chains V X).X n ⟶ (chains V E).X n :=
  Sigma.desc fun s : simplex X n => I V (c.chosen s)

private def readMap (n : ℕ) : (chains V E).X n ⟶ (chains V X).X n := by
  classical
  exact Sigma.desc fun t : simplex E n =>
    if t = c.chosen (project p t) then I V (project p t) else 0

private lemma i_lift {n : ℕ} (s : simplex X n) : I V s ≫ c.liftMap V n = I V (c.chosen s) :=
  Sigma.ι_comp_desc ..

private lemma i_read {n : ℕ} (t : simplex E n) : I V t ≫ c.readMap V n =
    @ite _ (t = c.chosen (project p t)) (Classical.propDecidable _) (I V (project p t)) 0 :=
  Sigma.ι_comp_desc ..

private lemma i_project {n : ℕ} (t : simplex E n) :
    I V t ≫ (projectChains V p).f n = I V (project p t) := SSet.ι_chainComplexMap_f ..

private lemma i_swap {n : ℕ} (t : simplex E n) :
    I V t ≫ (c.swapChains V).f n = I V (c.mate t) := SSet.ι_chainComplexMap_f ..

private lemma chosen_read {n : ℕ} (s : simplex X n) : I V (c.chosen s) ≫ c.readMap V n = I V s := by
  rw [i_read, pr_chosen, ite_eq_left rfl]

private lemma mate_read {n : ℕ} (s : simplex X n) :
    I V (c.mate (c.chosen s)) ≫ c.readMap V n = 0 := by
  rw [i_read, project_mate, pr_chosen, ite_eq_right (c.mate_ne _)]

private lemma lift_read (n : ℕ) : c.liftMap V n ≫ c.readMap V n = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext; intro s
  rw [← Category.assoc, i_lift, chosen_read, Category.comp_id]

private lemma lift_swap_read (n : ℕ) :
    c.liftMap V n ≫ (c.swapChains V).f n ≫ c.readMap V n = 0 := by
  apply SSet.chainComplex_hom_ext; intro s
  rw [← Category.assoc, i_lift, ← Category.assoc, i_swap, mate_read, comp_zero]

private lemma lift_project (n : ℕ) : c.liftMap V n ≫ (projectChains V p).f n = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext; intro s
  rw [← Category.assoc, i_lift, i_project, pr_chosen, Category.comp_id]

private lemma swap_swap_f (n : ℕ) : (c.swapChains V).f n ≫ (c.swapChains V).f n = 𝟙 _ := by
  let F := (AlgebraicTopology.singularChainComplexFunctor.{u} (ModuleCat.{u} R)).obj V
  have h : c.exchangeMap ≫ c.exchangeMap = 𝟙 _ := by ext x; exact c.swap_swap x
  exact HomologicalComplex.congr_hom ((F.map_comp _ _).symm.trans ((congrArg F.map h).trans
    (F.map_id _))) n

private lemma swap_project (n : ℕ) : (c.swapChains V).f n ≫ (projectChains V p).f n =
    (projectChains V p).f n := by
  let F := (AlgebraicTopology.singularChainComplexFunctor.{u} (ModuleCat.{u} R)).obj V
  have h : c.exchangeMap ≫ p = p := by ext x; exact deck.proj_smul c.swap x
  exact HomologicalComplex.congr_hom ((F.map_comp _ _).symm.trans (congrArg F.map h)) n

private lemma rebuild (n : ℕ) : c.readMap V n ≫ c.liftMap V n +
    (c.swapChains V).f n ≫ c.readMap V n ≫ c.liftMap V n ≫ (c.swapChains V).f n = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext; intro t
  obtain ⟨s, hs | hs⟩ : ∃ s, t = c.chosen s ∨ t = c.mate (c.chosen s) :=
    ⟨project p t, c.simplex_pair (c.pr_chosen _)⟩
  · subst t
    simp only [Preadditive.comp_add, ← Category.assoc, chosen_read, i_lift, i_swap, mate_read,
      zero_comp, add_zero, Category.comp_id]
  · subst t
    simp only [Preadditive.comp_add, ← Category.assoc, mate_read, zero_comp, i_swap, mate_mate,
      chosen_read, i_lift, zero_add, Category.comp_id]

private abbrev sw (n : ℕ) := ((c.swapChains V).f n).hom
private abbrev liftL (n : ℕ) := (c.liftMap V n).hom
private abbrev readL (n : ℕ) := (c.readMap V n).hom

private lemma sw_sw {n : ℕ} (z : (chains V E).X n) : c.sw V n (c.sw V n z) = z :=
  ConcreteCategory.congr_hom (c.swap_swap_f V n) z

/-- **Paired coordinates on the singular chains of a double cover.** Choose one of the two
lifts of each singular simplex of the base. Every chain upstairs has unique coordinates
$(a,b)$ in two copies of the base chain group: put $a$ on the chosen lifts and $b$ on their
deck translates. These
are degreewise coordinates; no face-compatible choice of lifts is required.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed p. 329, for the two integral lifts.
The degreewise module coordinates are derived here. -/
def paired (n : ℕ) : (chains V E).X n ≃ₗ[R] (chains V X).X n × (chains V X).X n :=
  LinearEquiv.ofLinearMap ((c.readL V n).prod ((c.readL V n).comp (c.sw V n)))
    ((c.liftL V n).coprod ((c.sw V n).comp (c.liftL V n))) (by
      apply LinearMap.ext; rintro ⟨x,y⟩
      have h (v) : c.readL V n (c.liftL V n v) = v := ConcreteCategory.congr_hom (c.lift_read V n) v
      have g (v) : c.readL V n (c.sw V n (c.liftL V n v)) = 0 :=
        ConcreteCategory.congr_hom (c.lift_swap_read V n) v
      simp [LinearMap.coprod_apply, h, g, sw_sw]) (by
      apply LinearMap.ext; intro z; exact ConcreteCategory.congr_hom (c.rebuild V n) z)

lemma paired_swap (n : ℕ) (z : (chains V E).X n) : c.paired V n ((c.swapChains V).f n z) =
    (c.paired V n z).swap := by
  refine Prod.ext ?_ ?_
  · rfl
  · exact congrArg (c.readL V n) (c.sw_sw V z)

lemma paired_project (n : ℕ) (z : (chains V E).X n) : (projectChains V p).f n z =
    (c.paired V n z).1 + (c.paired V n z).2 := by
  obtain ⟨⟨a,b⟩, rfl⟩ := (c.paired V n).symm.surjective z
  rw [LinearEquiv.apply_symm_apply]
  change ((projectChains V p).f n) (c.liftL V n a + c.sw V n (c.liftL V n b)) = _
  rw [map_add]
  exact congrArg₂ (· + ·) (ConcreteCategory.congr_hom (c.lift_project V n) a)
    ((ConcreteCategory.congr_hom (c.swap_project V n) (c.liftL V n b)).trans
      (ConcreteCategory.congr_hom (c.lift_project V n) b))

/-- **Kernel of projection and anti-invariant chains.** A chain of any degree in a double cover
projects to zero if and only if the sheet exchange sends it to its negative. In paired
sheet coordinates this is the equation $a+b=0$; it does not require division by two.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed pp. 329–330, for integral chains.
The coefficient-module form is derived here. -/
theorem project_zero_iff (n : ℕ) (z : (chains V E).X n) :
    (projectChains V p).f n z = 0 ↔ (c.swapChains V).f n z = -z := by
  rw [c.paired_project, ← (c.paired V n).injective.eq_iff (a := (c.swapChains V).f n z),
    paired_swap, map_neg]
  generalize c.paired V n z = v; obtain ⟨a,b⟩ := v
  change a + b = 0 ↔ (b,a) = (-a,-b)
  constructor
  · intro h; exact Prod.ext (eq_neg_of_add_eq_zero_right h) (eq_neg_of_add_eq_zero_left h)
  · intro h; rw [show b = -a from congrArg Prod.fst h, add_neg_cancel]

private abbrev diagon (n : ℕ) : (chains V X).X n ⟶ (chains V E).X n :=
  c.liftMap V n + c.liftMap V n ≫ (c.swapChains V).f n

private lemma i_diagon {n : ℕ} (s : simplex E n) : I V (project p s) ≫ c.diagon V n =
    I V s + I V (c.mate s) := by
  let b := project p s
  have h := c.simplex_pair (a := c.chosen b) (b := s) (c.pr_chosen b)
  change I V b ≫ _ = _
  rcases h with h | h <;> rw [h]
  · simp only [diagon, Preadditive.comp_add, ← Category.assoc, i_lift, i_swap]
  · simp only [diagon, Preadditive.comp_add, ← Category.assoc, i_lift, i_swap, mate_mate, add_comm]

private lemma norm_f (n : ℕ) :
    (projectChains V p).f n ≫ c.diagon V n = 𝟙 _ + (c.swapChains V).f n := by
  apply SSet.chainComplex_hom_ext; intro s
  rw [← Category.assoc, i_project, i_diagon, Preadditive.comp_add, Category.comp_id, i_swap]

include c in
private lemma finite_fibre (x : X) : Finite (p ⁻¹' {x}) :=
  Nat.finite_of_card_ne_zero (by rw [c.sheets x]; norm_num)

include c in
lemma project_surj (n : ℕ) : Function.Surjective ((projectChains V p).f n) := fun y =>
  ⟨c.liftL V n y, ConcreteCategory.congr_hom (c.lift_project V n) y⟩

/-- **The invariant lift of an ordinary singular chain.** In a double cover lift every
base simplex to both sheets with the same coefficient and add the two lifts. This gives a
chain map, independently of their ordering. On a simplex upstairs, projecting and then
lifting gives that simplex plus its deck translate.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed p. 329, for integral chains. The map
with arbitrary module coefficients is derived here. -/
def invariantLift : chains V X ⟶ chains V E :=
  IsCoveringMap.Transfer.chainTransfer p V c.covering c.finite_fibre

lemma invariantLift_simplex {n : ℕ} (s : simplex E n) :
    (TopCat.toSSet.obj X).ιChainComplex (project p s) ≫ (c.invariantLift V).f n =
      (TopCat.toSSet.obj E).ιChainComplex s + (TopCat.toSSet.obj E).ιChainComplex (c.mate s) := by
  rw [invariantLift, IsCoveringMap.Transfer.simplex_transfer]
  have key : ({t | project p t = project p s} : Set (simplex E n)) = {s, c.mate s} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact fun h => c.simplex_pair h.symm
    · rintro (rfl | rfl)
      · rfl
      · exact c.project_mate s
  refine (finsum_set_coe_eq_finsum_mem
    (f := fun t => (TopCat.toSSet.obj E).ιChainComplex (R := V) t)
    ({t | project p t = project p s} : Set (simplex E n))).trans ?_
  rw [key, finsum_mem_pair (c.mate_ne s).symm]

private lemma lift_eq_diagon (n : ℕ) : (c.invariantLift V).f n = c.diagon V n := by
  apply SSet.chainComplex_hom_ext; intro b
  obtain ⟨s, rfl⟩ := c.exists_simplex_lift b
  rw [invariantLift_simplex, i_diagon]

lemma norm_formula (n : ℕ) (z : (chains V E).X n) :
    (c.invariantLift V).f n ((projectChains V p).f n z) = z + (c.swapChains V).f n z := by
  rw [lift_eq_diagon]; exact ConcreteCategory.congr_hom (c.norm_f V n) z

lemma paired_invariantLift (n : ℕ) (b : (chains V X).X n) :
    c.paired V n ((c.invariantLift V).f n b) = (b,b) := by
  obtain ⟨z, rfl⟩ := c.project_surj V n b
  rw [norm_formula, map_add, paired_swap, paired_project]
  exact Prod.ext rfl (add_comm ..)

/-- **Invariant chains are ordinary chains downstairs.** In every degree the sum-of-lifts
map is injective and its image consists exactly of the chains fixed by the sheet exchange.
Thus each invariant chain has a unique ordinary chain of coefficients on the base; the
inverse reads one coefficient per pair, rather than dividing a projected chain by two.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed pp. 329–330, for the integral
invariant-chain identification. The general module version is derived here. -/
theorem invariants (n : ℕ) : Function.Injective ((c.invariantLift V).f n) ∧
    ∀ z : (chains V E).X n, (∃ b, (c.invariantLift V).f n b = z) ↔ (c.swapChains V).f n z = z := by
  constructor
  · intro x y h; simpa only [paired_invariantLift] using!
      congrArg (fun z => (c.paired V n z).1) h
  · intro z
    rw [← (c.paired V n).injective.eq_iff (a := (c.swapChains V).f n z), paired_swap]
    constructor
    · rintro ⟨b, rfl⟩; rw [paired_invariantLift]; rfl
    · intro h; refine ⟨(c.paired V n z).1, (c.paired V n).injective ?_⟩
      rw [paired_invariantLift]; have he := congrArg Prod.snd h; exact Prod.ext rfl he

end DoubleCover.Exchange
