/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.InclusionReduction
public import CSLibExt.Computability.Automata.Register.NestedEqualityDeterminization
public import CSLibExt.Computability.Automata.Register.UniversalDecisionEffective
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic

/-!
# Effective decision procedures for multi-register URA over `(ℕ × ℕ, =₁, =)`

Combining the multi-register configuration bound (`card_le_of_nonemptyReachable_nestedEq`), a
two-sorted finite-pool saturation search (`NestedNominalSystem`), and the generic language
containment reduction (`InclusionReduction.reduce`), this module proves, building on Klin, Lasota
and Toruńczyk (FoSSaCS 2021), three decidability results over nested equality atoms
`(ℕ × ℕ, =₁, =)` for **arbitrary register counts**:

* `NestedEqualityDecision.nonemptyB`: computable configuration-language nonemptiness test on
  `ListDesc NestedEqSig S Q r` over `nestedEqStructure ℕ ℕ`.
* `NestedEqualityDecision.decideUniversal`, `decideUniversal_iff`, `decidableUniversal`: computable
  universality decision procedure for arbitrary `r`-register unambiguous register automata over
  `(ℕ × ℕ, =₁, =)`.
* `NestedEqualityDecision.decideContainment`, `decideContainment_iff`, `decidableLanguageLe`:
  computable containment decision procedure `L(A) ⊆ L(B)` for arbitrary multi-register NRA `A` and
  multi-register URA `B` over `(ℕ × ℕ, =₁, =)`.
* `NestedEqualityDecision.decideEquivalence`, `decideEquivalence_iff`, `decidableLanguageEq`:
  computable language equivalence decision procedure `L(A) = L(B)` for arbitrary multi-register
  URAs `A` and `B` over `(ℕ × ℕ, =₁, =)`.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021.
-/

@[expose] public section

namespace Cslib.Automata.Register.NestedEqualityDecision

open Cslib.Nominal Cslib.Automata.Register Cslib.Automata.Register.UniversalDecision
open scoped Pointwise

/-! ### Decidable guards over `(ℕ × ℕ, =₁, =)` -/

/-- Total evaluation of a quantifier-free guard over `nestedEqStructure ℕ ℕ` is decidable. -/
instance decidableEvalTotalNested {r : ℕ} (reg : Fin r → ℕ × ℕ) (x : ℕ × ℕ) :
    ∀ φ : QFFormula NestedEqSig r, Decidable (QFFormula.evalTotal (nestedEqStructure ℕ ℕ) reg x φ)
  | .top => isTrue trivial
  | .bot => isFalse fun h => h
  | .eq u v =>
    inferInstanceAs (Decidable (QFFormula.evalVar reg x u = QFFormula.evalVar reg x v))
  | .rel .eqFst args =>
    inferInstanceAs (Decidable ((QFFormula.evalVar reg x (args 0)).1 =
      (QFFormula.evalVar reg x (args 1)).1))
  | .neg φ => @instDecidableNot _ (decidableEvalTotalNested reg x φ)
  | .and φ ψ =>
    @instDecidableAnd _ _ (decidableEvalTotalNested reg x φ) (decidableEvalTotalNested reg x ψ)
  | .or φ ψ =>
    @instDecidableOr _ _ (decidableEvalTotalNested reg x φ) (decidableEvalTotalNested reg x ψ)

/-- Partial evaluation of a quantifier-free guard over `nestedEqStructure ℕ ℕ` is decidable. -/
instance decidableEvalPartialNested {r : ℕ} (a : Fin r → Option (ℕ × ℕ)) (x : ℕ × ℕ)
    (φ : QFFormula NestedEqSig r) :
    Decidable (QFFormula.evalPartial (nestedEqStructure ℕ ℕ) a x φ) :=
  inferInstanceAs (Decidable ((∀ i ∈ φ.usedRegs, (a i).isSome) ∧
    QFFormula.evalTotal (nestedEqStructure ℕ ℕ) (fun i => (a i).getD x) x φ))

/-! ### Effective nominal transition systems over `(ℕ × ℕ, =₁, =)` -/

/-- Fiber of `F : Finset (ℕ × ℕ)` over `a : ℕ`. -/
def nestedFib (F : Finset (ℕ × ℕ)) (a : ℕ) : Finset ℕ :=
  (F.filter fun p => p.1 = a).image Prod.snd

theorem mem_nestedFib {F : Finset (ℕ × ℕ)} {a b : ℕ} :
    b ∈ nestedFib F a ↔ (a, b) ∈ F := by
  simp only [nestedFib, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨⟨_, _⟩, ⟨hp, rfl⟩, rfl⟩ => hp, fun h => ⟨(a, b), ⟨h, rfl⟩, rfl⟩⟩

theorem card_nestedFib_le (F : Finset (ℕ × ℕ)) (a : ℕ) : (nestedFib F a).card ≤ F.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

/-- Finite pool of input pairs constructed from `F : Finset (ℕ × ℕ)`: every pair in `F`, one fresh
element `(a, freshNat (nestedFib F a))` in each existing `=₁`-class `a ∈ F.image Prod.fst`, and one
pair `(freshNat (F.image Prod.fst), 0)` in a fresh `=₁`-class. -/
def nestedPool (F : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  insert (freshNat (F.image Prod.fst), 0)
    (F ∪ (F.image Prod.fst).image fun a => (a, freshNat (nestedFib F a)))

/-- An equivariant transition system over `(ℕ × ℕ, =₁, =)` with finite atom support `atoms x` and
finite successor sets `next`. The atom assignment is equivariant, and successors introduce no
supporting pair other than the input pair. -/
structure NestedNominalSystem (S X : Type*)
    [MulAction (RelAut (nestedEqStructure ℕ ℕ)) X] where
  /-- Finite set of atom pairs supporting a state. -/
  atoms : X → Finset (ℕ × ℕ)
  /-- Finite set of successor states along an input letter. -/
  next : X → S × (ℕ × ℕ) → Finset X
  /-- Equivariance of `atoms`. -/
  atoms_smul : ∀ (g : RelAut (nestedEqStructure ℕ ℕ)) (x : X),
    atoms (g • x) = (atoms x).image (g • ·)
  /-- Action on `x` depends only on `atoms x`. -/
  smul_congr : ∀ (g₁ g₂ : RelAut (nestedEqStructure ℕ ℕ)) (x : X),
    (∀ p ∈ atoms x, g₁ • p = g₂ • p) → g₁ • x = g₂ • x
  /-- Equivariance of `next`. -/
  smul_mem_next : ∀ (g : RelAut (nestedEqStructure ℕ ℕ)) (x : X) (l : S × (ℕ × ℕ)) (y : X),
    y ∈ next x l → g • y ∈ next (g • x) (l.1, g • l.2)
  /-- Successors introduce at most the input atom pair. -/
  atoms_next_subset : ∀ (x : X) (l : S × (ℕ × ℕ)) (y : X),
    y ∈ next x l → atoms y ⊆ insert l.2 (atoms x)

namespace NestedNominalSystem

variable {S X : Type*} [MulAction (RelAut (nestedEqStructure ℕ ℕ)) X]
  (T : NestedNominalSystem S X)

/-- Unrestricted reachability along words over `S × (ℕ × ℕ)`. -/
def Reaches (x₀ y : X) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ l, b ∈ T.next a l) x₀ y

variable [Fintype S] [DecidableEq X]

/-- Restricted successors exploring only `nestedPool (T.atoms x)`. -/
def rsucc (x : X) : Finset X :=
  (Finset.univ : Finset S).biUnion fun s =>
    (nestedPool (T.atoms x)).biUnion fun p => T.next x (s, p)

theorem mem_rsucc {x y : X} :
    y ∈ T.rsucc x ↔ ∃ s, ∃ p ∈ nestedPool (T.atoms x), y ∈ T.next x (s, p) := by
  simp [rsucc]

theorem reaches_of_mem_reach {x₀ y : X} (h : y ∈ Reach T.rsucc x₀) : T.Reaches x₀ y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨s, p, -, hy⟩ := T.mem_rsucc.mp hbc
    exact Relation.ReflTransGen.tail ih ⟨(s, p), hy⟩

/-- Every state reachable over unrestricted `ℕ × ℕ`-atoms has a `RelAut`-renaming reachable via
`T.rsucc`. -/
theorem exists_smul_mem_rreach {x₀ y : X} (h : T.Reaches x₀ y) :
    ∃ g : RelAut (nestedEqStructure ℕ ℕ), g • y ∈ Reach T.rsucc x₀ := by
  induction h with
  | refl => exact ⟨1, by rw [one_smul]; exact Relation.ReflTransGen.refl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨π, hπ⟩ := ih
    obtain ⟨⟨s, p⟩, hz⟩ := hyz
    let F := T.atoms (π • y)
    let q := π • p
    by_cases hqF : q ∈ F
    · refine ⟨π, Relation.ReflTransGen.tail hπ (T.mem_rsucc.mpr ⟨s, q, ?_, ?_⟩)⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hqF)
      · exact T.smul_mem_next π y (s, p) z hz
    · by_cases hq1 : q.1 ∈ F.image Prod.fst
      · let b := freshNat (nestedFib F q.1)
        let ρ : RelAut (nestedEqStructure ℕ ℕ) := RelAut.wreathFiberHom q.1 (Equiv.swap q.2 b)
        let σ := ρ * π
        have hρF : ∀ u ∈ F, ρ • u = u := by
          intro u hu
          refine Prod.ext rfl ?_
          change (Pi.mulSingle q.1 (Equiv.swap q.2 b) : ℕ → Equiv.Perm ℕ) u.1 u.2 = u.2
          by_cases hu1 : u.1 = q.1
          · rw [hu1, Pi.mulSingle_eq_same]
            have hu2 : u.2 ∈ nestedFib F q.1 := mem_nestedFib.mpr (hu1 ▸ hu)
            have hne1 : u.2 ≠ q.2 := fun hEq => hqF (by
              have : u = q := Prod.ext hu1 hEq
              exact this ▸ hu)
            have hne2 : u.2 ≠ b := fun hEq => by
              rw [hEq] at hu2
              exact freshNat_notMem (nestedFib F q.1) hu2
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
          · rw [Pi.mulSingle_eq_of_ne hu1]; rfl
        have hσy : σ • y = π • y := by
          apply T.smul_congr
          intro u hu
          rw [mul_smul]
          exact hρF (π • u) (by
            dsimp only [F]
            rw [T.atoms_smul]
            exact Finset.mem_image_of_mem _ hu)
        have hσp : σ • p = (q.1, b) := by
          change ρ • q = (q.1, b)
          refine Prod.ext rfl ?_
          change (Pi.mulSingle q.1 (Equiv.swap q.2 b) : ℕ → Equiv.Perm ℕ) q.1 q.2 = b
          rw [Pi.mulSingle_eq_same, Equiv.swap_apply_left]
        refine ⟨σ, Relation.ReflTransGen.tail hπ (T.mem_rsucc.mpr ⟨s, (q.1, b), ?_, ?_⟩)⟩
        · exact Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq1))
        · have h := T.smul_mem_next σ y (s, p) z hz
          rwa [hσy, hσp] at h
      · let c := freshNat (F.image Prod.fst)
        let ρ : RelAut (nestedEqStructure ℕ ℕ) :=
          RelAut.wreathFiberHom c (Equiv.swap q.2 0) * RelAut.wreathFstHom (Equiv.swap q.1 c)
        let σ := ρ * π
        have hρF : ∀ u ∈ F, ρ • u = u := by
          intro u hu
          have hu1 : u.1 ∈ F.image Prod.fst := Finset.mem_image_of_mem _ hu
          have hne_q : u.1 ≠ q.1 := fun hEq => hq1 (hEq ▸ hu1)
          have hne_c : u.1 ≠ c := fun hEq => by
            rw [hEq] at hu1
            exact freshNat_notMem (F.image Prod.fst) hu1
          rw [mul_smul]
          have h1 : (RelAut.wreathFstHom (Equiv.swap q.1 c) :
              RelAut (nestedEqStructure ℕ ℕ)) • u = u :=
            Prod.ext (Equiv.swap_apply_of_ne_of_ne hne_q hne_c) rfl
          rw [h1]
          refine Prod.ext rfl ?_
          change (Pi.mulSingle c (Equiv.swap q.2 0) : ℕ → Equiv.Perm ℕ) u.1 u.2 = u.2
          rw [Pi.mulSingle_eq_of_ne hne_c]; rfl
        have hσy : σ • y = π • y := by
          apply T.smul_congr
          intro u hu
          rw [mul_smul]
          exact hρF (π • u) (by
            dsimp only [F]
            rw [T.atoms_smul]
            exact Finset.mem_image_of_mem _ hu)
        have hσp : σ • p = (c, 0) := by
          change (RelAut.wreathFiberHom c (Equiv.swap q.2 0) *
            RelAut.wreathFstHom (Equiv.swap q.1 c)) • q = (c, 0)
          rw [mul_smul]
          have h1 : (RelAut.wreathFstHom (Equiv.swap q.1 c) :
              RelAut (nestedEqStructure ℕ ℕ)) • q = (c, q.2) :=
            Prod.ext (Equiv.swap_apply_left q.1 c) rfl
          rw [h1]
          refine Prod.ext rfl ?_
          change (Pi.mulSingle c (Equiv.swap q.2 0) : ℕ → Equiv.Perm ℕ) c q.2 = 0
          rw [Pi.mulSingle_eq_same, Equiv.swap_apply_left]
        refine ⟨σ, Relation.ReflTransGen.tail hπ (T.mem_rsucc.mpr ⟨s, (c, 0), ?_, ?_⟩)⟩
        · exact Finset.mem_insert_self _ _
        · have h := T.smul_mem_next σ y (s, p) z hz
          rwa [hσy, hσp] at h

/-- When `(T.atoms x₀).card ≤ K` and every successor of every state has at most $K$ supporting
pairs, every state `y ∈ Reach T.rsucc x₀` satisfies `T.atoms y ⊆ B₀ ×ˢ B₀` and
`(T.atoms y).card ≤ K` for
`B₀ := (T.atoms x₀).image Prod.fst ∪ (T.atoms x₀).image Prod.snd ∪ Finset.range (K + 1)`. -/
theorem atoms_subset_of_mem_rreach {K : ℕ} {x₀ : X} (h₀ : (T.atoms x₀).card ≤ K)
    (hK : ∀ x l y, y ∈ T.next x l → (T.atoms y).card ≤ K) {y : X}
    (hy : y ∈ Reach T.rsucc x₀) :
    let B₀ := (T.atoms x₀).image Prod.fst ∪ (T.atoms x₀).image Prod.snd ∪ Finset.range (K + 1)
    T.atoms y ⊆ B₀ ×ˢ B₀ ∧ (T.atoms y).card ≤ K := by
  intro B₀
  induction hy with
  | refl =>
    refine ⟨fun p hp => Finset.mem_product.mpr ⟨?_, ?_⟩, h₀⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  | @tail y z _ hyz ih =>
    obtain ⟨s, p, hp, hz⟩ := T.mem_rsucc.mp hyz
    refine ⟨fun u hu => ?_, hK _ _ _ hz⟩
    rcases Finset.mem_insert.mp (T.atoms_next_subset y (s, p) z hz hu) with rfl | hu'
    · rcases Finset.mem_insert.mp hp with rfl | hp'
      · refine Finset.mem_product.mpr ⟨Finset.mem_union_right _ (Finset.mem_range.mpr ?_),
          Finset.mem_union_right _ (Finset.mem_range.mpr (Nat.zero_lt_succ K))⟩
        have hle := (freshNat_le_card ((T.atoms y).image Prod.fst)).trans
          (Finset.card_image_le.trans ih.2)
        omega
      · rcases Finset.mem_union.mp hp' with hpF | hpImg
        · exact ih.1 hpF
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpImg
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
          refine Finset.mem_product.mpr ⟨(Finset.mem_product.mp (ih.1 hq)).1,
            Finset.mem_union_right _ (Finset.mem_range.mpr ?_)⟩
          have hle := (freshNat_le_card (nestedFib (T.atoms y) q.1)).trans
            ((card_nestedFib_le _ _).trans ih.2)
          omega
    · exact ih.1 hu'

theorem rreach_finite {K : ℕ} {x₀ : X} (h₀ : (T.atoms x₀).card ≤ K)
    (hK : ∀ x l y, y ∈ T.next x l → (T.atoms y).card ≤ K)
    (hfinP : ∀ P : Finset (ℕ × ℕ), {x : X | T.atoms x ⊆ P}.Finite) :
    (Reach T.rsucc x₀).Finite := by
  let B₀ := (T.atoms x₀).image Prod.fst ∪ (T.atoms x₀).image Prod.snd ∪ Finset.range (K + 1)
  exact (hfinP (B₀ ×ˢ B₀)).subset fun _ hy => (T.atoms_subset_of_mem_rreach h₀ hK hy).1

theorem forall_mem_finClosure_iff {x₀ : X} (hfin : (Reach T.rsucc x₀).Finite) (P : X → Prop)
    (hP : ∀ (g : RelAut (nestedEqStructure ℕ ℕ)) (y : X), P (g • y) ↔ P y) :
    (∀ y ∈ finClosure T.rsucc x₀ hfin, P y) ↔ ∀ y, T.Reaches x₀ y → P y := by
  refine ⟨fun h y hy => ?_, fun h y hy => h y (T.reaches_of_mem_reach (mem_finClosure_iff.mp hy))⟩
  obtain ⟨g, hg⟩ := T.exists_smul_mem_rreach hy
  exact (hP g y).mp (h _ (mem_finClosure_iff.mpr hg))

theorem exists_mem_finClosure_iff {x₀ : X} (hfin : (Reach T.rsucc x₀).Finite) (P : X → Prop)
    (hP : ∀ (g : RelAut (nestedEqStructure ℕ ℕ)) (y : X), P (g • y) ↔ P y) :
    (∃ y ∈ finClosure T.rsucc x₀ hfin, P y) ↔ ∃ y, T.Reaches x₀ y ∧ P y := by
  constructor
  · rintro ⟨y, hy, hPy⟩
    exact ⟨y, T.reaches_of_mem_reach (mem_finClosure_iff.mp hy), hPy⟩
  · rintro ⟨y, hy, hPy⟩
    obtain ⟨g, hg⟩ := T.exists_smul_mem_rreach hy
    exact ⟨g • y, mem_finClosure_iff.mpr hg, (hP g y).mpr hPy⟩

end NestedNominalSystem

/-! ### Configuration nonemptiness and truncated powerset search on `ListDesc NestedEqSig` -/

section EffectiveAutomata

private theorem mem_cfg_atoms_iff {Q : Type*} {r : ℕ} {c : Config Q (ℕ × ℕ) r} {p : ℕ × ℕ} :
    p ∈ c.atoms ↔ ∃ i, c.regs i = some p := by
  simp [Config.atoms]

theorem cfg_atoms_smul {Q : Type*} {r : ℕ}
    (g : RelAut (nestedEqStructure ℕ ℕ)) (c : Config Q (ℕ × ℕ) r) :
    (g • c).atoms = c.atoms.image (g • ·) := by
  ext p
  simp only [mem_cfg_atoms_iff, Finset.mem_image]
  constructor
  · rintro ⟨i, hp⟩
    change (c.regs i).map (g • ·) = some p at hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact ⟨q, ⟨i, hq⟩, rfl⟩
  · rintro ⟨q, ⟨i, hq⟩, rfl⟩
    exact ⟨i, by change (c.regs i).map (g • ·) = some (g • q); rw [hq]; rfl⟩

theorem cfg_smul_congr {Q : Type*} {r : ℕ}
    (g₁ g₂ : RelAut (nestedEqStructure ℕ ℕ)) (c : Config Q (ℕ × ℕ) r)
    (h : ∀ p ∈ c.atoms, g₁ • p = g₂ • p) : g₁ • c = g₂ • c := by
  refine Config.ext rfl (funext fun i => ?_)
  change (c.regs i).map (g₁ • ·) = (c.regs i).map (g₂ • ·)
  cases hci : c.regs i with
  | none => rfl
  | some p => exact congrArg some (h p (mem_cfg_atoms_iff.mpr ⟨i, hci⟩))

private theorem cfg_atoms_update_subset {Q : Type*} {r : ℕ}
    (c : Config Q (ℕ × ℕ) r) (st : Option (Fin r)) (x : ℕ × ℕ) (q : Q) :
    (⟨q, Config.update c.regs st x⟩ : Config Q (ℕ × ℕ) r).atoms ⊆ insert x c.atoms := by
  intro a ha
  obtain ⟨i, hi⟩ := mem_cfg_atoms_iff.mp ha
  cases st with
  | none => exact Finset.mem_insert_of_mem (mem_cfg_atoms_iff.mpr ⟨i, hi⟩)
  | some j =>
    change Function.update c.regs j (some x) i = some a at hi
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self] at hi
      exact Finset.mem_insert.mpr (Or.inl (Option.some.inj hi).symm)
    · rw [Function.update_of_ne hij] at hi
      exact Finset.mem_insert_of_mem (mem_cfg_atoms_iff.mpr ⟨i, hi⟩)

private theorem finite_setOf_cfg_atoms_subset {Q : Type*} [Finite Q] {r : ℕ}
    (P : Finset (ℕ × ℕ)) : {c : Config Q (ℕ × ℕ) r | c.atoms ⊆ P}.Finite := by
  have hfin : ((Set.univ : Set Q) ×ˢ Set.univ.pi
      (fun _ : Fin r => (insert none (some '' (P : Set (ℕ × ℕ))) : Set (Option (ℕ × ℕ))))).Finite :=
    Set.finite_univ.prod (Set.Finite.pi fun _ => (P.finite_toSet.image _).insert none)
  refine (hfin.image fun x : Q × (Fin r → Option (ℕ × ℕ)) =>
      (⟨x.1, x.2⟩ : Config Q (ℕ × ℕ) r)).subset ?_
  intro c hc
  refine ⟨(c.state, c.regs), ⟨Set.mem_univ _, fun i _ => ?_⟩, rfl⟩
  change c.regs i ∈ insert none (some '' (P : Set (ℕ × ℕ)))
  cases hci : c.regs i with
  | none => exact Set.mem_insert _ _
  | some p =>
    exact Set.mem_insert_of_mem _
      ⟨p, Finset.mem_coe.mpr (hc (mem_cfg_atoms_iff.mpr ⟨i, hci⟩)), rfl⟩

section DescOps

variable {S Q : Type*} {r : ℕ} [DecidableEq S] [DecidableEq Q]

/-- Computable successor configurations of `D : ListDesc NestedEqSig S Q r` over
`nestedEqStructure ℕ ℕ`. -/
def nextCfg (D : ListDesc NestedEqSig S Q r) (c : Config Q (ℕ × ℕ) r)
    (l : S × (ℕ × ℕ)) : Finset (Config Q (ℕ × ℕ) r) :=
  ((D.rules.filter fun t => decide (t.src = c.state ∧ t.label = l.1 ∧
      QFFormula.evalPartial (nestedEqStructure ℕ ℕ) c.regs l.2 t.guard)).map
    fun t => (⟨t.dst, Config.update c.regs t.store l.2⟩ : Config Q (ℕ × ℕ) r)).toFinset

theorem mem_nextCfg {D : ListDesc NestedEqSig S Q r} {c c' : Config Q (ℕ × ℕ) r}
    {l : S × (ℕ × ℕ)} :
    c' ∈ nextCfg D c l ↔ (D.toRA (nestedEqStructure ℕ ℕ)).Step c l c' := by
  simp only [nextCfg, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ⟨ht, hs, hl, hg⟩, rfl⟩
    exact ⟨t, ht, hs, hl, rfl, hg, rfl⟩
  · rintro ⟨t, ht, hs, hl, hd, hg, hr⟩
    exact ⟨t, ⟨ht, hs, hl, hg⟩, Config.ext hd hr.symm⟩

theorem mem_nextCfg_smul_iff (D : ListDesc NestedEqSig S Q r)
    (g : RelAut (nestedEqStructure ℕ ℕ)) (c c' : Config Q (ℕ × ℕ) r) (l : S × (ℕ × ℕ)) :
    g • c' ∈ nextCfg D (g • c) (l.1, g • l.2) ↔ c' ∈ nextCfg D c l := by
  rw [mem_nextCfg, mem_nextCfg]
  exact (D.toRA (nestedEqStructure ℕ ℕ)).step_aut g

theorem atoms_subset_of_mem_nextCfg (D : ListDesc NestedEqSig S Q r)
    (c : Config Q (ℕ × ℕ) r) (l : S × (ℕ × ℕ)) (c' : Config Q (ℕ × ℕ) r)
    (h : c' ∈ nextCfg D c l) : c'.atoms ⊆ insert l.2 c.atoms := by
  obtain ⟨t, -, -, -, hdst, -, hregs⟩ := mem_nextCfg.mp h
  rw [show c' = ⟨t.dst, Config.update c.regs t.store l.2⟩ from Config.ext hdst.symm hregs]
  exact cfg_atoms_update_subset c t.store l.2 t.dst

/-- Configurations of `D` as a `NestedNominalSystem`. -/
def configNestedSystem (D : ListDesc NestedEqSig S Q r) :
    NestedNominalSystem S (Config Q (ℕ × ℕ) r) where
  atoms := Config.atoms
  next := nextCfg D
  atoms_smul := cfg_atoms_smul
  smul_congr := cfg_smul_congr
  smul_mem_next g c l c' h := (mem_nextCfg_smul_iff D g c c' l).mpr h
  atoms_next_subset := atoms_subset_of_mem_nextCfg D

theorem configNestedSystem_reaches_iff (D : ListDesc NestedEqSig S Q r)
    {c c' : Config Q (ℕ × ℕ) r} :
    (configNestedSystem D).Reaches c c' ↔
      ∃ w, (D.toRA (nestedEqStructure ℕ ℕ)).Run c w c' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], .nil _⟩
    | tail _ hstep ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨l, hl⟩ := hstep
      exact ⟨w ++ [l], hw.append (.cons (mem_nextCfg.mp hl) (.nil _))⟩
  · rintro ⟨w, hw⟩
    induction hw with
    | nil => exact Relation.ReflTransGen.refl
    | cons hs _ ih => exact Relation.ReflTransGen.head ⟨_, mem_nextCfg.mpr hs⟩ ih

theorem configNestedSystem_rreach_finite [Fintype S] [Finite Q]
    (D : ListDesc NestedEqSig S Q r)
    (c : Config Q (ℕ × ℕ) r) : (Reach (configNestedSystem D).rsucc c).Finite :=
  (configNestedSystem D).rreach_finite (K := r) c.card_atoms_le
    (fun _ _ y _ => y.card_atoms_le) finite_setOf_cfg_atoms_subset

variable [Fintype S] [Fintype Q]

/-- For finite enumerated label and state types with decidable equality, test whether some word is
accepted from the given configuration over nested natural-number pairs. -/
def nonemptyB (D : ListDesc NestedEqSig S Q r) (c : Config Q (ℕ × ℕ) r) : Bool :=
  decide (∃ y ∈ finClosure (configNestedSystem D).rsucc c (configNestedSystem_rreach_finite D c),
    y.state ∈ D.accept)

theorem nonemptyB_iff (D : ListDesc NestedEqSig S Q r) (c : Config Q (ℕ × ℕ) r) :
    nonemptyB D c = true ↔
      ((D.toRA (nestedEqStructure ℕ ℕ)).configLang c :
        Set (List (S × (ℕ × ℕ)))).Nonempty := by
  rw [nonemptyB, decide_eq_true_eq,
    (configNestedSystem D).exists_mem_finClosure_iff _ (fun y => y.state ∈ D.accept)
      (fun _ _ => Iff.rfl)]
  constructor
  · rintro ⟨y, hy, hacc⟩
    obtain ⟨w, hw⟩ := (configNestedSystem_reaches_iff D).mp hy
    exact ⟨w, y, hw, hacc⟩
  · rintro ⟨w, y, hw, hacc⟩
    exact ⟨y, (configNestedSystem_reaches_iff D).mpr ⟨w, hw⟩, hacc⟩

theorem nonemptyB_smul (D : ListDesc NestedEqSig S Q r)
    (g : RelAut (nestedEqStructure ℕ ℕ)) (c : Config Q (ℕ × ℕ) r) :
    nonemptyB D (g • c) = nonemptyB D c := by
  apply Bool.eq_iff_iff.mpr
  rw [nonemptyB_iff, nonemptyB_iff, (D.toRA (nestedEqStructure ℕ ℕ)).configLang_smul]
  exact Set.image_nonempty

/-! ### Truncated powerset automaton and decision procedures over `(ℕ × ℕ, =₁, =)` -/

/-- State of the truncated powerset automaton over `(ℕ × ℕ, =₁, =)`: `some X` for a set of
nonempty reachable configurations within bound, or `none` on overflow. -/
abbrev NestedTruncCfg (Q : Type*) (r : ℕ) : Type _ :=
  Option (Finset (Config Q (ℕ × ℕ) r))

omit [DecidableEq S] [Fintype S] [DecidableEq Q] [Fintype Q] in
/-- Atom pairs occurring in a truncated powerset state (`∅` for overflow `none`). -/
def nestedTruncAtoms (x : NestedTruncCfg Q r) : Finset (ℕ × ℕ) :=
  match x with
  | none => ∅
  | some X => X.biUnion Config.atoms

/-- Successors along `l` of configurations in `X` that have nonempty configuration language. -/
def nextNonempty (D : ListDesc NestedEqSig S Q r) (X : Finset (Config Q (ℕ × ℕ) r))
    (l : S × (ℕ × ℕ)) : Finset (Config Q (ℕ × ℕ) r) :=
  (X.biUnion fun c => nextCfg D c l).filter fun c => nonemptyB D c = true

/-- Initial configurations of `D` that have nonempty configuration language. -/
def startNonempty (D : ListDesc NestedEqSig S Q r) : Finset (Config Q (ℕ × ℕ) r) :=
  (D.init.image Config.init).filter fun c => nonemptyB D c = true

/-- `some (startNonempty D)` if `(startNonempty D).card ≤ M`, else overflow `none`. -/
def truncStart (D : ListDesc NestedEqSig S Q r) (M : ℕ) : NestedTruncCfg Q r :=
  if (startNonempty D).card ≤ M then some (startNonempty D) else none

/-- One step of the `M`-truncated powerset automaton; overflow `none` is absorbing. -/
def truncStep (D : ListDesc NestedEqSig S Q r) (M : ℕ) :
    NestedTruncCfg Q r → S × (ℕ × ℕ) → NestedTruncCfg Q r
  | none, _ => none
  | some X, l => if (nextNonempty D X l).card ≤ M then some (nextNonempty D X l) else none

/-- Truncated powerset state reached along input word `w`. -/
def truncEval (D : ListDesc NestedEqSig S Q r) (M : ℕ)
    (w : List (S × (ℕ × ℕ))) : NestedTruncCfg Q r :=
  w.foldl (truncStep D M) (truncStart D M)

/-- Non-overflow truncated state containing at least one configuration in an accepting state. -/
def Good (D : ListDesc NestedEqSig S Q r) : NestedTruncCfg Q r → Prop
  | none => False
  | some X => ∃ c ∈ X, c.state ∈ D.accept

instance instDecidableGood (D : ListDesc NestedEqSig S Q r) : DecidablePred (Good D)
  | none => isFalse id
  | some X => inferInstanceAs (Decidable (∃ c ∈ X, c.state ∈ D.accept))

private theorem nextNonempty_smul (D : ListDesc NestedEqSig S Q r)
    (g : RelAut (nestedEqStructure ℕ ℕ)) (X : Finset (Config Q (ℕ × ℕ) r)) (l : S × (ℕ × ℕ)) :
    nextNonempty D (g • X) (l.1, g • l.2) = g • nextNonempty D X l := by
  ext c'
  rw [← Finset.inv_smul_mem_iff]
  simp only [nextNonempty, Finset.mem_filter, Finset.mem_biUnion, nonemptyB_smul]
  refine and_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨c, hc, hc'⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_smul_finset.mp hc
    refine ⟨d, hd, (mem_nextCfg_smul_iff D g d (g⁻¹ • c') l).mp ?_⟩
    rwa [smul_inv_smul]
  · rintro ⟨d, hd, hd'⟩
    refine ⟨g • d, Finset.smul_mem_smul_finset hd, ?_⟩
    have h := (mem_nextCfg_smul_iff D g d (g⁻¹ • c') l).mpr hd'
    rwa [smul_inv_smul] at h

private theorem truncStep_smul (D : ListDesc NestedEqSig S Q r) (M : ℕ)
    (g : RelAut (nestedEqStructure ℕ ℕ)) (x : NestedTruncCfg Q r) (l : S × (ℕ × ℕ)) :
    truncStep D M (g • x) (l.1, g • l.2) = g • truncStep D M x l := by
  cases x with
  | none => rfl
  | some X =>
    change (if (nextNonempty D (g • X) (l.1, g • l.2)).card ≤ M then
      some (nextNonempty D (g • X) (l.1, g • l.2)) else none) =
      g • (if (nextNonempty D X l).card ≤ M then some (nextNonempty D X l) else none)
    rw [nextNonempty_smul, Finset.card_smul_finset]
    split_ifs <;> rfl

omit [DecidableEq S] [Fintype S] [Fintype Q] in
theorem nestedTruncAtoms_smul (g : RelAut (nestedEqStructure ℕ ℕ))
    (x : NestedTruncCfg Q r) :
    nestedTruncAtoms (g • x) = (nestedTruncAtoms x).image (g • ·) := by
  cases x with
  | none => rfl
  | some X =>
    change (g • X).biUnion Config.atoms = (X.biUnion Config.atoms).image (g • ·)
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_smul_finset]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, hp⟩
      rw [cfg_atoms_smul, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact ⟨q, ⟨c, hc, hq⟩, rfl⟩
    · rintro ⟨q, ⟨c, hc, hq⟩, rfl⟩
      exact ⟨g • c, ⟨c, hc, rfl⟩, by rw [cfg_atoms_smul]; exact Finset.mem_image_of_mem _ hq⟩

omit [DecidableEq S] [Fintype S] [Fintype Q] in
theorem nestedTruncSmul_congr (g₁ g₂ : RelAut (nestedEqStructure ℕ ℕ))
    (x : NestedTruncCfg Q r) (h : ∀ p ∈ nestedTruncAtoms x, g₁ • p = g₂ • p) :
    g₁ • x = g₂ • x := by
  cases x with
  | none => rfl
  | some X =>
    change some (g₁ • X) = some (g₂ • X)
    rw [Finset.smul_finset_def, Finset.smul_finset_def]
    refine congrArg some (Finset.image_congr fun c hc => cfg_smul_congr g₁ g₂ c fun p hp => ?_)
    exact h p (Finset.mem_biUnion.mpr ⟨c, hc, hp⟩)

private theorem nestedTruncAtoms_truncStep_subset (D : ListDesc NestedEqSig S Q r) (M : ℕ)
    (x : NestedTruncCfg Q r) (l : S × (ℕ × ℕ)) :
    nestedTruncAtoms (truncStep D M x l) ⊆ insert l.2 (nestedTruncAtoms x) := by
  cases x with
  | none => exact Finset.empty_subset _
  | some X =>
    change nestedTruncAtoms (if (nextNonempty D X l).card ≤ M then some (nextNonempty D X l)
      else none) ⊆ _
    split_ifs
    · intro p hp
      obtain ⟨c', hc', hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hc'b, -⟩ := Finset.mem_filter.mp hc'
      obtain ⟨c, hc, hstep⟩ := Finset.mem_biUnion.mp hc'b
      rcases Finset.mem_insert.mp (atoms_subset_of_mem_nextCfg D c l c' hstep hp') with rfl | hpc
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hpc⟩)
    · exact Finset.empty_subset _

/-- Truncated powerset automaton as a `NestedNominalSystem`. -/
def truncNestedSystem (D : ListDesc NestedEqSig S Q r) (M : ℕ) :
    NestedNominalSystem S (NestedTruncCfg Q r) where
  atoms := nestedTruncAtoms
  next x l := {truncStep D M x l}
  atoms_smul := nestedTruncAtoms_smul
  smul_congr := nestedTruncSmul_congr
  smul_mem_next g x l y hy := by
    rw [Finset.mem_singleton] at hy ⊢
    rw [hy, truncStep_smul]
  atoms_next_subset x l y hy := by
    rw [Finset.mem_singleton] at hy
    rw [hy]
    exact nestedTruncAtoms_truncStep_subset D M x l

omit [DecidableEq S] [Fintype S] [DecidableEq Q] [Fintype Q] in
private theorem card_nestedTruncAtoms_le {X : Finset (Config Q (ℕ × ℕ) r)} {M : ℕ}
    (hX : X.card ≤ M) : (nestedTruncAtoms (some X)).card ≤ M * r := by
  have hsum : (∑ _c ∈ X, r) = X.card * r := by rw [Finset.sum_const, smul_eq_mul]
  calc (X.biUnion Config.atoms).card ≤ ∑ c ∈ X, c.atoms.card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ X, r := Finset.sum_le_sum fun c _ => c.card_atoms_le
    _ = X.card * r := hsum
    _ ≤ M * r := Nat.mul_le_mul_right r hX

omit [DecidableEq S] [Fintype S] [DecidableEq Q] [Fintype Q] in
private theorem finite_setOf_nestedTruncAtoms_subset [Finite Q] (P : Finset (ℕ × ℕ)) :
    {x : NestedTruncCfg Q r | nestedTruncAtoms x ⊆ P}.Finite := by
  classical
  have hcfg := finite_setOf_cfg_atoms_subset (Q := Q) (r := r) P
  have hpow : {X : Finset (Config Q (ℕ × ℕ) r) |
      (↑X : Set (Config Q (ℕ × ℕ) r)) ⊆ {c | c.atoms ⊆ P}}.Finite := by
    refine (hcfg.toFinset.powerset.finite_toSet).subset fun X hX => ?_
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun c hc => hcfg.mem_toFinset.mpr (hX hc))
  refine (Set.Finite.union (Set.finite_singleton none) (hpow.image some)).subset fun x hx => ?_
  cases x with
  | none => exact Or.inl rfl
  | some X =>
    exact Or.inr ⟨X, fun c hc p hp => hx (Finset.mem_biUnion.mpr ⟨c, hc, hp⟩), rfl⟩

theorem truncNestedSystem_rreach_finite_of_finite {S Q : Type*} {r : ℕ}
    [DecidableEq S] [Fintype S] [DecidableEq Q] [Fintype Q]
    (D : ListDesc NestedEqSig S Q r) (M : ℕ) :
    (Reach (truncNestedSystem D M).rsucc (truncStart D M)).Finite := by
  refine (truncNestedSystem D M).rreach_finite (K := M * r) ?_ ?_
    finite_setOf_nestedTruncAtoms_subset
  · dsimp only [truncNestedSystem, truncStart]
    split_ifs with h
    · exact card_nestedTruncAtoms_le h
    · simp [nestedTruncAtoms]
  · intro x l y hy
    have hy' : y = truncStep D M x l := Finset.mem_singleton.mp hy
    subst hy'
    dsimp only [truncNestedSystem]
    cases x with
    | none => simp [truncStep, nestedTruncAtoms]
    | some X =>
      dsimp only [truncStep]
      split_ifs with h
      · exact card_nestedTruncAtoms_le h
      · simp [nestedTruncAtoms]

/-- Computable bounded universality check with truncation bound `M` over `(ℕ × ℕ, =₁, =)`. -/
def decideUniversalWith (D : ListDesc NestedEqSig S Q r) (M : ℕ) : Bool :=
  decide (∀ y ∈ finClosure (truncNestedSystem D M).rsucc (truncStart D M)
    (truncNestedSystem_rreach_finite_of_finite D M), Good D y)

/-- Universality decision procedure for unambiguous `r`-register automata over `(ℕ × ℕ, =₁, =)`
instantiating `decideUniversalWith` at `nestedUniversalBoundNum (Fintype.card Q) r` (computable in
Lean, though the worst-case bound `nestedUniversalBoundNum` is astronomical; concrete evaluations
use `decideUniversalWith` at smaller `M`). -/
def decideUniversal (D : ListDesc NestedEqSig S Q r) : Bool :=
  decideUniversalWith D (nestedUniversalBoundNum (Fintype.card Q) r)

private theorem truncNestedSystem_reaches_iff (D : ListDesc NestedEqSig S Q r) (M : ℕ)
    (y : NestedTruncCfg Q r) :
    (truncNestedSystem D M).Reaches (truncStart D M) y ↔ ∃ w, truncEval D M w = y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hstep ih =>
      obtain ⟨w, rfl⟩ := ih
      obtain ⟨l, hl⟩ := hstep
      refine ⟨w ++ [l], ?_⟩
      rw [truncEval, List.foldl_append]
      exact (Finset.mem_singleton.mp hl).symm
  · rintro ⟨w, rfl⟩
    induction w using List.reverseRecOn with
    | nil => exact Relation.ReflTransGen.refl
    | append_singleton w l ih =>
      have happ : truncEval D M (w ++ [l]) = truncStep D M (truncEval D M w) l := by
        simp [truncEval]
      rw [happ]
      exact Relation.ReflTransGen.tail ih ⟨l, Finset.mem_singleton_self _⟩

omit [DecidableEq S] [Fintype S] [Fintype Q] in
private theorem good_smul_iff (D : ListDesc NestedEqSig S Q r)
    (g : RelAut (nestedEqStructure ℕ ℕ)) (y : NestedTruncCfg Q r) :
    Good D (g • y) ↔ Good D y := by
  cases y with
  | none => exact Iff.rfl
  | some X =>
    change (∃ c ∈ g • X, c.state ∈ D.accept) ↔ ∃ c ∈ X, c.state ∈ D.accept
    constructor
    · rintro ⟨_, hc, hacc⟩
      obtain ⟨d, hd, rfl⟩ := Finset.mem_smul_finset.mp hc
      exact ⟨d, hd, hacc⟩
    · rintro ⟨d, hd, hacc⟩
      exact ⟨g • d, Finset.smul_mem_smul_finset hd, hacc⟩

theorem decideUniversalWith_eq_true_iff (D : ListDesc NestedEqSig S Q r) (M : ℕ) :
    decideUniversalWith D M = true ↔ ∀ w, Good D (truncEval D M w) := by
  rw [decideUniversalWith, decide_eq_true_eq,
    (truncNestedSystem D M).forall_mem_finClosure_iff _ (Good D) (good_smul_iff D)]
  exact ⟨fun h w => h _ ((truncNestedSystem_reaches_iff D M _).mpr ⟨w, rfl⟩),
    fun h _ hy => by obtain ⟨w, rfl⟩ := (truncNestedSystem_reaches_iff D M _).mp hy; exact h w⟩

/-- Reachable configuration of `D` whose configuration language is nonempty. -/
def NonemptyReachableNested (D : ListDesc NestedEqSig S Q r)
    (w : List (S × (ℕ × ℕ))) (c : Config Q (ℕ × ℕ) r) : Prop :=
  c ∈ (D.toRA (nestedEqStructure ℕ ℕ)).reachable w ∧
    ((D.toRA (nestedEqStructure ℕ ℕ)).configLang c : Set (List (S × (ℕ × ℕ)))).Nonempty

private theorem mem_startNonempty_iff (D : ListDesc NestedEqSig S Q r)
    (c : Config Q (ℕ × ℕ) r) : c ∈ startNonempty D ↔ NonemptyReachableNested D [] c := by
  simp only [startNonempty, Finset.mem_filter, Finset.mem_image, nonemptyB_iff,
    NonemptyReachableNested]
  refine and_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, .nil _⟩
  · rintro ⟨q, hq, hrun⟩
    cases hrun
    exact ⟨q, hq, rfl⟩

private theorem mem_nextNonempty_iff_of (D : ListDesc NestedEqSig S Q r)
    {X : Finset (Config Q (ℕ × ℕ) r)} {w : List (S × (ℕ × ℕ))}
    (hX : ∀ c, c ∈ X ↔ NonemptyReachableNested D w c)
    (l : S × (ℕ × ℕ)) (c' : Config Q (ℕ × ℕ) r) :
    c' ∈ nextNonempty D X l ↔ NonemptyReachableNested D (w ++ [l]) c' := by
  simp only [nextNonempty, Finset.mem_filter, Finset.mem_biUnion, mem_nextCfg, nonemptyB_iff,
    NonemptyReachableNested]
  constructor
  · rintro ⟨⟨c, hc, hstep⟩, hne⟩
    obtain ⟨⟨q₀, hq₀, hrun⟩, -⟩ := (hX c).mp hc
    exact ⟨⟨q₀, hq₀, hrun.append (.cons hstep (.nil _))⟩, hne⟩
  · rintro ⟨⟨q₀, hq₀, hrun⟩, u, c'', hu, hacc⟩
    obtain ⟨c, hrun₁, hrun₂⟩ := (RegisterAutomaton.run_append_iff).mp hrun
    cases hrun₂ with
    | cons hstep hnil =>
      cases hnil
      refine ⟨⟨c, (hX c).mpr ⟨⟨q₀, hq₀, hrun₁⟩, l :: u, c'', .cons hstep hu, hacc⟩, hstep⟩,
        u, c'', hu, hacc⟩

theorem mem_of_truncEval_eq_some (D : ListDesc NestedEqSig S Q r) (M : ℕ)
    {w : List (S × (ℕ × ℕ))} {X : Finset (Config Q (ℕ × ℕ) r)}
    (h : truncEval D M w = some X) (c : Config Q (ℕ × ℕ) r) :
    c ∈ X ↔ NonemptyReachableNested D w c := by
  induction w using List.reverseRecOn generalizing X c with
  | nil =>
    change (if (startNonempty D).card ≤ M then some (startNonempty D) else none) = some X at h
    split_ifs at h
    rw [← Option.some.inj h, mem_startNonempty_iff]
  | append_singleton w l ih =>
    have happ : truncEval D M (w ++ [l]) = truncStep D M (truncEval D M w) l := by simp [truncEval]
    rw [happ] at h
    cases hw : truncEval D M w with
    | none => rw [hw] at h; cases h
    | some Z =>
      rw [hw] at h
      change (if (nextNonempty D Z l).card ≤ M then some (nextNonempty D Z l) else none) =
        some X at h
      split_ifs at h
      rw [← Option.some.inj h]
      exact mem_nextNonempty_iff_of D (ih hw) l c

/-- **Soundness of `decideUniversalWith` over `(ℕ × ℕ, =₁, =)`:** for finite label and state types
`S` and `Q` with decidable equality, every truncation bound `M`, and every `r`-register automaton
description `D` (unambiguous or not), `decideUniversalWith D M = true` implies universality. -/
theorem language_eq_univ_of_decideUniversalWith (D : ListDesc NestedEqSig S Q r) (M : ℕ)
    (h : decideUniversalWith D M = true) :
    (D.toRA (nestedEqStructure ℕ ℕ)).language = Set.univ := by
  refine Set.eq_univ_of_forall fun w => ?_
  have hgood := (decideUniversalWith_eq_true_iff D M).mp h w
  cases hw : truncEval D M w with
  | none => rw [hw] at hgood; exact hgood.elim
  | some X =>
    rw [hw] at hgood
    obtain ⟨c, hc, hacc⟩ := hgood
    exact ⟨c, ((mem_of_truncEval_eq_some D M hw c).mp hc).1, hacc⟩

/-- **Completeness of `decideUniversalWith` over `(ℕ × ℕ, =₁, =)`:** for finite label and state
types `S` and `Q` with decidable equality and a universal unambiguous `r`-register automaton
description `D`, `decideUniversalWith D M = true` holds whenever
`nestedUniversalBoundNum (Fintype.card Q) r ≤ M`. -/
theorem decideUniversalWith_of_language_eq_univ (D : ListDesc NestedEqSig S Q r)
    (hURA : (D.toRA (nestedEqStructure ℕ ℕ)).IsUnambiguous)
    {M : ℕ} (hM : nestedUniversalBoundNum (Fintype.card Q) r ≤ M)
    (hUniv : (D.toRA (nestedEqStructure ℕ ℕ)).language = Set.univ) :
    decideUniversalWith D M = true := by
  have hcard : ∀ (v : List (S × (ℕ × ℕ))) (Y : Finset (Config Q (ℕ × ℕ) r)),
      (∀ c, c ∈ Y ↔ NonemptyReachableNested D v c) → Y.card ≤ M := by
    intro v Y hY
    have hb := card_le_of_nonemptyReachable_nestedEq (D.toRA (nestedEqStructure ℕ ℕ))
      hURA hUniv v Y hY
    unfold nestedUniversalBound at hb
    rw [Nat.card_eq_fintype_card] at hb
    exact hb.trans hM
  have hexists : ∀ w : List (S × (ℕ × ℕ)), ∃ X, truncEval D M w = some X := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨startNonempty D, ?_⟩
      change (if (startNonempty D).card ≤ M then some (startNonempty D) else none) =
        some (startNonempty D)
      exact ite_eq_left_iff.mpr fun h => absurd (hcard [] _ (mem_startNonempty_iff D)) h
    | append_singleton w l ih =>
      obtain ⟨X, hX⟩ := ih
      refine ⟨nextNonempty D X l, ?_⟩
      have happ : truncEval D M (w ++ [l]) = truncStep D M (truncEval D M w) l := by
        simp [truncEval]
      rw [happ, hX]
      change (if (nextNonempty D X l).card ≤ M then some (nextNonempty D X l) else none) =
        some (nextNonempty D X l)
      exact ite_eq_left_iff.mpr fun h =>
        absurd (hcard (w ++ [l]) _
          (mem_nextNonempty_iff_of D (mem_of_truncEval_eq_some D M hX) l)) h
  refine (decideUniversalWith_eq_true_iff D M).mpr fun w => ?_
  obtain ⟨X, hX⟩ := hexists w
  rw [hX]
  have hw : w ∈ (D.toRA (nestedEqStructure ℕ ℕ)).language := hUniv ▸ Set.mem_univ w
  obtain ⟨c, hc, hacc⟩ := hw
  exact ⟨c, (mem_of_truncEval_eq_some D M hX c).mpr ⟨hc, [], c, .nil c, hacc⟩, hacc⟩

/-- **Multi-register universality test over `(ℕ × ℕ, =₁, =)`:** for finite label and state
types `S` and `Q` with decidable equality and an unambiguous `r`-register automaton description `D`,
`decideUniversal D = true` if and only if `D` accepts every word. -/
theorem decideUniversal_iff (D : ListDesc NestedEqSig S Q r)
    (hURA : (D.toRA (nestedEqStructure ℕ ℕ)).IsUnambiguous) :
    decideUniversal D = true ↔ (D.toRA (nestedEqStructure ℕ ℕ)).language = Set.univ :=
  ⟨language_eq_univ_of_decideUniversalWith D _,
    decideUniversalWith_of_language_eq_univ D hURA le_rfl⟩

/-- `Decidable` witness (`def`, parameterized by `hURA`) for multi-register URA universality over
`(ℕ × ℕ, =₁, =)` with finite `S` and `Q` and decidable equality. -/
def decidableUniversal (D : ListDesc NestedEqSig S Q r)
    (hURA : (D.toRA (nestedEqStructure ℕ ℕ)).IsUnambiguous) :
    Decidable ((D.toRA (nestedEqStructure ℕ ℕ)).language = Set.univ) :=
  decidable_of_iff _ (decideUniversal_iff D hURA)

end DescOps

/-! ### Multi-register containment and equivalence deciders over `(ℕ × ℕ, =₁, =)` -/

section ContainmentAndEquivalence

-- `InclusionReduction.reduce` requires `Type` (universe `0`), matching `InclusionReduction`.
variable {S QA QB : Type} [Fintype S] [DecidableEq S] [Fintype QA] [DecidableEq QA]
  [Fintype QB] [DecidableEq QB] {rA rB : ℕ}

omit [Fintype S] [Fintype QA] in
/-- Boolean test for language containment over nested natural-number pairs. For list descriptions
with decidable equality on labels and both state types, and an enumerated finite right state type,
it decides containment when the right automaton is unambiguous. -/
def decideContainment (A : ListDesc NestedEqSig S QA rA)
    (B : ListDesc NestedEqSig S QB rB) : Bool :=
  decideUniversal (InclusionReduction.reduce A B)

omit [Fintype S] in
/-- Boolean test for language equality over nested natural-number pairs. For list descriptions with
decidable equality on labels and both state types, and two enumerated finite state types, it
decides equality when both automata are unambiguous. -/
def decideEquivalence (A : ListDesc NestedEqSig S QA rA)
    (B : ListDesc NestedEqSig S QB rB) : Bool :=
  decideContainment A B && decideContainment B A

omit [Fintype S] [Fintype QA] in
/-- **Multi-register containment test over `(ℕ × ℕ, =₁, =)`:** for `S QA QB : Type` with
decidable equality, finite `QB`, an `rA`-register automaton `A`, and an unambiguous `rB`-register
automaton `B` over `(ℕ × ℕ, =₁, =)`: `decideContainment A B = true ↔ L(A) ≤ L(B)`. -/
theorem decideContainment_iff (A : ListDesc NestedEqSig S QA rA)
    (B : ListDesc NestedEqSig S QB rB)
    (hB : (B.toRA (nestedEqStructure ℕ ℕ)).IsUnambiguous) :
    decideContainment A B = true ↔
      (A.toRA (nestedEqStructure ℕ ℕ)).language ≤
        (B.toRA (nestedEqStructure ℕ ℕ)).language :=
  (decideUniversal_iff _ (InclusionReduction.reduce_isUnambiguous hB)).trans
    InclusionReduction.reduce_universal_iff

omit [Fintype S] in
/-- **Multi-register equivalence test over `(ℕ × ℕ, =₁, =)`:** for `S QA QB : Type` with
decidable equality, finite `QA` and `QB`, and unambiguous multi-register automata `A` and `B` over
`(ℕ × ℕ, =₁, =)`: `decideEquivalence A B = true ↔ L(A) = L(B)`. -/
theorem decideEquivalence_iff (A : ListDesc NestedEqSig S QA rA)
    (B : ListDesc NestedEqSig S QB rB)
    (hA : (A.toRA (nestedEqStructure ℕ ℕ)).IsUnambiguous)
    (hB : (B.toRA (nestedEqStructure ℕ ℕ)).IsUnambiguous) :
    decideEquivalence A B = true ↔
      (A.toRA (nestedEqStructure ℕ ℕ)).language =
        (B.toRA (nestedEqStructure ℕ ℕ)).language := by
  rw [decideEquivalence, Bool.and_eq_true, decideContainment_iff A B hB,
    decideContainment_iff B A hA, le_antisymm_iff]

omit [Fintype S] [Fintype QA] in
/-- `Decidable` witness (`def`, parameterized by `hB`) for multi-register `NRA ⊆ URA` language
containment over `(ℕ × ℕ, =₁, =)` (`S QA QB : Type` with decidable equality and finite `QB`). -/
def decidableLanguageLe (A : ListDesc NestedEqSig S QA rA)
    (B : ListDesc NestedEqSig S QB rB)
    (hB : (B.toRA (nestedEqStructure ℕ ℕ)).IsUnambiguous) :
    Decidable ((A.toRA (nestedEqStructure ℕ ℕ)).language ≤
      (B.toRA (nestedEqStructure ℕ ℕ)).language) :=
  decidable_of_iff _ (decideContainment_iff A B hB)

omit [Fintype S] in
/-- `Decidable` witness (`def`, parameterized by `hA` and `hB`) for multi-register URA language
equivalence over `(ℕ × ℕ, =₁, =)` (`S QA QB : Type` with decidable equality and finite `QA`, `QB`).
-/
def decidableLanguageEq (A : ListDesc NestedEqSig S QA rA)
    (B : ListDesc NestedEqSig S QB rB)
    (hA : (A.toRA (nestedEqStructure ℕ ℕ)).IsUnambiguous)
    (hB : (B.toRA (nestedEqStructure ℕ ℕ)).IsUnambiguous) :
    Decidable ((A.toRA (nestedEqStructure ℕ ℕ)).language =
      (B.toRA (nestedEqStructure ℕ ℕ)).language) :=
  decidable_of_iff _ (decideEquivalence_iff A B hA hB)

end ContainmentAndEquivalence

end EffectiveAutomata

end Cslib.Automata.Register.NestedEqualityDecision
