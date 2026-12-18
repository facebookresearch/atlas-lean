/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.HomogeneousSynthesis
public import CSLibExt.Foundations.Nominal.DclSupport
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Finite-depth hierarchical equality atoms: homogeneity and exact subsupports

This module prepares a restricted case (finite-depth hierarchical equality atoms) of the
deterministic-collapse question `NRA ∩ co-NRA = DRA` for multi-register automata without guessing,
related to Klin, Lasota and Toruńczyk (FoSSaCS 2021). Beyond
depth-2 nested equality atoms `(ℕ², =₁, =)` (`NestedEqualityDeterminization`), finite-depth
equivalence hierarchies `(Atom^(d+1), =₁, …, =_d, =)` (`hierEqStructure Atom d`) provide an
infinite-depth family of oligomorphic `ω`-stable structures whose automorphism groups are iterated
permutational wreath products `Perm Atom ≀ ⋯ ≀ Perm Atom`.

This module defines `hierEqStructure Atom d` for every finite depth `d : ℕ`, establishes the
wreath-product decomposition of `RelAut (hierEqStructure Atom (d + 1))`, and proves by induction on
`d` that `hierEqStructure Atom d` is homogeneous over a finite relational vocabulary and satisfies
exact `HasSubsupports` (`|S'| ≤ |U|`).

## Main definitions

* `HierAtom Atom d`, `HierEqSig d`, `hierEqStructure Atom d`: the `(d + 1)`-level nested
  equivalence structure (`d = 0` has no relation symbols, so `hierAutZeroEquiv` identifies its
  automorphisms with `Equiv.Perm Atom`; `d = 1` has the single relation `eqAt 0`; in general
  `eqAt i` is agreement on the first `i + 1` coordinates).
* `ofHierWreath`, `hierFstPerm`, `hierSndPerm`: wreath-product constructors and projections for
  `RelAut (hierEqStructure Atom (d + 1))`.

## Main results

* `homogeneous_hierEqStructure`: `hierEqStructure Atom d` is homogeneous for every `d : ℕ`.
* `hasSubsupports_hierEqStructure`: for infinite `Atom`, `hierEqStructure Atom d` satisfies
  `HasSubsupports` for every `d : ℕ`.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021.
* M. Bojańczyk, *Slightly Infinite Sets*.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Finite-depth hierarchical equality structures -/

/-- Carrier of the `(d + 1)`-level hierarchical equality structure: `HierAtom Atom 0 = Atom` and
`HierAtom Atom (d + 1) = Atom × HierAtom Atom d`. -/
abbrev HierAtom (Atom : Type*) : ℕ → Type _
  | 0 => Atom
  | d + 1 => Atom × HierAtom Atom d

instance instNonemptyHierAtom (Atom : Type*) [Nonempty Atom] : ∀ d, Nonempty (HierAtom Atom d)
  | 0 => inferInstanceAs (Nonempty Atom)
  | d + 1 => @instNonemptyProd Atom (HierAtom Atom d) ‹_› (instNonemptyHierAtom Atom d)

instance instInfiniteHierAtom (Atom : Type*) [Infinite Atom] : ∀ d, Infinite (HierAtom Atom d)
  | 0 => inferInstanceAs (Infinite Atom)
  | d + 1 =>
    letI := instNonemptyHierAtom Atom d
    @Prod.infinite_of_left Atom (HierAtom Atom d) _ _

instance instDecidableEqHierAtom (Atom : Type*) [DecidableEq Atom] :
    ∀ d, DecidableEq (HierAtom Atom d)
  | 0 => inferInstanceAs (DecidableEq Atom)
  | d + 1 =>
    letI := instDecidableEqHierAtom Atom d
    inferInstanceAs (DecidableEq (Atom × HierAtom Atom d))

/-- Relational signature of depth `d`: `d` binary equivalence relations `eqAt i` (`i : Fin d`)
representing agreement on the first `i + 1` coordinates, and no relations of other arities. -/
inductive HierEqSig (d : ℕ) : ℕ → Type where
  /-- Agreement on the first `i + 1` levels. -/
  | eqAt (i : Fin d) : HierEqSig d 2
  deriving DecidableEq

instance instFiniteSigmaHierEqSig (d : ℕ) : Finite (Σ k, HierEqSig d k) :=
  Finite.of_equiv (Fin d)
    { toFun := fun i => ⟨2, .eqAt i⟩
      invFun := fun ⟨_, .eqAt i⟩ => i
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, .eqAt _⟩ => rfl }

/-- Prefix equivalence at level `i : Fin d` on `HierAtom Atom d`. -/
def hierEqRel {Atom : Type*} : ∀ {d : ℕ}, Fin d → HierAtom Atom d → HierAtom Atom d → Prop
  | 0, i, _, _ => i.elim0
  | d + 1, i, p, q =>
    Fin.cases (p.1 = q.1) (fun j => p.1 = q.1 ∧ hierEqRel (d := d) j p.2 q.2) i

/-- The `(d + 1)`-level hierarchical equality structure `(Atom^(d+1), =₁, …, =_d, =)`. -/
def hierEqStructure (Atom : Type*) (d : ℕ) : RelStructure (HierEqSig d) (HierAtom Atom d) where
  interp
    | .eqAt i, args => hierEqRel i (args 0) (args 1)

/-! ### Wreath-product decomposition of `RelAut (hierEqStructure Atom d)` -/

section WreathAut

variable {Atom : Type*}

/-- Isomorphism between `RelAut (hierEqStructure Atom 0)` and `Equiv.Perm Atom`. -/
def hierAutZeroEquiv (Atom : Type*) : RelAut (hierEqStructure Atom 0) ≃* Equiv.Perm Atom where
  toFun π := π.toEquiv
  invFun σ := ⟨σ, by rintro _ ⟨i⟩ _; exact i.elim0⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := rfl

/-- Construct an automorphism of `hierEqStructure Atom (d + 1)` from a top-level permutation
`σ : Equiv.Perm Atom` and fiber automorphisms `τ : Atom → RelAut (hierEqStructure Atom d)`. -/
def ofHierWreath {d : ℕ} (σ : Equiv.Perm Atom)
    (τ : Atom → RelAut (hierEqStructure Atom d)) :
    RelAut (hierEqStructure Atom (d + 1)) where
  toEquiv := Equiv.prodShear σ fun a => (τ a).toEquiv
  map_rel_iff' := by
    rintro _ ⟨i⟩ args
    change hierEqRel i (σ (args 0).1, τ (args 0).1 • (args 0).2)
      (σ (args 1).1, τ (args 1).1 • (args 1).2) ↔ hierEqRel i (args 0) (args 1)
    refine Fin.cases ?_ (fun j => ?_) i
    · exact σ.injective.eq_iff
    · dsimp only [hierEqRel, Fin.cases_succ]
      constructor
      · rintro ⟨hσ, hrel⟩
        have ha : (args 0).1 = (args 1).1 := σ.injective hσ
        refine ⟨ha, ?_⟩
        rw [ha] at hrel
        exact ((τ (args 1).1).map_rel_iff (.eqAt j) ![(args 0).2, (args 1).2]).mp hrel
      · rintro ⟨ha, hrel⟩
        refine ⟨congrArg σ ha, ?_⟩
        rw [ha]
        exact ((τ (args 1).1).map_rel_iff (.eqAt j) ![(args 0).2, (args 1).2]).mpr hrel

theorem ofHierWreath_smul {d : ℕ} (σ : Equiv.Perm Atom)
    (τ : Atom → RelAut (hierEqStructure Atom d)) (p : HierAtom Atom (d + 1)) :
    ofHierWreath σ τ • p = (σ p.1, τ p.1 • p.2) := rfl

theorem ofHierWreath_mul {d : ℕ} (σ₁ σ₂ : Equiv.Perm Atom)
    (τ₁ τ₂ : Atom → RelAut (hierEqStructure Atom d)) :
    ofHierWreath (σ₁ * σ₂) (fun a => τ₁ (σ₂ a) * τ₂ a) =
      ofHierWreath σ₁ τ₁ * ofHierWreath σ₂ τ₂ :=
  RelAut.ext (Equiv.ext fun _ => rfl)

theorem fst_smul_eq_iff_hier {d : ℕ} (π : RelAut (hierEqStructure Atom (d + 1)))
    (p q : HierAtom Atom (d + 1)) : (π • p).1 = (π • q).1 ↔ p.1 = q.1 :=
  π.map_rel_iff (HierEqSig.eqAt 0) ![p, q]

/-- For nonempty `Atom`, top-level permutation induced by
`π : RelAut (hierEqStructure Atom (d + 1))`. -/
noncomputable def hierFstPerm [Nonempty Atom] {d : ℕ}
    (π : RelAut (hierEqStructure Atom (d + 1))) : Equiv.Perm Atom :=
  let x₀ : HierAtom Atom d := Classical.arbitrary _
  { toFun := fun a => (π • ((a, x₀) : HierAtom Atom (d + 1))).1
    invFun := fun a => (π⁻¹ • ((a, x₀) : HierAtom Atom (d + 1))).1
    left_inv := fun a => by
      have h := (fst_smul_eq_iff_hier π
        (π⁻¹ • (((π • ((a, x₀) : HierAtom Atom (d + 1))).1, x₀) : HierAtom Atom (d + 1)))
        (a, x₀)).mp
      rw [smul_inv_smul] at h
      exact h rfl
    right_inv := fun a => by
      have h := (fst_smul_eq_iff_hier π⁻¹
        (π • (((π⁻¹ • ((a, x₀) : HierAtom Atom (d + 1))).1, x₀) : HierAtom Atom (d + 1)))
        (a, x₀)).mp
      rw [inv_smul_smul] at h
      exact h rfl }

theorem hierFstPerm_apply [Nonempty Atom] {d : ℕ}
    (π : RelAut (hierEqStructure Atom (d + 1))) (a : Atom) (x : HierAtom Atom d) :
    hierFstPerm π a = (π • ((a, x) : HierAtom Atom (d + 1))).1 :=
  (fst_smul_eq_iff_hier π _ _).mpr rfl

@[simp]
theorem hierFstPerm_one [Nonempty Atom] {d : ℕ} :
    hierFstPerm (1 : RelAut (hierEqStructure Atom (d + 1))) = 1 :=
  Equiv.ext fun _ => rfl

theorem hierFstPerm_mul [Nonempty Atom] {d : ℕ}
    (π ρ : RelAut (hierEqStructure Atom (d + 1))) :
    hierFstPerm (π * ρ) = hierFstPerm π * hierFstPerm ρ := by
  let x₀ : HierAtom Atom d := Classical.arbitrary _
  refine Equiv.ext fun a => ?_
  let p : HierAtom Atom (d + 1) := (a, x₀)
  change (π • (ρ • p)).1 = hierFstPerm π (hierFstPerm ρ a)
  rw [hierFstPerm_apply ρ a x₀, hierFstPerm_apply π (ρ • p).1 (ρ • p).2]

@[simp]
theorem hierFstPerm_ofHierWreath [Nonempty Atom] {d : ℕ} (σ : Equiv.Perm Atom)
    (τ : Atom → RelAut (hierEqStructure Atom d)) :
    hierFstPerm (ofHierWreath σ τ) = σ :=
  Equiv.ext fun _ => rfl

/-- For nonempty `Atom`, fiber automorphism on class `a : Atom` induced by
`π : RelAut (hierEqStructure Atom (d + 1))`. -/
noncomputable def hierSndPerm [Nonempty Atom] {d : ℕ}
    (π : RelAut (hierEqStructure Atom (d + 1))) (a : Atom) :
    RelAut (hierEqStructure Atom d) where
  toEquiv :=
    { toFun := fun x => (π • ((a, x) : HierAtom Atom (d + 1))).2
      invFun := fun y => (π⁻¹ • ((hierFstPerm π a, y) : HierAtom Atom (d + 1))).2
      left_inv := fun x => by
        dsimp only
        have hEq : ((hierFstPerm π a, (π • ((a, x) : HierAtom Atom (d + 1))).2) :
            HierAtom Atom (d + 1)) = π • ((a, x) : HierAtom Atom (d + 1)) :=
          Prod.ext (hierFstPerm_apply π a x) rfl
        rw [hEq, inv_smul_smul]
      right_inv := fun y => by
        dsimp only
        let q : HierAtom Atom (d + 1) := π⁻¹ • ((hierFstPerm π a, y) : HierAtom Atom (d + 1))
        have hq1 : q.1 = a := by
          apply (hierFstPerm π).injective
          rw [hierFstPerm_apply π q.1 q.2, Prod.mk.eta, smul_inv_smul]
        have hEq : ((a, q.2) : HierAtom Atom (d + 1)) = q := Prod.ext hq1.symm rfl
        change (π • ((a, q.2) : HierAtom Atom (d + 1))).2 = y
        rw [hEq, smul_inv_smul] }
  map_rel_iff' := by
    rintro _ ⟨j⟩ args
    let p₀ : HierAtom Atom (d + 1) := (a, args 0)
    let p₁ : HierAtom Atom (d + 1) := (a, args 1)
    have h := π.map_rel_iff (HierEqSig.eqAt j.succ) ![p₀, p₁]
    change (π • p₀).1 = (π • p₁).1 ∧ hierEqRel j (π • p₀).2 (π • p₁).2 ↔
      a = a ∧ hierEqRel j (args 0) (args 1) at h
    have hf : (π • p₀).1 = (π • p₁).1 := (fst_smul_eq_iff_hier π p₀ p₁).mpr rfl
    exact (and_iff_right hf).symm.trans (h.trans (and_iff_right rfl))

theorem smul_eq_hierWreath [Nonempty Atom] {d : ℕ}
    (π : RelAut (hierEqStructure Atom (d + 1))) (a : Atom) (x : HierAtom Atom d) :
    π • ((a, x) : HierAtom Atom (d + 1)) = (hierFstPerm π a, hierSndPerm π a • x) :=
  Prod.ext (hierFstPerm_apply π a x).symm rfl

theorem eq_ofHierWreath [Nonempty Atom] {d : ℕ}
    (π : RelAut (hierEqStructure Atom (d + 1))) :
    π = ofHierWreath (hierFstPerm π) (hierSndPerm π) :=
  RelAut.ext (Equiv.ext fun p => smul_eq_hierWreath π p.1 p.2)

/-- Top-level lift `Equiv.Perm Atom →* RelAut (hierEqStructure Atom (d + 1))`. -/
def hierWreathFstHom {d : ℕ} :
    Equiv.Perm Atom →* RelAut (hierEqStructure Atom (d + 1)) :=
  MonoidHom.mk' (fun ρ => ofHierWreath ρ fun _ => 1) fun _ _ =>
    RelAut.ext (Equiv.ext fun _ => rfl)

/-- For `Atom` with decidable equality, single-fiber lift
`RelAut (hierEqStructure Atom d) →* RelAut (hierEqStructure Atom (d + 1))`. -/
def hierWreathFiberHom [DecidableEq Atom] {d : ℕ} (a : Atom) :
    RelAut (hierEqStructure Atom d) →* RelAut (hierEqStructure Atom (d + 1)) :=
  MonoidHom.mk' (fun η => ofHierWreath 1 (Pi.mulSingle a η)) fun η₁ η₂ =>
    RelAut.ext (Equiv.ext fun p => by
      refine Prod.ext rfl ?_
      change (Pi.mulSingle a (η₁ * η₂) : Atom → RelAut (hierEqStructure Atom d)) p.1 • p.2 =
        (Pi.mulSingle a η₁ : Atom → _) p.1 • ((Pi.mulSingle a η₂ : Atom → _) p.1 • p.2)
      rw [Pi.mulSingle_mul]
      exact mul_smul _ _ _)

end WreathAut

/-! ### Homogeneity and exact subsupports at every finite depth -/

section HomogeneityAndSubsupports

private theorem exists_perm_of_eq_iff_hier {ι Atom : Type*} [Finite ι] (u w : ι → Atom)
    (h : ∀ i j, u i = u j ↔ w i = w j) : ∃ σ : Equiv.Perm Atom, ∀ i, σ (u i) = w i := by
  classical
  let _ := Fintype.ofFinite ι
  let f : Atom → Atom := fun a => if ha : ∃ i, u i = a then w ha.choose else a
  have hf : ∀ i, f (u i) = w i := fun i => by
    have ha : ∃ j, u j = u i := ⟨i, rfl⟩
    simp only [f, ha, ↓reduceDIte]
    exact (h _ _).mp ha.choose_spec
  have hinj : Set.InjOn f ((Finset.univ.image u : Finset Atom) : Set Atom) := by
    intro a₁ ha₁ a₂ ha₂ hEq
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha₁)
    obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha₂)
    rw [hf, hf] at hEq
    exact (h _ _).mpr hEq
  obtain ⟨π, -, hπ⟩ := exists_finPerm_fixing_of_injOn (C := ∅)
    (Finset.disjoint_empty_right _) hinj (fun _ _ => Finset.notMem_empty _)
  exact ⟨π.1, fun i => (hπ (u i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans (hf i)⟩

/-- **Homogeneity of finite-depth hierarchical equality structures.** For every type `Atom` and
depth `d : ℕ`, `hierEqStructure Atom d` is homogeneous. -/
theorem homogeneous_hierEqStructure (Atom : Type*) :
    ∀ d : ℕ, Homogeneous (hierEqStructure Atom d)
  | 0 => by
    rw [homogeneous_iff_forall_sameDiagram]
    intro n u v hdiag
    obtain ⟨σ, hσ⟩ := exists_perm_of_eq_iff_hier u v hdiag.1
    exact ⟨(hierAutZeroEquiv Atom).symm σ, funext hσ⟩
  | d + 1 => by
    rw [homogeneous_iff_forall_sameDiagram]
    intro n u v hdiag
    classical
    have h₁ : ∀ i j : Fin n, (u i).1 = (u j).1 ↔ (v i).1 = (v j).1 := fun i j =>
      hdiag.2 2 (HierEqSig.eqAt 0) ![i, j]
    obtain ⟨σ, hσ⟩ := exists_perm_of_eq_iff_hier (fun i => (u i).1) (fun i => (v i).1) h₁
    have hfib : ∀ a : Atom, ∃ τ : RelAut (hierEqStructure Atom d),
        ∀ i : { i : Fin n // (u i).1 = a }, τ • (u i.1).2 = (v i.1).2 := by
      intro a
      let F := { i : Fin n // (u i).1 = a }
      let eF : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
      have hdiagF : SameDiagram (hierEqStructure Atom d)
          (fun m => (u (eF m).1).2) (fun m => (v (eF m).1).2) := by
        refine ⟨fun m₁ m₂ => ?_, fun _ R args => ?_⟩
        · have hu1 : (u (eF m₁).1).1 = (u (eF m₂).1).1 := (eF m₁).2.trans (eF m₂).2.symm
          have hv1 : (v (eF m₁).1).1 = (v (eF m₂).1).1 := (h₁ _ _).mp hu1
          rw [← Prod.ext_iff.trans (and_iff_right hu1), ← Prod.ext_iff.trans (and_iff_right hv1)]
          exact hdiag.1 _ _
        · cases R with
          | eqAt j =>
            have hu1 : (u (eF (args 0)).1).1 = (u (eF (args 1)).1).1 :=
              (eF (args 0)).2.trans (eF (args 1)).2.symm
            have hv1 : (v (eF (args 0)).1).1 = (v (eF (args 1)).1).1 := (h₁ _ _).mp hu1
            have hstep := hdiag.2 2 (HierEqSig.eqAt j.succ) ![(eF (args 0)).1, (eF (args 1)).1]
            change ((u (eF (args 0)).1).1 = (u (eF (args 1)).1).1 ∧ _) ↔
              ((v (eF (args 0)).1).1 = (v (eF (args 1)).1).1 ∧ _) at hstep
            exact (and_iff_right hu1).symm.trans (hstep.trans (and_iff_right hv1))
      obtain ⟨τ, hτ⟩ := (homogeneous_hierEqStructure Atom d).exists_relAut_of_sameDiagram hdiagF
      refine ⟨τ, fun i => ?_⟩
      have hm := congrFun hτ (eF.symm i)
      simpa using hm
    choose τ hτ using hfib
    refine ⟨ofHierWreath σ τ, funext fun i => ?_⟩
    exact Prod.ext (hσ i) (hτ (u i).1 ⟨i, rfl⟩)

/-- **Exact subsupports for finite-depth hierarchical equality structures.** For infinite `Atom`
and every `d : ℕ`, `hierEqStructure Atom d` satisfies `HasSubsupports` (with bound `|S'| ≤ |U|`). -/
theorem hasSubsupports_hierEqStructure (Atom : Type*) [Infinite Atom] :
    ∀ d : ℕ, HasSubsupports (RelAut (hierEqStructure Atom d)) (HierAtom Atom d)
  | 0 => by
    classical
    intro U S
    refine ⟨U ∩ S, Finset.inter_subset_right, Finset.card_le_card Finset.inter_subset_left, ?_⟩
    intro π hπ
    have hcl := DclSystem.mem_closure_fixing_perm U S (hierAutZeroEquiv Atom π) fun a haU haS =>
      hπ a (Finset.mem_inter.mpr ⟨haU, haS⟩)
    let H := Subgroup.closure
      ({σ : RelAut (hierEqStructure Atom 0) | ∀ a ∈ U, σ • a = a} ∪
        {σ | ∀ a ∈ S, σ • a = a})
    have hmem := (Subgroup.closure_le (H.comap (hierAutZeroEquiv Atom).symm.toMonoidHom)).mpr ?_ hcl
    · have hid : (hierAutZeroEquiv Atom).symm (hierAutZeroEquiv Atom π) = π :=
        (hierAutZeroEquiv Atom).symm_apply_apply π
      change (hierAutZeroEquiv Atom).symm (hierAutZeroEquiv Atom π) ∈ H at hmem
      rwa [hid] at hmem
    · rintro ρ (hρ | hρ)
      · exact Subgroup.subset_closure (Or.inl hρ)
      · exact Subgroup.subset_closure (Or.inr hρ)
  | d + 1 => by
    classical
    have ih := hasSubsupports_hierEqStructure Atom d
    intro U S
    let fib (V : Finset (HierAtom Atom (d + 1))) (a : Atom) : Finset (HierAtom Atom d) :=
      (V.filter fun p => p.1 = a).image Prod.snd
    have mem_fib : ∀ V a x, x ∈ fib V a ↔ ((a, x) : HierAtom Atom (d + 1)) ∈ V := fun V a x => by
      simp only [fib, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨⟨_, _⟩, ⟨hp, rfl⟩, rfl⟩ => hp, fun h => ⟨(a, x), ⟨h, rfl⟩, rfl⟩⟩
    let com : Finset Atom := U.image Prod.fst ∩ S.image Prod.fst
    have hper : ∀ a ∈ com, ∃ Sa : Finset (HierAtom Atom d),
        Sa.Nonempty ∧ Sa ⊆ fib S a ∧ Sa.card ≤ (fib U a).card ∧
        ∀ η : RelAut (hierEqStructure Atom d), (∀ x ∈ Sa, η • x = x) →
          η ∈ Subgroup.closure
            ({μ | ∀ x ∈ fib U a, μ • x = x} ∪ {μ | ∀ x ∈ fib S a, μ • x = x}) := by
      intro a ha
      obtain ⟨haU, haS⟩ := Finset.mem_inter.mp ha
      obtain ⟨pU, hpU, rfl⟩ := Finset.mem_image.mp haU
      obtain ⟨pS, hpS, hpS1⟩ := Finset.mem_image.mp haS
      have hUne : (fib U pU.1).Nonempty := ⟨pU.2, (mem_fib U pU.1 pU.2).mpr hpU⟩
      obtain ⟨Sa₀, hSa₀_sub, hSa₀_card, hSa₀_cl⟩ := ih (fib U pU.1) (fib S pU.1)
      by_cases hne : Sa₀.Nonempty
      · exact ⟨Sa₀, hne, hSa₀_sub, hSa₀_card, hSa₀_cl⟩
      · refine ⟨{pS.2}, Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr
            ((mem_fib S pU.1 pS.2).mpr (hpS1 ▸ hpS)), ?_, fun η _ => hSa₀_cl η fun x hx =>
              absurd ⟨x, hx⟩ hne⟩
        rw [Finset.card_singleton]
        exact Finset.card_pos.mpr hUne
    choose Sa hSa_ne hSa_sub hSa_card hSa_cl using hper
    let S' : Finset (HierAtom Atom (d + 1)) :=
      com.attach.biUnion fun a => (Sa a.1 a.2).image fun x => ((a.1, x) : HierAtom Atom (d + 1))
    refine ⟨S', ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨a, -, hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp'
      exact (mem_fib S a.1 x).mp (hSa_sub a.1 a.2 hx)
    · have hU_sum : ∑ a ∈ com, (fib U a).card ≤ U.card := by
        have hfib_eq : ∑ a ∈ U.image Prod.fst, (U.filter fun p => p.1 = a).card = U.card := by
          have := Finset.sum_card_fiberwise_eq_card_filter U (U.image Prod.fst) Prod.fst
          refine this.trans ?_
          have hfilt : (U.filter fun p => p.1 ∈ U.image Prod.fst) = U :=
            Finset.filter_eq_self.mpr fun p hp => Finset.mem_image_of_mem _ hp
          rw [hfilt]
        calc ∑ a ∈ com, (fib U a).card
            ≤ ∑ a ∈ U.image Prod.fst, (fib U a).card :=
              Finset.sum_le_sum_of_subset Finset.inter_subset_left
          _ = ∑ a ∈ U.image Prod.fst, (U.filter fun p => p.1 = a).card := by
              refine Finset.sum_congr rfl fun a _ => Finset.card_image_of_injOn ?_
              intro p₁ hp₁ p₂ hp₂ hEq
              exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans
                (Finset.mem_filter.mp hp₂).2.symm) hEq
          _ = U.card := hfib_eq
      calc S'.card
          ≤ ∑ a ∈ com.attach, ((Sa a.1 a.2).image fun x =>
              ((a.1, x) : HierAtom Atom (d + 1))).card := Finset.card_biUnion_le
        _ ≤ ∑ a ∈ com.attach, (Sa a.1 a.2).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ a ∈ com.attach, (fib U a.1).card :=
            Finset.sum_le_sum fun a _ => hSa_card a.1 a.2
        _ = ∑ a ∈ com, (fib U a).card := Finset.sum_attach com fun a => (fib U a).card
        _ ≤ U.card := hU_sum
    · intro π hπ
      let G := RelAut (hierEqStructure Atom (d + 1))
      set H := Subgroup.closure ({σ : G | ∀ p ∈ U, σ • p = p} ∪ {σ | ∀ p ∈ S, σ • p = p})
      have hU : ∀ σ : G, (∀ p ∈ U, σ • p = p) → σ ∈ H := fun σ h =>
        Subgroup.subset_closure (Or.inl h)
      have hS : ∀ σ : G, (∀ p ∈ S, σ • p = p) → σ ∈ H := fun σ h =>
        Subgroup.subset_closure (Or.inr h)
      have hfst_inter : ∀ a ∈ U.image Prod.fst, a ∈ S.image Prod.fst →
          hierFstPerm π a = a := by
        intro a haU haS
        have hacom : a ∈ com := Finset.mem_inter.mpr ⟨haU, haS⟩
        obtain ⟨x, hx⟩ := hSa_ne a hacom
        have hfix : π • ((a, x) : HierAtom Atom (d + 1)) = (a, x) :=
          hπ (a, x) (Finset.mem_biUnion.mpr
            ⟨⟨a, hacom⟩, Finset.mem_attach _ _, Finset.mem_image_of_mem _ hx⟩)
        rw [hierFstPerm_apply π a x, hfix]
      have hfst_mem : (hierWreathFstHom (d := d)) (hierFstPerm π) ∈ H := by
        have hcl := DclSystem.mem_closure_fixing_perm _ _ (hierFstPerm π) hfst_inter
        refine (Subgroup.closure_le (H.comap hierWreathFstHom)).mpr ?_ hcl
        rintro ρ (hρ | hρ)
        · exact hU _ fun p hp => Prod.ext (hρ p.1 (Finset.mem_image_of_mem _ hp)) rfl
        · exact hS _ fun p hp => Prod.ext (hρ p.1 (Finset.mem_image_of_mem _ hp)) rfl
      let g₀ : G := hierWreathFstHom (hierFstPerm π)
      let π' : G := g₀⁻¹ * π
      suffices hπ' : π' ∈ H by
        have heq : π = g₀ * π' := by simp [π']
        rw [heq]
        exact H.mul_mem hfst_mem hπ'
      have hg₀_fst : hierFstPerm g₀ = hierFstPerm π :=
        hierFstPerm_ofHierWreath (hierFstPerm π) (fun _ => 1)
      have hfst_π' : hierFstPerm π' = 1 := by
        have hmul : hierFstPerm (g₀ * π') = hierFstPerm π := by
          have heq : g₀ * π' = π := by simp [π']
          rw [heq]
        rw [hierFstPerm_mul, hg₀_fst] at hmul
        exact mul_left_cancel (hmul.trans (mul_one _).symm)
      let τ := hierSndPerm π'
      have hπ'_eq : π' = ofHierWreath 1 τ := by
        have h := eq_ofHierWreath π'
        rwa [hfst_π'] at h
      have hlift₂ : ∀ a, ∀ η ∈ Subgroup.closure
          ({η : RelAut (hierEqStructure Atom d) | ∀ x ∈ fib U a, η • x = x} ∪
            {η | ∀ x ∈ fib S a, η • x = x}), hierWreathFiberHom a η ∈ H := by
        intro a η hη
        refine (Subgroup.closure_le (H.comap (hierWreathFiberHom a))).mpr ?_ hη
        have hw : ∀ (V : Finset (HierAtom Atom (d + 1)))
            (η : RelAut (hierEqStructure Atom d)),
            (∀ x ∈ fib V a, η • x = x) → ∀ p ∈ V, hierWreathFiberHom a η • p = p := by
          intro V η hηV p hp
          refine Prod.ext rfl ?_
          change (Pi.mulSingle a η : Atom → _) p.1 • p.2 = p.2
          by_cases hpa : p.1 = a
          · rw [hpa, Pi.mulSingle_eq_same]
            exact hηV p.2 ((mem_fib V a p.2).mpr (hpa ▸ hp))
          · rw [Pi.mulSingle_eq_of_ne hpa]; exact one_smul _ _
        rintro η (hηU | hηS)
        · exact hU _ (hw U η hηU)
        · exact hS _ (hw S η hηS)
      have hτ_mem : ∀ a ∈ U.image Prod.fst, hierWreathFiberHom a (τ a) ∈ H := by
        intro a haU
        by_cases haS : a ∈ S.image Prod.fst
        · have hacom : a ∈ com := Finset.mem_inter.mpr ⟨haU, haS⟩
          refine hlift₂ a (τ a) (hSa_cl a hacom (τ a) fun x hx => ?_)
          let pax : HierAtom Atom (d + 1) := (a, x)
          have hfix : π • pax = pax := hπ pax (Finset.mem_biUnion.mpr
            ⟨⟨a, hacom⟩, Finset.mem_attach _ _, Finset.mem_image_of_mem _ hx⟩)
          have ha_fix : hierFstPerm π a = a := hfst_inter a haU haS
          have hπ'p : π' • pax = pax := by
            rw [show π' • pax = g₀⁻¹ • (π • pax) from mul_smul g₀⁻¹ π pax, hfix, inv_smul_eq_iff]
            exact Prod.ext ha_fix.symm rfl
          rw [hπ'_eq] at hπ'p
          exact congrArg Prod.snd hπ'p
        · refine hlift₂ a (τ a) (Subgroup.subset_closure (Or.inr fun x hx => ?_))
          exact absurd (Finset.mem_image_of_mem Prod.fst ((mem_fib S a x).mp hx)) haS
      have hfib_ind : ∀ (F : Finset Atom) (μ : Atom → RelAut (hierEqStructure Atom d)),
          (∀ a ∈ F, hierWreathFiberHom a (μ a) ∈ H) →
          (∀ a ∈ U.image Prod.fst, a ∉ F → μ a = 1) → ofHierWreath 1 μ ∈ H := by
        intro F
        induction F using Finset.induction_on with
        | empty =>
          intro μ _ hout
          refine hU _ fun p hp => ?_
          rw [ofHierWreath_smul, hout p.1 (Finset.mem_image_of_mem _ hp) (Finset.notMem_empty _),
            one_smul]
          rfl
        | @insert a F haF ih =>
          intro μ hμ hout
          have hdecomp : ofHierWreath 1 μ = hierWreathFiberHom a (μ a) *
              ofHierWreath 1 (Function.update μ a 1) := by
            change ofHierWreath 1 μ =
              ofHierWreath 1 (Pi.mulSingle a (μ a)) * ofHierWreath 1 (Function.update μ a 1)
            rw [← ofHierWreath_mul, mul_one]
            congr 1; funext a'
            by_cases ha' : a' = a
            · subst ha'; simp
            · simp [Pi.mulSingle_eq_of_ne ha', Function.update_of_ne ha']
          rw [hdecomp]
          refine H.mul_mem (hμ a (Finset.mem_insert_self a F))
            (ih (Function.update μ a 1) (fun c hc => ?_) fun c hcU hcF => ?_)
          · have hne : c ≠ a := fun hEq => haF (hEq ▸ hc)
            rw [Function.update_of_ne hne]
            exact hμ c (Finset.mem_insert_of_mem hc)
          · by_cases hca : c = a
            · subst hca; simp
            · rw [Function.update_of_ne hca]
              exact hout c hcU fun h => by
                rcases Finset.mem_insert.mp h with hEq | hF
                · exact hca hEq
                · exact hcF hF
      rw [hπ'_eq]
      exact hfib_ind (U.image Prod.fst) τ hτ_mem fun _ h₁ h₂ => absurd h₁ h₂

end HomogeneityAndSubsupports

end Cslib.Automata.Register
