/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.SupportedSynthesis
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Order.WellFoundedSet

/-!
# Nested equality atoms

This module verifies, for the third canonical data domain of Section 2 of Klin, Lasota, and
Toruńczyk (FoSSaCS 2021), the nested equality atoms `(Atom₁ × Atom₂, =₁, =)` in which two pairs
are `=₁`-related when their first coordinates agree, the structural conditions used for
Theorems 2 and 3: oligomorphicity, quantifier-free orbit guards, and well-quasi-ordering of finite
labeled substructures. It also records the Section 5 distinction: on `ℕ × ℕ` the support
intersection property fails, so least supports need not exist, whereas when `Atom₁` and `Atom₂`
are infinite every finite support contains a support no larger than any given finite support.

## Main definitions

* `NestedEqSig`, `nestedEqStructure`: the signature with one binary symbol `=₁` and its
  interpretation on pairs.
* `RelAut.ofWreath`, `RelAut.fstPerm`, `RelAut.sndPerm`: automorphisms of the wreath product
  `Perm Atom₂ ≀ Perm Atom₁` and the decomposition of an automorphism into them.
* `nestedLabelCount`: label-count vectors of the `=₁`-classes of a finite labeled substructure.

## Main results

* `RelAut.existsUnique_wreath`: when `Atom₂` is nonempty, every automorphism is
  `(a, b) ↦ (σ a, τ a b)` for unique `σ, τ`.
* `exists_relAut_of_eq_iff`: homogeneity — tuples with the same `=`-type and `=₁`-type are related
  by an automorphism.
* `oligomorphic_nestedEqStructure`, `qfOrbitGuards_nestedEqStructure`,
  `admitsWQO_nestedEqStructure`: the structural conditions of Sections 2 and 4.
* `supportIntersection_perm`: permutations of an infinite type have the support intersection
  property.
* `not_supportIntersection_nestedEqStructure`: nested equality atoms on `ℕ × ℕ` do not.
* `exists_subsupport_nestedEqStructure`: for infinite `Atom₁` and `Atom₂`, given finite supports
  `U` and `S` of `x`, some `S' ⊆ S` with `S'.card ≤ U.card` also supports `x`.
* `oneNra_and_coOneNra_imp_orbitFinite_nerodeClass_nestedEq`,
  `orbitFinite_nerodeClass_of_dra_nestedEq`: Theorem 2 (Myhill–Nerode collapse) and the forward
  direction of Theorem 3 over nested equality atoms.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Sections 2, 4, and 5.
* M. Bojańczyk, B. Klin, and S. Lasota, *Automata theory in nominal sets*, Log. Methods Comput.
  Sci. 10(3), 2014.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal
open scoped Pointwise

/-! ### Signature and structure -/

/-- The relational signature of nested equality atoms: one binary symbol `=₁`. -/
inductive NestedEqSig : ℕ → Type
  | eqFst : NestedEqSig 2

instance : Finite (Σ k, NestedEqSig k) :=
  Finite.of_surjective (fun _ : Unit => ⟨2, .eqFst⟩) (by rintro ⟨_, ⟨⟩⟩; exact ⟨(), rfl⟩)

/-- Nested equality atoms `(Atom₁ × Atom₂, =₁, =)`: pairs related by `=₁` when their first
coordinates agree. -/
def nestedEqStructure (Atom₁ Atom₂ : Type*) : RelStructure NestedEqSig (Atom₁ × Atom₂) where
  interp
    | .eqFst, v => (v 0).1 = (v 1).1

variable {Atom₁ Atom₂ : Type*}

namespace RelAut

/-- Automorphisms of nested equality atoms preserve and reflect equality of first coordinates. -/
theorem fst_smul_eq_iff (π : RelAut (nestedEqStructure Atom₁ Atom₂)) (p q : Atom₁ × Atom₂) :
    (π • p).1 = (π • q).1 ↔ p.1 = q.1 :=
  π.map_rel_iff NestedEqSig.eqFst ![p, q]

/-- The automorphism `(a, b) ↦ (σ a, τ a b)` of the wreath product `Perm Atom₂ ≀ Perm Atom₁`. -/
def ofWreath (σ : Equiv.Perm Atom₁) (τ : Atom₁ → Equiv.Perm Atom₂) :
    RelAut (nestedEqStructure Atom₁ Atom₂) where
  toEquiv := Equiv.prodShear σ τ
  map_rel_iff' := by
    rintro _ ⟨⟩ v
    exact σ.injective.eq_iff

theorem ofWreath_smul (σ : Equiv.Perm Atom₁) (τ : Atom₁ → Equiv.Perm Atom₂) (p : Atom₁ × Atom₂) :
    ofWreath σ τ • p = (σ p.1, τ p.1 p.2) := rfl

@[simp]
theorem ofWreath_toEquiv_apply (σ : Equiv.Perm Atom₁) (τ : Atom₁ → Equiv.Perm Atom₂)
    (p : Atom₁ × Atom₂) : (ofWreath σ τ).toEquiv p = (σ p.1, τ p.1 p.2) := rfl

theorem ofWreath_mul (σ₁ σ₂ : Equiv.Perm Atom₁) (τ₁ τ₂ : Atom₁ → Equiv.Perm Atom₂) :
    ofWreath σ₁ τ₁ * ofWreath σ₂ τ₂ = ofWreath (σ₁ * σ₂) fun a => τ₁ (σ₂ a) * τ₂ a :=
  RelAut.ext (Equiv.ext fun _ => rfl)

open scoped Classical in
/-- The action of an automorphism on first coordinates (the identity on an empty `Atom₂`). -/
noncomputable def fstFun (π : RelAut (nestedEqStructure Atom₁ Atom₂)) (a : Atom₁) : Atom₁ :=
  if h : Nonempty Atom₂ then (π • (a, h.some)).1 else a

theorem fstFun_spec (π : RelAut (nestedEqStructure Atom₁ Atom₂)) (a : Atom₁) (b : Atom₂) :
    fstFun π a = (π • (a, b)).1 := by
  have h : Nonempty Atom₂ := ⟨b⟩
  simp only [fstFun, h, ↓reduceDIte]
  exact (fst_smul_eq_iff π _ _).mpr rfl

theorem fstFun_mul (π ρ : RelAut (nestedEqStructure Atom₁ Atom₂)) (a : Atom₁) :
    fstFun (π * ρ) a = fstFun π (fstFun ρ a) := by
  rcases isEmpty_or_nonempty Atom₂ with h | ⟨⟨b⟩⟩
  · have h' : ¬Nonempty Atom₂ := not_nonempty_iff.mpr h
    simp only [fstFun, h', ↓reduceDIte]
  · rw [fstFun_spec _ a b, fstFun_spec ρ a b, mul_smul,
      fstFun_spec π _ (ρ • (a, b)).2]

theorem fstFun_one (a : Atom₁) : fstFun (1 : RelAut (nestedEqStructure Atom₁ Atom₂)) a = a := by
  rcases isEmpty_or_nonempty Atom₂ with h | ⟨⟨b⟩⟩
  · have h' : ¬Nonempty Atom₂ := not_nonempty_iff.mpr h
    simp only [fstFun, h', ↓reduceDIte]
  · rw [fstFun_spec _ a b, one_smul]

/-- The permutation of first coordinates induced by an automorphism of nested equality atoms. -/
noncomputable def fstPerm (π : RelAut (nestedEqStructure Atom₁ Atom₂)) : Equiv.Perm Atom₁ where
  toFun := fstFun π
  invFun := fstFun π⁻¹
  left_inv a := by rw [← fstFun_mul, inv_mul_cancel, fstFun_one]
  right_inv a := by rw [← fstFun_mul, mul_inv_cancel, fstFun_one]

theorem fstPerm_apply (π : RelAut (nestedEqStructure Atom₁ Atom₂)) (a : Atom₁) (b : Atom₂) :
    fstPerm π a = (π • (a, b)).1 :=
  fstFun_spec π a b

theorem fstPerm_mul (π ρ : RelAut (nestedEqStructure Atom₁ Atom₂)) :
    fstPerm (π * ρ) = fstPerm π * fstPerm ρ :=
  Equiv.ext (fstFun_mul π ρ)

theorem fstPerm_one : fstPerm (1 : RelAut (nestedEqStructure Atom₁ Atom₂)) = 1 :=
  Equiv.ext fstFun_one

/-- The fiberwise permutations of second coordinates induced by an automorphism. -/
noncomputable def sndPerm (π : RelAut (nestedEqStructure Atom₁ Atom₂)) (a : Atom₁) :
    Equiv.Perm Atom₂ where
  toFun b := (π • (a, b)).2
  invFun b := (π⁻¹ • (fstPerm π a, b)).2
  left_inv b := by
    change (π⁻¹ • (fstPerm π a, (π • (a, b)).2)).2 = b
    rw [fstPerm_apply π a b, Prod.mk.eta, inv_smul_smul]
  right_inv b := by
    change (π • (a, (π⁻¹ • (fstPerm π a, b)).2)).2 = b
    have h : (π⁻¹ • (fstPerm π a, b)).1 = a := by
      rw [← fstPerm_apply, ← Equiv.Perm.mul_apply, ← fstPerm_mul, inv_mul_cancel, fstPerm_one]
      rfl
    have h' : (a, (π⁻¹ • (fstPerm π a, b)).2) = π⁻¹ • (fstPerm π a, b) := Prod.ext h.symm rfl
    rw [h', smul_inv_smul]

theorem sndPerm_apply (π : RelAut (nestedEqStructure Atom₁ Atom₂)) (a : Atom₁) (b : Atom₂) :
    sndPerm π a b = (π • (a, b)).2 := rfl

/-- **Wreath decomposition**: every automorphism acts by `(a, b) ↦ (fstPerm π a, sndPerm π a b)`.
-/
theorem smul_eq_fstPerm_sndPerm (π : RelAut (nestedEqStructure Atom₁ Atom₂)) (a : Atom₁)
    (b : Atom₂) : π • (a, b) = (fstPerm π a, sndPerm π a b) :=
  Prod.ext (fstPerm_apply π a b).symm rfl

theorem eq_ofWreath (π : RelAut (nestedEqStructure Atom₁ Atom₂)) :
    π = ofWreath (fstPerm π) (sndPerm π) :=
  RelAut.ext (Equiv.ext fun p => smul_eq_fstPerm_sndPerm π p.1 p.2)

theorem fstPerm_ofWreath [Nonempty Atom₂] (σ : Equiv.Perm Atom₁) (τ : Atom₁ → Equiv.Perm Atom₂) :
    fstPerm (ofWreath σ τ) = σ :=
  Equiv.ext fun a => fstPerm_apply _ a (Classical.arbitrary Atom₂)

theorem sndPerm_ofWreath (σ : Equiv.Perm Atom₁) (τ : Atom₁ → Equiv.Perm Atom₂) :
    sndPerm (ofWreath σ τ) = τ :=
  funext fun _ => Equiv.ext fun _ => rfl

/-- The wreath decomposition of an automorphism is unique (for nonempty `Atom₂`). -/
theorem existsUnique_wreath [Nonempty Atom₂] (π : RelAut (nestedEqStructure Atom₁ Atom₂)) :
    ∃! στ : Equiv.Perm Atom₁ × (Atom₁ → Equiv.Perm Atom₂),
      ∀ a b, π • (a, b) = (στ.1 a, στ.2 a b) := by
  refine ⟨(fstPerm π, sndPerm π), smul_eq_fstPerm_sndPerm π, ?_⟩
  rintro ⟨σ, τ⟩ h
  have hπ : π = ofWreath σ τ := RelAut.ext (Equiv.ext fun p => h p.1 p.2)
  rw [hπ, fstPerm_ofWreath, sndPerm_ofWreath]

end RelAut

/-! ### Homogeneity -/

/-- A finite tuple of elements of an arbitrary type extends to a permutation onto any tuple with
the same equality type. -/
private theorem exists_perm_of_eq_iff {ι α : Type*} [Finite ι] (u w : ι → α)
    (h : ∀ i j, u i = u j ↔ w i = w j) : ∃ σ : Equiv.Perm α, ∀ i, σ (u i) = w i := by
  classical
  let _ := Fintype.ofFinite ι
  let f : α → α := fun a => if ha : ∃ i, u i = a then w ha.choose else a
  have hf : ∀ i, f (u i) = w i := by
    intro i
    have ha : ∃ j, u j = u i := ⟨i, rfl⟩
    simp only [f, ha, ↓reduceDIte]
    exact (h _ _).mp ha.choose_spec
  have hinj : Set.InjOn f ((Finset.univ.image u : Finset α) : Set α) := by
    intro a₁ ha₁ a₂ ha₂ hEq
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha₁)
    obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha₂)
    rw [hf, hf] at hEq
    exact (h _ _).mpr hEq
  obtain ⟨π, -, hπ⟩ := exists_finPerm_fixing_of_injOn (C := ∅)
    (Finset.disjoint_empty_right _) hinj (fun _ _ => Finset.notMem_empty _)
  exact ⟨π.1, fun i => (hπ (u i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans (hf i)⟩

/-- **Homogeneity of nested equality atoms**: two finite tuples with the same `=`-type and the
same `=₁`-type are related by an automorphism. The first coordinates are matched by a permutation
of `Atom₁`, and the second coordinates within each `=₁`-class by a permutation of `Atom₂`. -/
theorem exists_relAut_of_eq_iff {ι : Type*} [Finite ι] (u v : ι → Atom₁ × Atom₂)
    (h₁ : ∀ i j, u i = u j ↔ v i = v j) (h₂ : ∀ i j, (u i).1 = (u j).1 ↔ (v i).1 = (v j).1) :
    ∃ π : RelAut (nestedEqStructure Atom₁ Atom₂), π • u = v := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_eq_iff (fun i => (u i).1) (fun i => (v i).1) h₂
  have hfib : ∀ a : Atom₁, ∃ τ : Equiv.Perm Atom₂,
      ∀ i : {i // (u i).1 = a}, τ (u i.1).2 = (v i.1).2 := by
    intro a
    refine exists_perm_of_eq_iff (fun i : {i // (u i).1 = a} => (u i.1).2)
      (fun i => (v i.1).2) fun i j => ?_
    have hu : (u i.1).1 = (u j.1).1 := i.2.trans j.2.symm
    have hv : (v i.1).1 = (v j.1).1 := (h₂ _ _).mp hu
    rw [← Prod.ext_iff.trans (and_iff_right hu), ← Prod.ext_iff.trans (and_iff_right hv)]
    exact h₁ _ _
  choose τ hτ using hfib
  refine ⟨RelAut.ofWreath σ τ, funext fun i => ?_⟩
  change (σ (u i).1, τ (u i).1 (u i).2) = v i
  rw [hσ i, hτ (u i).1 ⟨i, rfl⟩]

/-- Two `Fin n`-indexed tuples of nested equality atoms with the same pairwise equality and
first-coordinate equality patterns are carried to each other by one automorphism. -/
theorem exists_relAut_smul_eq_of_eq_iff {n : ℕ} (u v : Fin n → Atom₁ × Atom₂)
    (h₁ : ∀ i j, u i = u j ↔ v i = v j) (h₂ : ∀ i j, (u i).1 = (u j).1 ↔ (v i).1 = (v j).1) :
    ∃ π : RelAut (nestedEqStructure Atom₁ Atom₂), π • u = v :=
  exists_relAut_of_eq_iff u v h₁ h₂

/-- Automorphisms preserve the `=`-type and the `=₁`-type of a tuple. -/
theorem RelAut.eq_iff_and_fst_eq_iff (π : RelAut (nestedEqStructure Atom₁ Atom₂))
    (p q : Atom₁ × Atom₂) : (π • p = π • q ↔ p = q) ∧ ((π • p).1 = (π • q).1 ↔ p.1 = q.1) :=
  ⟨smul_left_cancel_iff π, RelAut.fst_smul_eq_iff π p q⟩

/-- Nested equality atoms are oligomorphic: the orbit of an `n`-tuple is determined by its `=`-type
and its `=₁`-type. -/
theorem oligomorphic_nestedEqStructure (Atom₁ Atom₂ : Type*) :
    Oligomorphic (nestedEqStructure Atom₁ Atom₂) := by
  intro n
  let pat : MulAction.orbitRel.Quotient (RelAut (nestedEqStructure Atom₁ Atom₂))
      (Fin n → Atom₁ × Atom₂) → (Fin n → Fin n → Prop × Prop) :=
    Quotient.lift (fun v i j => (v i = v j, (v i).1 = (v j).1)) (by
      rintro v w ⟨π, rfl⟩
      funext i j
      exact Prod.ext (propext (smul_left_cancel_iff π)) (propext (RelAut.fst_smul_eq_iff π _ _)))
  refine Finite.of_injective pat ?_
  intro x y hxy
  induction x using Quotient.inductionOn with
  | _ v =>
    induction y using Quotient.inductionOn with
    | _ w =>
      have hxy' : (fun i j => (v i = v j, (v i).1 = (v j).1)) =
          fun i j => (w i = w j, (w i).1 = (w j).1) := hxy
      have h := fun i j => congrFun (congrFun hxy' i) j
      obtain ⟨π, hπ⟩ := exists_relAut_of_eq_iff w v
        (fun i j => Iff.of_eq (congrArg Prod.fst (h i j)).symm)
        (fun i j => Iff.of_eq (congrArg Prod.snd (h i j)).symm)
      exact Quotient.sound ⟨π, hπ⟩

/-! ### Quantifier-free orbit guards -/

/-- The literal `u = v` (for `true`) or `u ≠ v` (for `false`). -/
def nestedEqLit {n : ℕ} (u v : Option (Fin n)) : Bool → QFFormula NestedEqSig n
  | true => .eq u v
  | false => .neg (.eq u v)

/-- The literal `u =₁ v` (for `true`) or its negation (for `false`). -/
def nestedFstLit {n : ℕ} (u v : Option (Fin n)) : Bool → QFFormula NestedEqSig n
  | true => .rel .eqFst ![u, v]
  | false => .neg (.rel .eqFst ![u, v])

theorem evalTotal_nestedEqLit {n : ℕ} (reg : Fin n → Atom₁ × Atom₂) (x : Atom₁ × Atom₂)
    (u v : Option (Fin n)) (b : Bool) :
    QFFormula.evalTotal (nestedEqStructure Atom₁ Atom₂) reg x (nestedEqLit u v b) ↔
      (QFFormula.evalVar reg x u = QFFormula.evalVar reg x v ↔ b = true) := by
  cases b
  · change ¬QFFormula.evalVar reg x u = QFFormula.evalVar reg x v ↔ _
    simp
  · change QFFormula.evalVar reg x u = QFFormula.evalVar reg x v ↔ _
    simp

theorem evalTotal_nestedFstLit {n : ℕ} (reg : Fin n → Atom₁ × Atom₂) (x : Atom₁ × Atom₂)
    (u v : Option (Fin n)) (b : Bool) :
    QFFormula.evalTotal (nestedEqStructure Atom₁ Atom₂) reg x (nestedFstLit u v b) ↔
      ((QFFormula.evalVar reg x u).1 = (QFFormula.evalVar reg x v).1 ↔ b = true) := by
  cases b
  · change ¬(QFFormula.evalVar reg x u).1 = (QFFormula.evalVar reg x v).1 ↔ _
    simp
  · change (QFFormula.evalVar reg x u).1 = (QFFormula.evalVar reg x v).1 ↔ _
    simp

/-- The quantifier-free type of `(reg, x)`: over all pairs of variables, the conjunction of the
`=`/`≠` literal and the `=₁`/`¬=₁` literal that hold of them. -/
noncomputable def nestedTypeFormula [DecidableEq Atom₁] [DecidableEq Atom₂] {n : ℕ}
    (reg : Fin n → Atom₁ × Atom₂) (x : Atom₁ × Atom₂) : QFFormula NestedEqSig n :=
  QFFormula.bigAnd ((Finset.univ : Finset (Option (Fin n) × Option (Fin n))).toList.map fun p =>
    .and (nestedEqLit p.1 p.2 (decide (QFFormula.evalVar reg x p.1 = QFFormula.evalVar reg x p.2)))
      (nestedFstLit p.1 p.2
        (decide ((QFFormula.evalVar reg x p.1).1 = (QFFormula.evalVar reg x p.2).1))))

theorem evalTotal_nestedTypeFormula [DecidableEq Atom₁] [DecidableEq Atom₂] {n : ℕ}
    (reg reg' : Fin n → Atom₁ × Atom₂) (x x' : Atom₁ × Atom₂) :
    QFFormula.evalTotal (nestedEqStructure Atom₁ Atom₂) reg' x' (nestedTypeFormula reg x) ↔
      ∀ u v : Option (Fin n),
        (QFFormula.evalVar reg' x' u = QFFormula.evalVar reg' x' v ↔
          QFFormula.evalVar reg x u = QFFormula.evalVar reg x v) ∧
        ((QFFormula.evalVar reg' x' u).1 = (QFFormula.evalVar reg' x' v).1 ↔
          (QFFormula.evalVar reg x u).1 = (QFFormula.evalVar reg x v).1) := by
  rw [nestedTypeFormula, QFFormula.evalTotal_bigAnd]
  constructor
  · intro h u v
    have hmem := h _ (List.mem_map.mpr ⟨(u, v), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
    obtain ⟨h₁, h₂⟩ := hmem
    rw [evalTotal_nestedEqLit, decide_eq_true_iff] at h₁
    rw [evalTotal_nestedFstLit, decide_eq_true_iff] at h₂
    exact ⟨h₁, h₂⟩
  · intro h φ hφ
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hφ
    refine ⟨?_, ?_⟩
    · rw [evalTotal_nestedEqLit, decide_eq_true_iff]
      exact (h p.1 p.2).1
    · rw [evalTotal_nestedFstLit, decide_eq_true_iff]
      exact (h p.1 p.2).2

/-- Nested equality atoms have quantifier-free orbit guards: the orbit of `(reg, x)` is defined by
its quantifier-free type in `=` and `=₁`. -/
theorem qfOrbitGuards_nestedEqStructure (Atom₁ Atom₂ : Type*) :
    QFOrbitGuards (nestedEqStructure Atom₁ Atom₂) := by
  classical
  intro n reg x
  refine ⟨nestedTypeFormula reg x, fun reg' x' => ?_⟩
  rw [evalTotal_nestedTypeFormula]
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := exists_relAut_of_eq_iff (QFFormula.evalVar reg x)
      (QFFormula.evalVar reg' x') (fun u v => (h u v).1.symm) fun u v => (h u v).2.symm
    exact ⟨π, funext fun i => congrFun hπ (some i), congrFun hπ none⟩
  · rintro ⟨π, rfl, rfl⟩ u v
    have hvar : ∀ w, QFFormula.evalVar (π • reg) (π • x) w = π • QFFormula.evalVar reg x w := by
      intro w
      cases w <;> rfl
    rw [hvar, hvar]
    exact RelAut.eq_iff_and_fst_eq_iff π _ _

/-! ### Well-quasi-ordering of finite labeled substructures -/

/-- The label-count vector of the `=₁`-class `a` in a finite labeled substructure: for each label
`x`, the number of elements of the carrier with first coordinate `a` and label `x`. -/
noncomputable def nestedLabelCount {X : Type*} (B : LabeledSubstructure (Atom₁ × Atom₂) X)
    (a : Atom₁) : X → ℕ :=
  fun x => Nat.card {p : ↥B.carrier // p.1.1 = a ∧ B.label p = x}

/-- Label-preserving injections exist as soon as every label is used at most as often. -/
private theorem exists_injective_label_of_card_le {S T X : Type*} [Finite S] [Finite T]
    (ℓ : S → X) (ℓ' : T → X) (h : ∀ x, Nat.card {s // ℓ s = x} ≤ Nat.card {t // ℓ' t = x}) :
    ∃ f : S → T, Function.Injective f ∧ ∀ s, ℓ' (f s) = ℓ s := by
  classical
  have he : ∀ x, Nonempty ({s // ℓ s = x} ↪ {t // ℓ' t = x}) := by
    intro x
    let _ := Fintype.ofFinite S
    let _ := Fintype.ofFinite T
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Nat.card_eq_fintype_card] using h x
  let e := fun x => (he x).some
  refine ⟨(Equiv.sigmaFiberEquiv ℓ') ∘ Sigma.map id (fun x => e x) ∘
    (Equiv.sigmaFiberEquiv ℓ).symm, ?_, fun s => (e (ℓ s) ⟨s, rfl⟩).2⟩
  exact (Equiv.injective _).comp
    ((Function.injective_id.sigma_map fun x => (e x).injective).comp (Equiv.injective _))

/-- **Embedding criterion**: if the touched `=₁`-classes of `B` map injectively to classes of `C`
with pointwise larger label-count vectors, then `B` embeds into `C` by an automorphism. -/
theorem embeds_of_nestedLabelCount_le {X : Type*} (B C : LabeledSubstructure (Atom₁ × Atom₂) X)
    (f : Atom₁ → Atom₁) (hf : Set.InjOn f (Prod.fst '' (B.carrier : Set (Atom₁ × Atom₂))))
    (hcnt : ∀ a ∈ Prod.fst '' (B.carrier : Set (Atom₁ × Atom₂)),
      nestedLabelCount B a ≤ nestedLabelCount C (f a)) :
    Embeds (G := RelAut (nestedEqStructure Atom₁ Atom₂)) B C := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_eq_iff (fun p : ↥B.carrier => p.1.1)
    (fun p => f p.1.1) fun p q =>
      ⟨congrArg f, fun h => hf ⟨p.1, p.2, rfl⟩ ⟨q.1, q.2, rfl⟩ h⟩
  have hfib : ∀ a, ∃ g : {p : ↥B.carrier // p.1.1 = a} → {q : ↥C.carrier // q.1.1 = f a},
      Function.Injective g ∧ ∀ s, C.label (g s).1 = B.label s.1 := by
    intro a
    refine exists_injective_label_of_card_le (fun s : {p : ↥B.carrier // p.1.1 = a} => B.label s.1)
      (fun t : {q : ↥C.carrier // q.1.1 = f a} => C.label t.1) fun x => ?_
    by_cases ha : a ∈ Prod.fst '' (B.carrier : Set (Atom₁ × Atom₂))
    · rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun p : ↥B.carrier => p.1.1 = a)
        fun p => B.label p = x), Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun q : ↥C.carrier => q.1.1 = f a) fun q => C.label q = x)]
      exact hcnt a ha x
    · have : IsEmpty {s : {p : ↥B.carrier // p.1.1 = a} // B.label s.1 = x} :=
        ⟨fun s => ha ⟨s.1.1.1, s.1.1.2, s.1.2⟩⟩
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _
  choose g hg hglab using hfib
  have hτ : ∀ a, ∃ τ : Equiv.Perm Atom₂,
      ∀ s : {p : ↥B.carrier // p.1.1 = a}, τ s.1.1.2 = (g a s).1.1.2 := by
    intro a
    refine exists_perm_of_eq_iff _ _ fun s s' => ?_
    have h₁ : s.1.1.2 = s'.1.1.2 ↔ s = s' :=
      ⟨fun h => Subtype.ext (Subtype.ext (Prod.ext (s.2.trans s'.2.symm) h)),
        fun h => h ▸ rfl⟩
    have h₂ : (g a s).1.1.2 = (g a s').1.1.2 ↔ g a s = g a s' :=
      ⟨fun h => Subtype.ext (Subtype.ext (Prod.ext ((g a s).2.trans (g a s').2.symm) h)),
        fun h => h ▸ rfl⟩
    rw [h₁, h₂]
    exact (hg a).eq_iff.symm
  choose τ hτ using hτ
  have hπ : ∀ b (hb : b ∈ B.carrier),
      RelAut.ofWreath σ τ • b = (g b.1 ⟨⟨b, hb⟩, rfl⟩).1.1 := by
    intro b hb
    rw [RelAut.ofWreath_smul]
    refine Prod.ext ?_ ?_
    · exact (hσ ⟨b, hb⟩).trans (g b.1 ⟨⟨b, hb⟩, rfl⟩).2.symm
    · exact hτ b.1 ⟨⟨b, hb⟩, rfl⟩
  refine ⟨RelAut.ofWreath σ τ, fun b hb => ?_, fun b hb => ?_⟩
  · rw [hπ b hb]
    exact (g b.1 ⟨⟨b, hb⟩, rfl⟩).1.2
  · have hsub : (⟨RelAut.ofWreath σ τ • b, hπ b hb ▸ (g b.1 ⟨⟨b, hb⟩, rfl⟩).1.2⟩ :
        ↥C.carrier) = (g b.1 ⟨⟨b, hb⟩, rfl⟩).1 := Subtype.ext (hπ b hb)
    rw [hsub, hglab]

/-- An embedding of a sublist witness: `SublistForall₂ R l₁ l₂` yields an injection of positions
along which `R` holds. -/
private theorem exists_fin_injective_of_sublistForall₂ {α : Type*} {R : α → α → Prop}
    {l₁ l₂ : List α}
    (h : List.SublistForall₂ R l₁ l₂) :
    ∃ g : Fin l₁.length → Fin l₂.length, Function.Injective g ∧ ∀ k, R l₁[k] l₂[g k] := by
  induction h with
  | nil => exact ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
  | @cons a₁ a₂ l₁ l₂ hr _ ih =>
    obtain ⟨g, hg, hR⟩ := ih
    refine ⟨Fin.cons (0 : Fin (l₂.length + 1)) (Fin.succ ∘ g), ?_, ?_⟩
    · exact Fin.cons_injective_iff.mpr
        ⟨fun ⟨k, hk⟩ => Fin.succ_ne_zero _ hk, (Fin.succ_injective _).comp hg⟩
    · intro k
      refine Fin.cases ?_ (fun k => ?_) k
      · simpa using hr
      · simpa using hR k
  | cons_right _ ih =>
    obtain ⟨g, hg, hR⟩ := ih
    exact ⟨Fin.succ ∘ g, (Fin.succ_injective _).comp hg, fun k => by simpa using hR k⟩

/-- **Nested equality atoms admit WQO.** Over any fixed finite label set `X`, the finite
`X`-labeled substructures of `nestedEqStructure Atom₁ Atom₂` are well-quasi-ordered: Dickson's
lemma well-quasi-orders the `=₁`-class label-count vectors and Higman's lemma lifts this to lists
of touched classes.

Source: B. Klin, S. Lasota and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
Deterministic, for Data Languages* (FoSSaCS 2021), §4. -/
theorem admitsWQO_nestedEqStructure (Atom₁ Atom₂ : Type*) :
    AdmitsWQO (nestedEqStructure Atom₁ Atom₂) := by
  classical
  intro X _ seq
  let _ := Fintype.ofFinite X
  let C : ℕ → Finset Atom₁ := fun n => (seq n).carrier.image Prod.fst
  let enum : ∀ n, Fin (C n).card → Atom₁ := fun n k => ((C n).equivFin.symm k).1
  let word : ℕ → List (X → ℕ) := fun n =>
    List.ofFn fun k => nestedLabelCount (seq n) (enum n k)
  have hpwo : {l : List (X → ℕ) | ∀ x ∈ l, x ∈ (Set.univ : Set (X → ℕ))}.PartiallyWellOrderedOn
      (List.SublistForall₂ (· ≤ ·)) :=
    Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ _
      (Set.partiallyWellOrderedOn_of_wellQuasiOrdered wellQuasiOrdered_le _)
  obtain ⟨i, j, hij, hsub⟩ := hpwo.exists_lt (f := word) (fun n x _ => Set.mem_univ x)
  obtain ⟨g, hg, hle⟩ := exists_fin_injective_of_sublistForall₂ hsub
  refine ⟨i, j, hij, ?_⟩
  have hlen : ∀ n, (word n).length = (C n).card := fun n => List.length_ofFn
  let k₀ : ∀ a, a ∈ C i → Fin (word i).length := fun a ha =>
    Fin.cast (hlen i).symm ((C i).equivFin ⟨a, ha⟩)
  let f : Atom₁ → Atom₁ := fun a =>
    if ha : a ∈ C i then enum j (Fin.cast (hlen j) (g (k₀ a ha))) else a
  have hmemC : ∀ a ∈ Prod.fst '' ((seq i).carrier : Set (Atom₁ × Atom₂)), a ∈ C i := by
    rintro a ⟨p, hp, rfl⟩
    exact Finset.mem_image_of_mem _ hp
  have henum : ∀ a (ha : a ∈ C i), enum i (Fin.cast (hlen i) (k₀ a ha)) = a := by
    intro a ha
    simp [enum, k₀]
  refine embeds_of_nestedLabelCount_le (seq i) (seq j) f ?_ ?_
  · intro a ha a' ha' hEq
    have ha₁ := hmemC a ha
    have ha₁' := hmemC a' ha'
    simp only [f, ha₁, ha₁', ↓reduceDIte, enum] at hEq
    have h1 := hg (Fin.cast_injective _ ((C j).equivFin.symm.injective (Subtype.ext hEq)))
    rw [← henum a ha₁, ← henum a' ha₁', h1]
  · intro a ha
    have ha₁ := hmemC a ha
    have h := hle (k₀ a ha₁)
    simp only [word, Fin.getElem_fin, List.getElem_ofFn] at h
    have e1 : enum i ⟨(k₀ a ha₁).1, by simp [k₀]⟩ = a := henum a ha₁
    rw [e1] at h
    simp only [f, ha₁, ↓reduceDIte]
    exact h

/-! ### Support intersection for permutations of an infinite type -/

/-- **Support intersection for permutations of an infinite type.** On an infinite type `α`, for
all finite sets `S` and `T` of atoms, every permutation fixing `S ∩ T` pointwise lies in the
subgroup generated by the pointwise stabilizers of `S` and of `T`. -/
theorem supportIntersection_perm {α : Type*} [Infinite α] :
    SupportIntersection (Equiv.Perm α) α := by
  classical
  intro S T π hπ
  set H := Subgroup.closure
    ({σ : Equiv.Perm α | ∀ a ∈ S, σ • a = a} ∪ {σ | ∀ a ∈ T, σ • a = a}) with hH
  suffices key : ∀ n (π : Equiv.Perm α), ((S \ T).filter fun a => π a ≠ a).card = n →
      (∀ a ∈ S, a ∈ T → π a = a) → π ∈ H from key _ π rfl hπ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro π hn hfix
  by_cases hM : ((S \ T).filter fun a => π a ≠ a) = ∅
  · refine Subgroup.subset_closure (Or.inl fun a ha => ?_)
    by_cases haT : a ∈ T
    · exact hfix a ha haT
    · by_contra hne
      have hmem : a ∈ (S \ T).filter fun a => π a ≠ a :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha, haT⟩, hne⟩
      rw [hM] at hmem
      exact Finset.notMem_empty _ hmem
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hM
  obtain ⟨haST, hπa⟩ := Finset.mem_filter.mp ha
  obtain ⟨haS, haT⟩ := Finset.mem_sdiff.mp haST
  have hcb : ∀ c, π c = c → c ≠ π a := by
    intro c hcπ h
    rw [h] at hcπ
    exact hπa (π.injective hcπ)
  have hρ : ∃ ρ ∈ H, ρ (π a) = a ∧ ∀ c ∈ S, π c = c → ρ c = c := by
    by_cases hbT : π a ∈ T
    · have hbS : π a ∉ S := fun hbS => hcb (π a) (hfix _ hbS hbT) rfl
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert (π a) (S ∪ T))
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
      obtain ⟨hzb, hzS, hzT⟩ := hz
      refine ⟨Equiv.swap a z * Equiv.swap z (π a), H.mul_mem ?_ ?_, ?_, ?_⟩
      · refine Subgroup.subset_closure (Or.inr fun c hc => ?_)
        exact Equiv.swap_apply_of_ne_of_ne (fun h => haT (h ▸ hc)) fun h => hzT (h ▸ hc)
      · refine Subgroup.subset_closure (Or.inl fun c hc => ?_)
        exact Equiv.swap_apply_of_ne_of_ne (fun h => hzS (h ▸ hc)) fun h => hbS (h ▸ hc)
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
      · intro c hc hcπ
        have hca : c ≠ a := fun h => hπa (h ▸ hcπ)
        have hcz : c ≠ z := fun h => hzS (h ▸ hc)
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hcz (hcb c hcπ),
          Equiv.swap_apply_of_ne_of_ne hca hcz]
    · refine ⟨Equiv.swap a (π a), Subgroup.subset_closure (Or.inr fun c hc => ?_),
        Equiv.swap_apply_right _ _, fun c _ hcπ => ?_⟩
      · exact Equiv.swap_apply_of_ne_of_ne (fun h => haT (h ▸ hc)) fun h => hbT (h ▸ hc)
      · exact Equiv.swap_apply_of_ne_of_ne (fun h => hπa (h ▸ hcπ)) (hcb c hcπ)
  obtain ⟨ρ, hρH, hρa, hρfix⟩ := hρ
  have hsub : ((S \ T).filter fun c => (ρ * π) c ≠ c) ⊆
      ((S \ T).filter fun c => π c ≠ c).erase a := by
    intro c hc
    obtain ⟨hcST, hc'⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hcST, fun hcπ => hc' ?_⟩⟩
    · rintro rfl
      exact hc' hρa
    · rw [Equiv.Perm.mul_apply, hcπ, hρfix c (Finset.mem_sdiff.mp hcST).1 hcπ]
  have hlt : ((S \ T).filter fun c => (ρ * π) c ≠ c).card < n :=
    hn ▸ lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem ha)
  have hmem := ih _ hlt (ρ * π) rfl fun c hcS hcT => by
    rw [Equiv.Perm.mul_apply, hfix c hcS hcT, hρfix c hcS (hfix c hcS hcT)]
  rw [← inv_mul_cancel_left ρ π]
  exact H.mul_mem (H.inv_mem hρH) hmem

/-! ### Failure of the support intersection property -/

/-- An automorphism fixing a pair fixes its `=₁`-class as a set. -/
theorem smul_fstClass_of_smul_eq (π : RelAut (nestedEqStructure Atom₁ Atom₂))
    (p : Atom₁ × Atom₂) (hp : π • p = p) :
    π • {q : Atom₁ × Atom₂ | q.1 = p.1} = {q | q.1 = p.1} := by
  ext q
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  have h := RelAut.fst_smul_eq_iff π (π⁻¹ • q) p
  rw [smul_inv_smul, hp] at h
  exact h.symm

/-- **Failure of support intersection on `ℕ × ℕ`.** The nested equality structure on `ℕ × ℕ` does
not satisfy `SupportIntersection`: `{p : ℕ × ℕ | p.1 = 0}` is supported by `{(0, 0)}` and by
`{(0, 1)}`, but not by their empty intersection.

Source: B. Klin, S. Lasota and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
Deterministic, for Data Languages* (FoSSaCS 2021), §5. -/
theorem not_supportIntersection_nestedEqStructure :
    ¬SupportIntersection (RelAut (nestedEqStructure ℕ ℕ)) (ℕ × ℕ) := by
  intro h
  have hsupp : ∀ c : ℕ, MulAction.Supports (RelAut (nestedEqStructure ℕ ℕ))
      (({(0, c)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) {q : ℕ × ℕ | q.1 = 0} := fun c π hπ =>
    smul_fstClass_of_smul_eq π (0, c) (hπ (by simp))
  have hinter := h.supports_inter (hsupp 0) (hsupp 1)
  have hE : ({(0, 0)} ∩ {(0, 1)} : Finset (ℕ × ℕ)) = ∅ := by decide
  rw [hE] at hinter
  let π : RelAut (nestedEqStructure ℕ ℕ) := RelAut.ofWreath (Equiv.swap 0 1) fun _ => 1
  have hfix : π • {q : ℕ × ℕ | q.1 = 0} = {q | q.1 = 0} := hinter π fun a ha => by simp at ha
  have hmem : π • ((0 : ℕ), (0 : ℕ)) ∈ π • {q : ℕ × ℕ | q.1 = 0} :=
    Set.smul_mem_smul_set (show ((0 : ℕ), (0 : ℕ)) ∈ {q : ℕ × ℕ | q.1 = 0} from rfl)
  rw [hfix] at hmem
  have h10 : (Equiv.swap (0 : ℕ) 1) 0 = 0 := hmem
  simp at h10

/-! ### Exact subsupports -/

section Subsupport

variable [DecidableEq Atom₁]

/-- The homomorphism sending `ρ : Equiv.Perm Atom₁` to the automorphism `(a, b) ↦ (ρ a, b)`. -/
def RelAut.wreathFstHom : Equiv.Perm Atom₁ →* RelAut (nestedEqStructure Atom₁ Atom₂) :=
  MonoidHom.mk' (fun ρ => RelAut.ofWreath ρ fun _ => 1) fun _ _ =>
    RelAut.ext (Equiv.ext fun _ => rfl)

/-- The homomorphism sending `ρ : Equiv.Perm Atom₂` to the automorphism that acts as `ρ` on the
`=₁`-class `a` and trivially on all other classes. -/
def RelAut.wreathFiberHom (a : Atom₁) :
    Equiv.Perm Atom₂ →* RelAut (nestedEqStructure Atom₁ Atom₂) :=
  MonoidHom.mk' (fun ρ => RelAut.ofWreath 1 (Pi.mulSingle a ρ)) fun ρ₁ ρ₂ =>
    RelAut.ext (Equiv.ext fun p => by
      change (p.1, (Pi.mulSingle a (ρ₁ * ρ₂) : Atom₁ → Equiv.Perm Atom₂) p.1 p.2) =
        (p.1, (Pi.mulSingle a ρ₁ : Atom₁ → Equiv.Perm Atom₂) p.1
          ((Pi.mulSingle a ρ₂ : Atom₁ → Equiv.Perm Atom₂) p.1 p.2))
      rw [Pi.mulSingle_mul]
      rfl)

/-- **Stabilizer generation for nested equality atoms.** Suppose `Atom₁` and `Atom₂` are infinite
and `U, S` are finite. Any automorphism fixing `U ∩ S` pointwise whose first-coordinate permutation
fixes every common `=₁`-class of `U` and `S` lies in the subgroup generated by the pointwise
stabilizers of `U` and of `S`. -/
theorem mem_closure_stabilizers_nestedEq [Infinite Atom₁] [Infinite Atom₂]
    (U S : Finset (Atom₁ × Atom₂)) (π : RelAut (nestedEqStructure Atom₁ Atom₂))
    (h₁ : ∀ p ∈ U, p ∈ S → π • p = p)
    (h₂ : ∀ a ∈ U.image Prod.fst, a ∈ S.image Prod.fst → RelAut.fstPerm π a = a) :
    π ∈ Subgroup.closure ({σ : RelAut (nestedEqStructure Atom₁ Atom₂) | ∀ p ∈ U, σ • p = p} ∪
      {σ | ∀ p ∈ S, σ • p = p}) := by
  classical
  set H := Subgroup.closure ({σ : RelAut (nestedEqStructure Atom₁ Atom₂) | ∀ p ∈ U, σ • p = p} ∪
      {σ | ∀ p ∈ S, σ • p = p}) with hH
  have hU : ∀ σ : RelAut (nestedEqStructure Atom₁ Atom₂), (∀ p ∈ U, σ • p = p) → σ ∈ H :=
    fun σ hσ => Subgroup.subset_closure (Or.inl hσ)
  have hS : ∀ σ : RelAut (nestedEqStructure Atom₁ Atom₂), (∀ p ∈ S, σ • p = p) → σ ∈ H :=
    fun σ hσ => Subgroup.subset_closure (Or.inr hσ)
  let fib : Finset (Atom₁ × Atom₂) → Atom₁ → Finset Atom₂ := fun V a =>
    (V.filter fun p => p.1 = a).image Prod.snd
  have mem_fib : ∀ V a b, b ∈ fib V a ↔ (a, b) ∈ V := by
    intro V a b
    simp only [fib, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨hp, rfl⟩, rfl⟩
      exact hp
    · exact fun h => ⟨(a, b), ⟨h, rfl⟩, rfl⟩
  have hlift₁ : ∀ ρ ∈ Subgroup.closure ({ρ : Equiv.Perm Atom₁ | ∀ a ∈ U.image Prod.fst, ρ • a = a}
      ∪ {ρ | ∀ a ∈ S.image Prod.fst, ρ • a = a}), RelAut.ofWreath ρ (fun _ => 1) ∈ H := by
    intro ρ hρ
    refine (Subgroup.closure_le (H.comap RelAut.wreathFstHom)).mpr ?_ hρ
    rintro ρ (hρ | hρ)
    · exact hU _ fun p hp => Prod.ext (hρ p.1 (Finset.mem_image_of_mem _ hp)) rfl
    · exact hS _ fun p hp => Prod.ext (hρ p.1 (Finset.mem_image_of_mem _ hp)) rfl
  have hlift₂ : ∀ a, ∀ ρ ∈ Subgroup.closure ({ρ : Equiv.Perm Atom₂ | ∀ b ∈ fib U a, ρ • b = b}
      ∪ {ρ | ∀ b ∈ fib S a, ρ • b = b}), RelAut.ofWreath 1 (Pi.mulSingle a ρ) ∈ H := by
    intro a ρ hρ
    refine (Subgroup.closure_le (H.comap (RelAut.wreathFiberHom a))).mpr ?_ hρ
    have hgen : ∀ (V : Finset (Atom₁ × Atom₂)) (ρ : Equiv.Perm Atom₂),
        (∀ b ∈ fib V a, ρ • b = b) → ∀ p ∈ V, RelAut.wreathFiberHom a ρ • p = p := by
      intro V ρ hρ p hp
      refine Prod.ext rfl ?_
      change (Pi.mulSingle a ρ : Atom₁ → Equiv.Perm Atom₂) p.1 p.2 = p.2
      by_cases hpa : p.1 = a
      · rw [hpa, Pi.mulSingle_eq_same]
        exact hρ p.2 ((mem_fib V a p.2).mpr (hpa ▸ hp))
      · rw [Pi.mulSingle_eq_of_ne hpa]
        rfl
    rintro ρ (hρ | hρ)
    · exact hU _ (hgen U ρ hρ)
    · exact hS _ (hgen S ρ hρ)
  have hfib : ∀ (F : Finset Atom₁) (τ : Atom₁ → Equiv.Perm Atom₂),
      (∀ a, ∀ b ∈ fib U a, b ∈ fib S a → τ a b = b) →
      (∀ a ∈ U.image Prod.fst, a ∉ F → τ a = 1) → RelAut.ofWreath 1 τ ∈ H := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro τ _ hout
      refine hU _ fun p hp => ?_
      rw [RelAut.ofWreath_smul, hout p.1 (Finset.mem_image_of_mem _ hp) (Finset.notMem_empty _)]
      rfl
    | insert a F _ ih =>
      intro τ hτ hout
      have hdecomp : RelAut.ofWreath 1 τ = RelAut.ofWreath 1 (Pi.mulSingle a (τ a)) *
          RelAut.ofWreath 1 (Function.update τ a 1) := by
        rw [RelAut.ofWreath_mul, mul_one]
        congr 1
        funext a'
        by_cases h : a' = a
        · subst h
          simp
        · simp [h]
      rw [hdecomp]
      refine H.mul_mem (hlift₂ a _ (supportIntersection_perm _ _ _ fun b hbU hbS =>
        hτ a b hbU hbS)) (ih _ ?_ ?_)
      · intro a' b hbU hbS
        by_cases h : a' = a
        · subst h
          simp
        · rw [Function.update_of_ne h]
          exact hτ a' b hbU hbS
      · intro a' ha' haF'
        by_cases h : a' = a
        · subst h
          simp
        · rw [Function.update_of_ne h]
          exact hout a' ha' (by simp [h, haF'])
  have hσ : RelAut.ofWreath (RelAut.fstPerm π) (fun _ => 1) ∈ H :=
    hlift₁ _ (supportIntersection_perm _ _ _ h₂)
  have hτ : RelAut.ofWreath 1 (RelAut.sndPerm π) ∈ H := by
    refine hfib (U.image Prod.fst) _ (fun a b hbU hbS => ?_) fun a ha haF => absurd ha haF
    rw [RelAut.sndPerm_apply, h₁ _ ((mem_fib U a b).mp hbU) ((mem_fib S a b).mp hbS)]
  have hπ : π = RelAut.ofWreath (RelAut.fstPerm π) (fun _ => 1) *
      RelAut.ofWreath 1 (RelAut.sndPerm π) := by
    refine (RelAut.eq_ofWreath π).trans ?_
    rw [RelAut.ofWreath_mul, mul_one]
    congr 1
  rw [hπ]
  exact H.mul_mem hσ hτ

end Subsupport

/-- **Bounded subsupports for nested equality atoms.** Suppose `Atom₁` and `Atom₂` are infinite
and `U, S` are finite. Given that `U` and `S` both support `x`, there exists `S' ⊆ S` with
`S'.card ≤ U.card` that also supports `x`.

Source: B. Klin, S. Lasota and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
Deterministic, for Data Languages* (FoSSaCS 2021), §5. -/
theorem exists_subsupport_nestedEqStructure {Atom₁ Atom₂ X : Type*}
    [Infinite Atom₁] [Infinite Atom₂] [MulAction (RelAut (nestedEqStructure Atom₁ Atom₂)) X]
    (x : X) (U S : Finset (Atom₁ × Atom₂))
    (hU : MulAction.Supports (RelAut (nestedEqStructure Atom₁ Atom₂)) (U : Set (Atom₁ × Atom₂)) x)
    (hS : MulAction.Supports (RelAut (nestedEqStructure Atom₁ Atom₂)) (S : Set (Atom₁ × Atom₂)) x) :
    ∃ S' ⊆ S, S'.card ≤ U.card ∧
      MulAction.Supports (RelAut (nestedEqStructure Atom₁ Atom₂)) (S' : Set (Atom₁ × Atom₂)) x := by
  classical
  set R := (U.image Prod.fst ∩ S.image Prod.fst) \ (U ∩ S).image Prod.fst with hR
  have hrep : ∀ a ∈ R, ∃ p, p ∈ S ∧ p.1 = a := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).2
    exact ⟨p, hp, rfl⟩
  choose rep hrepS hrep1 using hrep
  refine ⟨(U ∩ S) ∪ R.attach.image (fun a => rep a.1 a.2), ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Finset.mem_inter.mp hp).2
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hp
      exact hrepS _ _
  · have hRU : R.card ≤ (U \ S).card := by
      refine Finset.card_le_card_of_surjOn Prod.fst fun a ha => ?_
      obtain ⟨haUS, haI⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp haUS).1
      exact ⟨p, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hp, fun hpS =>
        haI (Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hp, hpS⟩))⟩), rfl⟩
    calc _ ≤ (U ∩ S).card + (R.attach.image fun a => rep a.1 a.2).card :=
          Finset.card_union_le _ _
      _ ≤ (U ∩ S).card + R.card := by
          gcongr
          exact Finset.card_image_le.trans Finset.card_attach.le
      _ ≤ (U ∩ S).card + (U \ S).card := by gcongr
      _ = U.card := by rw [add_comm, Finset.card_sdiff_add_card_inter]
  · intro π hπ
    have h₁ : ∀ p ∈ U, p ∈ S → π • p = p := fun p hpU hpS =>
      hπ (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpU, hpS⟩)))
    have h₂ : ∀ a ∈ U.image Prod.fst, a ∈ S.image Prod.fst → RelAut.fstPerm π a = a := by
      intro a haU haS
      by_cases haI : a ∈ (U ∩ S).image Prod.fst
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp haI
        rw [RelAut.fstPerm_apply π p.1 p.2, Prod.mk.eta,
          h₁ p (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hp).2]
      · have haR : a ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨haU, haS⟩, haI⟩
        have hfix : π • rep a haR = rep a haR := hπ (Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨a, haR⟩, Finset.mem_attach _ _, rfl⟩)))
        have h := RelAut.fstPerm_apply π (rep a haR).1 (rep a haR).2
        rw [Prod.mk.eta, hfix, hrep1] at h
        exact h
    have hmem := mem_closure_stabilizers_nestedEq U S π h₁ h₂
    clear hπ h₁ h₂
    induction hmem using Subgroup.closure_induction with
    | mem σ hσ =>
      rcases hσ with hσ | hσ
      · exact hU σ fun {a} ha => hσ a (Finset.mem_coe.mp ha)
      · exact hS σ fun {a} ha => hσ a (Finset.mem_coe.mp ha)
    | one => exact one_smul _ x
    | mul σ τ _ _ ih₁ ih₂ => rw [mul_smul, ih₂, ih₁]
    | inv σ _ ih => rw [inv_smul_eq_iff, ih]

/-! ### Theorems 2 and 3 over nested equality atoms -/

/-- **Theorem 2 (Myhill–Nerode collapse) over nested equality atoms**: if a data language and its
complement are both recognized by one-register nondeterministic automata over
`(Atom₁ × Atom₂, =₁, =)`, then its Myhill–Nerode quotient is orbit-finite. -/
theorem oneNra_and_coOneNra_imp_orbitFinite_nerodeClass_nestedEq {S : Type*}
    {L : Language (S × (Atom₁ × Atom₂))}
    (hL : IsOneNRARecognizable (nestedEqStructure Atom₁ Atom₂) L)
    (hLc : IsOneNRARecognizable (nestedEqStructure Atom₁ Atom₂) Lᶜ) :
    ∃ hEqv : IsEquivariantLang (RelAut (nestedEqStructure Atom₁ Atom₂)) L,
      OrbitFinite (RelAut (nestedEqStructure Atom₁ Atom₂)) (Atom₁ × Atom₂)
        (Set.univ : Set (DataNerodeClass L hEqv)) :=
  oneNra_and_coOneNra_imp_orbitFinite_nerodeClass (admitsWQO_nestedEqStructure Atom₁ Atom₂) hL hLc

/-- **Theorem 3 (forward direction) over nested equality atoms**: every language recognized by a
deterministic register automaton over `(Atom₁ × Atom₂, =₁, =)` has an orbit-finite
Myhill–Nerode quotient. -/
theorem orbitFinite_nerodeClass_of_dra_nestedEq {S : Type*} {L : Language (S × (Atom₁ × Atom₂))}
    (hDRA : IsDRARecognizable (nestedEqStructure Atom₁ Atom₂) L) :
    ∃ hL : IsEquivariantLang (RelAut (nestedEqStructure Atom₁ Atom₂)) L,
      OrbitFinite (RelAut (nestedEqStructure Atom₁ Atom₂)) (Atom₁ × Atom₂)
        (Set.univ : Set (DataNerodeClass L hL)) :=
  orbitFinite_nerodeClass_of_dra (oligomorphic_nestedEqStructure Atom₁ Atom₂) hDRA

end Cslib.Automata.Register
