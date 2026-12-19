/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.HierarchicalEqualityAtoms
public import CSLibExt.Computability.Automata.Register.NestedEqualitySplits

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Inductive `DclSystem` and multi-register `DRA = NRA ∩ co-NRA` at every finite depth

Building on `HierarchicalEqualityAtoms`, this module constructs the `(d + 1)`-sorted imaginary tree
domain `HierImag Atom d` and its `DclSystem` (`dclSystem_hierEq Atom d`) by induction on `d : ℕ`,
and proves, for every finite-depth equivalence hierarchy `(Atom^(d+1), =₁, …, =_d, =)`, the
orbit-finite Myhill–Nerode characterization of deterministic recognizability and multi-register
`DRA = NRA ∩ co-NRA`. As a partial result, this is a restricted case (finite-depth hierarchical
equality atoms) of the deterministic-collapse question `NRA ∩ co-NRA = DRA` for register automata,
related to Klin, Lasota and Toruńczyk (FoSSaCS 2021).

## Main definitions

* `HierImag Atom d`, `hierLeaf`: the `(d + 1)`-sorted imaginary tree domain and leaf embedding.
* `dclSystem_hierEq Atom d`: the inductive `DclSystem` over `RelAut (hierEqStructure Atom d)`.

## Main results

* `draRecognizable_iff_orbitFinite_nerodeClass_hierEq`: orbit-finite Myhill–Nerode
  characterization of deterministic recognizability at every finite depth `d`.
* `nra_and_coNra_imp_dra_hierEq`, `draRecognizable_iff_nra_and_coNra_hierEq`,
  `nra_and_coNra_imp_dra_hierEq_nat`: **`DRA = NRA ∩ co-NRA`** for
  arbitrary multi-register automata at every finite depth `d : ℕ`.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Inductive `DclSystem` and multi-register `DRA = NRA ∩ co-NRA` at every depth -/

/-- `(d + 1)`-sorted imaginary tree domain for `hierEqStructure Atom d`:
`.zero a` at depth `0`, and `.inl a` (top-level class) or `.inr a u` (subtree element in class `a`)
at depth `d + 1`. -/
inductive HierImag (Atom : Type*) : ℕ → Type _
  /-- Atom at depth `0`. -/
  | zero (a : Atom) : HierImag Atom 0
  /-- Top-level equivalence class `a` at depth `d + 1`. -/
  | inl {d : ℕ} (a : Atom) : HierImag Atom (d + 1)
  /-- Subtree imaginary element `u` inside top-level class `a` at depth `d + 1`. -/
  | inr {d : ℕ} (a : Atom) (u : HierImag Atom d) : HierImag Atom (d + 1)
  deriving DecidableEq

/-- For a nonempty atom type, the action of `RelAut (hierEqStructure Atom d)` on `HierImag Atom d`,
defined recursively through `hierFstPerm` and `hierSndPerm`. -/
noncomputable def hierImagSmul {Atom : Type*} [Nonempty Atom] :
    ∀ {d : ℕ}, RelAut (hierEqStructure Atom d) → HierImag Atom d → HierImag Atom d
  | 0, π, .zero a => .zero ((hierAutZeroEquiv Atom π) a)
  | _ + 1, π, .inl a => .inl (hierFstPerm π a)
  | _ + 1, π, .inr a u => .inr (hierFstPerm π a) (hierImagSmul (hierSndPerm π a) u)

theorem hierImagSmul_one {Atom : Type*} [Nonempty Atom] :
    ∀ {d : ℕ} (u : HierImag Atom d), hierImagSmul 1 u = u
  | 0, .zero _ => rfl
  | _ + 1, .inl _ => rfl
  | _ + 1, .inr _ u => congrArg (HierImag.inr _) (hierImagSmul_one u)

theorem hierImagSmul_mul {Atom : Type*} [Nonempty Atom] :
    ∀ {d : ℕ} (π ρ : RelAut (hierEqStructure Atom d)) (u : HierImag Atom d),
      hierImagSmul (π * ρ) u = hierImagSmul π (hierImagSmul ρ u)
  | 0, _, _, .zero _ => rfl
  | _ + 1, π, ρ, .inl a => by
    change HierImag.inl (hierFstPerm (π * ρ) a) = HierImag.inl (hierFstPerm π (hierFstPerm ρ a))
    rw [hierFstPerm_mul]; rfl
  | _ + 1, π, ρ, .inr a u => by
    have hmul_snd : hierSndPerm (π * ρ) a =
        hierSndPerm π (hierFstPerm ρ a) * hierSndPerm ρ a := by
      refine RelAut.ext (Equiv.ext fun x => ?_)
      have h1 := smul_eq_hierWreath (π * ρ) a x
      rw [mul_smul, smul_eq_hierWreath ρ a x,
        smul_eq_hierWreath π (hierFstPerm ρ a) (hierSndPerm ρ a • x)] at h1
      exact (Prod.mk.inj h1).2.symm
    change HierImag.inr (hierFstPerm (π * ρ) a) (hierImagSmul (hierSndPerm (π * ρ) a) u) =
      HierImag.inr (hierFstPerm π (hierFstPerm ρ a))
        (hierImagSmul (hierSndPerm π (hierFstPerm ρ a)) (hierImagSmul (hierSndPerm ρ a) u))
    rw [hierFstPerm_mul, hmul_snd, hierImagSmul_mul]
    rfl

-- `no_index` wildcards the implicit carrier slot of `RelAut` in the discrimination tree so
-- `HierAtom` reduction at numerals (`0`, `2`) still matches this single `d`-parametric instance.
noncomputable instance instMulActionHierImag (Atom : Type*) [Nonempty Atom] (d : ℕ) :
    @MulAction (@RelAut (HierEqSig d) (no_index (HierAtom Atom d)) (hierEqStructure Atom d))
      (HierImag Atom d) _ where
  smul := hierImagSmul
  one_smul := hierImagSmul_one
  mul_smul := hierImagSmul_mul

@[simp]
theorem hierImag_smul_zero {Atom : Type*} [Nonempty Atom]
    (π : RelAut (hierEqStructure Atom 0)) (a : Atom) :
    π • HierImag.zero a = HierImag.zero ((hierAutZeroEquiv Atom π) a) := rfl

@[simp]
theorem hierImag_smul_inl {Atom : Type*} [Nonempty Atom] {d : ℕ}
    (π : RelAut (hierEqStructure Atom (d + 1))) (a : Atom) :
    π • (HierImag.inl a : HierImag Atom (d + 1)) = HierImag.inl (hierFstPerm π a) := rfl

@[simp]
theorem hierImag_smul_inr {Atom : Type*} [Nonempty Atom] {d : ℕ}
    (π : RelAut (hierEqStructure Atom (d + 1))) (a : Atom) (u : HierImag Atom d) :
    π • HierImag.inr a u = HierImag.inr (hierFstPerm π a) (hierSndPerm π a • u) := rfl

/-- Embedding real atoms `HierAtom Atom d` as leaves of `HierImag Atom d`. -/
def hierLeaf {Atom : Type*} : ∀ {d : ℕ}, HierAtom Atom d → HierImag Atom d
  | 0, a => .zero a
  | d + 1, (a, x) => .inr a (hierLeaf (d := d) x)

theorem hierLeaf_smul {Atom : Type*} [Nonempty Atom] :
    ∀ {d : ℕ} (π : RelAut (hierEqStructure Atom d)) (x : HierAtom Atom d),
      hierLeaf (π • x) = π • hierLeaf x
  | 0, _, _ => rfl
  | _ + 1, π, (a, x) => by
    rw [smul_eq_hierWreath π a x, hierLeaf, hierLeaf, hierImag_smul_inr, hierLeaf_smul]

theorem hierLeaf_injective {Atom : Type*} :
    ∀ {d : ℕ}, Function.Injective (hierLeaf (Atom := Atom) (d := d))
  | 0 => fun _ _ h => HierImag.zero.inj h
  | _ + 1 => fun ⟨_, _⟩ ⟨_, _⟩ h =>
    Prod.ext (HierImag.inr.inj h).1 (hierLeaf_injective (HierImag.inr.inj h).2)

/-- **Inductive `DclSystem` for finite-depth hierarchical equality structures.** For infinite
decidable `Atom` and every depth `d : ℕ`, `RelAut (hierEqStructure Atom d)` forms a `DclSystem`
over `HierImag Atom d`. -/
noncomputable def dclSystem_hierEq (Atom : Type*) [Infinite Atom] [DecidableEq Atom] :
    ∀ d : ℕ, DclSystem (RelAut (hierEqStructure Atom d)) (HierImag Atom d)
  | 0 =>
    let unzero : HierImag Atom 0 → Atom | .zero a => a
    { dcl := fun u => {u}
      mem_dcl_self := Finset.mem_singleton_self
      dcl_subset_of_mem := fun h => by rw [Finset.mem_singleton.mp h]
      dcl_smul := fun g u => by cases u; ext w; cases w; simp [eq_comm]
      smul_eq_of_mem_dcl := fun hg hv => by rw [Finset.mem_singleton.mp hv]; exact hg
      support_inter := fun {U S} _ _ g hg => by
        have hcl := (DclSystem.ofPerm Atom).support_inter
          (U := U.image unzero) (S := S.image unzero)
          (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
          (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
          (hierAutZeroEquiv Atom g) fun a haU haS => by
            obtain ⟨⟨a₁⟩, hu₁, rfl⟩ := Finset.mem_image.mp haU
            obtain ⟨⟨a₂⟩, hu₂, hEq⟩ := Finset.mem_image.mp haS
            dsimp only [unzero] at hEq; subst hEq
            exact HierImag.zero.inj (hg _ hu₁ hu₂)
        let H := Subgroup.closure
          ({σ : RelAut (hierEqStructure Atom 0) | ∀ u ∈ U, σ • u = u} ∪
            {σ | ∀ u ∈ S, σ • u = u})
        have hm := (Subgroup.closure_le (H.comap (hierAutZeroEquiv Atom).symm.toMonoidHom)).mpr
          (by
            rintro ρ (hρ | hρ)
            · refine Subgroup.subset_closure (Or.inl fun u hu => ?_)
              cases u with | zero a =>
                exact congrArg HierImag.zero (hρ a (Finset.mem_image_of_mem unzero hu))
            · refine Subgroup.subset_closure (Or.inr fun u hu => ?_)
              cases u with | zero a =>
                exact congrArg HierImag.zero (hρ a (Finset.mem_image_of_mem unzero hu))) hcl
        have hid : (hierAutZeroEquiv Atom).symm (hierAutZeroEquiv Atom g) = g :=
          (hierAutZeroEquiv Atom).symm_apply_apply g
        change (hierAutZeroEquiv Atom).symm (hierAutZeroEquiv Atom g) ∈ H at hm
        rwa [hid] at hm
      exists_fresh := fun {C A B} _ _ _ => by
        obtain ⟨σ, hσC, hσdisj⟩ := (DclSystem.ofPerm Atom).exists_fresh
          (C := C.image unzero) (A := A.image unzero) (B := B.image unzero)
          (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
          (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
          (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
        refine ⟨(hierAutZeroEquiv Atom).symm σ, fun c hc => ?_,
          Finset.disjoint_left.mpr fun v hv hvB => ?_⟩
        · cases c with | zero a =>
            exact congrArg HierImag.zero (hσC a (Finset.mem_image_of_mem unzero hc))
        · obtain ⟨⟨a⟩, haAC, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨haA, haC⟩ := Finset.mem_sdiff.mp haAC
          obtain ⟨hvBm, hvCm⟩ := Finset.mem_sdiff.mp hvB
          have ha_img : a ∈ A.image unzero \ C.image unzero := Finset.mem_sdiff.mpr
            ⟨Finset.mem_image_of_mem unzero haA, fun h => by
              obtain ⟨⟨c⟩, hc, hEq⟩ := Finset.mem_image.mp h
              dsimp only [unzero] at hEq; subst hEq; exact haC hc⟩
          have hσa_img : σ • a ∈ B.image unzero \ C.image unzero := Finset.mem_sdiff.mpr
            ⟨Finset.mem_image_of_mem unzero hvBm, fun h => by
              obtain ⟨⟨c⟩, hc, hEq⟩ := Finset.mem_image.mp h
              change c = σ a at hEq
              subst hEq
              exact hvCm hc⟩
          exact Finset.disjoint_left.mp hσdisj (Finset.mem_image_of_mem _ ha_img) hσa_img
      exists_fixing_eq_of_agree := fun {B A} _ _ g₁ g₂ hagree => by
        obtain ⟨σ, hσB, hσA⟩ := (DclSystem.ofPerm Atom).exists_fixing_eq_of_agree
          (B := B.image unzero) (A := A.image unzero)
          (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
          (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
          (hierAutZeroEquiv Atom g₁) (hierAutZeroEquiv Atom g₂) fun a ha => by
            obtain ⟨⟨a'⟩, haA, rfl⟩ := Finset.mem_image.mp ha
            have h := hagree (.zero a') haA
            have hmB : ∀ b : Atom, b ∈ B.image unzero ↔ HierImag.zero b ∈ B := fun b =>
              ⟨fun hb => by obtain ⟨⟨c⟩, hc, rfl⟩ := Finset.mem_image.mp hb; exact hc,
               fun hb => Finset.mem_image_of_mem unzero hb⟩
            exact ⟨(hmB _).trans (h.1.trans (hmB _).symm),
              fun hb => HierImag.zero.inj (h.2 ((hmB _).mp hb))⟩
        refine ⟨(hierAutZeroEquiv Atom).symm σ, fun b hb => ?_, fun u hu => ?_⟩
        · cases b with | zero a =>
            exact congrArg HierImag.zero (hσB a (Finset.mem_image_of_mem unzero hb))
        · cases u with | zero a =>
            exact congrArg HierImag.zero (hσA a (Finset.mem_image_of_mem unzero hu))
      univBound := id
      exists_universal := fun N => by
        obtain ⟨S₀, _, hS₀c, hS₀u⟩ := (DclSystem.ofPerm Atom).exists_universal N
        refine ⟨S₀.image HierImag.zero,
          fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu,
          Finset.card_image_le.trans hS₀c, fun S _ hSc => ?_⟩
        obtain ⟨σ, hσ⟩ := hS₀u (S.image unzero)
          (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu) (Finset.card_image_le.trans hSc)
        refine ⟨(hierAutZeroEquiv Atom).symm σ, fun v hv => ?_⟩
        obtain ⟨⟨a⟩, haS, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_image_of_mem _
          (hσ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem unzero haS))) }
  | d + 1 =>
    let sys := dclSystem_hierEq Atom d
    let dcl1 : HierImag Atom (d + 1) → Finset (HierImag Atom (d + 1))
      | .inl a => {.inl a}
      | .inr a u => insert (.inl a) ((sys.dcl u).image fun v => .inr a v)
    let inlP (S : Finset (HierImag Atom (d + 1))) : Finset Atom :=
      S.biUnion fun | .inl a => {a} | .inr _ _ => ∅
    let fibP (S : Finset (HierImag Atom (d + 1))) (a : Atom) : Finset (HierImag Atom d) :=
      S.biUnion fun
        | .inl _ => ∅
        | .inr c u => if c = a then {u} else ∅
    have mem_inlP : ∀ {S a}, a ∈ inlP S ↔ HierImag.inl a ∈ S := fun {S a} => by
      simp only [inlP, Finset.mem_biUnion]
      exact ⟨fun ⟨w, hw, ha⟩ => by cases w with
        | inl a' => exact Finset.mem_singleton.mp ha ▸ hw
        | inr _ _ => exact absurd ha (Finset.notMem_empty _),
        fun h => ⟨.inl a, h, Finset.mem_singleton_self a⟩⟩
    have mem_fibP : ∀ {S a u}, u ∈ fibP S a ↔ HierImag.inr a u ∈ S := fun {S a u} => by
      simp only [fibP, Finset.mem_biUnion]
      constructor
      · rintro ⟨w, hw, hu⟩
        cases w with
        | inl _ => exact absurd hu (Finset.notMem_empty _)
        | inr c v =>
          by_cases hca : c = a
          · subst hca
            simp only [↓reduceIte, Finset.mem_singleton] at hu
            subst hu; exact hw
          · simp only [hca, ↓reduceIte] at hu
            exact absurd hu (Finset.notMem_empty _)
      · exact fun h => ⟨.inr a u, h, by simp⟩
    have fst_of_closed : ∀ {S}, (∀ w ∈ S, dcl1 w ⊆ S) → ∀ {a u},
        u ∈ fibP S a → a ∈ inlP S := fun {S} hS {a u} hu =>
      mem_inlP.mpr (hS (.inr a u) (mem_fibP.mp hu) (Finset.mem_insert_self _ _))
    have fibP_closed : ∀ {S}, (∀ w ∈ S, dcl1 w ⊆ S) → ∀ a,
        ∀ u ∈ fibP S a, sys.dcl u ⊆ fibP S a := fun {S} hS a u hu v hv =>
      mem_fibP.mpr (hS (.inr a u) (mem_fibP.mp hu)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv)))
    have sndPerm_ofHierWreath : ∀ (σ : Equiv.Perm Atom)
        (τ : Atom → RelAut (hierEqStructure Atom d)),
        hierSndPerm (ofHierWreath σ τ) = τ := fun _ _ =>
      funext fun _ => RelAut.ext (Equiv.ext fun _ => rfl)
    { dcl := dcl1
      mem_dcl_self := fun u => match u with
        | .inl _ => Finset.mem_singleton_self _
        | .inr _ v => Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (sys.mem_dcl_self v))
      dcl_subset_of_mem := fun {u v} hv => by
        cases u with
        | inl _ => rw [Finset.mem_singleton.mp hv]
        | inr a x =>
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · intro w hw; rw [Finset.mem_singleton.mp hw]; exact Finset.mem_insert_self _ _
          · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hv'
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_insert_self _ _
            · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw'
              exact Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ (sys.dcl_subset_of_mem hu' hz))
      dcl_smul := fun g u => by
        cases u with
        | inl a =>
          change ({HierImag.inl (hierFstPerm g a)} : Finset (HierImag Atom (d + 1))) =
            ({HierImag.inl a} : Finset (HierImag Atom (d + 1))).image (g • ·)
          rw [Finset.image_singleton, hierImag_smul_inl]
        | inr a v =>
          change insert (HierImag.inl (hierFstPerm g a))
              ((sys.dcl (hierSndPerm g a • v)).image fun x =>
                HierImag.inr (hierFstPerm g a) x) =
            (insert (HierImag.inl a) ((sys.dcl v).image fun x =>
              HierImag.inr a x)).image (g • ·)
          rw [sys.dcl_smul, Finset.image_insert, hierImag_smul_inl]
          congr 1; ext w; simp only [Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            exact ⟨HierImag.inr a z, ⟨z, hz, rfl⟩, hierImag_smul_inr g a z⟩
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            exact ⟨hierSndPerm g a • z, ⟨z, hz, rfl⟩, (hierImag_smul_inr g a z).symm⟩
      smul_eq_of_mem_dcl := fun {g u v} hg hv => by
        cases u with
        | inl _ => rw [Finset.mem_singleton.mp hv]; exact hg
        | inr a x =>
          have hpair := HierImag.inr.inj hg
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact congrArg HierImag.inl hpair.1
          · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv'
            rw [hierImag_smul_inr, hpair.1, sys.smul_eq_of_mem_dcl hpair.2 hz]
      support_inter := fun {U S} hU hS g hg => by
        let G1 := RelAut (hierEqStructure Atom (d + 1))
        set H := Subgroup.closure ({σ : G1 | ∀ u ∈ U, σ • u = u} ∪ {σ | ∀ u ∈ S, σ • u = u})
        have hmemU : ∀ σ : G1, (∀ u ∈ U, σ • u = u) → σ ∈ H := fun σ h =>
          Subgroup.subset_closure (Or.inl h)
        have hmemS : ∀ σ : G1, (∀ u ∈ S, σ • u = u) → σ ∈ H := fun σ h =>
          Subgroup.subset_closure (Or.inr h)
        have hfst_inter : ∀ a ∈ inlP U, a ∈ inlP S → hierFstPerm g a = a := fun a haU haS =>
          HierImag.inl.inj (hg (.inl a) (mem_inlP.mp haU) (mem_inlP.mp haS))
        have hfst_mem : (hierWreathFstHom (d := d)) (hierFstPerm g) ∈ H := by
          have hcl := DclSystem.mem_closure_fixing_perm (inlP U) (inlP S) (hierFstPerm g)
            hfst_inter
          refine (Subgroup.closure_le (H.comap hierWreathFstHom)).mpr ?_ hcl
          have hw : ∀ (V : Finset (HierImag Atom (d + 1))), (∀ w ∈ V, dcl1 w ⊆ V) →
              ∀ ρ : Equiv.Perm Atom, (∀ a ∈ inlP V, ρ • a = a) →
                ∀ w ∈ V, (hierWreathFstHom (d := d)) ρ • w = w := by
            intro V hV ρ hρ w hwV
            cases w with
            | inl a =>
              change HierImag.inl (hierFstPerm (ofHierWreath ρ fun _ => 1) a) = .inl a
              rw [hierFstPerm_ofHierWreath]
              exact congrArg HierImag.inl (hρ a (mem_inlP.mpr hwV))
            | inr a u =>
              have ha1 : a ∈ inlP V := fst_of_closed hV (mem_fibP.mpr hwV)
              have hρa : ρ a = a := hρ a ha1
              rw [hierWreathFstHom, MonoidHom.mk'_apply, hierImag_smul_inr,
                hierFstPerm_ofHierWreath, sndPerm_ofHierWreath, one_smul, hρa]
          rintro ρ (hρ | hρ)
          · exact hmemU _ (hw U hU ρ hρ)
          · exact hmemS _ (hw S hS ρ hρ)
        let g₀ : G1 := hierWreathFstHom (hierFstPerm g)
        let g' : G1 := g₀⁻¹ * g
        suffices hg' : g' ∈ H by
          have heq : g = g₀ * g' := by simp [g']
          rw [heq]; exact H.mul_mem hfst_mem hg'
        have hg₀_fst : hierFstPerm g₀ = hierFstPerm g :=
          hierFstPerm_ofHierWreath (hierFstPerm g) (fun _ => 1)
        have hfst_g' : hierFstPerm g' = 1 := by
          have hmul : hierFstPerm (g₀ * g') = hierFstPerm g := by
            have heq : g₀ * g' = g := by simp [g']
            rw [heq]
          rw [hierFstPerm_mul, hg₀_fst] at hmul
          exact mul_left_cancel (hmul.trans (mul_one _).symm)
        let τ := hierSndPerm g'
        have hg'_eq : g' = ofHierWreath 1 τ := by
          have h := eq_ofHierWreath g'
          rwa [hfst_g'] at h
        have hτ_inter : ∀ a, ∀ u ∈ fibP U a, u ∈ fibP S a → τ a • u = u := by
          intro a u huU huS
          have hfix : g • (HierImag.inr a u : HierImag Atom (d + 1)) = .inr a u :=
            hg _ (mem_fibP.mp huU) (mem_fibP.mp huS)
          have hpair := HierImag.inr.inj hfix
          have hg₀inv : g₀⁻¹ • (HierImag.inr a u : HierImag Atom (d + 1)) = .inr a u := by
            rw [inv_smul_eq_iff]
            symm
            dsimp only [g₀]
            rw [hierWreathFstHom, MonoidHom.mk'_apply, hierImag_smul_inr,
              hierFstPerm_ofHierWreath, sndPerm_ofHierWreath, one_smul, hpair.1]
          have hg'u : g' • (HierImag.inr a u : HierImag Atom (d + 1)) = .inr a u := by
            rw [show g' • (HierImag.inr a u : HierImag Atom (d + 1)) =
              g₀⁻¹ • (g • .inr a u) from mul_smul _ _ _, hfix, hg₀inv]
          exact (HierImag.inr.inj hg'u).2
        have hlift₂ : ∀ a, ∀ η ∈ Subgroup.closure
            ({η : RelAut (hierEqStructure Atom d) | ∀ u ∈ fibP U a, η • u = u} ∪
              {η | ∀ u ∈ fibP S a, η • u = u}), hierWreathFiberHom a η ∈ H := by
          intro a η hη
          refine (Subgroup.closure_le (H.comap (hierWreathFiberHom a))).mpr ?_ hη
          have hw : ∀ (V : Finset (HierImag Atom (d + 1))) (η : RelAut (hierEqStructure Atom d)),
              (∀ u ∈ fibP V a, η • u = u) →
                ∀ w ∈ V, (hierWreathFiberHom a η : G1) • w = w := by
            intro V η hηV w hwV
            cases w with
            | inl c =>
              change HierImag.inl (hierFstPerm (ofHierWreath 1 (Pi.mulSingle a η)) c) = .inl c
              rw [hierFstPerm_ofHierWreath]; rfl
            | inr c u =>
              change HierImag.inr (hierFstPerm (ofHierWreath 1 (Pi.mulSingle a η)) c)
                (hierSndPerm (ofHierWreath 1 (Pi.mulSingle a η)) c • u) = .inr c u
              rw [hierFstPerm_ofHierWreath, sndPerm_ofHierWreath]
              by_cases hca : c = a
              · subst hca; rw [Pi.mulSingle_eq_same]
                exact congrArg (HierImag.inr c) (hηV u (mem_fibP.mpr hwV))
              · rw [Pi.mulSingle_eq_of_ne hca, one_smul]; rfl
          rintro η (hηU | hηS)
          · exact hmemU _ (hw U η hηU)
          · exact hmemS _ (hw S η hηS)
        have hfib_ind : ∀ (F : Finset Atom) (μ : Atom → RelAut (hierEqStructure Atom d)),
            (∀ a, ∀ u ∈ fibP U a, u ∈ fibP S a → μ a • u = u) →
            (∀ a ∈ inlP U, a ∉ F → μ a = 1) → ofHierWreath 1 μ ∈ H := by
          intro F
          induction F using Finset.induction_on with
          | empty =>
            intro μ _ hout
            refine hmemU _ fun w hwU => ?_
            cases w with
            | inl a =>
              change HierImag.inl (hierFstPerm (ofHierWreath 1 μ) a) = .inl a
              rw [hierFstPerm_ofHierWreath]; rfl
            | inr a u =>
              have ha1 : a ∈ inlP U := fst_of_closed hU (mem_fibP.mpr hwU)
              change HierImag.inr (hierFstPerm (ofHierWreath 1 μ) a)
                (hierSndPerm (ofHierWreath 1 μ) a • u) = .inr a u
              rw [hierFstPerm_ofHierWreath, sndPerm_ofHierWreath,
                hout a ha1 (Finset.notMem_empty _), one_smul]
              rfl
          | @insert a F _ ih =>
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
            refine H.mul_mem
              (hlift₂ a (μ a) (sys.support_inter (fibP_closed hU a) (fibP_closed hS a)
                (μ a) (hμ a)))
              (ih (Function.update μ a 1) (fun c u huU huS => ?_) fun c hcU hcF => ?_)
            · by_cases hca : c = a
              · subst hca; simp
              · rw [Function.update_of_ne hca]; exact hμ c u huU huS
            · by_cases hca : c = a
              · subst hca; simp
              · rw [Function.update_of_ne hca]
                exact hout c hcU fun h => by
                  rcases Finset.mem_insert.mp h with hEq | hF
                  · exact hca hEq
                  · exact hcF hF
        rw [hg'_eq]
        exact hfib_ind (inlP U) τ hτ_inter fun _ h₁ h₂ => absurd h₁ h₂
      exists_fresh := fun {C A B} hC hA hB => by
        obtain ⟨ρ, hρC, hρdisj⟩ := exists_finPerm_fixing_disjoint (inlP C)
          (inlP A \ inlP C) (inlP B \ inlP C) Finset.sdiff_disjoint
        have hfib_fr : ∀ c : Atom, ∃ τ : RelAut (hierEqStructure Atom d),
            (∀ u ∈ fibP C c, τ • u = u) ∧
            Disjoint ((fibP A c \ fibP C c).image (τ • ·)) (fibP B c \ fibP C c) := fun c =>
          sys.exists_fresh (fibP_closed hC c) (fibP_closed hA c) (fibP_closed hB c)
        choose τ hτC hτdisj using hfib_fr
        let g := ofHierWreath ρ.1 fun a => if a ∈ inlP C then τ a else 1
        refine ⟨g, fun c hc => ?_, Finset.disjoint_left.mpr fun v hv hvB => ?_⟩
        · cases c with
          | inl a =>
            change HierImag.inl (hierFstPerm g a) = .inl a
            rw [hierFstPerm_ofHierWreath]
            exact congrArg HierImag.inl (hρC a (mem_inlP.mpr hc))
          | inr a u =>
            have ha1 : a ∈ inlP C := fst_of_closed hC (mem_fibP.mpr hc)
            have hρa : ρ.1 a = a := hρC a ha1
            change HierImag.inr (hierFstPerm g a) (hierSndPerm g a • u) = .inr a u
            rw [hierFstPerm_ofHierWreath, sndPerm_ofHierWreath, hρa]
            simp only [ha1, ↓reduceIte]
            exact congrArg (HierImag.inr a) (hτC a u (mem_fibP.mpr hc))
        · obtain ⟨w, hwAC, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨hwA, hwC⟩ := Finset.mem_sdiff.mp hwAC
          obtain ⟨hvBm, hvCm⟩ := Finset.mem_sdiff.mp hvB
          cases w with
          | inl a =>
            have haA : a ∈ inlP A \ inlP C :=
              Finset.mem_sdiff.mpr ⟨mem_inlP.mpr hwA, fun h => hwC (mem_inlP.mp h)⟩
            have hgm : g • (HierImag.inl a : HierImag Atom (d + 1)) = .inl (ρ.1 a) := by
              change HierImag.inl (hierFstPerm g a) = _; rw [hierFstPerm_ofHierWreath]
            rw [hgm] at hvBm hvCm
            exact Finset.disjoint_left.mp hρdisj (Finset.mem_image_of_mem _ haA)
              (Finset.mem_sdiff.mpr ⟨mem_inlP.mpr hvBm, fun h => hvCm (mem_inlP.mp h)⟩)
          | inr a u =>
            by_cases haC : a ∈ inlP C
            · have huA : u ∈ fibP A a \ fibP C a :=
                Finset.mem_sdiff.mpr ⟨mem_fibP.mpr hwA, fun h => hwC (mem_fibP.mp h)⟩
              have hρa : ρ.1 a = a := hρC a haC
              have hgp : g • (HierImag.inr a u : HierImag Atom (d + 1)) =
                  .inr a (τ a • u) := by
                change HierImag.inr (hierFstPerm g a) (hierSndPerm g a • u) = _
                rw [hierFstPerm_ofHierWreath, sndPerm_ofHierWreath, hρa]
                simp [haC]
              rw [hgp] at hvBm hvCm
              exact Finset.disjoint_left.mp (hτdisj a) (Finset.mem_image_of_mem _ huA)
                (Finset.mem_sdiff.mpr ⟨mem_fibP.mpr hvBm, fun h => hvCm (mem_fibP.mp h)⟩)
            · have haA : a ∈ inlP A \ inlP C :=
                Finset.mem_sdiff.mpr ⟨fst_of_closed hA (mem_fibP.mpr hwA), haC⟩
              have hgp : g • (HierImag.inr a u : HierImag Atom (d + 1)) =
                  .inr (ρ.1 a) u := by
                change HierImag.inr (hierFstPerm g a) (hierSndPerm g a • u) = _
                rw [hierFstPerm_ofHierWreath, sndPerm_ofHierWreath]
                simp [haC]
              rw [hgp] at hvBm
              have hρB : ρ.1 a ∈ inlP B := fst_of_closed hB (mem_fibP.mpr hvBm)
              have hρnotC : ρ.1 a ∉ inlP C := fun h =>
                haC ((fixingPerm_mem_iff ⟨ρ.1, mem_fixingPerm_iff.mpr hρC⟩ a).mp h)
              exact Finset.disjoint_left.mp hρdisj (Finset.mem_image_of_mem _ haA)
                (Finset.mem_sdiff.mpr ⟨hρB, hρnotC⟩)
      exists_fixing_eq_of_agree := fun {B A} hB hA g₁ g₂ hagree => by
        obtain ⟨σ₁, hσ₁B, hσ₁A⟩ := (DclSystem.ofPerm Atom).exists_fixing_eq_of_agree
          (B := inlP B) (A := inlP A)
          (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
          (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
          (hierFstPerm g₁) (hierFstPerm g₂) fun a ha => by
            have h := hagree (.inl a) (mem_inlP.mp ha)
            rw [hierImag_smul_inl, hierImag_smul_inl] at h
            exact ⟨mem_inlP.trans (h.1.trans mem_inlP.symm),
              fun hm => HierImag.inl.inj (h.2 (mem_inlP.mp hm))⟩
        have hfib_ext : ∀ x : Atom, ∃ τ : RelAut (hierEqStructure Atom d),
            (x ∈ inlP B → ∀ u ∈ fibP B x, τ • u = u) ∧
            ∀ a ∈ inlP A, hierFstPerm g₁ a = x →
              ∀ u ∈ fibP A a, τ • (hierSndPerm g₁ a • u) = hierSndPerm g₂ a • u := by
          intro x
          by_cases hxA : ∃ a ∈ inlP A, hierFstPerm g₁ a = x
          · obtain ⟨a, haA, rfl⟩ := hxA
            let x₁ := hierFstPerm g₁ a
            by_cases hxB : x₁ ∈ inlP B
            · have hx₂ : hierFstPerm g₂ a = x₁ := by
                have h := hagree (.inl a) (mem_inlP.mp haA)
                rw [hierImag_smul_inl, hierImag_smul_inl] at h
                exact (HierImag.inl.inj (h.2 (mem_inlP.mp hxB))).symm
              obtain ⟨τ, hτB, hτA⟩ := sys.exists_fixing_eq_of_agree
                (fibP_closed hB x₁) (fibP_closed hA a)
                (hierSndPerm g₁ a) (hierSndPerm g₂ a) fun u hu => by
                  have h := hagree (.inr a u) (mem_fibP.mp hu)
                  rw [hierImag_smul_inr, hierImag_smul_inr, hx₂] at h
                  exact ⟨mem_fibP.trans (h.1.trans mem_fibP.symm),
                    fun hm => (HierImag.inr.inj (h.2 (mem_fibP.mp hm))).2⟩
              refine ⟨τ, fun _ => hτB, fun a' _ ha' u hu => ?_⟩
              have rfl_a : a' = a := (hierFstPerm g₁).injective ha'
              subst rfl_a; exact hτA u hu
            · obtain ⟨τ, -, hτA⟩ := sys.exists_fixing_eq_of_agree
                sys.isClosed_empty (fibP_closed hA a)
                (hierSndPerm g₁ a) (hierSndPerm g₂ a) fun _ _ =>
                  ⟨⟨fun h => absurd h (Finset.notMem_empty _),
                    fun h => absurd h (Finset.notMem_empty _)⟩,
                   fun h => absurd h (Finset.notMem_empty _)⟩
              refine ⟨τ, fun h => absurd h hxB, fun a' _ ha' u hu => ?_⟩
              have rfl_a : a' = a := (hierFstPerm g₁).injective ha'
              subst rfl_a; exact hτA u hu
          · exact ⟨1, fun _ _ _ => one_smul _ _, fun a ha hEq => absurd ⟨a, ha, hEq⟩ hxA⟩
        choose τ hτB hτA using hfib_ext
        refine ⟨ofHierWreath σ₁ τ, fun w hw => ?_, fun w hw => ?_⟩
        · cases w with
          | inl a =>
            change HierImag.inl (hierFstPerm (ofHierWreath σ₁ τ) a) = .inl a
            rw [hierFstPerm_ofHierWreath]
            exact congrArg HierImag.inl (hσ₁B a (mem_inlP.mpr hw))
          | inr a u =>
            have ha1 : a ∈ inlP B := fst_of_closed hB (mem_fibP.mpr hw)
            have hσa : σ₁ a = a := hσ₁B a ha1
            change HierImag.inr (hierFstPerm (ofHierWreath σ₁ τ) a)
              (hierSndPerm (ofHierWreath σ₁ τ) a • u) = .inr a u
            rw [hierFstPerm_ofHierWreath, sndPerm_ofHierWreath, hσa,
              hτB a ha1 u (mem_fibP.mpr hw)]
        · cases w with
          | inl a =>
            change HierImag.inl (hierFstPerm (ofHierWreath σ₁ τ) (hierFstPerm g₁ a)) =
              HierImag.inl (hierFstPerm g₂ a)
            rw [hierFstPerm_ofHierWreath]
            exact congrArg HierImag.inl (hσ₁A a (mem_inlP.mpr hw))
          | inr a u =>
            have ha1 : a ∈ inlP A := fst_of_closed hA (mem_fibP.mpr hw)
            have hσa : σ₁ (hierFstPerm g₁ a) = hierFstPerm g₂ a := hσ₁A a ha1
            change HierImag.inr (hierFstPerm (ofHierWreath σ₁ τ) (hierFstPerm g₁ a))
              (hierSndPerm (ofHierWreath σ₁ τ) (hierFstPerm g₁ a) • (hierSndPerm g₁ a • u)) =
              HierImag.inr (hierFstPerm g₂ a) (hierSndPerm g₂ a • u)
            rw [hierFstPerm_ofHierWreath, sndPerm_ofHierWreath, hσa,
              hτA _ a ha1 rfl u (mem_fibP.mpr hw)]
      univBound := fun N => N + N * sys.univBound N
      exists_universal := fun N => by
        obtain ⟨B₁, -, hB₁c, hB₁u⟩ := (DclSystem.ofPerm Atom).exists_universal N
        obtain ⟨B₂, hB₂cl, hB₂c, hB₂u⟩ := sys.exists_universal N
        let S₀ : Finset (HierImag Atom (d + 1)) :=
          B₁.image HierImag.inl ∪ (B₁ ×ˢ B₂).image fun p => HierImag.inr p.1 p.2
        refine ⟨S₀, ?_, ?_, fun S hScl hScard => ?_⟩
        · intro w hw z hz
          rcases Finset.mem_union.mp hw with hw₁ | hw₂
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw₁
            rw [Finset.mem_singleton.mp hz]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
          · obtain ⟨⟨a, u⟩, hp, rfl⟩ := Finset.mem_image.mp hw₂
            obtain ⟨ha, hu⟩ := Finset.mem_product.mp hp
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
            · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz'
              exact Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨(a, v), Finset.mem_product.mpr ⟨ha, hB₂cl u hu hv⟩, rfl⟩)
        · calc S₀.card
              ≤ (B₁.image HierImag.inl).card +
                  ((B₁ ×ˢ B₂).image fun p => HierImag.inr p.1 p.2).card :=
                Finset.card_union_le _ _
            _ ≤ B₁.card + (B₁ ×ˢ B₂).card :=
                Nat.add_le_add Finset.card_image_le Finset.card_image_le
            _ = B₁.card + B₁.card * B₂.card := by rw [Finset.card_product]
            _ ≤ N + N * sys.univBound N :=
                Nat.add_le_add hB₁c (Nat.mul_le_mul hB₁c hB₂c)
        · have hinl_card : (inlP S).card ≤ N :=
            (Finset.card_le_card_of_injOn HierImag.inl (fun _ h => mem_inlP.mp h)
              fun _ _ _ _ h => HierImag.inl.inj h).trans hScard
          obtain ⟨σ₁, hσ₁⟩ := hB₁u (inlP S)
            (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu) hinl_card
          have hfib_u : ∀ a : Atom, ∃ τ : RelAut (hierEqStructure Atom d),
              (fibP S a).image (τ • ·) ⊆ B₂ := fun a => by
            have hfc : (fibP S a).card ≤ N :=
              (Finset.card_le_card_of_injOn (HierImag.inr a)
                (fun _ h => mem_fibP.mp h)
                fun _ _ _ _ h => (HierImag.inr.inj h).2).trans hScard
            exact hB₂u (fibP S a) (fibP_closed hScl a) hfc
          choose τ hτ using hfib_u
          refine ⟨ofHierWreath σ₁ τ, fun z hz => ?_⟩
          obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hz
          cases w with
          | inl a =>
            rw [hierImag_smul_inl, hierFstPerm_ofHierWreath]
            exact Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (hσ₁ (Finset.mem_image_of_mem _ (mem_inlP.mpr hwS))))
          | inr a u =>
            have ha1 : a ∈ inlP S := fst_of_closed hScl (mem_fibP.mpr hwS)
            rw [hierImag_smul_inr, hierFstPerm_ofHierWreath, sndPerm_ofHierWreath]
            refine Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨(σ₁ a, τ a • u), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩)
            · exact hσ₁ (Finset.mem_image_of_mem _ ha1)
            · exact hτ a (Finset.mem_image_of_mem _ (mem_fibP.mpr hwS)) }

/-! ### Orbit-finite Nerode quotients and `DRA = NRA ∩ co-NRA` at every finite depth -/

section HierDeterminization

theorem supports_hierImag_of_supports_atoms {Atom X : Type*} [Nonempty Atom] [DecidableEq Atom]
    {d : ℕ} [MulAction (RelAut (hierEqStructure Atom d)) X]
    {P : Finset (HierAtom Atom d)} {x : X}
    (hP : MulAction.Supports (RelAut (hierEqStructure Atom d))
      (P : Set (HierAtom Atom d)) x) :
    MulAction.Supports (RelAut (hierEqStructure Atom d))
      ((P.image hierLeaf : Finset (HierImag Atom d)) : Set (HierImag Atom d)) x := by
  intro g hg
  refine hP g fun {p} hp => hierLeaf_injective ?_
  rw [hierLeaf_smul]
  exact hg (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hp)))

theorem card_dcl_hierLeaf_le {Atom : Type*} [Infinite Atom] [DecidableEq Atom] :
    ∀ (d : ℕ) (p : HierAtom Atom d),
      ((dclSystem_hierEq Atom d).dcl (hierLeaf p)).card ≤ d + 1
  | 0, _ => by simp [dclSystem_hierEq, hierLeaf]
  | d + 1, (a, x) => by
    have ih := card_dcl_hierLeaf_le d x
    change (insert (HierImag.inl a)
      (((dclSystem_hierEq Atom d).dcl (hierLeaf x)).image fun v => HierImag.inr a v)).card ≤
      (d + 1) + 1
    calc (insert (HierImag.inl a)
          (((dclSystem_hierEq Atom d).dcl (hierLeaf x)).image fun v => HierImag.inr a v)).card
        ≤ (((dclSystem_hierEq Atom d).dcl (hierLeaf x)).image fun v => HierImag.inr a v).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ((dclSystem_hierEq Atom d).dcl (hierLeaf x)).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ (d + 1) + 1 := Nat.add_le_add_right ih 1

instance instDclNominalDataWordHier {Atom S : Type*} [Nonempty Atom] {d : ℕ} :
    DclNominalSet (RelAut (hierEqStructure Atom d)) (HierImag Atom d)
      (DataWord S (HierAtom Atom d)) where
  finiteSupport w := by
    classical
    refine ⟨(wordAtoms w.toList).image hierLeaf,
      supports_hierImag_of_supports_atoms fun g hg => DataWord.ext ?_⟩
    exact actWord_eq_self_of_fix_wordAtoms fun a ha => hg ha

/-- For a nonempty atom type with decidable equality, the configuration language is a finitely
supported set supported by the leaves corresponding to occupied registers. -/
def configHierFSSet {Atom S Q : Type*} [Nonempty Atom] [DecidableEq Atom] {d r : ℕ}
    (A : RegisterAutomaton (hierEqStructure Atom d) S Q r)
    (c : Config Q (HierAtom Atom d) r) :
    DclFSSet (RelAut (hierEqStructure Atom d)) (HierImag Atom d)
      (DataWord S (HierAtom Atom d)) where
  carrier := DataWord.ofLang (A.configLang c)
  finiteSupport := ⟨c.atoms.image hierLeaf,
    supports_hierImag_of_supports_atoms (configLang_supported_relAut A c)⟩

theorem configHierFSSet_smul {Atom S Q : Type*} [Nonempty Atom] [DecidableEq Atom] {d r : ℕ}
    (A : RegisterAutomaton (hierEqStructure Atom d) S Q r)
    (g : RelAut (hierEqStructure Atom d)) (c : Config Q (HierAtom Atom d) r) :
    configHierFSSet A (g • c) = g • configHierFSSet A c := by
  ext w
  change w ∈ DataWord.ofLang (A.configLang (g • c)) ↔
    w ∈ g • DataWord.ofLang (A.configLang c)
  rw [A.configLang_smul g c, DataWord.smul_ofLang]

theorem card_dclSupp_configHierFSSet_le {Atom S Q : Type*} [Infinite Atom] [DecidableEq Atom]
    {d r : ℕ} (A : RegisterAutomaton (hierEqStructure Atom d) S Q r)
    (c : Config Q (HierAtom Atom d) r) :
    ((dclSystem_hierEq Atom d).dclSupp (configHierFSSet A c)).card ≤ (d + 1) * r := by
  let sys := dclSystem_hierEq Atom d
  let S₀ : Finset (HierImag Atom d) := c.atoms.image hierLeaf
  have hsup : MulAction.Supports (RelAut (hierEqStructure Atom d))
      (S₀ : Set (HierImag Atom d)) (configHierFSSet A c) :=
    DclFSSet.supports_iff_carrier.mpr
      (supports_hierImag_of_supports_atoms (configLang_supported_relAut A c))
  have hsub := sys.dclSupp_subset_closure hsup
  have hsum : (∑ _u ∈ S₀, (d + 1)) = S₀.card * (d + 1) := by
    rw [Finset.sum_const, smul_eq_mul]
  calc (sys.dclSupp (configHierFSSet A c)).card
      ≤ (sys.closure S₀).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ S₀, (sys.dcl u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ S₀, (d + 1) := Finset.sum_le_sum fun u hu => by
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hu
        exact card_dcl_hierLeaf_le d p
    _ = S₀.card * (d + 1) := hsum
    _ ≤ c.atoms.card * (d + 1) := Nat.mul_le_mul_right _ Finset.card_image_le
    _ ≤ r * (d + 1) := Nat.mul_le_mul_right _ c.card_atoms_le
    _ = (d + 1) * r := Nat.mul_comm _ _

/-- For a finite state type `Q`, a nonempty type `Atom`, and an oligomorphic structure `M` on
`Atom`, the configurations `Config Q Atom r` have at most `l` orbits under `RelAut M` for some
`l : ℕ`. -/
theorem exists_hasAtMostOrbits_config_of_oligomorphic {Sig : ℕ → Type*} {Atom Q : Type*}
    [Finite Q] [Nonempty Atom] {M : RelStructure Sig Atom} (holigo : Oligomorphic M) (r : ℕ) :
    ∃ l : ℕ, HasAtMostOrbits (RelAut M) (Set.univ : Set (Config Q Atom r)) l := by
  classical
  let a₀ : Atom := Classical.arbitrary Atom
  have _ := holigo r
  let Pack := Q × (Fin r → Bool) × MulAction.orbitRel.Quotient (RelAut M) (Fin r → Atom)
  have _ : Finite Pack := inferInstance
  let build (q : Q) (m : Fin r → Bool) (w : Fin r → Atom) : Config Q Atom r :=
    ⟨q, fun i => if m i then some (w i) else none⟩
  have hbuild_eqv : ∀ (q : Q) (m : Fin r → Bool) (g : RelAut M) (w : Fin r → Atom),
      build q m (g • w) = g • build q m w := by
    intro q m g w
    refine Config.ext rfl (funext fun i => ?_)
    change (if m i then some (g • w i) else none) = (if m i then some (w i) else none).map (g • ·)
    by_cases hm : m i <;> simp [hm]
  let liftBuild : Pack → MulAction.orbitRel.Quotient (RelAut M) (Config Q Atom r) :=
    fun ⟨q, m, o⟩ => Quotient.liftOn o (fun w => ⟦build q m w⟧) fun w₁ w₂ ⟨g, hg⟩ => by
      apply Quotient.sound
      refine ⟨g, ?_⟩
      change g • w₂ = w₁ at hg
      change g • build q m w₂ = build q m w₁
      rw [← hbuild_eqv, hg]
  have hsurj : Function.Surjective liftBuild := by
    intro z
    induction z using Quotient.inductionOn with
    | _ c =>
      let m : Fin r → Bool := fun i => (c.regs i).isSome
      let w : Fin r → Atom := fun i => (c.regs i).getD a₀
      refine ⟨(c.state, m, ⟦w⟧), ?_⟩
      change (⟦build c.state m w⟧ : MulAction.orbitRel.Quotient (RelAut M) _) = ⟦c⟧
      congr 1
      refine Config.ext rfl (funext fun i => ?_)
      have hopt : ∀ o : Option Atom,
          (if o.isSome = true then some (o.getD a₀) else none) = o := fun o => by
        cases o <;> rfl
      exact hopt (c.regs i)
  let Qorb := MulAction.orbitRel.Quotient (RelAut M) (Config Q Atom r)
  have _ : Finite Qorb := Finite.of_surjective liftBuild hsurj
  let _ : Fintype Qorb := Fintype.ofFinite Qorb
  let reps : Finset (Config Q Atom r) := (Finset.univ : Finset Qorb).image Quotient.out
  refine ⟨reps.card, reps, le_rfl, fun _ _ => Set.mem_univ _, fun c _ => ?_⟩
  obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (⟦c⟧ : Qorb))
  exact ⟨Quotient.out (⟦c⟧ : Qorb),
    Finset.mem_image_of_mem _ (Finset.mem_univ (⟦c⟧ : Qorb)), g⁻¹,
    by change g⁻¹ • Quotient.out (⟦c⟧ : Qorb) = c; rw [inv_smul_eq_iff]; exact hg.symm⟩

/-- **Orbit-finite Nerode quotients over finite-depth hierarchical equality atoms
`(Atom^(d+1), =₁, …, =_d, =)`** (at every depth `d : ℕ`, building on Klin, Lasota and Toruńczyk,
FoSSaCS 2021): for infinite `Atom` and finite `S`, an equivariant data language is recognized by a
syntactic deterministic register automaton if and only if its Myhill–Nerode quotient is
orbit-finite. -/
theorem draRecognizable_iff_orbitFinite_nerodeClass_hierEq
    {Atom S : Type*} [Infinite Atom] [Finite S] {d : ℕ}
    {L : Language (S × HierAtom Atom d)}
    (hL : IsEquivariantLang (RelAut (hierEqStructure Atom d)) L) :
    IsDRARecognizable (hierEqStructure Atom d) L ↔
      OrbitFinite (RelAut (hierEqStructure Atom d)) (HierAtom Atom d)
        (Set.univ : Set (DataNerodeClass L hL)) :=
  draRecognizable_iff_orbitFinite_nerodeClass_of_homogeneous
    (homogeneous_hierEqStructure Atom d)
    (hasSubsupports_hierEqStructure Atom d).hasBoundedSubsupports hL

/-- **Orbit-finiteness of the Myhill–Nerode quotient over `(Atom^(d+1), =₁, …, =_d, =)`.** Let
`Atom` be infinite and `Q₁`, `Q₂` finite. If NRAs `A` (`r₁` registers) and `B` (`r₂` registers)
over `hierEqStructure Atom d` recognize `L` and `Lᶜ`, then `L` is equivariant and its Myhill–Nerode
quotient is orbit-finite. -/
theorem orbitFinite_nerodeClass_of_complementary_nras_hierEq
    {Atom S Q₁ Q₂ : Type*} [Infinite Atom] [Finite Q₁] [Finite Q₂]
    {d r₁ r₂ : ℕ} {L : Language (S × HierAtom Atom d)}
    (A : RegisterAutomaton (hierEqStructure Atom d) S Q₁ r₁)
    (B : RegisterAutomaton (hierEqStructure Atom d) S Q₂ r₂)
    (hAL : A.language = L) (hBL : B.language = Lᶜ) :
    ∃ hL : IsEquivariantLang (RelAut (hierEqStructure Atom d)) L,
      OrbitFinite (RelAut (hierEqStructure Atom d)) (HierAtom Atom d)
        (Set.univ : Set (DataNerodeClass L hL)) := by
  classical
  have hL_eqv : IsEquivariantLang (RelAut (hierEqStructure Atom d)) L :=
    hAL ▸ A.language_equivariant
  have hLc_eqv : IsEquivariantLang (RelAut (hierEqStructure Atom d)) Lᶜ :=
    hBL ▸ B.language_equivariant
  refine ⟨hL_eqv, ?_⟩
  let sys := dclSystem_hierEq Atom d
  let holigo := (homogeneous_hierEqStructure Atom d).oligomorphic
  obtain ⟨l₁, horb₁⟩ := exists_hasAtMostOrbits_config_of_oligomorphic (Q := Q₁) holigo r₁
  obtain ⟨l₂, horb₂⟩ := exists_hasAtMostOrbits_config_of_oligomorphic (Q := Q₂) holigo r₂
  let cfgToFS : Config Q₁ (HierAtom Atom d) r₁ ⊕ Config Q₂ (HierAtom Atom d) r₂ →
      DclFSSet (RelAut (hierEqStructure Atom d)) (HierImag Atom d)
        (DataWord S (HierAtom Atom d))
    | .inl c => configHierFSSet A c
    | .inr c => configHierFSSet B c
  have hcfgToFS_eqv : ∀ (g : RelAut (hierEqStructure Atom d))
      (c : Config Q₁ (HierAtom Atom d) r₁ ⊕ Config Q₂ (HierAtom Atom d) r₂),
      cfgToFS (g • c) = g • cfgToFS c := by
    intro g c; cases c with
    | inl c => exact configHierFSSet_smul A g c
    | inr c => exact configHierFSSet_smul B g c
  let ℱ := Set.range cfgToFS
  have hℱinv : ∀ g : RelAut (hierEqStructure Atom d), ∀ {F}, F ∈ ℱ → g • F ∈ ℱ := by
    rintro g _ ⟨c, rfl⟩; exact ⟨g • c, hcfgToFS_eqv g c⟩
  have hCorb : HasAtMostOrbits (RelAut (hierEqStructure Atom d))
      (Set.univ : Set (Config Q₁ (HierAtom Atom d) r₁ ⊕ Config Q₂ (HierAtom Atom d) r₂))
      (l₁ + l₂) := by
    have hsum := horb₁.sum horb₂
    have huniv : (Sum.inl '' (Set.univ : Set (Config Q₁ (HierAtom Atom d) r₁)) ∪
        Sum.inr '' (Set.univ : Set (Config Q₂ (HierAtom Atom d) r₂))) = Set.univ := by
      ext c; cases c <;> simp
    rwa [huniv] at hsum
  have hℱorb : HasAtMostOrbits (RelAut (hierEqStructure Atom d)) ℱ (l₁ + l₂) := by
    simpa [ℱ, Set.image_univ] using hCorb.image hcfgToFS_eqv
  let dim := (d + 1) * max r₁ r₂
  have hℱdim : ∀ F ∈ ℱ, (sys.dclSupp F).card ≤ dim := by
    rintro _ ⟨c, rfl⟩
    cases c with
    | inl c =>
      exact (card_dclSupp_configHierFSSet_le A c).trans
        (Nat.mul_le_mul_left (d + 1) (le_max_left r₁ r₂))
    | inr c =>
      exact (card_dclSupp_configHierFSSet_le B c).trans
        (Nat.mul_le_mul_left (d + 1) (le_max_right r₁ r₂))
  have hSplitsOrb := sys.hasAtMostOrbits_splits hℱinv hℱorb hℱdim
  have hwordSplit : ∀ v : List (S × HierAtom Atom d),
      IsSplit (DclFSSet.carrier '' ℱ)
        (DataWord.ofLang (L.leftQuotient v)) (DataWord.ofLang (Lᶜ.leftQuotient v)) := by
    intro v
    have hdisj : Disjoint (DataWord.ofLang (L.leftQuotient v))
        (DataWord.ofLang (Lᶜ.leftQuotient v)) :=
      Set.disjoint_left.mpr fun _ hw₁ hw₂ => hw₂ hw₁
    have hcov : DataWord.ofLang (L.leftQuotient v) ∪ DataWord.ofLang (Lᶜ.leftQuotient v) =
        Set.univ := by
      ext w
      simp only [Set.mem_union, DataWord.mem_ofLang, Language.mem_leftQuotient,
        Set.mem_univ, iff_true]
      exact em _
    have hAfin := A.reachable_finite v
    have hBfin := B.reachable_finite v
    refine ⟨hcov, hdisj, ?_, ?_⟩
    · refine ⟨hAfin.toFinset.image fun c => DataWord.ofLang (A.configLang c), ?_, ?_⟩
      · intro K hK
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
        exact ⟨configHierFSSet A c, ⟨Sum.inl c, rfl⟩, rfl⟩
      · ext w
        rw [← hAL, DataWord.mem_ofLang]
        have hq := congrArg (w.toList ∈ ·) (A.leftQuotient_language v)
        change (w.toList ∈ A.language.leftQuotient v) =
          (w.toList ∈ ⋃ c ∈ A.reachable v,
            (A.configLang c : Set (List (S × HierAtom Atom d)))) at hq
        rw [hq]
        exact ⟨fun hw => by
            obtain ⟨_, hK, hwK⟩ := Set.mem_iUnion₂.mp hw
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
            exact Set.mem_iUnion₂.mpr ⟨c, hAfin.mem_toFinset.mp hc, hwK⟩,
          fun hw => by
            obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp hw
            exact Set.mem_iUnion₂.mpr ⟨DataWord.ofLang (A.configLang c),
              Finset.mem_image_of_mem _ (hAfin.mem_toFinset.mpr hc), hwc⟩⟩
    · refine ⟨hBfin.toFinset.image fun c => DataWord.ofLang (B.configLang c), ?_, ?_⟩
      · intro K hK
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
        exact ⟨configHierFSSet B c, ⟨Sum.inr c, rfl⟩, rfl⟩
      · ext w
        rw [← hBL, DataWord.mem_ofLang]
        have hq := congrArg (w.toList ∈ ·) (B.leftQuotient_language v)
        change (w.toList ∈ B.language.leftQuotient v) =
          (w.toList ∈ ⋃ c ∈ B.reachable v,
            (B.configLang c : Set (List (S × HierAtom Atom d)))) at hq
        rw [hq]
        exact ⟨fun hw => by
            obtain ⟨_, hK, hwK⟩ := Set.mem_iUnion₂.mp hw
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
            exact Set.mem_iUnion₂.mpr ⟨c, hBfin.mem_toFinset.mp hc, hwK⟩,
          fun hw => by
            obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp hw
            exact Set.mem_iUnion₂.mpr ⟨DataWord.ofLang (B.configLang c),
              Finset.mem_image_of_mem _ (hBfin.mem_toFinset.mpr hc), hwc⟩⟩
  let toSplit : DataNerodeClass L hL_eqv →
      Set (DataWord S (HierAtom Atom d)) × Set (DataWord S (HierAtom Atom d)) := fun q =>
    Quotient.lift (s := nerodeSetoid L)
      (fun v => (DataWord.ofLang (L.leftQuotient v), DataWord.ofLang (Lᶜ.leftQuotient v)))
      (fun u v huv => by
        have h1 : L.leftQuotient u = L.leftQuotient v := huv
        have h2 : Lᶜ.leftQuotient u = Lᶜ.leftQuotient v := by
          ext z; exact not_congr ((nerodeRel_iff.mp huv) z)
        rw [h1, h2]) q.toNerode
  have htoSplit_eqv : ∀ (g : RelAut (hierEqStructure Atom d))
      (q : DataNerodeClass L hL_eqv), toSplit (g • q) = g • toSplit q := by
    intro g ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ v =>
      have hleft : ∀ (K : Language (S × HierAtom Atom d)),
          IsEquivariantLang (RelAut (hierEqStructure Atom d)) K →
          DataWord.ofLang (K.leftQuotient (actWord g v)) =
            g • DataWord.ofLang (K.leftQuotient v) := by
        intro K hK
        ext w
        rw [Set.mem_smul_set_iff_inv_smul_mem, DataWord.mem_ofLang, DataWord.mem_ofLang,
          Language.mem_leftQuotient, Language.mem_leftQuotient]
        have h := isEquivariantLang_iff.mp hK g⁻¹ (actWord g v ++ w.toList)
        simpa [actWord_append, actWord_inv_cancel] using h.symm
      exact Prod.ext (hleft L hL_eqv) (hleft Lᶜ hLc_eqv)
  have htoSplit_inj : Set.InjOn toSplit (Set.univ : Set (DataNerodeClass L hL_eqv)) := by
    rintro ⟨q₁⟩ _ ⟨q₂⟩ _ hEq
    induction q₁ using Quotient.inductionOn with
    | _ v₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ v₂ =>
        exact DataNerodeClass.ext (Quotient.sound
          (DataWord.ofLang_injective (congrArg Prod.fst hEq)))
  have htoSplit_mem : ∀ q : DataNerodeClass L hL_eqv,
      IsSplit (DclFSSet.carrier '' ℱ) (toSplit q).1 (toSplit q).2 := by
    rintro ⟨q⟩; induction q using Quotient.inductionOn with | _ v => exact hwordSplit v
  have hNerodeOrb := hSplitsOrb.of_injOn htoSplit_eqv (fun q _ => htoSplit_mem q)
    htoSplit_inj (fun _ _ _ => Set.mem_univ _)
  exact (orbitFinite_iff_exists_hasAtMostOrbits fun _ => Set.smul_set_univ).mpr ⟨_, hNerodeOrb⟩

/-- **`NRA ∩ co-NRA ⊆ DRA` for finite-depth hierarchical equality atoms.** This partial result is a
restricted case (finite-depth hierarchical equality atoms) of the deterministic-collapse question
`NRA ∩ co-NRA = DRA` for register automata, related to Klin, Lasota and Toruńczyk (FoSSaCS 2021).
For the equivalence hierarchy `(Atom^(d+1), =₁, …, =_d, =)` at each depth `d : ℕ`, when `Atom` is
infinite and `S` is finite, if `L` and `Lᶜ` are recognized by nondeterministic register automata
with arbitrary register counts (without guessing), then both `L` and `Lᶜ` are recognized by
syntactic deterministic register automata. -/
theorem nra_and_coNra_imp_dra_hierEq
    {Atom S : Type*} [Infinite Atom] [Finite S] {d : ℕ}
    {L : Language (S × HierAtom Atom d)}
    (hL : IsNRARecognizable (hierEqStructure Atom d) L)
    (hLc : IsNRARecognizable (hierEqStructure Atom d) Lᶜ) :
    IsDRARecognizable (hierEqStructure Atom d) L ∧
      IsDRARecognizable (hierEqStructure Atom d) Lᶜ := by
  obtain ⟨r₁, _, Q₁, _, A, hAL⟩ := hL
  obtain ⟨r₂, _, Q₂, _, B, hBL⟩ := hLc
  obtain ⟨hEqv, hOF⟩ := orbitFinite_nerodeClass_of_complementary_nras_hierEq A B hAL hBL
  have hDRA : IsDRARecognizable (hierEqStructure Atom d) L :=
    (draRecognizable_iff_orbitFinite_nerodeClass_hierEq hEqv).mpr hOF
  exact ⟨hDRA, hDRA.compl⟩

/-- **`DRA = NRA ∩ co-NRA` over `(Atom^(d+1), =₁, …, =_d, =)` at every depth `d : ℕ`.** For
infinite `Atom` and finite `S`, a data language `L` is recognized by a syntactic deterministic
register automaton if and only if both `L` and `Lᶜ` are recognized by nondeterministic register
automata (with arbitrary numbers of registers, without guessing). -/
theorem draRecognizable_iff_nra_and_coNra_hierEq
    {Atom S : Type*} [Infinite Atom] [Finite S] {d : ℕ}
    {L : Language (S × HierAtom Atom d)} :
    IsDRARecognizable (hierEqStructure Atom d) L ↔
      IsNRARecognizable (hierEqStructure Atom d) L ∧
        IsNRARecognizable (hierEqStructure Atom d) Lᶜ :=
  ⟨fun h => ⟨h.toNRA, h.compl.toNRA⟩,
    fun ⟨hL, hLc⟩ => (nra_and_coNra_imp_dra_hierEq hL hLc).1⟩

/-- **`NRA ∩ co-NRA ⊆ DRA` over `(ℕ^(d+1), =₁, …, =_d, =)`.** For every depth `d : ℕ` and finite
label set `S`, if `L` and `Lᶜ` are recognized by nondeterministic register automata over
`hierEqStructure ℕ d`, then both are recognized by syntactic deterministic register automata. -/
theorem nra_and_coNra_imp_dra_hierEq_nat
    {S : Type*} [Finite S] (d : ℕ) {L : Language (S × HierAtom ℕ d)}
    (hL : IsNRARecognizable (hierEqStructure ℕ d) L)
    (hLc : IsNRARecognizable (hierEqStructure ℕ d) Lᶜ) :
    IsDRARecognizable (hierEqStructure ℕ d) L ∧
      IsDRARecognizable (hierEqStructure ℕ d) Lᶜ :=
  nra_and_coNra_imp_dra_hierEq hL hLc

end HierDeterminization

end Cslib.Automata.Register
