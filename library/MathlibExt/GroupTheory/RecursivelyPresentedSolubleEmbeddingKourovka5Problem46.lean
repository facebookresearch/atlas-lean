/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RE
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Computability.Primrec.List
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Computability.RE
import MathlibExt.Logic.NaturalsAsSumsOfFourSquares
import MathlibExt.NumberTheory.DPRM

/-!
# Recursively presented soluble groups in relatively finitely presented soluble groups

A finitely generated soluble group whose set of relators is recursively enumerable embeds in a
group with finitely many generators that is defined by finitely many relators together with the
identities of the soluble groups of derived length at most `n`, for some `n`.

## Main statements

* `recursivelyPresentedSolubleEmbeds_holds`: the embedding theorem, a positive answer to Problem
  5.46 of the Kourovka Notebook.
-/

namespace MathlibExt.GroupTheory.RecursivelyPresentedSolubleEmbeddingKourovka5Problem46Wanted

open FreeGroup (of)
open Multiplicative (ofAdd toAdd)
open RegularWreathProduct (inl)
open scoped commutatorElement

/-! ### Uniform words -/

section UniformWords

variable {J Q Q' : Type} [Fintype J] [Group Q] [Group Q']

/-- The product of the powers `b j ^ u j`, in a fixed order of the indices. -/
private noncomputable def powProd (b : J → Q) (u : J → ℤ) : Q :=
  ((Finset.univ : Finset J).toList.map fun j ↦ b j ^ u j).prod

private theorem map_powProd (f : Q →* Q') (b : J → Q) (u : J → ℤ) :
    f (powProd b u) = powProd (fun j ↦ f (b j)) u := by
  simp [powProd, map_list_prod, List.map_map, Function.comp_def, map_zpow]

private theorem powProd_zero (b : J → Q) : powProd b 0 = 1 := by
  simp [powProd]

private theorem commute_powProd {b : J → Q} {g : Q} (h : ∀ j, Commute g (b j)) (u : J → ℤ) :
    Commute g (powProd b u) := by
  refine Commute.list_prod_right _ _ fun y hy ↦ ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
  exact (h j).zpow_right _

private theorem powProd_add {b : J → Q} (hb : ∀ i j, Commute (b i) (b j)) (u v : J → ℤ) :
    powProd b (u + v) = powProd b u * powProd b v := by
  unfold powProd
  induction (Finset.univ : Finset J).toList with
  | nil => simp
  | cons i l ih =>
    have h : Commute (b i ^ v i) (l.map fun j ↦ b j ^ u j).prod := by
      refine Commute.list_prod_right _ _ fun y hy ↦ ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      exact (hb i j).zpow_zpow _ _
    simp only [List.map_cons, List.prod_cons, Pi.add_apply] at ih ⊢
    rw [ih, zpow_add, mul_assoc, ← mul_assoc (b i ^ v i), h.eq]
    simp only [mul_assoc]

/-- The commutator of `x` with the conjugate of `c` by `powProd b u`. -/
private noncomputable def uniformWord (b : J → Q) (x c : Q) (u : J → ℤ) : Q :=
  ⁅x, (powProd b u)⁻¹ * c * powProd b u⁆

private theorem map_uniformWord (f : Q →* Q') (b : J → Q) (x c : Q) (u : J → ℤ) :
    f (uniformWord b x c u) = uniformWord (fun j ↦ f (b j)) (f x) (f c) u := by
  simp [uniformWord, map_commutatorElement, map_powProd]

private theorem uniformWord_conj {b : J → Q} (hb : ∀ i j, Commute (b i) (b j)) (x c : Q)
    (u v : J → ℤ) :
    uniformWord b x ((powProd b u)⁻¹ * c * powProd b u) v = uniformWord b x c (u + v) := by
  simp only [uniformWord, powProd_add hb, mul_inv_rev, mul_assoc]

omit [Fintype J] in
private theorem int_pi_induction [Finite J] [DecidableEq J] {p : (J → ℤ) → Prop} (zero : p 0)
    (single : ∀ j, p (Pi.single j 1)) (add : ∀ u v, p u → p v → p (u + v))
    (neg : ∀ u, p u → p (-u)) (z : J → ℤ) : p z := by
  have := Fintype.ofFinite J
  let S : AddSubgroup (J → ℤ) :=
    { carrier := {z | p z}
      zero_mem' := zero
      add_mem' := fun {u v} hu hv ↦ add u v hu hv
      neg_mem' := fun {u} hu ↦ neg u hu }
  have hz : z = ∑ j, z j • (Pi.single j (1 : ℤ) : J → ℤ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  change z ∈ S
  rw [hz]
  exact S.sum_mem fun j _ ↦ S.zsmul_mem (single j) _

/-- One relation between uniform words spreads to an affine family of relations, given elements `e`
that move the letters `c` along the family and fix the other letters. -/
private theorem family_of_shift [DecidableEq J] {b e : J → Q} {x : Q} {c : Fin 3 → Q}
    {A : Fin 3 → (J → ℤ) →+ (J → ℤ)} {a : Fin 3 → J → ℤ}
    (hb : ∀ i j, Commute (b i) (b j)) (heb : ∀ i j, Commute (e i) (b j))
    (hex : ∀ j, Commute (e j) x)
    (hec : ∀ s j, Commute (c s) (e j * (powProd b (A s (Pi.single j 1)))⁻¹))
    (h : uniformWord b x (c 0) (a 0) =
      uniformWord b x (c 1) (a 1) * uniformWord b x (c 2) (a 2)) (z : J → ℤ) :
    uniformWord b x (c 0) (A 0 z + a 0) =
      uniformWord b x (c 1) (A 1 z + a 1) * uniformWord b x (c 2) (A 2 z + a 2) := by
  obtain ⟨g, hgb, hgx, hgc⟩ : ∃ g : Q, (∀ j, Commute g (b j)) ∧ Commute g x ∧
      ∀ s, Commute (c s) (g * (powProd b (A s z))⁻¹) := by
    induction z using int_pi_induction with
    | zero => exact ⟨1, by simp [powProd_zero]⟩
    | single j => exact ⟨e j, heb j, hex j, fun s ↦ hec s j⟩
    | add u v hu hv =>
      obtain ⟨g, hgb, hgx, hgc⟩ := hu
      obtain ⟨k, hkb, hkx, hkc⟩ := hv
      refine ⟨g * k, fun j ↦ (hgb j).mul_left (hkb j), hgx.mul_left hkx, fun s ↦ ?_⟩
      have h1 : g * k * (powProd b (A s (u + v)))⁻¹ =
          g * (powProd b (A s u))⁻¹ * (k * (powProd b (A s v))⁻¹) := by
        rw [add_comm, map_add, powProd_add hb, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc k,
          ← mul_assoc _ k, (commute_powProd hkb (A s u)).inv_right.eq]
      exact h1 ▸ (hgc s).mul_right (hkc s)
    | neg u hu =>
      obtain ⟨g, hgb, hgx, hgc⟩ := hu
      refine ⟨g⁻¹, fun j ↦ (hgb j).inv_left, hgx.inv_left, fun s ↦ ?_⟩
      have h1 : powProd b (A s (-u)) = (powProd b (A s u))⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← powProd_add hb, ← map_add, neg_add_cancel, map_zero,
          powProd_zero]
      have h2 : g⁻¹ * (powProd b (A s (-u)))⁻¹ = (g * (powProd b (A s u))⁻¹)⁻¹ := by
        rw [h1, mul_inv_rev, (commute_powProd hgb (A s u)).inv_right.inv_inv.eq]
      exact h2 ▸ (hgc s).inv_right
  have hconj : ∀ s, g⁻¹ * uniformWord b x (c s) (a s) * g =
      uniformWord b x (c s) (A s z + a s) := fun s ↦ by
    have hfix : ∀ y, Commute g y → MulAut.conj g⁻¹ y = y := fun y hy ↦ by
      rw [MulAut.conj_apply, inv_inv, mul_assoc, ← hy.eq, inv_mul_cancel_left]
    have hc : MulAut.conj g⁻¹ (c s) = (powProd b (A s z))⁻¹ * c s * powProd b (A s z) := by
      have h1 := hfix _ (commute_powProd hgb (A s z))
      have h2 := (hgc s).eq
      generalize powProd b (A s z) = B at h1 h2 ⊢
      rw [MulAut.conj_apply, inv_inv] at h1 ⊢
      calc g⁻¹ * c s * g = g⁻¹ * (c s * (g * B⁻¹)) * B := by group
        _ = _ := by rw [h2]; group
    have h1 := map_uniformWord (MulAut.conj g⁻¹).toMonoidHom b x (c s) (a s)
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, hfix _ (hgb _), hfix _ hgx,
      hc, uniformWord_conj hb] at h1
    simpa using h1
  rw [← hconj 0, ← hconj 1, ← hconj 2, h]
  group

/-- If conjugation by `s` multiplies each letter `y l` by a partner `y' l`, and the letters commute
with the partners, then the partners satisfy every relation of the letters. -/
private theorem lift_eq_one_of_conj {Λ : Type} {y y' : Λ → Q} {s : Q}
    (hs : ∀ l, s⁻¹ * y l * s = y l * y' l) (hc : ∀ l l', Commute (y l) (y' l'))
    {w : FreeGroup Λ} (hw : FreeGroup.lift y w = 1) : FreeGroup.lift y' w = 1 := by
  have h1 : ∀ l w, Commute (y l) (FreeGroup.lift y' w) := fun l w ↦ by
    induction w using FreeGroup.induction_on with
    | one => simp
    | of l' => simpa using hc l l'
    | inv_of l' h => simpa using h
    | mul u v hu hv => simpa using hu.mul_right hv
  have h2 : ∀ w w', Commute (FreeGroup.lift y w) (FreeGroup.lift y' w') := fun w w' ↦ by
    induction w using FreeGroup.induction_on with
    | one => simp
    | of l => simpa using h1 l w'
    | inv_of l h => simpa using h
    | mul u v hu hv => simpa using hu.mul_left hv
  have h3 : ∀ w, s⁻¹ * FreeGroup.lift y w * s = FreeGroup.lift y w * FreeGroup.lift y' w :=
    fun w ↦ by
      induction w using FreeGroup.induction_on with
      | one => simp
      | of l => simpa using hs l
      | inv_of l h =>
        rw [map_inv, map_inv, (h2 _ _).inv_inv.eq]
        simpa [mul_assoc] using congrArg (·⁻¹) h
      | mul u v hu hv =>
        calc s⁻¹ * FreeGroup.lift y (u * v) * s
            = s⁻¹ * FreeGroup.lift y u * s * (s⁻¹ * FreeGroup.lift y v * s) := by
              rw [map_mul]; group
          _ = FreeGroup.lift y u * (FreeGroup.lift y' u * FreeGroup.lift y v) *
                FreeGroup.lift y' v := by rw [hu, hv]; simp only [mul_assoc]
          _ = _ := by rw [← (h2 v u).eq]; simp only [map_mul, mul_assoc]
  simpa [hw] using (h3 w).symm

end UniformWords

/-! ### Wreath products -/

section Wreath

variable {D Q : Type} [Group D] [Group Q]

private theorem isSolvable_fun (ι D : Type) [Group D] [Group.IsSolvable D] :
    Group.IsSolvable (ι → D) := by
  obtain ⟨n, hn⟩ := (Group.isSolvable_def D).1 inferInstance
  refine (Group.isSolvable_def _).2 ⟨n, eq_bot_iff.2 fun f hf ↦ ?_⟩
  refine Subgroup.mem_bot.2 (funext fun i ↦ ?_)
  have h := Subgroup.map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom (fun _ : ι ↦ D) i) n
    (Subgroup.mem_map_of_mem _ hf)
  rw [hn] at h
  simpa using h

/-- The inclusion of the base group of a wreath product. -/
private def base (D Q : Type) [Group D] [Group Q] : (Q → D) →* D ≀ᵣ Q :=
  MonoidHom.mk' (fun f ↦ ⟨f, 1⟩) fun f g ↦ by ext x <;> simp

@[simp] private theorem base_left (f : Q → D) : (base D Q f).left = f := rfl

@[simp] private theorem base_right (f : Q → D) : (base D Q f).right = 1 := rfl

private theorem isSolvable_wreath [Group.IsSolvable D] [Group.IsSolvable Q] :
    Group.IsSolvable (D ≀ᵣ Q) := by
  have := isSolvable_fun Q D
  refine Group.isSolvable_of_ker_le_range (base D Q) RegularWreathProduct.rightHom fun a ha ↦ ?_
  have ha' : a.right = 1 := ha
  exact ⟨a.left, by ext x <;> simp [ha']⟩

private theorem inl_conj_base (q : Q) (f : Q → D) :
    (inl q : D ≀ᵣ Q)⁻¹ * base D Q f * inl q = base D Q fun x ↦ f (q * x) := by
  ext x <;> simp

private theorem commute_inl_base_const (q : Q) (d : D) :
    Commute (inl q : D ≀ᵣ Q) (base D Q fun _ ↦ d) := by
  ext x <;> simp

end Wreath

/-! ### The soluble model -/

section Model

/-- The group in which the values of the uniform words are computed. -/
private abbrev ValueGroup (G J : Type) [Group G] := (G ≀ᵣ G) ≀ᵣ Multiplicative (J → ℤ)

/-- Functions of an integer point with values in the value group, together with the shifts. -/
private abbrev FamilyGroup (G J : Type) [Group G] := ValueGroup G J ≀ᵣ Multiplicative (J → ℤ)

/-- The model: one family group for each family `φ`, acting on functions to the value group. -/
private abbrev Model (G J Φ : Type) [Group G] := ValueGroup G J ≀ᵣ (Φ → FamilyGroup G J)

variable {G I J Φ : Type} [Group G]

/-- The letters `b` act as the coordinate shifts. -/
private def valueB [DecidableEq J] (j : J) : ValueGroup G J := inl (ofAdd (Pi.single j 1))

/-- The letter `c i` is the function `v i`, with values in the acting copy of `G`. -/
private def valueC (v : I → (J → ℤ) → G) (i : I) : ValueGroup G J :=
  base _ _ fun u ↦ inl (v i (toAdd u))

/-- The elements of the model that are constant functions. -/
private def modelConst : ValueGroup G J →* Model G J Φ :=
  (base _ _).comp (Pi.constMonoidHom _ _)

private theorem modelConst_injective :
    Function.Injective (modelConst : ValueGroup G J →* Model G J Φ) := fun a b h ↦ by
  simpa [modelConst] using congrFun (congrArg RegularWreathProduct.left h) 1

/-- The family group of the family `φ`, acting on functions. -/
private def modelCopy [DecidableEq Φ] (φ : Φ) : FamilyGroup G J →* Model G J Φ :=
  inl.comp (MonoidHom.mulSingle (fun _ ↦ FamilyGroup G J) φ)

/-- The function whose value at `p` is the inverse of the value of `p φ` at the origin. -/
private def modelS (φ : Φ) : Model G J Φ := base _ _ fun p ↦ ((p φ).left 1)⁻¹

/-- Conjugation by `modelS φ` multiplies a function by its value at the origin. -/
private theorem modelS_conj [DecidableEq Φ] (φ : Φ) (f : Multiplicative (J → ℤ) → ValueGroup G J) :
    (modelS φ)⁻¹ * modelCopy φ (base _ _ f) * modelS φ =
      (modelCopy φ (base _ _ f) * modelConst (f 1) : Model G J Φ) := by
  have h : (modelS φ : Model G J Φ)⁻¹ = base _ _ fun p ↦ (p φ).left 1 := by
    rw [modelS, ← map_inv]
    congr 1
    funext p
    simp
  have h1 : (modelCopy φ (base _ _ f))⁻¹ * (modelS φ)⁻¹ * modelCopy φ (base _ _ f) =
      (base _ _ fun p ↦ f 1 * (p φ).left 1 : Model G J Φ) := by
    rw [h]
    simp only [modelCopy, MonoidHom.comp_apply]
    rw [inl_conj_base]
    congr 1
    funext p
    simp
  calc (modelS φ)⁻¹ * modelCopy φ (base _ _ f) * modelS φ
      = modelCopy φ (base _ _ f) *
          ((modelCopy φ (base _ _ f))⁻¹ * (modelS φ)⁻¹ * modelCopy φ (base _ _ f)) *
          modelS φ := by group
    _ = _ := by
      rw [h1, mul_assoc, modelS, ← map_mul]
      congr 1
      simp only [modelConst, MonoidHom.comp_apply]
      congr 1
      funext p
      simp

variable [Fintype J]

/-- The letter `x` is supported at the origin, where it is the identity function of `G`. -/
private def valueX : ValueGroup G J := base _ _ (Pi.mulSingle 1 (base G G id))

/-- The copy of `G` formed by the values of the uniform words. -/
private def valueEmb : G →* ValueGroup G J :=
  (base _ _).comp ((MonoidHom.mulSingle (fun _ ↦ G ≀ᵣ G) 1).comp ((base G G).comp
    (Pi.constMonoidHom G G)))

private theorem valueEmb_injective :
    Function.Injective (valueEmb : G →* ValueGroup G J) := by
  intro g h hgh
  have h1 := congrFun (congrArg RegularWreathProduct.left hgh) 1
  have h2 := congrFun (congrArg RegularWreathProduct.left h1) 1
  simpa [valueEmb] using h2

variable [DecidableEq J]

private theorem powProd_valueB (u : J → ℤ) :
    powProd (valueB : J → ValueGroup G J) u = inl (ofAdd u) := by
  refine (map_powProd inl (fun j : J ↦ ofAdd (Pi.single j (1 : ℤ) : J → ℤ)) u).symm.trans ?_
  rw [powProd, Finset.prod_map_toList]
  simp only [← ofAdd_zsmul, ← ofAdd_sum]
  congr 2
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

omit [Fintype J] in
private theorem commute_valueB (i j : J) : Commute (valueB i : ValueGroup G J) (valueB j) :=
  (Commute.all _ _).map inl

private theorem uniformWord_value (v : I → (J → ℤ) → G) (i : I) (u : J → ℤ) :
    uniformWord valueB valueX (valueC v i) u = valueEmb (v i u) := by
  have h : ⁅base G G id, (inl (v i u) : G ≀ᵣ G)⁆ =
      base G G (Pi.constMonoidHom G G (v i u)) := by
    ext t <;> simp [commutatorElement_def]
  rw [uniformWord, powProd_valueB, valueC, inl_conj_base, valueX, ← map_commutatorElement]
  simp only [valueEmb, MonoidHom.comp_apply]
  congr 1
  funext x
  by_cases hx : x = 1
  · subst hx
    simpa [commutatorElement_def] using h
  · simp [commutatorElement_def, Pi.mulSingle_eq_of_ne hx]

/-- The letters `b` as constant functions of the parameter. -/
private def familyB (j : J) : FamilyGroup G J := base _ _ fun _ ↦ valueB j

/-- The letter `x` as a constant function of the parameter. -/
private def familyX : FamilyGroup G J := base _ _ fun _ ↦ valueX

/-- The letter `c i`, conjugated by the power of the letters `b` which depends linearly on the
parameter. -/
private noncomputable def familyC (v : I → (J → ℤ) → G) (A : (J → ℤ) →+ (J → ℤ)) (i : I) :
    FamilyGroup G J :=
  base _ _ fun z ↦ (powProd valueB (A (toAdd z)))⁻¹ * valueC v i * powProd valueB (A (toAdd z))

/-- The shifts of the parameter. -/
private def familyE (j : J) : FamilyGroup G J := inl (ofAdd (Pi.single j 1))

private theorem powProd_familyB (u : J → ℤ) :
    powProd (familyB : J → FamilyGroup G J) u = base _ _ fun _ ↦ powProd valueB u :=
  (map_powProd ((base (ValueGroup G J) _).comp (Pi.constMonoidHom _ _)) valueB u).symm

omit [Fintype J] in
private theorem commute_familyB (i j : J) : Commute (familyB i : FamilyGroup G J) (familyB j) :=
  (commute_valueB i j).map ((base (ValueGroup G J) _).comp (Pi.constMonoidHom _ _))

private theorem uniformWord_family (v : I → (J → ℤ) → G) (A : (J → ℤ) →+ (J → ℤ)) (i : I)
    (a : J → ℤ) : uniformWord familyB familyX (familyC v A i) a =
      base _ _ fun z ↦ valueEmb (v i (A (toAdd z) + a)) := by
  refine (map_uniformWord (base (ValueGroup G J) _) (fun j _ ↦ valueB j) (fun _ ↦ valueX) _
    a).symm.trans ?_
  congr 1
  funext z
  refine (map_uniformWord (Pi.evalMonoidHom (fun _ ↦ ValueGroup G J) z) _ _ _ a).trans ?_
  exact (uniformWord_conj commute_valueB _ _ _ _).trans (uniformWord_value v i _)

private theorem commute_familyC (v : I → (J → ℤ) → G) (A : (J → ℤ) →+ (J → ℤ)) (i : I) (j : J) :
    Commute (familyC v A i) (familyE j * (powProd familyB (A (Pi.single j 1)))⁻¹) := by
  have h : (familyE j)⁻¹ * familyC v A i * familyE j = (powProd familyB (A (Pi.single j 1)))⁻¹ *
      familyC v A i * powProd familyB (A (Pi.single j 1)) := by
    rw [familyE, familyC, inl_conj_base, powProd_familyB, ← map_inv, ← map_mul, ← map_mul]
    congr 1
    funext z
    simp only [toAdd_mul, toAdd_ofAdd, map_add, Pi.mul_apply, Pi.inv_apply]
    rw [add_comm (A (Pi.single j 1)), powProd_add (b := (valueB : J → ValueGroup G J))
      commute_valueB]
    group
  generalize (powProd familyB (A (Pi.single j 1)) : FamilyGroup G J) = B at h ⊢
  calc familyC v A i * (familyE j * B⁻¹)
      = familyE j * ((familyE j)⁻¹ * familyC v A i * familyE j) * B⁻¹ := by group
    _ = _ := by rw [h]; group

end Model

/-! ### Finitely many relations -/

section Presentation

/-- The generators: the letters `b`, `x`, `c` of the uniform words and, for each family `φ`, a copy
of the letters it involves, the shifts `e` and the letter `s` which transfers relations. -/
private inductive Gen (I J Φ : Type)
  | c (i : I)
  | b (j : J)
  | x
  | copyC (φ : Φ) (s : Fin 3)
  | copyB (φ : Φ) (j : J)
  | copyX (φ : Φ)
  | e (φ : Φ) (j : J)
  | s (φ : Φ)
  deriving Fintype

/-- The copied letters of the family `φ`. -/
private def copy {I J Φ : Type} (φ : Φ) : J ⊕ Fin 3 ⊕ Unit → Gen I J Φ
  | .inl j => .copyB φ j
  | .inr (.inl s) => .copyC φ s
  | .inr (.inr _) => .copyX φ

/-- The letters of which `copy φ` lists the copies. -/
private def original {I J Φ : Type} (i : Φ → Fin 3 → I) (φ : Φ) : J ⊕ Fin 3 ⊕ Unit → Gen I J Φ
  | .inl j => .b j
  | .inr (.inl s) => .c (i φ s)
  | .inr (.inr _) => .x

/-- Names of the relations, spelled out in `sides`: for each family `φ`, the copies of the letters
`b` commute (`bb`); the shifts commute with the copies of the letters `b` (`eb`) and of `x` (`ex`);
a shift conjugates the copy of a letter `c` like a power of the copies of the letters `b` (`ec`);
the family holds at the origin for the copies (`base`); conjugation by `s` multiplies the copy of a
letter by the letter itself (`conj`); and copies commute with the letters themselves (`comm`). -/
private inductive Rel (J Φ : Type)
  | bb (φ : Φ) (j k : J)
  | eb (φ : Φ) (j k : J)
  | ex (φ : Φ) (j : J)
  | ec (φ : Φ) (s : Fin 3) (j : J)
  | base (φ : Φ)
  | conj (φ : Φ) (l : J ⊕ Fin 3 ⊕ Unit)
  | comm (φ : Φ) (l l' : J ⊕ Fin 3 ⊕ Unit)
  deriving Fintype

variable {I J Φ Q : Type} [Fintype J] [DecidableEq J] [Group Q]

/-- The two sides of each relation, evaluated at the values `q` of the generators. -/
private noncomputable def sides (i : Φ → Fin 3 → I) (A : Φ → Fin 3 → (J → ℤ) →+ (J → ℤ))
    (a : Φ → Fin 3 → J → ℤ) (q : Gen I J Φ → Q) : Rel J Φ → Q × Q
  | .bb φ j k => (q (.copyB φ j) * q (.copyB φ k), q (.copyB φ k) * q (.copyB φ j))
  | .eb φ j k => (q (.e φ j) * q (.copyB φ k), q (.copyB φ k) * q (.e φ j))
  | .ex φ j => (q (.e φ j) * q (.copyX φ), q (.copyX φ) * q (.e φ j))
  | .ec φ s j =>
    (q (.copyC φ s) * (q (.e φ j) * (powProd (q ∘ .copyB φ) (A φ s (Pi.single j 1)))⁻¹),
      q (.e φ j) * (powProd (q ∘ .copyB φ) (A φ s (Pi.single j 1)))⁻¹ * q (.copyC φ s))
  | .base φ => (uniformWord (q ∘ .copyB φ) (q (.copyX φ)) (q (.copyC φ 0)) (a φ 0),
      uniformWord (q ∘ .copyB φ) (q (.copyX φ)) (q (.copyC φ 1)) (a φ 1) *
        uniformWord (q ∘ .copyB φ) (q (.copyX φ)) (q (.copyC φ 2)) (a φ 2))
  | .conj φ l => ((q (.s φ))⁻¹ * q (copy φ l) * q (.s φ), q (copy φ l) * q (original i φ l))
  | .comm φ l l' => (q (copy φ l) * q (original i φ l'), q (original i φ l') * q (copy φ l))

private theorem lift_sides (i : Φ → Fin 3 → I) (A : Φ → Fin 3 → (J → ℤ) →+ (J → ℤ))
    (a : Φ → Fin 3 → J → ℤ) (q : Gen I J Φ → Q) (ρ : Rel J Φ) :
    FreeGroup.lift q ((sides i A a of ρ).1 * (sides i A a of ρ).2⁻¹) = 1 ↔
      (sides i A a q ρ).1 = (sides i A a q ρ).2 := by
  rw [map_mul, map_inv, mul_inv_eq_one]
  cases ρ <;> simp [sides, map_powProd, map_uniformWord, Function.comp_def]

/-- The relations imply every instance of every family. -/
private theorem family_of_sides {i : Φ → Fin 3 → I} {A : Φ → Fin 3 → (J → ℤ) →+ (J → ℤ)}
    {a : Φ → Fin 3 → J → ℤ} {q : Gen I J Φ → Q}
    (h : ∀ ρ, (sides i A a q ρ).1 = (sides i A a q ρ).2) (φ : Φ) (z : J → ℤ) :
    uniformWord (q ∘ .b) (q .x) (q (.c (i φ 0))) (A φ 0 z + a φ 0) =
      uniformWord (q ∘ .b) (q .x) (q (.c (i φ 1))) (A φ 1 z + a φ 1) *
        uniformWord (q ∘ .b) (q .x) (q (.c (i φ 2))) (A φ 2 z + a φ 2) := by
  have h1 := family_of_shift (fun j k ↦ h (.bb φ j k)) (fun j k ↦ h (.eb φ j k))
    (fun j ↦ h (.ex φ j)) (fun s j ↦ h (.ec φ s j)) (h (.base φ)) z
  let W (s : Fin 3) : FreeGroup (J ⊕ Fin 3 ⊕ Unit) :=
    uniformWord (of ∘ .inl) (of (.inr (.inr ()))) (of (.inr (.inl s))) (A φ s z + a φ s)
  have hW : ∀ (r : J ⊕ Fin 3 ⊕ Unit → Q) (s : Fin 3), FreeGroup.lift r (W s) =
      uniformWord (r ∘ .inl) (r (.inr (.inr ()))) (r (.inr (.inl s))) (A φ s z + a φ s) :=
    fun r s ↦ by simp [W, map_uniformWord, Function.comp_def]
  have h2 := lift_eq_one_of_conj (w := W 0 * (W 1 * W 2)⁻¹) (fun l ↦ h (.conj φ l))
    (fun l l' ↦ h (.comm φ l l')) (by
      rw [map_mul, map_inv, map_mul, hW, hW, hW, mul_inv_eq_one]
      exact h1)
  rw [map_mul, map_inv, map_mul, hW, hW, hW, mul_inv_eq_one] at h2
  exact h2

/-- For some `n`, the group `H` is finitely presented in the variety of soluble groups of derived
length at most `n`. -/
private def IsSolublyPresented (H : Type) [Group H] : Prop :=
  ∃ (n k : ℕ) (R : List (List (Fin k × Bool))) (ψ : FreeGroup (Fin k) →* H),
    Function.Surjective ψ ∧ ψ.ker = Subgroup.normalClosure {w | ∃ l ∈ R, w = FreeGroup.mk l} ⊔
      Subgroup.derivedSeries (FreeGroup (Fin k)) n

/-- Elements of a soluble group that satisfy finitely many relators are images of elements which
satisfy them in a group finitely presented in a variety of soluble groups. -/
private theorem exists_presentation {Γ M : Type} [Finite Γ] [Group M] [Group.IsSolvable M]
    (m : Γ → M) {S : Set (FreeGroup Γ)} (hS : S.Finite) (hm : ∀ r ∈ S, FreeGroup.lift m r = 1) :
    ∃ (H : Type) (_ : Group H) (q : Γ → H) (π : H →* M), IsSolublyPresented H ∧
      (∀ r ∈ S, FreeGroup.lift q r = 1) ∧ ∀ γ, π (q γ) = m γ := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin Γ
  obtain ⟨n, hn⟩ := (Group.isSolvable_def M).1 inferInstance
  let R : List (List (Fin k × Bool)) := hS.toFinset.toList.map fun r ↦ (FreeGroup.map e r).toWord
  let N : Subgroup (FreeGroup (Fin k)) :=
    Subgroup.normalClosure {w | ∃ l ∈ R, w = FreeGroup.mk l} ⊔
      Subgroup.derivedSeries (FreeGroup (Fin k)) n
  have hcomp : (FreeGroup.lift (m ∘ e.symm)).comp (FreeGroup.map e) = FreeGroup.lift m := by
    ext γ
    simp
  have hker : N ≤ (FreeGroup.lift (m ∘ e.symm)).ker := by
    refine sup_le (Subgroup.normalClosure_le_normal ?_) fun w hw ↦ ?_
    · rintro _ ⟨l, hl, rfl⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
      rw [SetLike.mem_coe, MonoidHom.mem_ker, FreeGroup.mk_toWord]
      exact (DFunLike.congr_fun hcomp r).trans (hm r (by simpa using hr))
    · have h := Subgroup.map_derivedSeries_le_derivedSeries (FreeGroup.lift (m ∘ e.symm)) n
        (Subgroup.mem_map_of_mem _ hw)
      rwa [hn, Subgroup.mem_bot] at h
  have hq : FreeGroup.lift (fun γ ↦ QuotientGroup.mk' N (of (e γ))) =
      (QuotientGroup.mk' N).comp (FreeGroup.map e) := by
    ext γ
    simp
  refine ⟨FreeGroup (Fin k) ⧸ N, inferInstance, fun γ ↦ QuotientGroup.mk' N (of (e γ)),
    QuotientGroup.lift N (FreeGroup.lift (m ∘ e.symm)) hker,
    ⟨n, k, R, QuotientGroup.mk' N, QuotientGroup.mk'_surjective N, QuotientGroup.ker_mk' N⟩,
    fun r hr ↦ ?_, fun γ ↦ by simp⟩
  rw [hq]
  exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left (Subgroup.subset_normalClosure
    ⟨_, List.mem_map.2 ⟨r, by simpa using hr, rfl⟩, FreeGroup.mk_toWord.symm⟩))

variable {G : Type} [Group G]

/-- The values of the generators in the model. -/
private noncomputable def modelVal [DecidableEq Φ] (v : I → (J → ℤ) → G) (i : Φ → Fin 3 → I)
    (A : Φ → Fin 3 → (J → ℤ) →+ (J → ℤ)) : Gen I J Φ → Model G J Φ
  | .c k => modelConst (valueC v k)
  | .b j => modelConst (valueB j)
  | .x => modelConst valueX
  | .copyC φ s => modelCopy φ (familyC v (A φ s) (i φ s))
  | .copyB φ j => modelCopy φ (familyB j)
  | .copyX φ => modelCopy φ familyX
  | .e φ j => modelCopy φ (familyE j)
  | .s φ => modelS φ

private theorem sides_modelVal [DecidableEq Φ] {v : I → (J → ℤ) → G} {i : Φ → Fin 3 → I}
    {A : Φ → Fin 3 → (J → ℤ) →+ (J → ℤ)} {a : Φ → Fin 3 → J → ℤ}
    (hv : ∀ φ z, v (i φ 0) (A φ 0 z + a φ 0) =
      v (i φ 1) (A φ 1 z + a φ 1) * v (i φ 2) (A φ 2 z + a φ 2)) (ρ : Rel J Φ) :
    (sides i A a (modelVal v i A) ρ).1 = (sides i A a (modelVal v i A) ρ).2 := by
  rcases ρ with ⟨φ, j, k⟩ | ⟨φ, j, k⟩ | ⟨φ, j⟩ | ⟨φ, s, j⟩ | φ | ⟨φ, l⟩ | ⟨φ, l, l'⟩
  · exact (commute_familyB j k).map (modelCopy φ)
  · exact (commute_inl_base_const _ _).map (modelCopy φ)
  · exact (commute_inl_base_const _ _).map (modelCopy φ)
  · have h := (commute_familyC v (A φ s) (i φ s) j).map (modelCopy φ : _ →* Model G J Φ)
    rw [map_mul, map_inv, map_powProd] at h
    exact h
  · have h : ∀ s, uniformWord (modelVal v i A ∘ .copyB φ) (modelVal v i A (.copyX φ))
        (modelVal v i A (.copyC φ s)) (a φ s) = modelCopy φ (base _ _ fun z ↦
          valueEmb (v (i φ s) (A φ s (toAdd z) + a φ s))) := fun s ↦ by
      rw [← uniformWord_family, map_uniformWord]
      rfl
    simp only [sides]
    rw [h, h, h, ← map_mul, ← map_mul]
    congr 2
    funext z
    rw [hv φ, map_mul]
    rfl
  · rcases l with j | s | _
    · exact modelS_conj φ _
    · refine (modelS_conj φ _).trans ?_
      simp [sides, modelVal, copy, original, familyC, powProd_zero]
    · exact modelS_conj φ _
  · rcases l with j | s | _ <;> rcases l' with j' | s' | _ <;>
      exact commute_inl_base_const _ _

/-- **Affine families of relations follow from finitely many relations.** Let `v` assign an element
of a soluble group to every state and every integer point, and let finitely many families of
equations, each an equation between three values at points depending affinely on a parameter, hold
for all values of the parameter. Then the values are images of elements `E k u` of a group finitely
presented in a variety of soluble groups, and these elements satisfy the families. -/
private theorem exists_enforce {I J Φ G : Type} [Finite I] [Finite J] [Finite Φ] [Group G]
    [Group.IsSolvable G] (v : I → (J → ℤ) → G)
    (i : Φ → Fin 3 → I) (A : Φ → Fin 3 → (J → ℤ) →+ (J → ℤ)) (a : Φ → Fin 3 → J → ℤ)
    (hv : ∀ φ z, v (i φ 0) (A φ 0 z + a φ 0) =
      v (i φ 1) (A φ 1 z + a φ 1) * v (i φ 2) (A φ 2 z + a φ 2)) :
    ∃ (H : Type) (_ : Group H) (E : I → (J → ℤ) → H) (M : Type) (_ : Group M) (π : H →* M)
      (δ : G →* M), IsSolublyPresented H ∧
      (∀ φ z, E (i φ 0) (A φ 0 z + a φ 0) =
        E (i φ 1) (A φ 1 z + a φ 1) * E (i φ 2) (A φ 2 z + a φ 2)) ∧
      Function.Injective δ ∧ ∀ k u, π (E k u) = δ (v k u) := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  have := Fintype.ofFinite Φ
  have : Group.IsSolvable (G ≀ᵣ G) := isSolvable_wreath
  have : Group.IsSolvable (ValueGroup G J) := isSolvable_wreath
  have : Group.IsSolvable (FamilyGroup G J) := isSolvable_wreath
  have := isSolvable_fun Φ (FamilyGroup G J)
  have : Group.IsSolvable (Model G J Φ) := isSolvable_wreath
  obtain ⟨H, hH, q, π, hHp, hq, hπ⟩ := exists_presentation (modelVal v i A)
    (Set.finite_range fun ρ ↦ (sides i A a of ρ).1 * (sides i A a of ρ).2⁻¹) (by
      rintro _ ⟨ρ, rfl⟩
      exact (lift_sides i A a _ ρ).2 (sides_modelVal hv ρ))
  refine ⟨H, hH, fun i ↦ uniformWord (q ∘ .b) (q .x) (q (.c i)), Model G J Φ, inferInstance, π,
    modelConst.comp valueEmb, hHp, family_of_sides fun ρ ↦ (lift_sides i A a q ρ).1 (hq _ ⟨ρ, rfl⟩),
    modelConst_injective.comp valueEmb_injective, fun k u ↦ ?_⟩
  rw [map_uniformWord, MonoidHom.comp_apply, ← uniformWord_value, map_uniformWord]
  simp only [Function.comp_apply, hπ]
  rfl

end Presentation

/-! ### Diophantine sets and quadratic equations -/

section Quadratic

/-- The function `c + l x + a x * b x` of the integer unknowns `x`. -/
private structure Quad (α : Type) where
  c : ℤ
  l : (α → ℤ) →+ ℤ
  a : (α → ℤ) →+ ℤ
  b : (α → ℤ) →+ ℤ

variable {α β : Type}

private def Quad.eval (r : Quad α) (x : α → ℤ) : ℤ := r.c + r.l x + r.a x * r.b x

/-- Substitution of unknowns, as an additive map. -/
private def reindex (f : α → β) : (β → ℤ) →+ (α → ℤ) where
  toFun x := x ∘ f
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] private theorem reindex_apply (f : α → β) (x : β → ℤ) : reindex f x = x ∘ f := rfl

private def Quad.map (f : α → β) (r : Quad α) : Quad β :=
  ⟨r.c, r.l.comp (reindex f), r.a.comp (reindex f), r.b.comp (reindex f)⟩

@[simp] private theorem Quad.eval_map (f : α → β) (r : Quad α) (x : β → ℤ) :
    (r.map f).eval x = r.eval (x ∘ f) := rfl

/-- The coordinate functions, as additive maps. -/
private def coord (i : α) : (α → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ ↦ ℤ) i

@[simp] private theorem coord_apply (i : α) (x : α → ℤ) : coord i x = x i := rfl

/-- The sets of integer points cut out by finitely many quadratic equations in finitely many
further integer unknowns. -/
private def QuadDefinable (S : Set (α → ℤ)) : Prop :=
  ∃ (β : Type) (_ : Finite β) (L : List (Quad (α ⊕ β))),
    ∀ v, v ∈ S ↔ ∃ t : β → ℤ, ∀ r ∈ L, r.eval (Sum.elim v t) = 0

private theorem quadDefinable_eq (r : Quad α) : QuadDefinable {v | r.eval v = 0} :=
  ⟨Empty, inferInstance, [r.map Sum.inl], fun v ↦ by simp⟩

private theorem quadDefinable_univ : QuadDefinable (Set.univ : Set (α → ℤ)) :=
  ⟨Empty, inferInstance, [], fun v ↦ by simp⟩

private theorem QuadDefinable.inter {S T : Set (α → ℤ)} (hS : QuadDefinable S)
    (hT : QuadDefinable T) : QuadDefinable (S ∩ T) := by
  obtain ⟨β, hβ, L, hL⟩ := hS
  obtain ⟨γ, hγ, K, hK⟩ := hT
  refine ⟨β ⊕ γ, inferInstance, L.map (Quad.map (Sum.map id Sum.inl)) ++
    K.map (Quad.map (Sum.map id Sum.inr)), fun v ↦ ?_⟩
  rw [Set.mem_inter_iff, hL, hK]
  simp only [List.forall_mem_append, List.forall_mem_map, Quad.eval_map, Sum.elim_comp_map,
    Function.comp_id]
  constructor
  · rintro ⟨⟨t, ht⟩, u, hu⟩
    exact ⟨Sum.elim t u, by simpa using ht, by simpa using hu⟩
  · rintro ⟨t, ht, hu⟩
    exact ⟨⟨_, ht⟩, _, hu⟩

private theorem QuadDefinable.preimage {S : Set (α → ℤ)} (hS : QuadDefinable S) (f : α → β) :
    QuadDefinable {v : β → ℤ | v ∘ f ∈ S} := by
  obtain ⟨γ, hγ, L, hL⟩ := hS
  refine ⟨γ, hγ, L.map (Quad.map (Sum.map f id)), fun v ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, hL, List.forall_mem_map, Quad.eval_map, Sum.elim_comp_map,
    Function.comp_id]

private theorem QuadDefinable.exists [Finite β] {S : Set (α ⊕ β → ℤ)} (hS : QuadDefinable S) :
    QuadDefinable {v : α → ℤ | ∃ u : β → ℤ, Sum.elim v u ∈ S} := by
  obtain ⟨γ, hγ, L, hL⟩ := hS
  refine ⟨β ⊕ γ, inferInstance, L.map (Quad.map (Equiv.sumAssoc α β γ)), fun v ↦ ?_⟩
  have h : ∀ t : β ⊕ γ → ℤ, Sum.elim v t ∘ Equiv.sumAssoc α β γ =
      Sum.elim (Sum.elim v (t ∘ Sum.inl)) (t ∘ Sum.inr) := fun t ↦ by
    ext ((i | i) | i) <;> rfl
  simp only [Set.mem_ofPred_eq, hL, List.forall_mem_map, Quad.eval_map, h]
  constructor
  · rintro ⟨u, t, ht⟩
    exact ⟨Sum.elim u t, by simpa using ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, _, ht⟩

private theorem QuadDefinable.forall {ι : Type} [Finite ι] {S : ι → Set (α → ℤ)}
    (hS : ∀ i, QuadDefinable (S i)) : QuadDefinable {v | ∀ i, v ∈ S i} := by
  classical
  have := Fintype.ofFinite ι
  have h : ∀ s : Finset ι, QuadDefinable {v | ∀ i ∈ s, v ∈ S i} := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using quadDefinable_univ
    | insert i s _ ih =>
      have h := (hS i).inter ih
      simp only [Finset.forall_mem_insert]
      exact h
  simpa using h Finset.univ

/-- The graph of an integer polynomial is cut out by quadratic equations. -/
private theorem quadDefinable_graph (q : MvPolynomial α ℤ) :
    QuadDefinable {v : α ⊕ Unit → ℤ | v (.inr ()) = MvPolynomial.eval (v ∘ Sum.inl) q} := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    convert quadDefinable_eq (⟨-c, coord (.inr ()), 0, 0⟩ : Quad (α ⊕ Unit)) using 2
    ext v
    simp only [MvPolynomial.eval_C, Quad.eval, coord_apply, AddMonoidHom.zero_apply]
    omega
  | add p q hp hq =>
    have h := ((hp.preimage (β := (α ⊕ Unit) ⊕ Bool)
        (Sum.elim (Sum.inl ∘ Sum.inl) fun _ ↦ .inr false)).inter
      ((hq.preimage (β := (α ⊕ Unit) ⊕ Bool)
        (Sum.elim (Sum.inl ∘ Sum.inl) fun _ ↦ .inr true)).inter
      (quadDefinable_eq
        ⟨0, coord (.inl (.inr ())) - coord (.inr false) - coord (.inr true), 0, 0⟩))).exists
    convert h using 2
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, map_add, Function.comp_apply, Sum.elim_inr,
      Sum.elim_inl, Quad.eval, AddMonoidHom.sub_apply, coord_apply, AddMonoidHom.zero_apply]
    constructor
    · intro hv
      exact ⟨fun b ↦ cond b (MvPolynomial.eval (v ∘ Sum.inl) q) (MvPolynomial.eval (v ∘ Sum.inl) p),
        rfl, rfl, by simp only [Bool.cond_true, Bool.cond_false]; omega⟩
    · rintro ⟨u, h1, h2, h3⟩
      have h1' : u false = MvPolynomial.eval (v ∘ Sum.inl) p := h1
      have h2' : u true = MvPolynomial.eval (v ∘ Sum.inl) q := h2
      omega
  | mul_X p i hp =>
    have h := ((hp.preimage (β := (α ⊕ Unit) ⊕ Unit)
        (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)).inter (quadDefinable_eq
          ⟨0, -coord (.inl (.inr ())), coord (.inr ()), coord (.inl (.inl i))⟩)).exists
    convert h using 2
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, map_mul, MvPolynomial.eval_X,
      Function.comp_apply, Sum.elim_inr, Sum.elim_inl, Quad.eval, AddMonoidHom.neg_apply,
      coord_apply]
    constructor
    · intro hv
      exact ⟨fun _ ↦ MvPolynomial.eval (v ∘ Sum.inl) p, rfl, by rw [hv]; ring⟩
    · rintro ⟨u, h1, h2⟩
      have h1' : u () = MvPolynomial.eval (v ∘ Sum.inl) p := h1
      rw [← h1']
      linarith

private theorem quadDefinable_nat (i : α) :
    QuadDefinable {v : α → ℤ | v i ∈ Set.range ((↑) : ℕ → ℤ)} := by
  have h := ((quadDefinable_graph (α := Fin 4) (∑ k, MvPolynomial.X k ^ 2)).preimage
    (β := α ⊕ Fin 4) (Sum.elim Sum.inr fun _ ↦ .inl i)).exists
  convert h using 2
  ext v
  rw [Logic.NaturalsAsSumsOfFourSquares.range_natCast_eq_sum_four_sq]
  simp only [Set.mem_ofPred_eq, Function.comp_apply, Sum.elim_inr, Sum.elim_inl, map_add, map_pow,
    MvPolynomial.eval_X, Fin.sum_univ_four]
  exact ⟨fun ⟨a, b, c, d, h⟩ ↦ ⟨![a, b, c, d], h⟩, fun ⟨u, h⟩ ↦ ⟨_, _, _, _, h⟩⟩

private theorem exists_mvPolynomial_of_isPoly {f : (α → ℕ) → ℤ} (hf : IsPoly f) :
    ∃ P : MvPolynomial α ℤ, ∀ v, f v = MvPolynomial.eval (fun i ↦ (v i : ℤ)) P := by
  induction hf with
  | proj i => exact ⟨.X i, fun v ↦ by simp⟩
  | const n => exact ⟨.C n, fun v ↦ by simp⟩
  | sub _ _ h₁ h₂ =>
    obtain ⟨P, hP⟩ := h₁
    obtain ⟨P', hP'⟩ := h₂
    exact ⟨P - P', fun v ↦ by simp [hP, hP']⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨P, hP⟩ := h₁
    obtain ⟨P', hP'⟩ := h₂
    exact ⟨P * P', fun v ↦ by simp [hP, hP']⟩

/-- A recursively enumerable set of natural numbers is cut out by quadratic equations over the
integers. -/
private theorem quadDefinable_of_rePred {T : Set ℕ} (hT : REPred fun n ↦ n ∈ T) :
    QuadDefinable {v : Unit → ℤ | v () ∈ ((↑) : ℕ → ℤ) '' T} := by
  classical
  obtain ⟨β, p, hp⟩ := (NumberTheory.DPRMWanted.dprm_theorem T).1 hT
  obtain ⟨P, hP⟩ := exists_mvPolynomial_of_isPoly p.isPoly
  obtain ⟨s, q, rfl⟩ := P.exists_finset_rename
  have h := ((quadDefinable_nat (α := Unit ⊕ s) (.inl ())).inter
    ((QuadDefinable.forall fun i : s ↦ quadDefinable_nat (α := Unit ⊕ s) (.inr i)).inter
    ((QuadDefinable.forall fun i : s ↦ (show QuadDefinable {v : Unit ⊕ s → ℤ | i.1 = .inl () →
      v (.inr i) = v (.inl ())} by
        by_cases hi : i.1 = .inl ()
        · convert quadDefinable_eq
            (⟨0, coord (.inr i) - coord (.inl ()), 0, 0⟩ : Quad (Unit ⊕ s)) using 2
          ext v
          simp only [hi, forall_const, Quad.eval, AddMonoidHom.sub_apply, coord_apply,
            AddMonoidHom.zero_apply]
          omega
        · simpa [hi] using quadDefinable_univ)).inter
    ((quadDefinable_graph q).preimage (β := (Unit ⊕ s) ⊕ Unit)
      (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) |>.inter
        (quadDefinable_eq ⟨0, coord (.inr ()), 0, 0⟩)).exists))).exists
  convert h using 2
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    Quad.eval, coord_apply, AddMonoidHom.zero_apply]
  constructor
  · rintro ⟨n, hn, hv⟩
    obtain ⟨t, ht⟩ := (hp fun _ ↦ n).1 hn
    rw [hP, MvPolynomial.eval_rename] at ht
    exact ⟨fun i ↦ (Sum.elim (fun _ ↦ n) t i.1 : ℕ), ⟨n, hv⟩, fun i ↦ ⟨_, rfl⟩,
      fun i hi ↦ by simp [hi, hv], fun _ ↦ 0, ht.symm, by simp⟩
  · rintro ⟨y, ⟨n, hn⟩, hy, h1, u, h2, h3⟩
    choose t ht using hy
    refine ⟨n, (hp fun _ ↦ n).2 ⟨fun b ↦ if h : Sum.inr b ∈ s then t ⟨_, h⟩ else 0, ?_⟩, hn⟩
    have hu : u () = 0 := by omega
    have h2' : u () = MvPolynomial.eval y q := h2
    rw [hP, MvPolynomial.eval_rename, ← hu, h2']
    congr 2
    funext ⟨i, hi⟩
    rcases i with _ | b
    · simpa [hn] using (h1 ⟨_, hi⟩ rfl).symm
    · simpa [hi] using ht ⟨_, hi⟩

end Quadratic

/-! ### Reading integers digit by digit -/

section Reading

variable {Λ G X : Type} [Group G]

open Classical in
/-- The product of the elements `y l` over the digits `d l` of `z` in base `B`. -/
private noncomputable def digitValue (B : ℤ) (d : Λ → ℤ) (y : Λ → G) (z : ℤ) : G :=
  if h : ∃ l, z % B = d l ∧ (z / B).natAbs < z.natAbs then digitValue B d y (z / B) * y h.choose
  else 1
termination_by z.natAbs
decreasing_by exact h.choose_spec.2

private theorem digitValue_zero (B : ℤ) (d : Λ → ℤ) (y : Λ → G) : digitValue B d y 0 = 1 := by
  rw [digitValue, dite_eq_right]
  rintro ⟨l, -, h⟩
  simp at h

private theorem digitValue_step {B : ℤ} {d : Λ → ℤ} (hd : Function.Injective d)
    (h1 : ∀ l, 1 ≤ d l) (h2 : ∀ l, d l + 2 ≤ B) (y : Λ → G) (z : ℤ) (l : Λ) :
    digitValue B d y (B * z + d l) = digitValue B d y z * y l := by
  have hl1 := h1 l
  have hl2 := h2 l
  have hdiv : (B * z + d l) / B = z := by
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega)
      (by omega), zero_add]
  have hmod : (B * z + d l) % B = d l := by
    rw [Int.add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hlt : z.natAbs < (B * z + d l).natAbs := by
    rcases le_or_gt 0 z with hz | hz
    · have : z ≤ B * z := by nlinarith
      omega
    · have : B * z + d l < z := by nlinarith
      omega
  have hex : ∃ l', (B * z + d l) % B = d l' ∧
      ((B * z + d l) / B).natAbs < (B * z + d l).natAbs := ⟨l, hmod, by rwa [hdiv]⟩
  have hl : hex.choose = l := hd (hex.choose_spec.1.symm.trans hmod)
  rw [digitValue, dite_eq_left hex, hl, hdiv]

/-- The states: a trivial one, one for each letter, the reading of an integer, and for a system of
`N` quadratic equations the states before the test of an equation and during its evaluation. -/
private inductive State (Λ : Type) (N : ℕ)
  | one
  | letter (l : Λ)
  | read
  | test (j : Fin (N + 1))
  | eval (j : Fin N)
  deriving Fintype

/-- The families of relations between the states. -/
private inductive Family (Λ : Type) (N : ℕ)
  | one
  | letter (l : Λ)
  | start
  | enter (j : Fin N)
  | loop (j : Fin N)
  | exit (j : Fin N)
  | final
  deriving Fintype

/-- Keep the unknowns and replace the two work coordinates. -/
private def setWork (p q : (X ⊕ Bool → ℤ) →+ ℤ) : (X ⊕ Bool → ℤ) →+ (X ⊕ Bool → ℤ) where
  toFun z := Sum.elim (z ∘ Sum.inl) fun b ↦ cond b (q z) (p z)
  map_zero' := by ext (i | _ | _) <;> simp
  map_add' u v := by ext (i | _ | _) <;> simp

private theorem setWork_apply (p q : (X ⊕ Bool → ℤ) →+ ℤ) (z : X ⊕ Bool → ℤ) :
    setWork p q z = Sum.elim (z ∘ Sum.inl) fun b ↦ cond b (q z) (p z) := rfl

variable {N : ℕ} (r : Fin N → Quad X) (x₀ : X) (g : ℤ → G) (y : Λ → G) (B : ℤ) (d : Λ → ℤ)

open Classical in
/-- The value of a state at an integer point. During the evaluation of an equation the work
coordinates hold a factor still to be processed and the partial sum. -/
private noncomputable def stateValue : State Λ N → (X ⊕ Bool → ℤ) → G
  | .one, _ => 1
  | .letter l, _ => y l
  | .read, z => g (z (.inl x₀))
  | .test j, z => if ∀ i : Fin N, j ≤ i.castSucc → (r i).eval (z ∘ Sum.inl) = 0 then 1
      else g (z (.inl x₀))
  | .eval j, z => if z (.inr true) + (r j).a (z ∘ Sum.inl) * z (.inr false) = 0 ∧
      ∀ i : Fin N, j < i → (r i).eval (z ∘ Sum.inl) = 0 then 1 else g (z (.inl x₀))

/-- The three states of a family: the value of the first one, at the point given by the linear part
`familyLin` and the constant part `familyConst`, is the product of the values of the other two. -/
private def familyState : Family Λ N → Fin 3 → State Λ N
  | .one => ![.one, .one, .one]
  | .letter l => ![.read, .read, .letter l]
  | .start => ![.read, .test 0, .one]
  | .enter j => ![.test j.castSucc, .eval j, .one]
  | .loop j => ![.eval j, .eval j, .one]
  | .exit j => ![.eval j, .test j.succ, .one]
  | .final => ![.test (Fin.last N), .one, .one]

/-- The linear parts of the points at which a family compares its states. -/
private def familyLin [DecidableEq X] :
    Family Λ N → Fin 3 → (X ⊕ Bool → ℤ) →+ (X ⊕ Bool → ℤ)
  | .one => ![0, 0, 0]
  | .letter _ => ![B • .id _, .id _, 0]
  | .start => ![(AddMonoidHom.single (fun _ ↦ ℤ) (.inl x₀)).comp (coord (.inl x₀)), .id _, 0]
  | .enter j => ![.id _, setWork ((r j).b.comp (reindex .inl)) ((r j).l.comp (reindex .inl)), 0]
  | .loop j => ![.id _, setWork (coord (.inr false))
      (coord (.inr true) + (r j).a.comp (reindex .inl)), 0]
  | .exit _ => ![setWork 0 0, .id _, 0]
  | .final => ![.id _, 0, 0]

/-- The constant parts of the points at which a family compares its states. -/
private def familyConst [DecidableEq X] : Family Λ N → Fin 3 → X ⊕ Bool → ℤ
  | .letter l => ![Pi.single (.inl x₀) (d l), 0, 0]
  | .enter j => ![0, Pi.single (.inr true) (r j).c, 0]
  | .loop _ => ![0, Pi.single (.inr false) (-1), 0]
  | _ => ![0, 0, 0]

private theorem stateValue_family [DecidableEq X] (hg : ∀ z l, g (B * z + d l) = g z * y l)
    (hr : ∀ x : X → ℤ, (∀ i, (r i).eval x = 0) → g (x x₀) = 1) (φ : Family Λ N)
    (z : X ⊕ Bool → ℤ) :
    stateValue r x₀ g y (familyState φ 0) (familyLin r x₀ B φ 0 z + familyConst r x₀ d φ 0) =
      stateValue r x₀ g y (familyState φ 1) (familyLin r x₀ B φ 1 z + familyConst r x₀ d φ 1) *
        stateValue r x₀ g y (familyState φ 2)
          (familyLin r x₀ B φ 2 z + familyConst r x₀ d φ 2) := by
  have hs : ∀ (b : Bool) (c : ℤ) (w : X ⊕ Bool → ℤ),
      (w + Pi.single (.inr b) c) ∘ Sum.inl = w ∘ Sum.inl := fun b c w ↦ by
    ext i
    simp
  rcases φ with _ | l | _ | j | j | j | _
  · simp [familyState, stateValue]
  · simp [familyState, familyLin, familyConst, stateValue, hg]
  · simp only [familyState, familyLin, familyConst, stateValue, Matrix.cons_val]
    split_ifs with h
    · simpa using hr (z ∘ Sum.inl) (by simpa using h)
    · simp
  · have h1 : (∀ i, j ≤ i → (r i).eval (z ∘ Sum.inl) = 0) ↔
        (r j).l (z ∘ Sum.inl) + (r j).c + (r j).a (z ∘ Sum.inl) * (r j).b (z ∘ Sum.inl) = 0 ∧
          ∀ i, j < i → (r i).eval (z ∘ Sum.inl) = 0 := by
      rw [add_comm ((r j).l _), ← Quad.eval]
      constructor
      · exact fun h ↦ ⟨h j le_rfl, fun i hi ↦ h i hi.le⟩
      · rintro ⟨h0, h⟩ i hi
        rcases eq_or_lt_of_le hi with rfl | hi'
        exacts [h0, h i hi']
    simp only [familyState, familyLin, familyConst, stateValue, Matrix.cons_val, hs]
    simp [setWork_apply, h1]
  · have h1 : ∀ a p q : ℤ, q + a + a * (p + -1) = q + a * p := fun a p q ↦ by ring
    simp only [familyState, familyLin, familyConst, stateValue, Matrix.cons_val, hs]
    simp [setWork_apply, h1]
  · simp only [familyState, familyLin, familyConst, stateValue, Matrix.cons_val]
    simp [setWork_apply]
  · simp [familyState, familyLin, familyConst, stateValue, Fin.last_le_iff]

variable {g y B d}

/-- A reading of integers digit by digit in a soluble group, trivial on a set cut out by quadratic
equations, comes from such a reading in a group finitely presented in a variety of soluble
groups. -/
private theorem exists_reading [Finite Λ] [Group.IsSolvable G]
    (hg : ∀ z l, g (B * z + d l) = g z * y l) {T : Set ℤ}
    (hT : QuadDefinable {v : Unit → ℤ | v () ∈ T}) (hgT : ∀ n ∈ T, g n = 1) :
    ∃ (H : Type) (_ : Group H) (V : ℤ → H) (Y : Λ → H) (M : Type) (_ : Group M) (π : H →* M)
      (δ : G →* M), IsSolublyPresented H ∧
      (∀ z l, V (B * z + d l) = V z * Y l) ∧ (∀ n ∈ T, V n = 1) ∧
      Function.Injective δ ∧ ∀ l, π (Y l) = δ (y l) := by
  classical
  obtain ⟨β, hβ, L, hL⟩ := hT
  have := Fintype.ofFinite β
  have := Fintype.ofFinite Λ
  have hr : ∀ x : Unit ⊕ β → ℤ, (∀ i : Fin L.length, L[i].eval x = 0) → g (x (.inl ())) = 1 :=
    fun x h ↦ hgT _ ((hL (x ∘ Sum.inl)).2 ⟨x ∘ Sum.inr, fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
      simpa using h ⟨i, hi⟩⟩)
  obtain ⟨H, hH, E, M, hM, π, δ, hHp, hE, hδ, hπ⟩ := exists_enforce
    (stateValue (fun i ↦ L[i]) (.inl ()) g y) familyState (familyLin (fun i ↦ L[i]) (.inl ()) B)
    (familyConst (fun i ↦ L[i]) (.inl ()) d) (stateValue_family _ _ g y B d hg hr)
  have h1 : E .one 0 = 1 := by simpa [familyState, familyLin, familyConst] using hE .one 0
  refine ⟨H, hH, fun n ↦ E .read (Pi.single (.inl (.inl ())) n), fun l ↦ E (.letter l) 0, M, hM, π,
    δ, hHp, fun z l ↦ ?_, fun n hn ↦ ?_, hδ, fun l ↦ hπ _ _⟩
  · have h := hE (.letter l) (Pi.single (.inl (.inl ())) z)
    simpa [familyState, familyLin, familyConst, ← Pi.single_smul, ← Pi.single_add] using h
  · obtain ⟨t, ht⟩ := (hL fun _ ↦ n).1 hn
    let x : Unit ⊕ β → ℤ := Sum.elim (fun _ ↦ n) t
    let pt (p q : ℤ) : (Unit ⊕ β) ⊕ Bool → ℤ := Sum.elim x fun b ↦ cond b q p
    have hx : ∀ i : Fin L.length, L[i].eval x = 0 := fun i ↦ ht _ (List.getElem_mem _)
    have hstep : ∀ (j : Fin L.length) (p q : ℤ),
        E (.eval j) (pt p q) = E (.eval j) (pt (p - 1) (q + L[j].a x)) := fun j p q ↦ by
      have h := hE (.loop j) (pt p q)
      simp only [familyState, familyLin, familyConst, Matrix.cons_val, h1, mul_one,
        AddMonoidHom.id_apply, add_zero, AddMonoidHom.zero_apply] at h
      rw [h]
      congr 1
      ext (i | _ | _) <;> simp [setWork_apply, pt, sub_eq_add_neg]
    have hloop : ∀ (j : Fin L.length) (p q m : ℤ),
        E (.eval j) (pt p q) = E (.eval j) (pt (p - m) (q + m * L[j].a x)) := fun j p q m ↦ by
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih => rw [ih, hstep]; congr 2 <;> ring
      | pred m ih => rw [ih, hstep j (p - (-m - 1))]; congr 2 <;> ring
    have htest : ∀ j : Fin (L.length + 1),
        E .read (Pi.single (.inl (.inl ())) n) = E (.test j) (pt 0 0) := fun j ↦ by
      induction j using Fin.induction with
      | zero => simpa [familyState, familyLin, familyConst, h1, pt, x] using hE .start (pt 0 0)
      | succ j ih =>
        have h2 := hE (.enter j) (pt 0 0)
        have h3 := hE (.exit j) (pt 0 0)
        simp only [familyState, familyLin, familyConst, Matrix.cons_val, h1, mul_one,
          AddMonoidHom.id_apply, add_zero, AddMonoidHom.zero_apply] at h2 h3
        have e2 : setWork (L[j].b.comp (reindex Sum.inl)) (L[j].l.comp (reindex Sum.inl)) (pt 0 0) +
            Pi.single (.inr true) L[j].c = pt (L[j].b x) (L[j].l x + L[j].c) := by
          ext (i | _ | _) <;> simp [setWork_apply, pt]
        have e3 : setWork 0 0 (pt 0 0) = pt 0 0 := by
          ext (i | _ | _) <;> simp [setWork_apply, pt]
        have e4 : pt (L[j].b x - L[j].b x) (L[j].l x + L[j].c + L[j].b x * L[j].a x) = pt 0 0 := by
          have h := hx j
          rw [Quad.eval] at h
          rw [sub_self]
          congr 1
          linarith
        rw [ih, h2, e2, hloop j _ _ (L[j].b x), e4, ← h3, e3]
    change E .read _ = 1
    rw [htest (Fin.last _)]
    simpa [familyState, familyLin, familyConst, h1] using hE .final (pt 0 0)

/-- The number with digits `d` in base `B` attached to a word. -/
private def wordCode (B : ℕ) (d : Λ → ℕ) (w : List Λ) : ℕ := w.foldl (fun n l ↦ B * n + d l) 0

private theorem map_wordCode {B : ℕ} {d : Λ → ℕ} {V : ℤ → G} {Y : Λ → G} (h0 : V 0 = 1)
    (h : ∀ z l, V ((B : ℤ) * z + (d l : ℤ)) = V z * Y l) (w : List Λ) :
    V (wordCode B d w) = (w.map Y).prod := by
  induction w using List.reverseRecOn with
  | nil => simpa [wordCode] using h0
  | append_singleton w l ih =>
    have hc : wordCode B d (w ++ [l]) = B * wordCode B d w + d l := by simp [wordCode]
    rw [hc, Nat.cast_add, Nat.cast_mul, h, ih]
    simp

private theorem rePred_wordCode [Primcodable Λ] [Finite Λ] {P : List Λ → Prop} (hP : REPred P)
    (B : ℕ) (d : Λ → ℕ) : REPred fun n ↦ ∃ w, wordCode B d w = n ∧ P w := by
  have hcode : Primrec (wordCode B d) :=
    Primrec.list_foldl Primrec.id (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const B) (Primrec.fst.comp Primrec.snd))
        ((Primrec.dom_finite d).comp (Primrec.snd.comp Primrec.snd))).to₂
  refine MetaMathlibExt.REPred.exists (R := fun n w ↦ wordCode B d w = n ∧ P w)
    (MetaMathlibExt.REPred.and ?_ (Partrec.comp hP Computable.snd))
  exact ((Primrec.eq.comp (hcode.comp Primrec.snd) Primrec.fst).computablePred).to_re

end Reading

end MathlibExt.GroupTheory.RecursivelyPresentedSolubleEmbeddingKourovka5Problem46Wanted

@[expose] public section

namespace MathlibExt.GroupTheory.RecursivelyPresentedSolubleEmbeddingKourovka5Problem46Wanted

/-!
Source: UnsolvedMath record UM-00700327 (`KOU-5.46`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0;
the original is E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue (2026), Archive of Solved Problems, Problem 5.46 (V. N. Remeslennikov)
(not read; unverified).

Recursively presented groups are taken with a finite generating family: `G` is given by a surjective
homomorphism `φ : FreeGroup (Fin m) →* G`, and the lists of letters that `φ` maps to `1` form a
recursively enumerable set. The ambient groups are the quotients of a free group of finite rank by
the normal closure of a finite set of words together with a term of the derived series.
-/

/-- **The embedding property of Kourovka Problem 5.46.** The proposition that for every soluble
group $G$ and every surjective homomorphism $\varphi \colon F_m \to G$ from a free group of finite
rank such that the set of words $w$ with $\varphi(w) = 1$ is recursively enumerable, there are
natural numbers $n$ and $k$, a finite set $R$ of words in the generators of the free group $F_k$ and
a group $H$ with
$$H \cong F_k / \bigl(\langle\langle R \rangle\rangle \, F_k^{(n)}\bigr)$$
that has a subgroup isomorphic to $G$. Here $\langle\langle R \rangle\rangle$ is the normal closure
of $R$, and $F_k^{(n)}$ is the $n$-th term of the derived series of $F_k$; so $H$ is given by
finitely many generators and relators within the class of soluble groups of derived length at most
$n$.

Source: UnsolvedMath record UM-00700327 (`KOU-5.46`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0;
the original is E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue (2026), Archive of Solved Problems, Problem 5.46 (V. N. Remeslennikov)
(not read; unverified). -/
def recursivelyPresentedSolubleEmbeds : Prop :=
  ∀ (G : Type) [Group G] (m : ℕ) (φ : FreeGroup (Fin m) →* G), Function.Surjective φ →
    REPred (fun w : List (Fin m × Bool) => φ (FreeGroup.mk w) = 1) → Group.IsSolvable G →
      ∃ (n k : ℕ) (R : List (List (Fin k × Bool))) (H : Type) (_ : Group H)
        (ψ : FreeGroup (Fin k) →* H), Function.Surjective ψ ∧
        ψ.ker = Subgroup.normalClosure {w | ∃ l ∈ R, w = FreeGroup.mk l} ⊔
          Subgroup.derivedSeries (FreeGroup (Fin k)) n ∧
        ∃ f : G →* H, Function.Injective f

/-- **Recursively presented soluble groups embed in groups finitely presented relative to bounded
derived length.** Let $G$ be a soluble group generated by finitely many elements $x_1, \dots, x_m$
such that the set of words in the letters $x_i^{\pm 1}$ that represent the identity is recursively
enumerable. Then there are natural numbers $n$ and $k$ and a finite set $R$ of words in the
generators of the free group $F_k$ of rank $k$ such that $G$ embeds in
$F_k / (\langle\langle R \rangle\rangle \, F_k^{(n)})$, where $\langle\langle R \rangle\rangle$ is
the normal closure of $R$ and $F_k^{(n)}$ is the $n$-th term of the derived series of $F_k$.

This answers Kourovka Problem 5.46 in the affirmative.

Source: for the question, UnsolvedMath record UM-00700327 (`KOU-5.46`), dataset ulamai/UnsolvedMath
v1.8.0, CC BY 4.0; the original is E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in
Group Theory: The Kourovka Notebook, 21st issue (2026), Archive of Solved Problems, Problem 5.46
(V. N. Remeslennikov) (not read; unverified). For the answer, G. P. Kukin, Soviet Math. Dokl. 21
(1980), 378-381 (not read; unverified). -/
public theorem recursivelyPresentedSolubleEmbeds_holds : recursivelyPresentedSolubleEmbeds := by
  intro G _ m φ hφ hre hG
  let e := Fintype.equivFin (Fin m × Bool)
  let d : Fin m × Bool → ℕ := fun l ↦ (e l : ℕ) + 1
  let B : ℕ := Fintype.card (Fin m × Bool) + 2
  let y : Fin m × Bool → G := fun l ↦ cond l.2 (φ (.of l.1)) (φ (.of l.1))⁻¹
  have hy : ∀ w, φ (FreeGroup.mk w) = (w.map y).prod := fun w ↦ by
    have h : φ = FreeGroup.lift fun i ↦ φ (.of i) := by ext i; simp
    rw [h, FreeGroup.lift_mk]
  have hd : Function.Injective fun l ↦ (d l : ℤ) := fun a b h ↦ e.injective (Fin.ext (by
    simpa [d] using h))
  have hg := digitValue_step hd (fun l ↦ by simp [d]) (B := B) (fun l ↦ by
    have := (e l).isLt
    simp only [d, B]
    omega) y
  have hgw := map_wordCode (digitValue_zero _ _ y) hg
  obtain ⟨H, hH, V, Y, M, hM, π, δ, ⟨n, k, R, ψ, hψ, hker⟩, hV, hVT, hδ, hπ⟩ := exists_reading hg
    (quadDefinable_of_rePred (T := {n | ∃ w, wordCode B d w = n ∧ φ (FreeGroup.mk w) = 1})
      (rePred_wordCode hre B d)) (by
      rintro _ ⟨_, ⟨w, rfl, hw⟩, rfl⟩
      rw [hgw, ← hy, hw])
  have hV0 : V 0 = 1 := hVT 0 ⟨0, ⟨[], rfl, map_one φ⟩, rfl⟩
  have hY : ∀ w, φ (FreeGroup.mk w) = 1 → (w.map Y).prod = 1 := fun w hw ↦ by
    rw [← map_wordCode hV0 hV]
    exact hVT _ ⟨_, ⟨w, rfl, hw⟩, rfl⟩
  have hinv : ∀ i, Y (i, false) = (Y (i, true))⁻¹ := fun i ↦ by
    have h := hY [(i, true), (i, false)] (by simp [hy, y])
    exact eq_inv_of_mul_eq_one_right (by simpa using h)
  let θ : FreeGroup (Fin m) →* H := FreeGroup.lift fun i ↦ Y (i, true)
  have hθ : ∀ w, θ (FreeGroup.mk w) = (w.map Y).prod := fun w ↦ by
    rw [FreeGroup.lift_mk]
    congr 2
    funext ⟨i, b⟩
    cases b <;> simp [hinv]
  have hle : φ.ker ≤ θ.ker := by
    rintro ⟨w⟩ hw
    exact (hθ w).trans (hY w hw)
  have hπθ : π.comp θ = δ.comp φ := by
    ext i
    simp [θ, hπ, y]
  let f : G →* H := φ.liftOfSurjective hφ ⟨θ, hle⟩
  have hf : ∀ w, δ (φ w) = π (f (φ w)) := fun w ↦ by
    rw [φ.liftOfRightInverse_comp_apply _ _ ⟨θ, hle⟩]
    exact (DFunLike.congr_fun hπθ w).symm
  refine ⟨n, k, R, H, hH, ψ, hψ, hker, f, fun a b hab ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hφ a
  obtain ⟨b, rfl⟩ := hφ b
  exact hδ (by rw [hf, hf, hab])

end MathlibExt.GroupTheory.RecursivelyPresentedSolubleEmbeddingKourovka5Problem46Wanted
