/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.CategoryTheory.Monad.BarAugmentation
public import MathlibExt.AlgebraicTopology.SimplicialObject.DataExtraToSimplicial

/-! # Regular-right bar contraction

Mathematical source: J. P. May, *The Geometry of Iterated Loop Spaces*,
Lecture Notes in Mathematics 271, Springer, 1972, Chapter 9,
Construction 9.6 and Remark 9.12, <https://doi.org/10.1007/BFb0067491>.

May's functor-valued two-sided bar has degree `n` of the form `Y C^n X`;
here `B(R,T,L)_n = R(T^n(L(-)))`, written in Lean's diagrammatic functor
order as `L.functor ⋙ monadPow T n ⋙ R.functor`. This API publicly counts
faces from the right-module end (`d₀` is the right action and `d_{n+1}`
the left action), while the internal `muAtPos`/`etaAtPos` count from the
left-module end and `barMuAtPos`/`barEtaAtPos` apply `Fin.rev`.
The regular-right specialization has the left extra degeneracy with
distinguished `d₀`. No further homotopical consequence is claimed here.

This module specializes the general two-sided bar `B(R, T, L)` to the regular
right module `R = T`. The balanced pairing targets `L.functor` via `L.action`,
hence the augmentation `B(T, T, L) → L`. The section `s'` and operators `s n`
insert the monad unit at the outer end, giving the left extra-degeneracy and
augmentation direction (distinguished face `d₀`). All faces, degeneracies, and
balanced-pairing machinery are reused from the general bar, and the genuine
contraction consequences are inherited from Mathlib's left-handed
`SimplicialObject.Augmented.ExtraDegeneracy` by transport rather than reproved
here. This is a contraction of the underlying augmented simplicial object in
functors, not a contraction inside the Eilenberg–Moore category. -/

@[expose] public section

namespace CategoryTheory
namespace Monad

universe v₁ v₃ u₁ u₃

variable {C : Type u₁} [Category.{v₁} C]
variable {A : Type u₃} [Category.{v₃} A]
variable {T : Monad C}

namespace BarRegularContraction

variable (L : LeftModule A T)

/--
Regular-right augmentation target: the underlying functor `L.functor`,
receiving the balanced pairing from degree zero of `B(T, T, L)`.
-/
abbrev regularTarget : A ⥤ C :=
  L.functor

@[simp]
theorem regularTarget_obj (a : A) :
    (regularTarget L).obj a = L.functor.obj a :=
  rfl

@[simp]
theorem regularTarget_map {a b : A} (f : a ⟶ b) :
    (regularTarget L).map f = L.functor.map f :=
  rfl

/--
Regular-right augmentation pairing `B₀ ⟶ regularTarget L` given by `L.action`,
the degree-zero component of the `B(T, T, L) → L` augmentation.
-/
abbrev regularPairing :
    barObj T (RightModule.regular T) L 0 ⟶ regularTarget L :=
  L.action

@[simp]
theorem regularPairing_app (a : A) :
    (regularPairing L).app a = L.action.app a :=
  rfl

/--
The regular pairing respects the right and left actions, hence is balanced
for the regular-right bar `B(T, T, L)`.
-/
theorem regularPairing_isBalanced :
    IsBalancedPairing (T := T) (R := RightModule.regular T)
      (L := L) (regularPairing L) := by
  rw [isBalancedPairing_iff_action_eq]
  intro a
  simp only [regularPairing, RightModule.regular_action,
    RightModule.regular_functor]
  exact LeftModule.assoc_app L a

/--
Packaged balanced pairing for the regular-right bar: target `regularTarget L`
with pairing `regularPairing L`, supplying the `B(T, T, L) → L` augmentation.
-/
noncomputable def regularBalancedPairing :
    BalancedPairing T (RightModule.regular T) L where
  target := regularTarget L
  pairing := regularPairing L
  balanced := regularPairing_isBalanced L

@[simp]
theorem regularBalancedPairing_target :
    (regularBalancedPairing L).target = regularTarget L :=
  rfl

@[simp]
theorem regularBalancedPairing_pairing :
    (regularBalancedPairing L).pairing = regularPairing L :=
  rfl

@[simp]
theorem regularBalancedPairing_pairing_app (a : A) :
    (regularBalancedPairing L).pairing.app a = L.action.app a :=
  rfl

/--
Augmentation section `regularTarget L ⟶ B₀` inserting the unit `η`.
This is the degree-zero section of the augmentation, distinct from the degreewise
extra-degeneracy operators `s n`.
-/
noncomputable def s' : regularTarget L ⟶ barObj T (RightModule.regular T) L 0 :=
  Functor.whiskerLeft L.functor T.η

@[simp]
theorem s'_app (a : A) :
    (s' L).app a = T.η.app (L.functor.obj a) :=
  rfl

/--
Successor object unfolding for the regular-right bar: `B_{n+1} a = T.obj (B_n a)`.
Internal transport form of `monadPow_obj_T_comm` orienting the forward/backward
successor comparison; not a broad end-user entry point.
-/
theorem barObj_obj_succ_eq (n : ℕ) (a : A) :
    (barObj T (RightModule.regular T) L (n + 1)).obj a =
      T.obj ((barObj T (RightModule.regular T) L n).obj a) :=
  congrArg T.obj (monadPow_obj_T_comm T n (L.functor.obj a))

/--
Transport cancellation: `eqToHom h.symm ≫ eqToHom h = 𝟙`.
Internal rewriting helper discharging inverse-pair transports from successor comparisons.
-/
theorem eqToHom_symm_comp_eq {X Y : C} (h : X = Y) :
    eqToHom h.symm ≫ eqToHom h = 𝟙 Y := by
  cases h
  simp

/--
Transport cancellation: `eqToHom h ≫ eqToHom h.symm = 𝟙`.
Internal rewriting helper discharging forward-then-backward transports from successor
comparisons.
-/
theorem eqToHom_comp_symm_eq {X Y : C} (h : X = Y) :
    eqToHom h ≫ eqToHom h.symm = 𝟙 X := by
  cases h
  simp

/--
Let `A₁ = T.obj A₀` (`hA`) and `B₁ = T.obj B₀` (`hB`), and let `P = T.map p` (`hP`) for a morphism
`p : A₁ ⟶ B₁`. If `p` agrees with `Q : T.obj A₀ ⟶ T.obj B₀` up to the transports along `hA` and
`hB` (`h`), then `P` agrees with `T.map Q` up to the transports along `congrArg T.obj` of `hA` and
`hB`.
-/
private theorem map_comp_eqToHom_square {A₀ B₀ A₁ B₁ : C} (hA : A₁ = T.obj A₀)
    (hB : B₁ = T.obj B₀) {p : A₁ ⟶ B₁} {P : T.obj A₁ ⟶ T.obj B₁} {Q : T.obj A₀ ⟶ T.obj B₀}
    (hP : P = T.map p) (h : p ≫ eqToHom hB = eqToHom hA ≫ Q) :
    P ≫ eqToHom (congrArg T.obj hB) = eqToHom (congrArg T.obj hA) ≫ T.map Q := by
  subst hP
  simpa only [Functor.map_comp, eqToHom_map] using congrArg T.map h

/--
Let `A₁ = T.obj A₀` (`hA`) and `B₁ = T.obj B₀` (`hB`). If `g : A₁ ⟶ B₁` agrees with `T.map f`, for
a morphism `f : A₀ ⟶ B₀`, up to the transports along `hA` and `hB` (`h`), then the unit at `A₀`
followed by transport to `A₁` and `g` equals `f` followed by the unit at `B₀` and transport to `B₁`.
-/
private theorem eta_comp_eqToHom_of_square {A₀ B₀ A₁ B₁ : C} (hA : A₁ = T.obj A₀)
    (hB : B₁ = T.obj B₀) {f : A₀ ⟶ B₀} {g : A₁ ⟶ B₁}
    (h : g ≫ eqToHom hB = eqToHom hA ≫ T.map f) :
    (T.η.app A₀ ≫ eqToHom hA.symm) ≫ g = f ≫ T.η.app B₀ ≫ eqToHom hB.symm := by
  have h_inv : eqToHom hA.symm ≫ g = T.map f ≫ eqToHom hB.symm := by
    rw [← Category.comp_id g, ← eqToHom_comp_symm_eq hB, ← Category.assoc g, h, Category.assoc,
      ← Category.assoc, eqToHom_symm_comp_eq, Category.id_comp]
  rw [Category.assoc, h_inv, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ eqToHom hB.symm) (T.η.naturality f).symm

/--
Successor map unfolding: the `B_{n+1}` map is forward transport ≫ `T.map`
of the `B_n` map ≫ backward transport. Internal naturality form used for the
successor forward morphism; not a broad end-user entry point.
-/
theorem barObj_map_succ_eq (n : ℕ) {a b : A} (f : a ⟶ b) :
    (barObj T (RightModule.regular T) L (n + 1)).map f =
      eqToHom (barObj_obj_succ_eq L n a) ≫
        T.map ((barObj T (RightModule.regular T) L n).map f) ≫
          eqToHom (barObj_obj_succ_eq L n b).symm := by
  rw [← Category.assoc]
  exact (comp_eqToHom_iff _ _ _).1 (map_comp_eqToHom_square _ _ rfl
    (monadPow_obj_T_comm_naturality T n (L.functor.map f)))

/--
Postcomposed comparison target `B_n ⋙ T` for the regular-right successor.
Internal codomain presenting `B_n` with the outer `T` factored out for unit
whiskering; not a broad end-user entry point.
-/
abbrev barObjCompT (n : ℕ) : A ⥤ C :=
  barObj T (RightModule.regular T) L n ⋙ T.toFunctor

/--
Forward successor comparison `B_{n+1} ⟶ B_n ⋙ T` via `eqToHom` of the
successor object equality. Internal orientation half of the successor isomorphism.
-/
noncomputable def barObjSuccForward (n : ℕ) :
    barObj T (RightModule.regular T) L (n + 1) ⟶ barObjCompT L n where
  app a := eqToHom (barObj_obj_succ_eq L n a)
  naturality a b f := by
    have h_map := barObj_map_succ_eq L n f
    have h_symm : eqToHom (barObj_obj_succ_eq L n b).symm ≫
        eqToHom (barObj_obj_succ_eq L n b) = 𝟙 _ :=
      eqToHom_symm_comp_eq (barObj_obj_succ_eq L n b)
    calc
      (barObj T (RightModule.regular T) L (n + 1)).map f ≫
            eqToHom (barObj_obj_succ_eq L n b)
          = (eqToHom (barObj_obj_succ_eq L n a) ≫
              T.map ((barObj T (RightModule.regular T) L n).map f) ≫
                eqToHom (barObj_obj_succ_eq L n b).symm) ≫
              eqToHom (barObj_obj_succ_eq L n b) := by
        rw [h_map]
      _ = eqToHom (barObj_obj_succ_eq L n a) ≫
            T.map ((barObj T (RightModule.regular T) L n).map f) ≫
              eqToHom (barObj_obj_succ_eq L n b).symm ≫
                eqToHom (barObj_obj_succ_eq L n b) := by
        simp only [Category.assoc]
      _ = eqToHom (barObj_obj_succ_eq L n a) ≫
            T.map ((barObj T (RightModule.regular T) L n).map f) ≫
              (eqToHom (barObj_obj_succ_eq L n b).symm ≫
                eqToHom (barObj_obj_succ_eq L n b)) := by
        simp only [← Category.assoc]
      _ = eqToHom (barObj_obj_succ_eq L n a) ≫
            T.map ((barObj T (RightModule.regular T) L n).map f) ≫
              𝟙 _ := by
        rw [h_symm]
      _ = eqToHom (barObj_obj_succ_eq L n a) ≫
            T.map ((barObj T (RightModule.regular T) L n).map f) := by
        simp only [Category.comp_id]
      _ = eqToHom (barObj_obj_succ_eq L n a) ≫
            (barObjCompT L n).map f := by
        rfl

/--
Successor isomorphism `B_{n+1} ≅ B_n ⋙ T` from the successor object equality.
Internal transport packaging used to define the extra-degeneracy operators.
-/
noncomputable def barObjSuccIso (n : ℕ) :
    barObj T (RightModule.regular T) L (n + 1) ≅ barObjCompT L n :=
  NatIso.ofComponents (fun a => eqToIso (barObj_obj_succ_eq L n a))
    (fun f => (barObjSuccForward L n).naturality f)

/--
Unit whiskering `B_n ⟶ B_n ⋙ T` given by `η` at `B_n` objects.
Internal first factor of the extra-degeneracy operator `s`.
-/
noncomputable def barObjWhiskerEta (n : ℕ) :
    barObj T (RightModule.regular T) L n ⟶ barObjCompT L n :=
  Functor.whiskerLeft (barObj T (RightModule.regular T) L n) T.η

/--
Degreewise extra degeneracy `Bₙ ⟶ Bₙ₊₁` inserting the outer unit via whiskering
plus the successor isomorphism; the regular-right left extra degeneracy with
distinguished face `d₀`.
-/
noncomputable def s (n : ℕ) :
    barObj T (RightModule.regular T) L n ⟶
      barObj T (RightModule.regular T) L (n + 1) :=
  barObjWhiskerEta L n ≫ (barObjSuccIso L n).inv

/--
Component formula for the extra-degeneracy operator:
`s_n a = η_{B_n a} ≫ eqToHom (succ_eq).symm`. Internal simp form of the
whiskering-plus-backward-transport definition.
-/
@[simp]
theorem s_app (n : ℕ) (a : A) :
    (s L n).app a = T.η.app ((barObj T (RightModule.regular T) L n).obj a) ≫
      eqToHom (barObj_obj_succ_eq L n a).symm :=
  rfl

/--
First regular-right endpoint law: `s' ≫ regularPairing = 𝟙`.

The composite `regularTarget L ⟶ B₀ ⟶ regularTarget L` is
`η_{L a} ≫ L.action_a`.  By `LeftModule.unit_app` this is the identity,
so `s'` is a section of the augmentation pairing.
-/
theorem s'_comp_regularPairing :
    s' L ≫ regularPairing L = 𝟙 (regularTarget L) := by
  ext a
  simp only [NatTrans.comp_app, s'_app, regularPairing_app]
  exact LeftModule.unit_app L a

/--
Degree-zero extra-degeneracy law: `s₀ ≫ d₁ = pairing ≫ s'`.

At degree zero the successor comparison `barObj_obj_succ_eq L 0 a` is `congrArg T.obj
(monadPow_obj_T_comm T 0 _)` with `monadPow_obj_T_comm T 0 _ = rfl`.  Hence `barObj T... L 1`
object equals `T.obj (barObj T... L 0).obj` by `rfl`.  We `cases` on that object equality – an
honest use of reflexivity at degree zero – making `B₁` and `T(B₀)` definitionally equal, so
`barObj_obj_succ_eq` becomes `rfl` and `eqToHom rfl = 𝟙` via `rfl`.  Then `s L 0` reduces to
`η_{B₀}` by `comp_id`.  The face `d₁ = barFace 0 1` is the last face, i.e. `T.map (L.action)`, by
`barFaceApp_of_val_last` and `rfl`.  The equality becomes `η ≫ T.map action = action ≫ η`, which
is `T.η.naturality (L.action.app a)`.
-/
theorem s_zero_comp_barFace_last :
    s L 0 ≫ barFace (T := T) (R := RightModule.regular T) (L := L) 0 (1 : Fin 2) =
      regularPairing L ≫ s' L := by
  ext a
  cases barObj_obj_succ_eq L 0 a
  have hs : (s L 0).app a = T.η.app (T.obj (L.functor.obj a)) := Category.comp_id _
  have hf := barFaceApp_of_val_last (R := RightModule.regular T) (L := L) (a := a)
    (i := (1 : Fin 2)) rfl
  exact (congrArg₂ (· ≫ ·) hs hf).trans (T.η.naturality (L.action.app a)).symm

/--
Regular-right distinguished zero-face law: `s_n ≫ d₀ = 𝟙`.

At `a : A` let `X = (monadPow T n).obj (L a)` so `B_n a = T.obj X` by `rfl`.
`s` is `η_{B_n} ≫ eqToHom (barObj_obj_succ_eq).symm` by `s_app`.
The `0`-face is `barFaceApp_of_val_zero` which is `rightActionPow`.
By `rightActionPow_eq` for the regular right module `(regular T).functor = T`
and `(regular T).action = T.μ`, this face is
`T.map (eqToHom (monadPow_succ_obj_eq)) ≫ T.μ_X`.
The generic `eqToHom_map` gives `T.map (eqToHom _) = eqToHom (congrArg T.obj _)`.
The bar successor comparison `barObj_obj_succ_eq L n a` is
`congrArg T.obj (monadPow_succ_obj_eq n _)` by `rfl`
(`monadPow_succ_obj_eq = monadPow_obj_T_comm`). Hence the composite is
`η_{T X} ≫ eqToHom.symm ≫ eqToHom ≫ μ_X`.
Cancelling by `eqToHom_symm_comp_eq` yields `η_{T X} ≫ μ_X`, which is `𝟙` by
`T.left_unit`.
-/
theorem s_comp_barFace_zero (n : ℕ) :
    s L n ≫ barFace (T := T) (R := RightModule.regular T) (L := L) n
      (0 : Fin (n + 2)) = 𝟙 _ := by
  ext a
  let X := L.functor.obj a
  refine (congrArg ((s L n).app a ≫ ·) ((barFaceApp_of_val_zero (T := T)
    (R := RightModule.regular T) (L := L) (i := 0) rfl).trans (rightActionPow_eq T _ n X))).trans ?_
  change (T.η.app (T.obj ((monadPow T n).obj X)) ≫
    eqToHom (congrArg T.obj (monadPow_succ_obj_eq T n X)).symm) ≫
      T.map (eqToHom (monadPow_succ_obj_eq T n X)) ≫ T.μ.app ((monadPow T n).obj X) = 𝟙 _
  rw [eqToHom_map, Category.assoc, ← Category.assoc (eqToHom _), eqToHom_symm_comp_eq,
    Category.id_comp]
  exact T.left_unit _

/-! ### Auxiliary coherences for positive faces

The positive face `i.succ` is never the right endpoint `0`.  For
`i : Fin (n+2)` we have `(i.succ).val = i.val + 1`.  After unfolding
`s L n = η_{Bₙ} ≫ (barObj_obj_succ_eq)⁻¹` and using `T.η.naturality`,
the remaining comparison is `eq⁻¹ ≫ d_{i.succ} = T(d_i) ≫ eq⁻¹`,
i.e. forward `d_{i.succ} ≫ eq = eq ≫ T(d_i)`.  For

* `i = last` (left action) – `monadPow_obj_T_comm_naturality`,
* `i = 0` (right action vs last μ) – `mu_last_coherence`,
* `1 ≤ i ≤ n` (μ vs μ) – `mu_castSucc_coherence`,

all of which keep `eqToHom (monadPow_obj_T_comm)` explicit and use
`eqToHom_map` to move `T.map` past `eqToHom`.
-/

/--
Interior multiplication coherence: `μ` at `castSucc` commutes past the
`monadPow_obj_T_comm` transport up to `T.map`. Internal face-coherence input for
the positive-face contraction law with `1 ≤ i ≤ n`.
-/
theorem mu_castSucc_coherence {C : Type u₁} [Category.{v₁} C] {T : Monad C}
    (n : ℕ) (k : Fin n) (X : C) :
    muAtPos T (n + 1) k.castSucc X ≫ eqToHom (monadPow_obj_T_comm T n X) =
    eqToHom (monadPow_obj_T_comm T n (T.obj X)) ≫ T.map (muAtPos T n k X) := by
  induction n generalizing X with
  | zero => exact isEmptyElim k
  | succ n ih =>
    match k with
    | ⟨0, _⟩ => exact monadPow_obj_T_comm_naturality T n (T.μ.app X)
    | ⟨k + 1, hk⟩ => exact ih ⟨k, by omega⟩ (T.obj X)

/--
Right-end multiplication coherence: `μ` at `last` commutes past the successor
transport as `T.map` of transport followed by `μ`. Internal face-coherence input
for the `i = 0` positive-face case.
-/
theorem mu_last_coherence {C : Type u₁} [Category.{v₁} C] {T : Monad C}
    (n : ℕ) (X : C) :
    muAtPos T (n + 1) (Fin.last n) X ≫ eqToHom (monadPow_obj_T_comm T n X) =
    eqToHom (monadPow_obj_T_comm T n (T.obj X)) ≫
      T.map (eqToHom (monadPow_obj_T_comm T n X)) ≫ T.μ.app ((monadPow T n).obj X) := by
  induction n generalizing X with
  | zero =>
    change T.μ.app X ≫ 𝟙 _ = 𝟙 _ ≫ T.map (𝟙 _) ≫ T.μ.app X
    simp
  | succ n ih => exact ih (T.obj X)

/--
Regular-right positive-face contraction law.

For `n : ℕ` and `i : Fin (n+2)`, `i.succ : Fin (n+3)` is the positive
face at level `n+1`.  `s L (n+1)` inserts `η` at `B_{n+1}` then
`eqToHom (barObj_obj_succ_eq (n+1))⁻¹`.  Using `T.η.naturality`,
the comparison reduces to the transport-aware face coherence
`eq⁻¹ ≫ d_{i.succ} = T(d_i) ≫ eq⁻¹`, i.e. forward
`d_{i.succ} ≫ eq = eq ≫ T(d_i)`.

We split `i : Fin (n+2)` into endpoint vs interior:

* endpoint `i = last (n+1)` (`i.val = n+1`): `d_{last}` is the left
  action `T.map (M_n.map L.action)`.  Forward coherence is
  `monadPow_obj_T_comm_naturality T n (L.action)` together with
  `eqToHom_map`.

* interior `i.val ≤ n`: further into `i.val = 0` (right action) and
  `1 ≤ i.val ≤ n` (μ).  For `i=0`, `d_0 = rightActionPow n` and
  `d_1 = T.map (muAtPos (n+1) (last n))`; forward coherence is
  `mu_last_coherence`.  For `1 ≤ i ≤ n`, write `i = ⟨k+1⟩` with
  `k : Fin n`, `k' = k.succ : Fin (n+1)`, then
  `barMuAtPos n k = muAtPos n k.rev`, `barMuAtPos (n+1) k' = muAtPos (n+1) (k.rev).castSucc`,
  and `fin_rev_succ` gives the `castSucc` position.  Forward coherence
  is `mu_castSucc_coherence`.

In each case the forward equality `d_{i.succ} ≫ eq(b_n) = eq(b_{n+1}) ≫ T(d_i)`
is transformed to the inverse form `eq(b_{n+1})⁻¹ ≫ d_{i.succ} = T(d_i) ≫ eq(b_n)⁻¹`
via `eqToHom_comp_symm_eq` / `eqToHom_symm_comp_eq` and `Category.assoc`,
exactly as in `s_comp_barFace_zero`.  Finally `T.η.naturality` rewrites
`η_{n+1} ≫ T(d_i)` to `d_i ≫ η_n`, yielding the claimed
`s_{n+1} ≫ d_{i.succ} = d_i ≫ s_n`.
-/
theorem s_comp_barFace_succ (n : ℕ) (i : Fin (n + 2)) :
    s L (n + 1) ≫
        barFace (T := T) (R := RightModule.regular T) (L := L) (n + 1) i.succ =
      barFace (T := T) (R := RightModule.regular T) (L := L) n i ≫ s L n := by
  ext a
  let X := L.functor.obj a
  refine eta_comp_eqToHom_of_square (barObj_obj_succ_eq L (n + 1) a) (barObj_obj_succ_eq L n a) ?_
  by_cases h_last : i.val = n + 1
  · -- `i = last`: left action
    have h_low := barFaceApp_of_val_last (R := RightModule.regular T) (L := L) (a := a) h_last
    have h_up := barFaceApp_of_val_last (R := RightModule.regular T) (L := L) (a := a)
      (i := i.succ) (by rw [Fin.val_succ, h_last])
    exact map_comp_eqToHom_square _ _ h_up
      ((monadPow_obj_T_comm_naturality T n (L.action.app a)).trans (congrArg (_ ≫ ·) h_low.symm))
  by_cases h_zero : i.val = 0
  · -- `i = 0`: right action against the last `μ`
    have h_low := (barFaceApp_of_val_zero (R := RightModule.regular T) (L := L) (a := a)
      h_zero).trans (rightActionPow_eq T _ n X)
    have h_up := barFaceApp_of_middle (R := RightModule.regular T) (L := L) (a := a)
      (i := i.succ) (k := (0 : Fin (n + 1))) (by rw [Fin.val_succ, h_zero]; rfl)
    exact map_comp_eqToHom_square _ _
      (h_up.trans (congrArg (fun j => T.map (muAtPos T (n + 1) j X)) (Fin.rev_zero n)))
      ((mu_last_coherence n X).trans (congrArg (_ ≫ ·) h_low.symm))
  · -- `1 ≤ i ≤ n`: `μ` against `μ`
    obtain ⟨k, hk⟩ : ∃ k : Fin n, i.val = k.val + 1 :=
      ⟨⟨i.val - 1, by omega⟩, by change _ = i.val - 1 + 1; omega⟩
    have h_low := barFaceApp_of_middle (R := RightModule.regular T) (L := L) (a := a) hk
    have h_up := barFaceApp_of_middle (R := RightModule.regular T) (L := L) (a := a)
      (i := i.succ) (k := k.succ) (by rw [Fin.val_succ, Fin.val_succ, hk])
    exact map_comp_eqToHom_square _ _
      (h_up.trans (congrArg (fun j => T.map (muAtPos T (n + 1) j X)) (fin_rev_succ k)))
      ((mu_castSucc_coherence n k.rev X).trans (congrArg (_ ≫ ·) h_low.symm))

/-! ### Left-handed degeneracy compatibility
`s` inserts the outer unit and `σ i` inserts `η` at raw `i.rev`
(`barData_σ_app`); `fin_rev_succ` reduces it to the `η` analogue of
`mu_castSucc_coherence` below. -/

theorem eta_castSucc_comm_coherence {C : Type u₁}
    [Category.{v₁} C] {T : Monad C} (n : ℕ) (k : Fin (n + 1))
    (X : C) :
    etaAtPos T (n + 1) k.castSucc X ≫
      eqToHom (monadPow_obj_T_comm T n (T.obj X)) =
    eqToHom (monadPow_obj_T_comm T n X) ≫
      T.map (etaAtPos T n k X) := by
  induction n generalizing X with
  | zero =>
    obtain rfl := Fin.fin_one_eq_zero k
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ n ih =>
    match k with
    | ⟨0, _⟩ => exact monadPow_obj_T_comm_naturality T (n + 1) (T.η.app X)
    | ⟨k + 1, hk⟩ => exact ih ⟨k, by omega⟩ (T.obj X)

/-- Left-handed degeneracy law on `barData` through `Fin.succ`. -/
theorem s_comp_σ_succ_app_aux_barData (n : ℕ)
    (i : Fin (n + 1)) (a : A) :
    (s L n).app a ≫
      ((barData T (RightModule.regular T) L).σ i.succ).app a =
    ((barData T (RightModule.regular T) L).σ i).app a ≫
      (s L (n + 1)).app a := by
  refine eta_comp_eqToHom_of_square (barObj_obj_succ_eq L n a) (barObj_obj_succ_eq L (n + 1) a)
    (map_comp_eqToHom_square _ _ ?_ (eta_castSucc_comm_coherence n i.rev (L.functor.obj a)))
  exact congrArg (fun j => T.map (etaAtPos T (n + 1) j (L.functor.obj a))) (fin_rev_succ i)

/-- Left-handed degeneracy law on the augmented data. -/
theorem s_comp_σ_succ (n : ℕ) (i : Fin (n + 1)) :
    s L n ≫ (regularBalancedPairing L).toAugmented.left.σ i.succ =
    (regularBalancedPairing L).toAugmented.left.σ i ≫
      s L (n + 1) := by
  have h_up : (regularBalancedPairing L).toAugmented.left.σ i.succ =
      (barData T (RightModule.regular T) L).σ i.succ := rfl
  have h_low : (regularBalancedPairing L).toAugmented.left.σ i =
      (barData T (RightModule.regular T) L).σ i := rfl
  rw [h_up, h_low]
  ext a : 2
  exact s_comp_σ_succ_app_aux_barData L n i a

/-- Data-level left extra degeneracy for the regular-right bar. -/
noncomputable def extraDegeneracy :
    SimplicialObject.Data.Augmented.ExtraDegeneracy
      (regularBalancedPairing L).toAugmented where
  s' := s' L
  s := s L
  s'_comp_ε := by
    have h : (regularBalancedPairing L).toAugmented.hom.app 0 =
      regularPairing L := BalancedPairing.toAugmented_hom_app_zero _
    rw [h]
    exact s'_comp_regularPairing L
  s₀_comp_δ₁ := by
    have hδ : (regularBalancedPairing L).toAugmented.left.δ (1 : Fin 2) =
        barFace (T := T) (R := RightModule.regular T) (L := L) 0
          (1 : Fin 2) := rfl
    have hhom : (regularBalancedPairing L).toAugmented.hom.app 0 =
      regularPairing L := BalancedPairing.toAugmented_hom_app_zero _
    rw [hδ, hhom]
    exact s_zero_comp_barFace_last L
  s_comp_δ₀ := by
    intro n
    have hδ : (regularBalancedPairing L).toAugmented.left.δ
        (0 : Fin (n + 2)) = barFace (T := T)
        (R := RightModule.regular T) (L := L) n (0 : Fin (n + 2)) := rfl
    rw [hδ]
    exact s_comp_barFace_zero L n
  s_comp_δ := by
    intro n i
    have h_up : (regularBalancedPairing L).toAugmented.left.δ i.succ =
        barFace (T := T) (R := RightModule.regular T) (L := L)
          (n + 1) i.succ := rfl
    have h_low : (regularBalancedPairing L).toAugmented.left.δ i =
        barFace (T := T) (R := RightModule.regular T) (L := L)
          n i := rfl
    rw [h_up, h_low]
    exact s_comp_barFace_succ L n i
  s_comp_σ := s_comp_σ_succ L
@[simp]
theorem extraDegeneracy_s' :
    (extraDegeneracy L).s' = s' L :=
  rfl

@[simp]
theorem extraDegeneracy_s (n : ℕ) :
    (extraDegeneracy L).s n = s L n :=
  rfl

/-- The left extra degeneracy through `ExtraDegeneracy.toSimplicial`. -/
noncomputable def extraDegeneracySimplicial :
    SimplicialObject.Augmented.ExtraDegeneracy
      (BalancedPairing.toSimplicialAugmented
        (regularBalancedPairing L)) where
  s' := (extraDegeneracy L).toSimplicial.s'
  s n := (extraDegeneracy L).toSimplicial.s n
  s'_comp_ε := by
    have hgen := (extraDegeneracy L).toSimplicial.s'_comp_ε
    rw [BalancedPairing.toSimplicialAugmented_hom_app_mk] at ⊢
    rw [SimplicialObject.Data.Augmented.toSimplicialAugmented_hom_app_mk]
      at hgen
    exact hgen
  s₀_comp_δ₁ := by
    have hgen := (extraDegeneracy L).toSimplicial.s₀_comp_δ₁
    have hδ : (BalancedPairing.toSimplicialAugmented
        (regularBalancedPairing L)).left.δ (1 : Fin 2) =
        (SimplicialObject.Data.Augmented.toSimplicialAugmented
          (regularBalancedPairing L).toAugmented).left.δ (1 : Fin 2) :=
      rfl
    rw [hδ, BalancedPairing.toSimplicialAugmented_hom_app_mk] at ⊢
    rw [SimplicialObject.Data.Augmented.toSimplicialAugmented_hom_app_mk]
      at hgen
    exact hgen
  s_comp_δ₀ := by
    intro n
    have hgen := (extraDegeneracy L).toSimplicial.s_comp_δ₀ n
    have hδ : (BalancedPairing.toSimplicialAugmented
        (regularBalancedPairing L)).left.δ (0 : Fin (n + 2)) =
        (SimplicialObject.Data.Augmented.toSimplicialAugmented
          (regularBalancedPairing L).toAugmented).left.δ (0 : Fin (n + 2)) :=
      rfl
    rw [hδ] at ⊢
    exact hgen
  s_comp_δ := by
    intro n i
    have hgen := (extraDegeneracy L).toSimplicial.s_comp_δ n i
    have h_up : (BalancedPairing.toSimplicialAugmented
        (regularBalancedPairing L)).left.δ i.succ =
        (SimplicialObject.Data.Augmented.toSimplicialAugmented
          (regularBalancedPairing L).toAugmented).left.δ i.succ := rfl
    have h_low : (BalancedPairing.toSimplicialAugmented
        (regularBalancedPairing L)).left.δ i =
        (SimplicialObject.Data.Augmented.toSimplicialAugmented
          (regularBalancedPairing L).toAugmented).left.δ i := rfl
    rw [h_up, h_low] at ⊢
    exact hgen
  s_comp_σ := by
    intro n i
    have hgen := (extraDegeneracy L).toSimplicial.s_comp_σ n i
    have h_up : (BalancedPairing.toSimplicialAugmented
        (regularBalancedPairing L)).left.σ i.succ =
        (SimplicialObject.Data.Augmented.toSimplicialAugmented
          (regularBalancedPairing L).toAugmented).left.σ i.succ := rfl
    have h_low : (BalancedPairing.toSimplicialAugmented
        (regularBalancedPairing L)).left.σ i =
        (SimplicialObject.Data.Augmented.toSimplicialAugmented
          (regularBalancedPairing L).toAugmented).left.σ i := rfl
    rw [h_up, h_low] at ⊢
    exact hgen
@[simp]
theorem extraDegeneracySimplicial_s' :
    (extraDegeneracySimplicial L).s' = s' L :=
  rfl
@[simp]
theorem extraDegeneracySimplicial_s (n : ℕ) :
    (extraDegeneracySimplicial L).s n = s L n :=
  rfl
end BarRegularContraction

end Monad
end CategoryTheory
