/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BaumslagSolitarGenerators
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Tactic

/-! # Coordinates for the deck group of the torus with a Möbius attachment -/

public section

noncomputable section
open Function Set Multiplicative
namespace MobiusTorusLongitude
local notation "B" => MetaMathlibExt.BaumslagSolitar 2 2
local notation "F" => FreeGroup Bool
local notation "Z" => Multiplicative ℤ
open MetaMathlibExt.BaumslagSolitar
local notation "letter" => (FreeGroup.of : Bool → FreeGroup Bool)

private def exchange : Equiv.Perm Bool :=
  ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

def swap : MulAut F :=
  FreeGroup.freeGroupCongr exchange

lemma swap_letter (b : Bool) : swap (letter b) = letter (!b) := by
  simp [swap, FreeGroup.freeGroupCongr, exchange]

private lemma swap_order : swap * swap = 1 := by
  apply MulEquiv.toMonoidHom_injective
  apply FreeGroup.ext_hom; intro b; change swap (swap (letter b)) = letter b
  rw [swap_letter, swap_letter, Bool.not_not]

def flipParity (n : ℤ) (b : Bool) :=
  if n % 2 = 0 then b else !b

def permute (n : ℤ) : MulAut F :=
  if n % 2 = 0 then 1 else swap

lemma permute_letter (n : ℤ) (b : Bool) :
    permute n (letter b) = letter (flipParity n b) := by
  unfold permute flipParity
  split_ifs
  · rfl
  · exact swap_letter _

private lemma plus (n k : ℤ) : permute (n + k) = permute n * permute k := by
  unfold permute; split_ifs <;> simp [swap_order] <;> omega

def twist : Z →* MulAut F where
  toFun n := permute n.toAdd
  map_one' := by change permute 0 = 1; simp [permute]
  map_mul' n k := plus n.toAdd k.toAdd

abbrev GroupCoord :=
  SemidirectProduct F Z twist

def rise : GroupCoord :=
  SemidirectProduct.inr (ofAdd 1)

def rail (b : Bool) : GroupCoord :=
  SemidirectProduct.inl (letter b)

lemma rise_word : rise.left = 1 := by rfl

lemma rail_word (b : Bool) : (rail b).left = letter b := by rfl

lemma rise_height : rise.right = ofAdd 1 := by rfl

lemma rail_height (b : Bool) : (rail b).right = 1 := by rfl

lemma rise_conj (b : Bool) : rise * rail b * rise⁻¹ = rail (!b) := by
  rw [rise, rail, ← map_inv, ← SemidirectProduct.inl_aut]
  exact
    congrArg SemidirectProduct.inl
      (show permute 1 (letter b) = letter (!b) from swap_letter b)

lemma rise_rel : rail false * rise ^ 2 * (rail false)⁻¹ = rise ^ 2 := by
  have h : rise ^ 2 * rail false * (rise ^ 2)⁻¹ = rail false :=
    calc
      _ = rise * (rise * rail false * rise⁻¹) * rise⁻¹ := by rw [pow_two]; group
      _ = _ := by rw [rise_conj, rise_conj]; rfl
  have c : rise ^ 2 * rail false = rail false * rise ^ 2 := by
    have e := congrArg (· * rise ^ 2) h
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using e
  calc
    _ = (rise ^ 2 * rail false) * (rail false)⁻¹ := by rw [c]
    _ = _ := by group

private def evalBS : B →* GroupCoord :=
  (existsUnique_hom (m := 2) (n := 2) rise_rel).exists.choose

private lemma eval_a : evalBS (of 2 2 0) = rise :=
  (existsUnique_hom (m := 2) (n := 2) rise_rel).exists.choose_spec.1

private lemma eval_b : evalBS (of 2 2 1) = rail false :=
  (existsUnique_hom (m := 2) (n := 2) rise_rel).exists.choose_spec.2

private abbrev A : B :=
  of 2 2 0

private abbrev R₀ : B :=
  of 2 2 1

private def railValue (b : Bool) : B :=
  if b then A * R₀ * A⁻¹ else R₀

private def evalFree : F →* B :=
  FreeGroup.lift railValue

private lemma eval_free (b : Bool) : evalFree (letter b) = railValue b := by
  simp [evalFree]

private lemma switch (b : Bool) : A * railValue b * A⁻¹ = railValue (!b) := by
  cases b
  · rfl
  · change A * (A * R₀ * A⁻¹) * A⁻¹ = R₀
    have r : R₀ * A ^ 2 * R₀⁻¹ = A ^ 2 := conj_pow 2 2
    calc
      _ = A ^ 2 * R₀ * (A ^ 2)⁻¹ := by rw [pow_two]; group
      _ = R₀ := by
        have c := congrArg (· * R₀) r
        simp only [mul_assoc, inv_mul_cancel, mul_one] at c; rw [← c]; group

private lemma intertwine (g : Z) :
    evalFree.comp (twist g).toMonoidHom =
      (MulAut.conj ((zpowersHom B A) g)).toMonoidHom.comp evalFree := by
  have single (w : F) : evalFree (swap w) = A * evalFree w * A⁻¹ := by
    have eq :
      evalFree.comp swap.toMonoidHom = (MulAut.conj A).toMonoidHom.comp evalFree := by
      apply FreeGroup.ext_hom; intro b
      change evalFree (swap (letter b)) = A * evalFree (letter b) * A⁻¹
      rw [swap_letter, eval_free, eval_free, switch]
    exact DFunLike.congr_fun eq w
  have allN (n : ℤ) (w : F) :
    evalFree (permute n w) = (A ^ n) * evalFree w * (A ^ n)⁻¹ := by
    induction n using Int.induction_on generalizing w with
    | zero => simp [permute]
    | succ n ih =>
      rw [plus]; change evalFree (permute (n : ℤ) (swap w)) = _
      rw [ih, single, zpow_add_one]; group
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, plus]
      change evalFree (permute (-(n : ℤ)) (swap w)) = _; rw [ih, zpow_add]
      have si := single (swap w)
      have sw : swap (swap w) = w := congrArg (fun u : MulAut F ↦ u w) swap_order
      rw [sw] at si; rw [si]; group
  exact MonoidHom.ext (fun w ↦ allN g.toAdd w)

private def fromCoord : GroupCoord →* B :=
  SemidirectProduct.lift evalFree (zpowersHom B A) intertwine

private lemma from_rise : fromCoord rise = A := by
  rw [fromCoord, rise, SemidirectProduct.lift_inr, zpowersHom_apply]; exact zpow_one _

private lemma from_rail (b : Bool) : fromCoord (rail b) = railValue b := by
  rw [fromCoord, rail, SemidirectProduct.lift_inl, eval_free]

/-- **The group BS(2,2) is a semidirect product of a rank-two free group by the integers.**

In the semidirect product coordinates for the Baumslag–Solitar group with relation
$ba^2b^{-1}=a^2$, the integer $1$ exchanges the two free generators and the integer $2$ acts
trivially.

Source: Derived here for the computation for the space $X$ posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 21, printed p. 81. -/
def coordinates : B ≃* GroupCoord := by
  have left : fromCoord.comp evalBS = MonoidHom.id B :=
    (existsUnique_hom (m := 2) (n := 2) (conj_pow 2 2)).unique
      ⟨by rw [MonoidHom.comp_apply, eval_a, from_rise], by
        rw [MonoidHom.comp_apply, eval_b, from_rail]; rfl⟩
      ⟨rfl, rfl⟩
  have right : evalBS.comp fromCoord = MonoidHom.id GroupCoord := by
    apply SemidirectProduct.hom_ext
    · apply FreeGroup.ext_hom; intro b; change evalBS (fromCoord (rail b)) = rail b
      rw [from_rail]; cases b
      · exact eval_b
      · change evalBS (A * R₀ * A⁻¹) = rail true
        rw [map_mul, map_mul, map_inv, eval_a, eval_b, rise_conj]; rfl
    · apply MonoidHom.ext_mint; change evalBS (fromCoord rise) = rise
      rw [from_rise, eval_a]
  exact
    { evalBS with
      invFun := fromCoord
      left_inv := DFunLike.congr_fun left
      right_inv := DFunLike.congr_fun right }

/-- **The first Baumslag–Solitar generator is the unit height translation.**

In the semidirect product coordinates of $\mathrm{BS}(2,2)$, the generator $a$ maps to the
pair consisting of the identity free word and height one.

Source: Derived here for the computation for the space $X$ posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 21, printed p. 81. -/
lemma coordinates_core : coordinates (of 2 2 0) = rise :=
  eval_a

/-- **The second Baumslag–Solitar generator is the first free letter at height zero.**

In the semidirect product coordinates of $\mathrm{BS}(2,2)$, the generator $b$ maps to the
first of the two free generators, at height zero.

Source: Derived here for the computation for the space $X$ posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 21, printed p. 81. -/
lemma coordinates_transverse : coordinates (of 2 2 1) = rail false :=
  eval_b

lemma twist_eval (n : Z) (w : F) : twist n w = permute n.toAdd w := by rfl

lemma perm_even {n : ℤ} (h : n % 2 = 0) (w : F) : permute n w = w := by simp [permute, h]

lemma perm_odd {n : ℤ} (h : n % 2 ≠ 0) (w : F) : permute n w = swap w := by
  simp [permute, h]

lemma flip_even {n : ℤ} (h : n % 2 = 0) (b : Bool) : flipParity n b = b := by
  simp [flipParity, h]

lemma flip_odd {n : ℤ} (h : n % 2 ≠ 0) (b : Bool) : flipParity n b = !b := by
  simp [flipParity, h]

lemma perm_add (n k : ℤ) (w : F) : permute (n + k) w = permute n (permute k w) := by
  rw [plus]; rfl

lemma flip_add (n k : ℤ) (b : Bool) :
    flipParity (n + k) b = flipParity n (flipParity k b) := by
  unfold flipParity
  split_ifs <;>
    first
    | rfl
    | exact (Bool.not_not _).symm
    | omega

lemma letters_ne_one (b : Bool) : letter b ≠ 1 :=
  FreeGroup.of_ne_one b

end MobiusTorusLongitude
