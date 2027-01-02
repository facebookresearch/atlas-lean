/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Abel
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

/-!
# Word integrals on a two-generator group

A label puts a function on each of the two types of edge in the Cayley graph. Integration
along a word is a crossed homomorphism. A label comes from a potential if the integrals
around the defining relators vanish. The filtration by iterated differences measures how
many degrees integration along a commutator or a square removes.
-/

noncomputable section

namespace FourSubsetNilpotentPair

open PresentedGroup Multiplicative
open scoped commutatorElement

local notation "K" => ZMod 2
local notation "W" => FreeGroup Bool

variable {G : Type} [Group G]

private def shift (g : G) : Module.End K (G → K) :=
  LinearMap.funLeft K K (fun a ↦ a * g)

private lemma shift_apply (g : G) (f : G → K) (a : G) : shift g f a = f (a * g) := rfl

/-- Right difference: `f(a g) - f(a)`. -/
public def diff (g : G) : Module.End K (G → K) := shift g - LinearMap.id

/-- Evaluate the difference at a vertex. -/
public lemma diff_apply (g : G) (f : G → K) (a : G) :
    diff g f a = f (a * g) - f a := by simp [diff, shift_apply]

/-- Functions killed by every string of `n` right differences, starting with the zero space. -/
public def layer (G : Type) [Group G] : ℕ → Submodule K (G → K)
  | 0 => ⊥
  | n + 1 => ⨅ g : G, (layer G n).comap (diff g)

/-- The initial layer is zero. -/
public lemma layer_zero : layer G 0 = ⊥ := by rw [layer]

/-- Membership in the next layer is tested by taking every first difference. -/
public lemma mem_layer_succ {n : ℕ} {f : G → K} :
    f ∈ layer G (n + 1) ↔ ∀ g, diff g f ∈ layer G n := by
  simp only [layer, Submodule.mem_iInf, Submodule.mem_comap]

private lemma layer_le (G : Type) [Group G] (n : ℕ) : layer G n ≤ layer G (n + 1) := by
  induction n with
  | zero => exact bot_le
  | succ n ih => exact fun _ hf ↦ mem_layer_succ.mpr fun g ↦ ih (mem_layer_succ.mp hf g)

private lemma lower {n : ℕ} {f : G → K} (hf : f ∈ layer G n) (g : G) :
    diff g f ∈ layer G (n - 1) := by
  cases n with
  | zero => simp only [layer_zero, Submodule.mem_bot] at hf; simp [hf]
  | succ n => exact mem_layer_succ.mp hf g

private lemma shifted {n : ℕ} {f : G → K} (hf : f ∈ layer G n) (g : G) :
    shift g f ∈ layer G n := by
  have hd := mem_layer_succ.mp (layer_le G n hf) g
  change shift g f - f ∈ layer G n at hd
  simpa using (layer G n).add_mem hd hf

private def action (G : Type) [Group G] : G →* MulAut (Multiplicative (G → K)) where
  toFun g :=
    { toFun := fun f ↦ ofAdd (shift g f.toAdd)
      invFun := fun f ↦ ofAdd (shift g⁻¹ f.toAdd)
      left_inv := by intro f; apply toAdd.injective; funext a; simp [shift_apply]
      right_inv := by intro f; apply toAdd.injective; funext a; simp [shift_apply]
      map_mul' := by intros; rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    apply toAdd.injective
    funext a
    exact congrArg f.toAdd (mul_one a)
  map_mul' g h := by
    apply MulEquiv.ext
    intro f
    apply toAdd.injective
    funext a
    exact congrArg f.toAdd (mul_assoc a g h).symm

variable (R : Set W)
local notation "Q" => PresentedGroup R

private def walk (h : Bool → Q → K) : W →* Multiplicative (Q → K) ⋊[action Q] Q :=
  FreeGroup.lift fun b ↦ ⟨ofAdd (h b), PresentedGroup.of b⟩

private lemma endpoint (h : Bool → Q → K) (w : W) : (walk R h w).right = mk R w := by
  have e : SemidirectProduct.rightHom.comp (walk R h) = mk R := by
    apply FreeGroup.ext_hom
    intro b
    rw [MonoidHom.comp_apply, walk, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun e w

private def path (w : W) (h : Bool → Q → K) : Q → K := (walk R h w).left.toAdd

private lemma path_one (h : Bool → Q → K) : path R 1 h = 0 := by rw [path, map_one]; rfl

private lemma path_of (b : Bool) (h : Bool → Q → K) : path R (FreeGroup.of b) h = h b := by
  rw [path, walk, FreeGroup.lift_apply_of]
  rfl

private lemma path_inv (w : W) (h : Bool → Q → K) :
    path R w⁻¹ h = -shift (mk R w)⁻¹ (path R w h) := by
  rw [path, map_inv, SemidirectProduct.inv_left, endpoint, ← map_neg]
  rfl

private lemma path_mul (a b : W) (h : Bool → Q → K) :
    path R (a * b) h = path R a h + shift (mk R a) (path R b h) := by
  rw [path, map_mul, SemidirectProduct.mul_left, endpoint]
  rfl

/-- Integrate the two edge labels along a word, at every starting vertex. -/
public def integral (w : W) : (Bool → Q → K) →ₗ[K] (Q → K) where
  toFun := path R w
  map_add' f g := by
    induction w with
    | one => simp [path_one]
    | of b => simp [path_of]
    | inv_of b ih => simp only [path_inv, ih, map_add]; abel
    | mul a b ha hb => simp only [path_mul, ha, hb, map_add]; abel
  map_smul' c f := by
    induction w with
    | one => simp [path_one]
    | of b => simp [path_of]
    | inv_of b ih => simp only [path_inv, ih, map_smul, smul_neg]
    | mul a b ha hb => simp only [path_mul, ha, hb, map_smul, smul_add]

private lemma telescope (w : W) (f : Q → K) :
    path R w (fun b ↦ diff (PresentedGroup.of b) f) = diff (mk R w) f := by
  induction w with
  | one => ext; simp [path_one, diff_apply]
  | of b => rw [path_of]; rfl
  | inv_of b ih => ext; simp [path_inv, ih, diff_apply, shift_apply]
  | mul a b ha hb =>
    ext
    simp only [path_mul, ha, hb, Pi.add_apply, shift_apply, diff_apply, map_mul, mul_assoc]
    abel

private lemma path_mem {n : ℕ} {h : Bool → Q → K} (hh : ∀ b, h b ∈ layer Q n) (w : W) :
    path R w h ∈ layer Q n := by
  induction w with
  | one => rw [path_one]; exact zero_mem _
  | of b => rw [path_of]; exact hh b
  | inv_of b ih => rw [path_inv]; exact neg_mem (shifted ih _)
  | mul a b ha hb => rw [path_mul]; exact add_mem ha (shifted hb _)

/-- If both edge labels lie in layer `n` and every defining relator has zero integral at every
starting vertex, the labels are the two generator differences of a function in layer `n + 1`. -/
public theorem potential {n : ℕ} (h : Bool → Q → K) (hh : ∀ b, h b ∈ layer Q n)
    (hz : ∀ w ∈ R, integral R w h = 0) :
    ∃ f ∈ layer Q (n + 1), ∀ b, diff (PresentedGroup.of b) f = h b := by
  have kill : ∀ w ∈ R, walk R h w = 1 := by
    intro w hw
    exact SemidirectProduct.ext (toAdd.injective (hz w hw))
      ((endpoint R h w).trans (one_of_mem hw))
  let lift := PresentedGroup.toGroup (f := fun b ↦
    (⟨ofAdd (h b), PresentedGroup.of b⟩ : Multiplicative (Q → K) ⋊[action Q] Q)) kill
  let f : Q → K := fun a ↦ (lift a).left.toAdd 1
  have hf (w : W) : diff (mk R w) f = path R w h := by
    funext x
    obtain ⟨a, rfl⟩ := mk_surjective R x
    rw [diff_apply, ← map_mul]
    change path R (a * w) h 1 - path R a h 1 = _
    simp [path_mul, shift_apply]
  refine ⟨f, mem_layer_succ.mpr ?_, fun b ↦ (hf (FreeGroup.of b)).trans (path_of R b h)⟩
  intro g
  obtain ⟨w, rfl⟩ := mk_surjective R g
  rw [hf]
  exact path_mem R hh w

/-- Weight `d` means that integration on labels in layer `n` lands in layer `n + 1 - d`. -/
@[expose] public def Weight (w : W) (d : ℕ) : Prop :=
  ∀ (n : ℕ) (h : Bool → Q → K), (∀ b, h b ∈ layer Q n) →
    integral R w h ∈ layer Q (n + 1 - d)

/-- Every word has weight at least one. -/
public lemma weight_one (w : W) : Weight R w 1 := fun _ _ hh ↦ path_mem R hh w

/-- The two exponent sums modulo two. -/
@[expose] public def parity : W →* Multiplicative (K × K) :=
  FreeGroup.lift fun b ↦ ofAdd (if b then (0, 1) else (1, 0))

private def firstPart (w : W) (h : Bool → Q → K) : Q → K :=
  (parity w).toAdd.1 • h false + (parity w).toAdd.2 • h true

private lemma remainder {n : ℕ} {h : Bool → Q → K} (hh : ∀ b, h b ∈ layer Q n) (w : W) :
    path R w h - firstPart R w h ∈ layer Q (n - 1) := by
  induction w with
  | one => simp [firstPart, path_one]
  | of b => cases b <;> simp [firstPart, path_of, parity]
  | inv_of b ih =>
    let a := FreeGroup.of b
    have he : firstPart R a⁻¹ h = -firstPart R a h := by
      simp only [firstPart, map_inv, toAdd_inv, Prod.fst_neg, Prod.snd_neg, neg_smul]
      abel
    rw [path_inv, he]
    have hd := lower (path_mem R hh a) (mk R a)⁻¹
    change shift _ _ - path R a h ∈ _ at hd
    convert neg_mem (add_mem hd ih) using 1
    dsimp [a]
    abel
  | mul a b ha hb =>
    have he : firstPart R (a * b) h = firstPart R a h + firstPart R b h := by
      simp [firstPart, add_smul, add_add_add_comm]
    rw [path_mul, he]
    have hd := lower (path_mem R hh b) (mk R a)
    change shift _ _ - path R b h ∈ _ at hd
    convert add_mem ha (add_mem hb hd) using 1
    abel

/-- A word with even exponent sums gains one further drop. -/
public lemma weight_two {w : W} (hw : parity w = 1) : Weight R w 2 := by
  intro n h hh
  change path R w h ∈ layer Q (n - 1)
  simpa [firstPart, hw] using remainder R hh w

variable {R} {w a b : W} {i j : ℕ}

-- Gradients start one layer lower than potentials, so differences drop the full weight.
private lemma Weight.drop (hw : Weight R w i) {n : ℕ} {f : Q → K} (hf : f ∈ layer Q n) :
    diff (mk R w) f ∈ layer Q (n - i) := by
  cases n with
  | zero => simp only [layer_zero, Submodule.mem_bot] at hf; simp [hf]
  | succ n =>
    rw [← telescope]
    exact hw n _ fun b ↦ mem_layer_succ.mp hf _

/-- In characteristic two, squaring doubles the weight bound. -/
public lemma Weight.sq (ha : Weight R a i) : Weight R (a ^ 2) (i + i) := by
  intro n h hh
  have hp : path R a h ∈ layer Q (n + 1 - i) := ha n h hh
  have e : path R (a ^ 2) h = diff (mk R a) (path R a h) := by
    ext x
    rw [pow_two, path_mul, Pi.add_apply, shift_apply, diff_apply, CharTwo.sub_eq_add, add_comm]
  change path R (a ^ 2) h ∈ _
  rw [e, ← Nat.sub_sub]
  exact ha.drop hp

-- Factor each coefficient into a single difference and translations. This avoids needing
-- an estimate for the difference of the commutator before its integral is controlled.
private lemma path_comm (a b : W) (h : Bool → Q → K) :
    path R ⁅a, b⁆ h =
      shift (mk R ⁅a, b⁆ * mk R b) (diff (mk R a) (shift (mk R b)⁻¹ (path R b h))) -
      shift (mk R a) (diff (mk R b) (shift (mk R a)⁻¹ (path R a h))) := by
  funext x
  simp only [commutatorElement_def, path_mul, path_inv, map_mul, map_inv, Pi.add_apply,
    Pi.neg_apply, Pi.sub_apply, shift_apply, diff_apply]
  group

/-- Weights add under commutators. -/
public lemma Weight.comm (ha : Weight R a i) (hb : Weight R b j) :
    Weight R ⁅a, b⁆ (i + j) := by
  intro n h hh
  have h₁ : path R a h ∈ layer Q (n + 1 - i) := ha n h hh
  have h₂ : path R b h ∈ layer Q (n + 1 - j) := hb n h hh
  change path R ⁅a, b⁆ h ∈ _
  rw [path_comm]
  apply sub_mem
  · rw [add_comm i, ← Nat.sub_sub]
    exact shifted (ha.drop (shifted h₂ _)) _
  · rw [← Nat.sub_sub]
    exact shifted (hb.drop (shifted h₁ _)) _

end FourSubsetNilpotentPair
