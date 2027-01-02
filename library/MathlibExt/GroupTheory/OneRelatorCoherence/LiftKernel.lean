/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Free kernels via lifts of crossed homomorphisms
-/

@[expose] public section

noncomputable section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal

variable {G Q V : Type} [Group G] [Group Q] [Group V]

-- Right translation in the target reindexes functions on it.
def rightAction (p : G →* Q) : G →* MulAut (Q → FreeGroup G) where
  toFun g :=
    { toFun := fun f x => f (x * p g)
      invFun := fun f x => f (x * (p g)⁻¹)
      left_inv := fun f => funext fun x => congrArg f (inv_mul_cancel_right x (p g))
      right_inv := fun f => funext fun x => congrArg f (mul_inv_cancel_right x (p g))
      map_mul' := fun _ _ => rfl }
  map_one' := by ext f x; change f (x * p 1) = f x; rw [map_one, mul_one]
  map_mul' a b := by
    ext f x
    change f (x * p (a * b)) = f (x * p a * p b)
    rw [map_mul, mul_assoc]

-- The semidirect product recording both a family of free words and a group element.
abbrev Lifted (p : G →* Q) := SemidirectProduct (Q → FreeGroup G) G (rightAction p)

private theorem lift_mul {p : G →* Q} (a b : Lifted p) (x : Q) :
    (a * b).left x = a.left x * b.left (x * p a.right) := rfl

-- The free word evaluates to the defect relative to the chosen function σ.
def lifts (p : G →* Q) (σ : Q → G) (a : Lifted p) : Prop :=
  ∀ x : Q, FreeGroup.lift id (a.left x) = σ x * a.right * (σ (x * p a.right))⁻¹

-- The condition on lifted words is preserved under multiplication.
theorem lifts_mul {p : G →* Q} {σ : Q → G} (a b : Lifted p) (ha : lifts p σ a)
    (hb : lifts p σ b) : lifts p σ (a * b) := by
  intro x
  rw [lift_mul, map_mul, ha, hb, SemidirectProduct.mul_right, map_mul, ← mul_assoc x]
  group

-- The condition on lifted words is preserved under inversion.
theorem lifts_inv {p : G →* Q} {σ : Q → G} (a : Lifted p) (ha : lifts p σ a) :
    lifts p σ a⁻¹ := by
  intro x
  have hi : (a⁻¹).left x * a.left (x * p (a⁻¹).right) = 1 := by
    rw [← lift_mul, inv_mul_cancel]; rfl
  rw [eq_inv_of_mul_eq_one_left hi, map_inv, ha, SemidirectProduct.inv_right,
    map_inv, inv_mul_cancel_right]
  group

-- A group admitting an injection into a free group is free.
theorem free_of_inj [IsFreeGroup G] (f : V →* G) (hf : Function.Injective f) :
    IsFreeGroup V := IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hf).symm

-- A homomorphic lift of the defect with identity right component implies a free kernel.
theorem free_of_lifts (p : G →* Q) (σ : Q → G) (f : G →* Lifted p)
    (hr : ∀ g, (f g).right = g) (hl : ∀ g, lifts p σ (f g)) : IsFreeGroup p.ker := by
  let u : p.ker →* FreeGroup G :=
    { toFun := fun g => (f g.val).left 1
      map_one' := by rw [Subgroup.coe_one, map_one]; rfl
      map_mul' := fun g h => by
        rw [Subgroup.coe_mul, map_mul, lift_mul, hr, MonoidHom.mem_ker.mp g.2, mul_one] }
  apply free_of_inj u
  intro g h he
  have hh := congrArg (FreeGroup.lift (id : G → G)) he
  change FreeGroup.lift id ((f g.val).left 1) = FreeGroup.lift id ((f h.val).left 1) at hh
  rw [hl, hl, hr, hr, MonoidHom.mem_ker.mp g.2, MonoidHom.mem_ker.mp h.2] at hh
  exact Subtype.ext (mul_left_cancel (mul_right_cancel hh))

-- A representative and a coordinate in each coset of the image.
theorem coset_coord (p : V →* Q) :
    ∃ (c : Q → Q) (k : Q → V), (∀ x, c x * p (k x) = x) ∧
      (∀ x h, c (x * p h) = c x) ∧
      (Function.Injective p → ∀ x h, k (x * p h) = k x * h) := by
  let c : Q → Q := fun x => (x : Q ⧸ p.range).out
  have hc (x : Q) (h : V) : c (x * p h) = c x := by
    unfold c
    rw [QuotientGroup.mk_mul_of_mem x (show p h ∈ p.range from ⟨h, rfl⟩)]
  have hk (x : Q) : ∃ k, p k = (c x)⁻¹ * x :=
    QuotientGroup.eq.mp (Quotient.out_eq' (x : Q ⧸ p.range))
  choose k he using hk
  refine ⟨c, k, fun x => by rw [he, mul_inv_cancel_left], hc, fun hi x h => hi ?_⟩
  rw [map_mul, he, he, hc, mul_assoc]

private theorem lift_free_map [IsFreeGroup V] (u : V →* G) :
    ∃ f : V →* FreeGroup G, ∀ x, FreeGroup.lift id (f x) = u x := by
  let f : V →* FreeGroup G := IsFreeGroup.lift fun x => FreeGroup.of (u (IsFreeGroup.of x))
  have he : (FreeGroup.lift (id : G → G)).comp f = u := by
    apply IsFreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply, show f = IsFreeGroup.lift _ from rfl, IsFreeGroup.lift_of,
      FreeGroup.lift_apply_of]
    rfl
  exact ⟨f, DFunLike.congr_fun he⟩

private theorem lift_vertex (p : G →* Q) (j : V →* G) [IsFreeGroup (p.comp j).ker] :
    ∃ (σ : Q → G) (f : V →* Lifted p), (∀ g, (f g).right = j g) ∧ ∀ g, lifts p σ (f g) := by
  let r := p.comp j
  obtain ⟨c, k, hk, hc, -⟩ := coset_coord r
  have hmem (x : Q) (g : V) : k x * g * (k (x * r g))⁻¹ ∈ r.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, mul_inv_eq_one]
    apply mul_left_cancel (a := c x)
    rw [← mul_assoc, hk, ← hc x g, hk]
  let δ : V → Q → r.ker := fun g x => ⟨_, hmem x g⟩
  obtain ⟨u, hu⟩ := lift_free_map (j.comp r.ker.subtype)
  let f : V →* Lifted p :=
    { toFun := fun g => ⟨fun x => u (δ g x), j g⟩
      map_one' := by
        apply SemidirectProduct.ext
        · funext x
          change u (δ 1 x) = 1
          rw [show δ 1 x = 1 by apply Subtype.ext; simp [δ], map_one]
        exact j.map_one
      map_mul' := fun a b => by
        apply SemidirectProduct.ext
        · funext x
          change u (δ (a * b) x) = u (δ a x) * u (δ b (x * r a))
          rw [← map_mul]
          congr 1
          apply Subtype.ext
          simp [δ, mul_assoc]
        exact j.map_mul a b }
  refine ⟨fun x => j (k x), f, fun _ => rfl, fun g x => ?_⟩
  change FreeGroup.lift id (u (δ g x)) = j (k x) * j g * (j (k (x * r g)))⁻¹
  rw [hu]
  simp [δ]

private theorem lift_stable (p : G →* Q) (σ : Q → G) (t : G) (a b : V →* Lifted p)
    (ha : ∀ g, lifts p σ (a g)) (hb : ∀ g, lifts p σ (b g))
    (he : ∀ g, t * (a g).right = (b g).right * t)
    (hi : Function.Injective (fun g => p (b g).right)) :
    ∃ T : Lifted p, T.right = t ∧ lifts p σ T ∧ ∀ g, T * a g = b g * T := by
  let r := p.comp (SemidirectProduct.rightHom.comp b)
  obtain ⟨_, d, -, -, hd⟩ := coset_coord r
  let E : Lifted p := ⟨fun x => FreeGroup.of (σ x * t * (σ (x * p t))⁻¹), t⟩
  have hE : lifts p σ E := fun x => by simp [E]
  let Y : Q → Lifted p := fun x => (b (d x))⁻¹ * E * a (d x)
  have hY (x : Q) : (Y x).right = t := by
    simp only [Y, SemidirectProduct.mul_right, SemidirectProduct.inv_right]
    change _ * t * _ = _
    rw [mul_assoc, he, inv_mul_cancel_left]
  have hL (x : Q) : lifts p σ (Y x) :=
    lifts_mul _ _ (lifts_mul _ _ (lifts_inv _ (hb _)) hE) (ha _)
  let T : Lifted p := ⟨fun x => (Y x).left x, t⟩
  refine ⟨T, rfl, fun x => ?_, fun g => ?_⟩
  · have h := hL x x
    rw [hY] at h
    exact h
  · apply SemidirectProduct.ext
    · funext x
      have hc : Y x * a g = b g * Y (x * r g) := by
        simp only [Y, hd hi, map_mul, mul_inv_rev]
        group
      have h := congrArg (fun z : Lifted p => z.left x) hc
      simp only [lift_mul, hY] at h
      rw [lift_mul, lift_mul]
      exact h
    exact he g

-- Freeness of the kernel from a free base kernel and injectivity on the edge group.
open HNNExtension in
theorem kernel_hnn {A B : Subgroup V} (φ : A ≃* B) (p : HNNExtension V A B φ →* Q)
    [IsFreeGroup (p.comp HNNExtension.of).ker]
    (hi : Function.Injective (fun b : B => p (HNNExtension.of b.val))) : IsFreeGroup p.ker := by
  obtain ⟨σ, f, hr, hL⟩ := lift_vertex p HNNExtension.of
  let a := f.comp A.subtype
  let b := (f.comp B.subtype).comp φ.toMonoidHom
  have hba (g : A) : t * (a g).right = (b g).right * t := by
    change t * (f g.val).right = (f (φ g).val).right * t
    rw [hr, hr]
    exact HNNExtension.t_mul_of g
  have hi' : Function.Injective (fun g : A => p (b g).right) := by
    intro g k h
    change p (f (φ g).val).right = p (f (φ k).val).right at h
    rw [hr, hr] at h
    exact φ.injective (hi h)
  obtain ⟨T, ht, hT, hc⟩ := lift_stable p σ t a b (fun g => hL _) (fun g => hL _) hba hi'
  let F := HNNExtension.lift (φ := φ) f T hc
  have hft : F t = T := HNNExtension.lift_t f T hc
  have hfo : ∀ g, F (HNNExtension.of g) = f g := HNNExtension.lift_of f T hc
  have hF : SemidirectProduct.rightHom.comp F = MonoidHom.id _ := by
    apply HNNExtension.hom_ext
    · apply MonoidHom.ext
      intro g
      simp only [MonoidHom.comp_apply, hfo, MonoidHom.id_apply]
      exact hr g
    · simp only [MonoidHom.comp_apply, hft, MonoidHom.id_apply]
      exact ht
  refine free_of_lifts p σ F (fun g => DFunLike.congr_fun hF g) ?_
  intro g
  induction g using HNNExtension.induction_on with
  | of h => simp only [hfo]; exact hL h
  | t => simp only [hft]; exact hT
  | inv g ih => rw [map_inv]; exact lifts_inv _ ih
  | mul g h ih ih' => rw [map_mul]; exact lifts_mul _ _ ih ih'

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal
