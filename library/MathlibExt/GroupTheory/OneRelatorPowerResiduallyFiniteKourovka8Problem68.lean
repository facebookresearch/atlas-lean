/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OneRelatorHeights
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Pointwise.Set.Finite

/-!
# Finite quotients of a one-relator group with a power relation

The answer to C. Y. Tang's question is affirmative: for a cyclically reduced word `r` on two
letters that is not a proper power, residual finiteness of the group defined by `r` implies
residual finiteness of the group defined by `rᵗ` for each natural number `t > 1`.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 8.68 (C. Y.
Tang). UnsolvedMath record UM-00700516 (`KOU-8.68`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`r` is an element of the free group on `a = of 0`, `b = of 1`; cyclically reduced is Mathlib's
`FreeGroup.IsCyclicallyReduced` of its reduced word; a proper power is `sᵏ` with `k ≥ 2`; residually
finite is `Group.ResiduallyFinite`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorPowerResiduallyFiniteKourovka8Problem68Wanted

/-- Kourovka 8.68 (C. Y. Tang): if `r` is a cyclically reduced word in `a, b` that is not a proper
power and `G = ⟨a, b | r⟩` is residually finite, then `G_t = ⟨a, b | rᵗ⟩` is residually finite for
every `t > 1`. -/
def oneRelatorPowerResiduallyFinite : Prop :=
  ∀ r : FreeGroup (Fin 2), FreeGroup.IsCyclicallyReduced r.toWord →
    (¬ ∃ (s : FreeGroup (Fin 2)) (k : ℕ), 2 ≤ k ∧ r = s ^ k) →
    Group.ResiduallyFinite (PresentedGroup ({r} : Set (FreeGroup (Fin 2)))) →
    ∀ t : ℕ, 1 < t → Group.ResiduallyFinite (PresentedGroup ({r ^ t} : Set (FreeGroup (Fin 2))))

namespace FiniteCovers

open RegularWreathProduct
open scoped Pointwise

abbrev F := FreeGroup (Fin 2)
abbrev Base (r : F) := PresentedGroup ({r} : Set F)
abbrev q (r : F) : F →* Base r := PresentedGroup.mk {r}
abbrev N (r : F) := (q r).ker

/-- A basis of the normal closure consisting of conjugates of the relator,
meeting each conjugacy class of such conjugates in the normal closure. -/
structure Basis (r : F) where
  I : Type
  e : FreeGroup I ≃* N r
  conj : ∀ i, IsConj r (e (FreeGroup.of i)).val
  covers : ∀ n : N r, IsConj r n.val → ∃ i, IsConj (e (FreeGroup.of i)) n

/-- A sequence of split extensions with kernels of exponent dividing `t`. -/
inductive Tower (t : ℕ) : (A : Type) → [Group A] → Prop
  | base {A : Type} [Group A] [Subsingleton A] : Tower t A
  | step {A B : Type} [Group A] [Group B] (π : A →* B) (j : B →* A)
    (section_eq : ∀ b, π (j b) = b) (exponent : ∀ a, π a = 1 → a ^ t = 1)
    (prev : Tower t B) : Tower t A

variable {r : F} {t : ℕ} {A B : Type} [Group A] [Group B]

def Kills (t : ℕ) (f : N r →* A) : Prop := ∀ n : N r, IsConj r n.val → f n ^ t = 1

abbrev Labels (r : F) (A : Type) := Fin 2 → Base r → A

def travel {Q : Type} [Group Q] (ρ : F →* Q) (a : Fin 2 → Q → A) : F →* (A ≀ᵣ Q) :=
  FreeGroup.lift fun i ↦ ⟨a i, ρ (FreeGroup.of i)⟩

abbrev walk (a : Labels r A) := travel (q r) a

theorem travel_right {Q : Type} [Group Q] (ρ : F →* Q) (a : Fin 2 → Q → A) (w : F) :
    (travel ρ a w).right = ρ w := by
  have h : rightHom.comp (travel ρ a) = ρ := by ext i; simp [travel]
  exact DFunLike.congr_fun h w

theorem walk_right (a : Labels r A) (w : F) : (walk a w).right = q r w :=
  travel_right _ _ _

/-- The value read on a word depends on the labels at finitely many translates of
its starting point. The same offsets work in every quotient of the base group. -/
theorem local_read (r : F) (A : Type) [Group A] (w : F) :
    ∃ U : Set (Base r), U.Finite ∧ ∀ {Q : Type} [Group Q] (π : Base r →* Q)
      (a : Labels r A) (c : Fin 2 → Q → A) (x : Base r) (y : Q),
      (∀ i s, s ∈ U → a i (s * x) = c i (π s * y)) →
      (walk a w).left x = (travel (π.comp (q r)) c w).left y := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨∅, Set.finite_empty, by intros; simp⟩
  | of i =>
    refine ⟨{1}, Set.finite_singleton _, ?_⟩
    intro Q _ π a c x y h
    simpa [walk, travel] using h i 1 (Set.mem_singleton _)
  | inv_of i ih =>
    obtain ⟨U, hU, read⟩ := ih
    let z := q r (FreeGroup.of i)
    refine ⟨(· * z) '' U, hU.image _, ?_⟩
    intro Q _ π a c x y h
    simp only [map_inv, inv_left, Pi.inv_apply, travel_right, MonoidHom.comp_apply]
    apply congrArg Inv.inv
    apply read π
    intro j s hs
    simpa [mul_assoc, z] using h j _ ⟨s, hs, rfl⟩
  | mul u v ihu ihv =>
    obtain ⟨U, hU, ru⟩ := ihu
    obtain ⟨V, hV, rv⟩ := ihv
    refine ⟨U ∪ (· * (q r u)⁻¹) '' V, hU.union (hV.image _), ?_⟩
    intro Q _ π a c x y h
    simp only [map_mul, mul_left, Pi.mul_apply, travel_right, MonoidHom.comp_apply]
    refine congrArg₂ (· * ·) (ru π a c x y fun i s hs ↦ h i s (.inl hs)) (rv π _ _ _ _ ?_)
    intro i s hs
    simpa [mul_assoc] using h i _ (.inr ⟨s, hs, rfl⟩)

theorem travel_trivial {Q : Type} [Group Q] (ρ : F →* Q) (w : F) (x : Q) :
    (travel ρ (fun _ _ ↦ (1 : A)) w).left x = 1 := by
  have h : travel ρ (fun _ _ ↦ (1 : A)) = inl.comp ρ := by
    apply FreeGroup.ext_hom
    intro i
    simp [travel]
    rfl
  simp [h]

theorem injective_on_finite {G : Type} [Group G] [Group.ResiduallyFinite G]
    {S : Set G} (hS : S.Finite) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (π : G →* Q), Set.InjOn π S := by
  classical
  have : Finite S := hS
  let I := {p : S × S // p.1 ≠ p.2}
  have sep (p : I) := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite
    (p.val.1 : G) p.val.2 (fun h ↦ p.property (Subtype.ext h))
  choose H hH using sep
  let π : G →* (∀ p : I, G ⧸ (H p).toSubgroup) :=
    MonoidHom.pi fun p ↦ QuotientGroup.mk' (H p).toSubgroup
  refine ⟨_, inferInstance, inferInstance, π, ?_⟩
  intro x hx y hy he
  by_contra hne
  let p : I := ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun h ↦ hne (congrArg Subtype.val h)⟩
  exact hH p (congrFun he p)

def readLoop (a : Labels r A) : N r →* A where
  toFun n := (walk a n.val).left 1
  map_one' := by simp
  map_mul' x y := by
    have hx : q r x.val = 1 := x.property
    simp [walk_right, hx]

def Bounded (a : Labels r A) : Prop :=
  ∃ S : Set (Base r), S.Finite ∧ ∀ i x, x ∉ S → a i x = 1

def basisLetter (b : Basis r) (i : b.I) := b.e (FreeGroup.of i)

theorem kill_basis_iff (b : Basis r) {f : N r →* A} :
    Kills t f ↔ ∀ i, f (basisLetter b i) ^ t = 1 := by
  refine ⟨fun h i ↦ h _ (b.conj i), ?_⟩
  intro h n hn
  obtain ⟨i, hi⟩ := b.covers n hn
  obtain ⟨x, hx⟩ := isConj_iff.mp (IsConj.pow t hi)
  change x * basisLetter b i ^ t * x⁻¹ = n ^ t at hx
  rw [← map_pow, ← hx, map_mul, map_inv, map_mul, map_pow, h i, mul_one, mul_inv_cancel]

theorem read_kills {a : Labels r A} (h : walk a (r ^ t) = 1) : Kills t (readLoop a) := by
  intro n hn
  obtain ⟨x, hx⟩ := isConj_iff.mp (IsConj.pow t hn)
  have he : walk a (n.val ^ t) = 1 := by
    rw [← hx, map_mul, map_inv, map_mul, h, mul_one, mul_inv_cancel]
  rw [← map_pow]
  exact congrArg (fun z ↦ RegularWreathProduct.left z 1) he

theorem finite_letters {I H : Type} [Group H] (w : FreeGroup I) :
    ∃ U : Set I, U.Finite ∧ ∀ f g : FreeGroup I →* H,
      (∀ i ∈ U, f (FreeGroup.of i) = g (FreeGroup.of i)) → f w = g w := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨∅, Set.finite_empty, by intros; simp⟩
  | of i => exact ⟨{i}, Set.finite_singleton i, fun _ _ h ↦ h i rfl⟩
  | inv_of i _ => exact ⟨{i}, Set.finite_singleton i, fun f g h ↦ by rw [map_inv, map_inv, h i rfl]⟩
  | mul x y ihx ihy =>
    obtain ⟨U, hU, a⟩ := ihx
    obtain ⟨V, hV, b⟩ := ihy
    refine ⟨U ∪ V, hU.union hV, fun f g h ↦ ?_⟩
    rw [map_mul, map_mul, a f g (fun i hi ↦ h i (.inl hi)), b f g (fun i hi ↦ h i (.inr hi))]

theorem lift_approximation (b : Basis r) (π : A →* B) (j : B →* A)
    (hj : ∀ x, π (j x) = x) (f : N r →* A) (hf : Kills t f)
    {S : Set (N r)} (hS : S.Finite) :
    ∃ T : Set (N r), T.Finite ∧ ∀ g : N r →* B, Kills t g → Set.EqOn g (π.comp f) T →
      ∃ u : N r →* A, Kills t u ∧ π.comp u = g ∧ Set.EqOn u f S := by
  classical
  choose U hU hu using fun n : N r ↦ finite_letters (H := A) (b.e.symm n)
  let V := ⋃ n ∈ S, U n
  have hV : V.Finite := hS.biUnion fun n _ ↦ hU n
  refine ⟨basisLetter b '' V, hV.image _, ?_⟩
  intro g hg he
  let d (i : b.I) := if i ∈ V then f (basisLetter b i) else j (g (basisLetter b i))
  let u := (FreeGroup.lift d).comp b.e.symm.toMonoidHom
  have val (i : b.I) : u (basisLetter b i) = d i := by simp [u, basisLetter]
  refine ⟨u, (kill_basis_iff b).mpr ?_, ?_, ?_⟩
  · intro i
    rw [val]
    by_cases hi : i ∈ V
    · rw [show d i = f (basisLetter b i) by simp [d, hi]]
      exact (kill_basis_iff b).mp hf i
    · rw [show d i = j (g (basisLetter b i)) by simp [d, hi], ← map_pow,
        (kill_basis_iff b).mp hg i, map_one]
  · have eq : (π.comp u).comp b.e.toMonoidHom = g.comp b.e.toMonoidHom := by
      apply FreeGroup.ext_hom
      intro i
      change π (u (basisLetter b i)) = g (basisLetter b i)
      rw [val]
      by_cases hi : i ∈ V
      · simpa [d, hi] using (he (Set.mem_image_of_mem (basisLetter b) hi)).symm
      · simp [d, hi, hj]
    exact MonoidHom.cancel_right b.e.surjective |>.mp eq
  · intro n hn
    have hh := hu n (u.comp b.e.toMonoidHom) (f.comp b.e.toMonoidHom) fun i hi ↦ by
      have hi' : i ∈ V := Set.mem_biUnion hn hi
      change u (basisLetter b i) = f (basisLetter b i)
      simp [val, d, hi']
    simpa using hh

theorem lift_labels (π : A →* B) (j : B →* A) (hj : ∀ x, π (j x) = x)
    (a : Labels r B) (u : N r →* A) (hu : Kills t u) (he : π.comp u = readLoop a) :
    ∃ c : Labels r A, readLoop c = u ∧ walk c (r ^ t) = 1 ∧ ∀ i x, π (c i x) = a i x := by
  classical
  choose d hd using PresentedGroup.mk_surjective ({r} : Set F)
  let s (x : Base r) := if x = 1 then (1 : F) else d x
  have hs (x : Base r) : q r (s x) = x := by
    by_cases h : x = 1
    · simp [s, h]
    · simpa [s, h] using hd x
  have h1 : s 1 = 1 := by simp [s]
  let v (x : Base r) := j ((walk a (s x)).left x)
  let loop (w : F) (x : Base r) : N r := ⟨(s x)⁻¹ * w * s ((q r w)⁻¹ * x), by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hs, hs, mul_assoc,
      mul_inv_cancel_left, inv_mul_cancel]⟩
  let ρ : F →* (A ≀ᵣ Base r) := {
    toFun w := ⟨fun x ↦ v x * u (loop w x) * (v ((q r w)⁻¹ * x))⁻¹, q r w⟩
    map_one' := by
      apply RegularWreathProduct.ext
      · funext x
        have hl : loop 1 x = 1 := Subtype.ext (by simp [loop])
        simp [hl]
      · exact map_one _
    map_mul' w z := by
      apply RegularWreathProduct.ext
      · funext x
        have hl : loop (w * z) x = loop w x * loop z ((q r w)⁻¹ * x) := by
          apply Subtype.ext
          simp [loop, mul_assoc]
        simp [hl, mul_assoc]
      · exact map_mul _ _ _ }
  let c (i : Fin 2) := (ρ (FreeGroup.of i)).left
  have hc : walk c = ρ := by
    apply FreeGroup.ext_hom
    intro i
    rw [walk, travel, FreeGroup.lift_apply_of]
    rfl
  refine ⟨c, ?_, ?_, ?_⟩
  · apply MonoidHom.ext
    intro n
    have hn : q r n.val = 1 := n.property
    have hl : loop n.val 1 = n := Subtype.ext (by simp [loop, hn, h1])
    change (walk c n.val).left 1 = u n
    rw [hc]
    simp [ρ, v, hl, hn, h1]
  · have hr : q r r = 1 := PresentedGroup.one_of_mem (Set.mem_singleton _)
    rw [hc]
    apply RegularWreathProduct.ext
    · funext x
      have hcon : IsConj r (loop r x).val := isConj_iff.mpr ⟨(s x)⁻¹, by simp [loop, hr]⟩
      have hpow : loop (r ^ t) x = loop r x ^ t := by
        apply Subtype.ext
        simp only [loop, map_pow, hr, one_pow, inv_one, one_mul, Subgroup.coe_pow]
        clear hu
        induction t with
        | zero => simp
        | succ n ih => rw [pow_succ, pow_succ, ← ih]; simp [mul_assoc]
      simp [ρ, hr, hpow, hu _ hcon]
    · change q r (r ^ t) = 1
      rw [map_pow, hr, one_pow]
  · intro i x
    let w := FreeGroup.of i
    have hh : π (u (loop w x)) = (walk a (loop w x).val).left 1 := DFunLike.congr_fun he _
    change π (v x * u (loop w x) * (v ((q r w)⁻¹ * x))⁻¹) = a i x
    rw [map_mul, map_inv, map_mul, hh]
    simp only [v, hj, loop, map_mul, map_inv, mul_left, Pi.mul_apply, inv_left, Pi.inv_apply,
      inv_right, walk_right, inv_inv, hs, mul_one, mul_inv_cancel_left, mul_assoc,
      mul_inv_cancel]
    simp [walk, travel, w]

/-- Project every lamp without changing the base. -/
def mapLamps {G : Type} [Group G] (π : A →* B) : (A ≀ᵣ G) →* (B ≀ᵣ G) where
  toFun z := ⟨π ∘ z.left, z.right⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

theorem project_walk (π : A →* B) (a : Labels r B) (c : Labels r A)
    (h : ∀ i x, π (c i x) = a i x) (w : F) (x : Base r) :
    π ((walk c w).left x) = (walk a w).left x := by
  have e : (mapLamps π).comp (walk c) = walk a := by
    apply FreeGroup.ext_hom
    intro i
    ext <;> simp [mapLamps, walk, travel, h]
  exact congrArg (fun z ↦ RegularWreathProduct.left z x) (DFunLike.congr_fun e w)

section Schreier

structure TreeEdges (r : F) where
  keep : Fin 2 → Base r → Prop
  solve : ∀ {D : Type} [Group D] (e : Labels r D) (d : Base r → D),
    ∃ a : Labels r D, (∀ i x, keep i x → a i x = e i x) ∧ (walk a r).left = d
  unique : ∀ {D : Type} [Group D] (a c : Labels r D),
    (∀ i x, keep i x → a i x = c i x) → (walk a r).left = (walk c r).left → a = c

theorem project_left (π : A →* B) (a : Labels r A) (w : F) :
    (walk (fun i x ↦ π (a i x)) w).left = π ∘ (walk a w).left := by
  funext x
  exact (project_walk π _ a (fun _ _ ↦ rfl) w x).symm

theorem constant_walk (ρ : F →* A) (w : F) (x : Base r) :
    (walk (r := r) (fun i _ ↦ ρ (FreeGroup.of i)) w).left x = ρ w := by
  induction w using FreeGroup.induction_on generalizing x with
  | one => simp
  | of i => simp [walk, travel]
  | inv_of i ih => simp only [map_inv, inv_left, Pi.inv_apply, ih]
  | mul u v ihu ihv => simp only [map_mul, mul_left, Pi.mul_apply, ihu, ihv]

theorem replace_walk (a : Labels r F) (b : Labels r A)
    (ha : ∀ i x, q r (a i x) = q r (FreeGroup.of i)) (w : F) (x : Base r) :
    (walk (fun i y ↦ (walk b (a i y)).left y) w).left x =
      (walk b ((walk a w).left x)).left x := by
  have eq (u : F) (y : Base r) : q r ((walk a u).left y) = q r u := by
    rw [project_walk (q r) (fun i _ ↦ q r (FreeGroup.of i)) a ha, constant_walk]
  induction w using FreeGroup.induction_on generalizing x with
  | one => simp
  | of i => simp [walk, travel]
  | inv_of i ih =>
    simp only [map_inv, inv_left, Pi.inv_apply, ih, walk_right, eq]
  | mul u v ihu ihv =>
    simp only [map_mul, mul_left, Pi.mul_apply, ihu, ihv, walk_right, eq]

theorem exists_section (d : TreeEdges r) :
    ∃ s : Base r → F, s 1 = 1 ∧ (∀ x, q r (s x) = x) ∧
      (∀ i x, d.keep i x → s x * (s ((q r (FreeGroup.of i))⁻¹ * x))⁻¹ = FreeGroup.of i) ∧
      ∀ {D : Type} [Group D] (b : Labels r D), (∀ i x, d.keep i x → b i x = 1) →
        ∀ x, (walk b (s x)).left x = 1 := by
  have hr : q r r = 1 := PresentedGroup.one_of_mem (Set.mem_singleton _)
  obtain ⟨a, hkeep, hrel⟩ := d.solve (fun i _ ↦ FreeGroup.of i) (fun _ ↦ 1)
  have hq : (fun i x ↦ q r (a i x)) = (fun i (_ : Base r) ↦ q r (FreeGroup.of i)) := by
    apply d.unique
    · intro i x hx
      rw [hkeep _ _ hx]
    · rw [project_left, hrel]
      funext x
      rw [constant_walk, hr]
      exact map_one _
  have ha (i : Fin 2) (x : Base r) : q r (a i x) = q r (FreeGroup.of i) :=
    congrFun (congrFun hq i) x
  have hwa : walk a r = 1 := RegularWreathProduct.ext hrel ((walk_right _ _).trans hr)
  let σ : Base r →* F ≀ᵣ Base r := QuotientGroup.lift _ (walk a)
    (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hwa))
  let s (x : Base r) := (σ x).left x
  have hs (w : F) : s (q r w) = (walk a w).left (q r w) := rfl
  refine ⟨s, by simp [s], ?_, ?_, ?_⟩
  · intro x
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
    rw [hs, project_walk (q r) (fun i _ ↦ q r (FreeGroup.of i)) a ha, constant_walk]
  · intro i x hx
    let w := FreeGroup.of i
    have he : s x = a i x * s ((q r w)⁻¹ * x) := by
      change (σ x).left x = _
      have h : σ x = walk a w * σ ((q r w)⁻¹ * x) := by
        change σ x = σ (q r w) * _
        rw [← map_mul, mul_inv_cancel_left]
      rw [h, mul_left, Pi.mul_apply, walk_right]
      change (walk a (FreeGroup.of i)).left x * _ = _
      rw [walk, travel, FreeGroup.lift_apply_of]
    rw [he, mul_inv_cancel_right, hkeep _ _ hx]
  · intro D _ b hb x
    let c : Labels r D := fun i y ↦ (walk b (a i y)).left y
    have hc : c = fun _ _ ↦ 1 := by
      apply d.unique
      · intro i y hy
        simp [c, hkeep _ _ hy, walk, travel, hb _ _ hy]
      · funext y
        rw [show (walk c r).left y = _ from replace_walk a b ha r y, hrel, map_one]
        exact (travel_trivial (q r) r y).symm
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
    rw [hs, ← replace_walk a b ha]
    change (walk c w).left _ = 1
    rw [hc, walk, travel_trivial]

theorem gauge_walk (s : Base r → F) (w : F) (x : Base r) :
    (walk (r := r) (fun i y ↦ (s y)⁻¹ * FreeGroup.of i * s ((q r (FreeGroup.of i))⁻¹ * y))
      w).left x = (s x)⁻¹ * w * s ((q r w)⁻¹ * x) := by
  induction w using FreeGroup.induction_on generalizing x with
  | one => simp
  | of i => simp [walk, travel]
  | inv_of i ih =>
    simp only [map_inv, inv_left, Pi.inv_apply, ih]
    simp [walk_right, mul_assoc]
  | mul u v ihu ihv =>
    rw [map_mul, mul_left, Pi.mul_apply, ihu, ihv]
    simp [walk_right, mul_assoc]

theorem basis_of_tree (d : TreeEdges r) : Nonempty (Basis r) := by
  have hr : q r r = 1 := PresentedGroup.one_of_mem (Set.mem_singleton _)
  obtain ⟨s, h1, hs, he, trivial⟩ := exists_section d
  let gen (x : Base r) : N r := ⟨(s x)⁻¹ * r * s x, by simp [MonoidHom.mem_ker, hr]⟩
  let θ := FreeGroup.lift gen
  let ι := (N r).subtype.comp θ
  obtain ⟨b, hb, hrel⟩ := d.solve (fun _ _ ↦ 1) (FreeGroup.of : Base r → FreeGroup (Base r))
  have left : (readLoop b).comp θ = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro x
    change readLoop b (FreeGroup.lift gen (FreeGroup.of x)) = FreeGroup.of x
    rw [FreeGroup.lift_apply_of]
    change (walk b ((s x)⁻¹ * r * s x)).left 1 = _
    simp [walk_right, hs, hr, hrel, trivial b hb]
  have right : θ.comp (readLoop b) = MonoidHom.id _ := by
    let a : Labels r F := fun i y ↦ (s y)⁻¹ * FreeGroup.of i * s ((q r (FreeGroup.of i))⁻¹ * y)
    have hae : (fun i x ↦ ι (b i x)) = a := by
      apply d.unique
      · intro i x hx
        rw [hb _ _ hx, map_one]
        exact (show a i x = 1 by unfold a; rw [← he i x hx]; simp [hs]).symm
      · rw [project_left, hrel]
        funext x
        change ι (FreeGroup.of x) = (walk a r).left x
        rw [show (walk a r).left x = _ from gauge_walk s r x, hr, inv_one, one_mul]
        simp [ι, θ, gen]
    apply MonoidHom.ext
    intro n
    apply Subtype.ext
    change ι ((walk b n.val).left 1) = n.val
    have hn : q r n.val = 1 := n.property
    rw [project_walk ι a b (fun i x ↦ congrFun (congrFun hae i) x),
      show (walk a n.val).left 1 = _ from gauge_walk s n.val 1, hn, h1]
    simp [h1]
  let e := MonoidHom.toMulEquiv θ (readLoop b) left right
  have val (x : Base r) : e (FreeGroup.of x) = gen x := FreeGroup.lift_apply_of
  refine ⟨⟨Base r, e, ?_, ?_⟩⟩
  · intro x
    rw [val]
    exact isConj_iff.mpr ⟨(s x)⁻¹, by simp [gen]⟩
  · intro n hn
    obtain ⟨w, hw⟩ := isConj_iff.mp hn
    let x := (q r w)⁻¹
    have hx : w * s x ∈ N r := by simp [N, MonoidHom.mem_ker, hs, x]
    refine ⟨x, isConj_iff.mpr ⟨⟨_, hx⟩, ?_⟩⟩
    rw [val]
    apply Subtype.ext
    simp [gen, mul_assoc, ← hw]

theorem walk_trace (a : Labels r A) (w : List (Fin 2 × Bool)) (x : Base r) :
    (walk a (FreeGroup.mk w)).left x = pathProd (Function.uncurry a) (traceEdges (q r) w x) := by
  induction w generalizing x with
  | nil => simp [← FreeGroup.one_eq_mk, pathProd, traceEdges]
  | cons p l ih =>
    rcases p with ⟨i, _ | _⟩
    · rw [show FreeGroup.mk ((i, false) :: l) = (FreeGroup.of i)⁻¹ * FreeGroup.mk l from rfl]
      simp only [map_mul, map_inv, mul_left, Pi.mul_apply, inv_left, Pi.inv_apply, inv_right,
        inv_inv, walk_right, ih]
      simp [traceEdges, pathProd, walk, travel]
    · rw [show FreeGroup.mk ((i, true) :: l) = FreeGroup.of i * FreeGroup.mk l from rfl]
      simp only [map_mul, mul_left, Pi.mul_apply, walk_right, ih]
      simp [traceEdges, pathProd, walk, travel]

theorem tree_of_triangular {p : Base r → Fin 2 × Base r}
    (h : Triangular (traceEdges (q r) r.toWord) p) : Nonempty (TreeEdges r) := by
  refine ⟨⟨fun i x ↦ (i, x) ∉ Set.range p, ?_, ?_⟩⟩
  · intro D _ e d
    obtain ⟨a, ha, hd⟩ := h.solve (Function.uncurry e) d
    refine ⟨Function.curry a, fun i x ↦ ha (i, x), ?_⟩
    funext x
    have he := walk_trace (Function.curry a) r.toWord x
    rw [FreeGroup.mk_toWord] at he
    exact he.trans (hd x)
  · intro D _ a c ha hc
    have eq : Function.uncurry a = Function.uncurry c := by
      apply h.unique
      · rintro ⟨i, x⟩ he; exact ha i x he
      · intro x
        rw [← walk_trace, ← walk_trace, FreeGroup.mk_toWord, hc]
    exact funext fun i ↦ funext fun x ↦ congrFun eq (i, x)

theorem staggered_cover {r : F} (hr : FreeGroup.IsCyclicallyReduced r.toWord)
    (hp : ¬ ∃ (s : F) (k : ℕ), 2 ≤ k ∧ r = s ^ k) (hn : r.toWord ≠ []) :
    HasHeights (Base r) ∧ ((traceEdges (q r) r.toWord 1).map Prod.fst).Nodup := by
  have root : Staggered.Rootless r.toWord := by
    unfold Staggered.Rootless
    rw [FreeGroup.mk_toWord]
    exact hp
  have hh := Staggered.Orbit.heights hn hr root
  have hs := Staggered.Orbit.simple hn hr root
  unfold Staggered.Orbit.quot at hs
  rw [FreeGroup.mk_toWord] at hh hs
  exact ⟨hh, hs⟩

theorem tree_exists {r : F} (hr : FreeGroup.IsCyclicallyReduced r.toWord)
    (hp : ¬ ∃ (s : F) (k : ℕ), 2 ≤ k ∧ r = s ^ k) : Nonempty (TreeEdges r) := by
  have hn : r.toWord ≠ [] := by
    intro eq
    have h1 : r = 1 := calc
      r = FreeGroup.mk r.toWord := FreeGroup.mk_toWord.symm
      _ = 1 := by rw [eq, ← FreeGroup.one_eq_mk]
    exact hp ⟨1, 2, le_rfl, by rw [h1, one_pow]⟩
  obtain ⟨hh, hs⟩ := staggered_cover hr hp hn
  obtain ⟨p, h⟩ := triangular_of_heights (q r) r.toWord hn hh hs
  exact tree_of_triangular h

/-- If `r` in the free group on two generators is cyclically reduced and not a proper power,
its normal closure has a free basis consisting of conjugates of `r`. Every conjugate of `r`
in the free group is conjugate within the normal closure to a member of this basis.
This case of a theorem of D. E. Cohen and R. C. Lyndon (1963) is formalized here. -/
theorem cohenLyndon {r : F} (hr : FreeGroup.IsCyclicallyReduced r.toWord)
    (hp : ¬ ∃ (s : F) (k : ℕ), 2 ≤ k ∧ r = s ^ k) : Nonempty (Basis r) := by
  obtain ⟨d⟩ := tree_exists hr hp
  exact basis_of_tree d

end Schreier

theorem loop_pow (c : Labels r A) (x : Base r) (t : ℕ) :
    (walk c (r ^ t)).left x = (walk c r).left x ^ t := by
  have hr : q r r = 1 := PresentedGroup.one_of_mem (Set.mem_singleton _)
  induction t with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, map_mul, mul_left, Pi.mul_apply, walk_right, map_pow (q r), hr, one_pow, inv_one,
      one_mul, ih, pow_succ]

theorem truncate (π : A →* B) (hp : ∀ z, π z = 1 → z ^ t = 1)
    (a : Labels r B) (ha : Bounded a) (c : Labels r A) (hc : walk c (r ^ t) = 1)
    (hπ : ∀ i x, π (c i x) = a i x) {S : Set (N r)} (hS : S.Finite) :
    ∃ e : Labels r A, Bounded e ∧ walk e (r ^ t) = 1 ∧ Set.EqOn (readLoop e) (readLoop c) S := by
  classical
  obtain ⟨T, hT, ht⟩ := ha
  obtain ⟨U, hU, ru⟩ := local_read r A r
  obtain ⟨V, hV, rv⟩ := local_read r B r
  choose D hD rd using fun n : N r ↦ local_read r A n.val
  let W := (T ∪ U * (V⁻¹ * T)) ∪ ⋃ n ∈ S, D n
  have hW : W.Finite := (hT.union (hU.mul (hV.inv.mul hT))).union (hS.biUnion fun n _ ↦ hD n)
  let e : Labels r A := fun i x ↦ if x ∈ W then c i x else 1
  have he (i : Fin 2) (x : Base r) : π (e i x) = a i x := by
    by_cases hx : x ∈ W
    · simp [e, hx, hπ]
    · simp [e, hx, ht i x (fun h ↦ hx (.inl (.inl h)))]
  refine ⟨e, ⟨W, hW, fun i x hx ↦ by simp [e, hx]⟩, ?_, ?_⟩
  · apply RegularWreathProduct.ext
    · funext x
      rw [loop_pow]
      by_cases near : x ∈ V⁻¹ * T
      · have key : (walk e r).left x = (walk c r).left x :=
          ru (MonoidHom.id _) e c x x fun i s hs ↦ by
            have h : s * x ∈ W := .inl (.inr (Set.mul_mem_mul hs near))
            simp [e, h]
        rw [key, ← loop_pow, hc]
      · apply hp
        rw [project_walk π a e he]
        have key : (walk a r).left x = (walk (r := r) (fun _ _ ↦ (1 : B)) r).left x :=
          rv (MonoidHom.id _) a _ x x fun i s hs ↦ ht i _ fun h ↦
            near (by simpa using Set.mul_mem_mul (Set.inv_mem_inv.mpr hs) h)
        rw [key, walk, travel_trivial]
    · rw [walk_right, map_pow, show q r r = 1 from PresentedGroup.one_of_mem (Set.mem_singleton _),
        one_pow, one_right]
  · intro n hn
    exact rd n (MonoidHom.id _) e c 1 1 fun i s hs ↦ by
      have h : s ∈ W := .inr (Set.mem_biUnion hn hs)
      simp [e, h]

theorem approximate (b : Basis r) (hA : Tower t A) (f : N r →* A) (hf : Kills t f)
    (S : Set (N r)) (hS : S.Finite) :
    ∃ a : Labels r A, Bounded a ∧ walk a (r ^ t) = 1 ∧ Set.EqOn (readLoop a) f S := by
  induction hA generalizing S with
  | @base A _ _ =>
    refine ⟨fun _ _ ↦ 1, ⟨∅, Set.finite_empty, by simp⟩, ?_, fun _ _ ↦ Subsingleton.elim _ _⟩
    apply RegularWreathProduct.ext
    · exact Subsingleton.elim _ _
    · rw [walk_right, map_pow, show q r r = 1 from PresentedGroup.one_of_mem (Set.mem_singleton _),
        one_pow, one_right]
  | step π j hj hp _ ih =>
    obtain ⟨T, hT, lift⟩ := lift_approximation b π j hj f hf hS
    have hf' : Kills t (π.comp f) := fun n hn ↦ by
      rw [MonoidHom.comp_apply, ← map_pow, hf n hn, map_one]
    obtain ⟨a, ha, hrel, hag⟩ := ih _ hf' T hT
    obtain ⟨u, hu, he, hag'⟩ := lift _ (read_kills hrel) hag
    obtain ⟨c, hc, hrc, hπ⟩ := lift_labels π j hj a u hu he
    obtain ⟨e, he', hre, h⟩ := truncate π hp a ha c hrc hπ hS
    rw [hc] at h
    exact ⟨e, he', hre, h.trans hag'⟩

theorem periodize [Finite A] [Group.ResiduallyFinite (Base r)] (a : Labels r A)
    (ha : Bounded a) (hrel : walk a (r ^ t) = 1) (w : N r) (hw : readLoop a w ≠ 1) :
    ∃ (D : Type) (_ : Group D) (_ : Finite D) (φ : F →* D), φ (r ^ t) = 1 ∧ φ w.val ≠ 1 := by
  classical
  obtain ⟨T, hT, ht⟩ := ha
  obtain ⟨U, hU, ru⟩ := local_read r A (r ^ t)
  obtain ⟨V, hV, rv⟩ := local_read r A w.val
  let S := (T ∪ V) ∪ U * (U⁻¹ * T)
  have hS : S.Finite := (hT.union hV).union (hU.mul (hU.inv.mul hT))
  obtain ⟨Q, _, _, π, hπ⟩ := injective_on_finite hS
  let c (i : Fin 2) (y : Q) := if h : ∃ x ∈ T, π x = y then a i h.choose else 1
  have agree (i : Fin 2) (x : Base r) (hx : x ∈ S) : a i x = c i (π x) := by
    dsimp only [c]
    split
    · rename_i h
      exact congrArg (a i) (hπ hx (.inl (.inl h.choose_spec.1)) h.choose_spec.2.symm)
    · rename_i h
      exact ht i x fun h' ↦ h ⟨x, h', rfl⟩
  let φ := travel (π.comp (q r)) c
  refine ⟨_, inferInstance, inferInstance, φ, ?_, ?_⟩
  · apply RegularWreathProduct.ext
    · funext y
      by_cases near : ∃ s ∈ U, ∃ z ∈ T, π s * y = π z
      · obtain ⟨s, hs, z, hz, hy⟩ := near
        have he : π (s⁻¹ * z) = y := by rw [map_mul, map_inv, ← hy, inv_mul_cancel_left]
        have key := ru π a c (s⁻¹ * z) y fun i u hu ↦ by
          rw [← he, ← map_mul]
          exact agree i _ (.inr (Set.mul_mem_mul hu (Set.mul_mem_mul (Set.inv_mem_inv.mpr hs) hz)))
        rw [hrel] at key
        exact key.symm
      · have key := ru π (fun _ _ ↦ 1) c 1 y fun i s hs ↦ by
          have hn : ¬ ∃ z ∈ T, π z = π s * y := by
            rintro ⟨z, hz, he⟩
            exact near ⟨s, hs, z, hz, he.symm⟩
          simp [c, hn]
        rw [walk, travel_trivial] at key
        exact key.symm
    · have eq : q r r = 1 := PresentedGroup.one_of_mem (Set.mem_singleton _)
      unfold φ
      rw [travel_right, MonoidHom.comp_apply, map_pow, eq, one_pow, map_one, one_right]
  · intro he
    have key := rv π a c 1 1 fun i s hs ↦ by
      rw [mul_one, mul_one]
      exact agree i s (.inl (.inr hs))
    change (walk a w.val).left 1 = (φ w.val).left 1 at key
    rw [he] at key
    exact hw key

section Detection

variable {I Q : Type} [Group Q]

theorem base_power (u : A ≀ᵣ Q) (hu : u.right = 1) (ht : ∀ x, u.left x ^ t = 1) :
    u ^ t = 1 := by
  let incl : (Q → A) →* A ≀ᵣ Q := {
    toFun z := ⟨z, 1⟩
    map_one' := rfl
    map_mul' _ _ := by ext <;> simp }
  have e : incl u.left = u := RegularWreathProduct.ext rfl hu.symm
  have h : u.left ^ t = 1 := funext fun x ↦ by rw [Pi.pow_apply]; exact ht x
  calc
    u ^ t = incl u.left ^ t := congrArg (· ^ t) e.symm
    _ = 1 := by rw [← map_pow, h, map_one]

theorem tower_exp (h : ∀ x : Q, x ^ t = 1) : Tower t Q :=
  .step (1 : Q →* Unit) 1 (fun _ ↦ Subsingleton.elim _ _) (fun x _ ↦ h x) .base

theorem tower_wreath (h : Tower t A) (hq : Tower t Q) : Tower t (A ≀ᵣ Q) := by
  induction h with
  | @base A _ _ =>
    exact .step rightHom inl (fun _ ↦ rfl) (fun x hx ↦
      base_power x hx (fun _ ↦ Subsingleton.elim _ _)) hq
  | step π j hj hp _ ih =>
    refine .step (mapLamps π) (mapLamps j) ?_ ?_ ih
    · intro x
      ext <;> simp [mapLamps, hj]
    · intro x hx
      refine base_power x (congrArg right hx) fun y ↦ hp _ ?_
      exact congrArg (fun z ↦ RegularWreathProduct.left z y) hx

theorem positive_word (ht : 1 < t) (w : FreeGroup I) :
    ∃ l : List I, ∀ {G : Type} [Group G] (φ : FreeGroup I →* G),
      (∀ i, φ (FreeGroup.of i) ^ t = 1) → φ w = (l.map fun i ↦ φ (FreeGroup.of i)).prod := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨[], by intros; simp⟩
  | of i => exact ⟨[i], by intros; simp⟩
  | inv_of i _ =>
    refine ⟨List.replicate (t - 1) i, ?_⟩
    intro G _ φ h
    rw [map_inv, List.map_replicate, List.prod_replicate]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel (by omega), h]
  | mul x y ihx ihy =>
    obtain ⟨l, hl⟩ := ihx
    obtain ⟨m, hm⟩ := ihy
    exact ⟨l ++ m, by intros G _ φ h; simp [hl φ h, hm φ h]⟩

variable [DecidableEq I]

def eraseShift (i : I) (z : Q) : List I → Q → List (I × Q)
  | [], _ => []
  | j :: l, x => if j = i then eraseShift i z l (z⁻¹ * x)
    else (j, x) :: eraseShift i z l x

theorem eraseShift_length (i : I) (z : Q) (l : List I) (x : Q) :
    (eraseShift i z l x).length ≤ l.length := by
  induction l generalizing x with
  | nil => simp [eraseShift]
  | cons j l ih =>
    by_cases h : j = i
    · simpa [eraseShift, h] using (ih (z⁻¹ * x)).trans (Nat.le_succ _)
    · simpa [eraseShift, h] using ih x

def shifted (i : I) (z : Q) (d : I × Q → A) (j : I) : A ≀ᵣ Q :=
  if j = i then inl z else ⟨fun x ↦ d (j, x), 1⟩

theorem shifted_read (i : I) (z : Q) (d : I × Q → A) (l : List I) (x : Q) :
    (l.map (shifted i z d)).prod.left x = ((eraseShift i z l x).map d).prod := by
  induction l generalizing x with
  | nil => simp [eraseShift]
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, mul_left, Pi.mul_apply, ih]
    by_cases h : j = i <;> simp [shifted, eraseShift, h]

def offset (i : I) (z : Q) (j : I) : Q := if j = i then z else 1

theorem shifted_factor (f : I → A) (i : I) (z : Q) (ρ : Q →* A) (hz : ρ z = f i)
    (l : List I) (x : Q) :
    (ρ x)⁻¹ * (l.map f).prod * ρ ((l.map (offset i z)).prod⁻¹ * x) =
      ((eraseShift i z l x).map (fun p ↦ (ρ p.2)⁻¹ * f p.1 * ρ p.2)).prod := by
  induction l generalizing x with
  | nil => simp [eraseShift]
  | cons j l ih =>
    by_cases h : j = i
    · subst j
      simp only [List.map_cons, List.prod_cons, eraseShift, ↓reduceIte, ← ih]
      simp [offset, hz, mul_assoc]
    · simp only [List.map_cons, List.prod_cons, eraseShift, h, ↓reduceIte, ← ih]
      simp [offset, h, mul_assoc]

theorem detect_word (ht : 1 < t) (n : ℕ) :
    ∀ {J : Type} (l : List J), l.length ≤ n → ∀ (f : J → A), (∀ j, f j ^ t = 1) →
      (l.map f).prod ≠ 1 → ∃ (D : Type) (_ : Group D) (_ : Finite D) (_ : Tower t D) (d : J → D),
        (∀ j, d j ^ t = 1) ∧ (l.map d).prod ≠ 1 := by
  classical
  induction n with
  | zero => intro J l hl f _ hn; simp_all
  | succ n ih =>
    intro J l hl f h hn
    cases l with
    | nil => simp at hn
    | cons i l =>
      let C := Subgroup.zpowers (f i)
      let z : C := ⟨f i, Subgroup.mem_zpowers _⟩
      have fin : IsOfFinOrder (f i) := isOfFinOrder_iff_pow_eq_one.mpr ⟨t, by omega, h i⟩
      have : Finite C := fin.finite_zpowers
      have hC (x : C) : x ^ t = 1 := by
        apply Subtype.ext
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.property
        rw [Subgroup.coe_pow, ← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
          zpow_natCast, h i, one_zpow, Subgroup.coe_one]
      by_cases hq : ((i :: l).map (offset i z)).prod = 1
      · let d (p : J × C) := p.2.val⁻¹ * f p.1 * p.2.val
        have hd (p : J × C) : d p ^ t = 1 := by
          have hc : IsConj (f p.1) (d p) := isConj_iff.mpr ⟨p.2.val⁻¹, by simp [d]⟩
          obtain ⟨x, e⟩ := isConj_iff.mp (IsConj.pow t hc)
          rw [← e, h, mul_one, mul_inv_cancel]
        have hne : ((eraseShift i z (i :: l) 1).map d).prod ≠ 1 := by
          have he := shifted_factor f i z C.subtype rfl (i :: l) 1
          simp only [hq, map_one, inv_one, one_mul, mul_one] at he
          exact he.symm.trans_ne hn
        have hlen : (eraseShift i z (i :: l) 1).length ≤ n := by
          simp only [eraseShift, ↓reduceIte]
          exact (eraseShift_length _ _ _ _).trans (Nat.le_of_succ_le_succ hl)
        obtain ⟨D, _, _, hD, u, hu, hne'⟩ := ih _ hlen d hd hne
        refine ⟨D ≀ᵣ C, inferInstance, inferInstance, tower_wreath hD (tower_exp hC),
          shifted i z u, ?_, ?_⟩
        · intro j
          by_cases hj : j = i
          · rw [shifted, ite_eq_left hj, ← map_pow, hC, map_one]
          · exact base_power _ (by simp [shifted, hj]) (fun x ↦ by simp [shifted, hj, hu])
        · intro h'
          apply hne'
          rw [← shifted_read, h']
          rfl
      · exact ⟨C, inferInstance, inferInstance, tower_exp hC, offset i z, fun _ ↦ hC _, hq⟩

end Detection

theorem separate (b : Basis r) (ht : 1 < t) (w : N r) (hw : q (r ^ t) w.val ≠ 1) :
    ∃ (D : Type) (_ : Group D) (_ : Finite D) (_ : Tower t D) (f : N r →* D),
      Kills t f ∧ f w ≠ 1 := by
  let φ := ((q (r ^ t)).comp (N r).subtype).comp b.e.toMonoidHom
  have hφ (i : b.I) : φ (FreeGroup.of i) ^ t = 1 := by
    obtain ⟨x, h⟩ := isConj_iff.mp (IsConj.pow t (b.conj i))
    change q (r ^ t) (b.e (FreeGroup.of i)).val ^ t = 1
    rw [← map_pow, ← h, map_mul, map_mul, map_inv,
      show q (r ^ t) (r ^ t) = 1 from PresentedGroup.one_of_mem (Set.mem_singleton _),
      mul_one, mul_inv_cancel]
  obtain ⟨l, hl⟩ := positive_word ht (b.e.symm w)
  have hn : φ (b.e.symm w) ≠ 1 := by simpa [φ] using hw
  rw [hl φ hφ] at hn
  obtain ⟨D, _, _, hD, d, hd, hne⟩ := detect_word ht _ l le_rfl _ hφ hn
  refine ⟨D, inferInstance, inferInstance, hD, (FreeGroup.lift d).comp b.e.symm.toMonoidHom,
    (kill_basis_iff b).mpr (fun i ↦ by simp [basisLetter, hd]), ?_⟩
  change FreeGroup.lift d (b.e.symm w) ≠ 1
  rw [hl _ (fun i ↦ by simp [hd])]
  simpa using hne

theorem finiteQuotient [Group.ResiduallyFinite (Base r)] (b : Basis r) (ht : 1 < t)
    (w : F) (hw : q (r ^ t) w ≠ 1) :
    ∃ (D : Type) (_ : Group D) (_ : Finite D) (φ : F →* D), φ (r ^ t) = 1 ∧ φ w ≠ 1 := by
  by_cases h : q r w = 1
  · let u : N r := ⟨w, h⟩
    obtain ⟨D, _, _, hD, f, hf, hu⟩ := separate b ht u hw
    obtain ⟨a, ha, hrel, hs⟩ := approximate b hD f hf {u} (Set.finite_singleton _)
    exact periodize a ha hrel u ((hs (Set.mem_singleton u)).trans_ne hu)
  · obtain ⟨H, hH⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (q r w) h
    refine ⟨Base r ⧸ H.toSubgroup, inferInstance, inferInstance,
      (QuotientGroup.mk' H.toSubgroup).comp (q r), ?_, ?_⟩
    · have eq : q r r = 1 := PresentedGroup.one_of_mem (Set.mem_singleton _)
      simp [eq]
    · exact fun h' ↦ hH ((QuotientGroup.eq_one_iff _).mp h')

theorem residuallyFinite_of_basis [Group.ResiduallyFinite (Base r)] (b : Basis r) (ht : 1 < t) :
    Group.ResiduallyFinite (Base (r ^ t)) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro x hx
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
  obtain ⟨D, _, _, φ, hφ, hw⟩ := finiteQuotient b ht w hx
  refine ⟨D, inferInstance, inferInstance, QuotientGroup.lift _ φ ?_, hw⟩
  exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hφ)

end FiniteCovers

open FiniteCovers

/-- **Residual finiteness after taking a power of a relator.** Let `r` be a cyclically reduced
word on two generators, not a proper power. If the group with defining relation `r = 1` is
residually finite, then for every natural number `t > 1` the group on the same generators with
sole relation `rᵗ = 1` is also residually finite.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, Archive of Solved Problems, Problem 8.68 (C. Y. Tang); resolution: D. T. Wise,
The structure of groups with a quasiconvex hierarchy, Annals of Mathematics Studies 209, Princeton
University Press, 2021, book, applications to one-relator groups with torsion (Ch. 18 of the 2011
preprint, cited in Minasyan and Zalesskii, arXiv:1211.0488, §1-2). -/
public theorem oneRelatorPowerResiduallyFinite_holds : oneRelatorPowerResiduallyFinite := by
  intro r hr hp hG t ht
  obtain ⟨b⟩ := cohenLyndon hr hp
  exact residuallyFinite_of_basis b ht

end MathlibExt.GroupTheory.OneRelatorPowerResiduallyFiniteKourovka8Problem68Wanted
