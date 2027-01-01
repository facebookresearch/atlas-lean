/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.OneRelatorCoherence.FreeByFinite

/-!
# Group coherence from the algebra criterion over a field of characteristic zero
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal.GroupCoherence

open MathlibExt.GroupTheory.Internal.Freiheitssatz
open MathlibExt.GroupTheory.Internal.Freiheitssatz.Magnus
open FreeGroup Approx RelationModule

section Root

-- Embed a group in an overgroup with a b-th root of the specified element when b ≠ 0.
theorem exists_root_ext {G : Type*} [Group G] (x : G) (b : ℤ) (hb : b ≠ 0) :
    ∃ (j : G →* Equiv.Perm (G × Fin b.natAbs)) (z : Equiv.Perm (G × Fin b.natAbs)),
      Function.Injective j ∧ z ^ b = j x := by
  set n := b.natAbs with hn
  have hn0 : 0 < n := Int.natAbs_pos.mpr hb
  let j : G →* Equiv.Perm (G × Fin n) :=
    { toFun := fun g => ⟨fun p => (g * p.1, p.2), fun p => (g⁻¹ * p.1, p.2), fun p => by simp,
        fun p => by simp⟩
      map_one' := by ext p <;> simp
      map_mul' := fun g h => by
        apply Equiv.ext
        intro p
        change (g * h * p.1, p.2) = (g * (h * p.1), p.2)
        rw [mul_assoc] }
  have hj : ∀ g p, j g p = (g * p.1, p.2) := fun _ _ => rfl
  let z : Equiv.Perm (G × Fin n) :=
    { toFun := fun p => if h : p.2.1 + 1 < n then (p.1, ⟨p.2.1 + 1, h⟩) else (x * p.1, ⟨0, hn0⟩)
      invFun := fun p => if p.2.1 = 0 then (x⁻¹ * p.1, ⟨n - 1, by omega⟩)
        else (p.1, ⟨p.2.1 - 1, by omega⟩)
      left_inv := by
        rintro ⟨g, i, hi⟩
        by_cases h : i + 1 < n
        · simp [h]
        · simp only [h, dite_false, ite_true, inv_mul_cancel_left]
          congr 2
          omega
      right_inv := by
        rintro ⟨g, i, hi⟩
        by_cases h : i = 0
        · subst h
          have h' : ¬ (n - 1 + 1 < n) := by omega
          simp [h']
        · have h' : i - 1 + 1 < n := by omega
          simp only [h, ite_false, h', dite_true]
          congr 2
          omega }
  have hz : ∀ g i (h : i + 1 < n), z (g, ⟨i, by omega⟩) = (g, ⟨i + 1, h⟩) := by
    intro g i h
    change (if h : i + 1 < n then _ else _) = _
    simp [h]
  have hzlast : ∀ g, z (g, ⟨n - 1, by omega⟩) = (x * g, ⟨0, hn0⟩) := by
    intro g
    have h' : ¬ (n - 1 + 1 < n) := by omega
    change (if h : n - 1 + 1 < n then _ else _) = _
    simp [h']
  have hpow : ∀ g i (h : i < n), (z ^ i) (g, ⟨0, hn0⟩) = (g, ⟨i, h⟩) := by
    intro g i
    induction i with
    | zero => intro h; rfl
    | succ i ih =>
      intro h
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hz g i h]
  have hzn0 : ∀ g, (z ^ n) (g, ⟨0, hn0⟩) = (x * g, ⟨0, hn0⟩) := by
    intro g
    have h : z ^ n = z * z ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    rw [h, Equiv.Perm.mul_apply, hpow g (n - 1) (by omega), hzlast]
  have hzn : z ^ n = j x := by
    apply Equiv.ext
    rintro ⟨g, i, hi⟩
    rw [hj, ← hpow g i hi, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add,
      Equiv.Perm.mul_apply, hzn0, hpow _ i hi, hpow _ i hi]
  have hjinj : Function.Injective j := by
    intro g h hgh
    have := congrArg (fun F : Equiv.Perm (G × Fin n) => (F (1, ⟨0, hn0⟩)).1) hgh
    simpa [hj] using this
  rcases Int.natAbs_eq b with h | h
  · refine ⟨j, z, hjinj, ?_⟩
    rw [h, ← hn, zpow_natCast]
    exact hzn
  · refine ⟨j, z⁻¹, hjinj, ?_⟩
    rw [h, ← hn, zpow_neg, zpow_natCast, inv_pow, inv_inv]
    exact hzn

end Root

section Embed

variable {X : Type*} [DecidableEq X] (x y : X) (α β : ℤ)

-- The map on presentations induced by the change of letters is injective when β ≠ 0.
theorem caseBRho_injective (hβ : β ≠ 0) (r : FreeGroup X) :
    Function.Injective (caseBRho x y α β r) := by
  obtain ⟨j, z, hj, hz⟩ := exists_root_ext
    (PresentedGroup.of x : PresentedGroup ({r} : Set (FreeGroup X))) β hβ
  let f : Option X → Equiv.Perm (PresentedGroup ({r} : Set (FreeGroup X)) × Fin β.natAbs) :=
    fun o => o.elim z fun w => if w = y then j (PresentedGroup.of y) * z ^ α
      else j (PresentedGroup.of w)
  have hf : (FreeGroup.lift f).comp (psi x y α β) = j.comp (PresentedGroup.mk _) := by
    apply FreeGroup.ext_hom
    intro w
    simp only [MonoidHom.comp_apply, psi, FreeGroup.lift_apply_of, psiGen]
    change _ = j (PresentedGroup.of w)
    by_cases hwx : w = x
    · subst hwx
      simp only [ite_true, map_zpow, FreeGroup.lift_apply_of]
      exact hz
    · by_cases hwy : w = y
      · subst hwy
        simp only [hwx, ite_false, ite_true, _root_.map_mul, map_zpow, FreeGroup.lift_apply_of, f,
          Option.elim_some, Option.elim_none]
        rw [mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, mul_one]
      · simp only [hwx, hwy, ite_false, FreeGroup.lift_apply_of, f, Option.elim_some]
  let τ : PresentedGroup ({psi x y α β r} : Set (FreeGroup (Option X))) →*
      Equiv.Perm (PresentedGroup ({r} : Set (FreeGroup X)) × Fin β.natAbs) :=
    PresentedGroup.toGroup (f := f) (by
      intro s hs
      rw [Set.mem_singleton_iff.mp hs, ← MonoidHom.comp_apply, hf, MonoidHom.comp_apply,
        PresentedGroup.one_of_mem (Set.mem_singleton _), _root_.map_one])
  have hτ : τ.comp (caseBRho x y α β r) = j := by
    apply PresentedGroup.ext
    intro w
    rw [MonoidHom.comp_apply, caseBRho, PresentedGroup.toGroup.of]
    have h := congrArg (fun F => F (FreeGroup.of w)) hf
    simp only [MonoidHom.comp_apply, psi, FreeGroup.lift_apply_of] at h
    exact h
  have h : Function.Injective (τ ∘ caseBRho x y α β r) := by
    rw [← MonoidHom.coe_comp, hτ]
    exact hj
  exact h.of_comp

end Embed

section OneLetter

variable {X : Type} [DecidableEq X]

-- A word involving only y is an integral power of y.
theorem exists_zpow_of_only (r : FreeGroup X) (y : X) (h : ∀ p ∈ r.toWord, p.1 = y) :
    ∃ k : ℤ, r = FreeGroup.of y ^ k := by
  have key : ∀ L : List (X × Bool), (∀ p ∈ L, p.1 = y) →
      ∃ k : ℤ, FreeGroup.mk L = FreeGroup.of y ^ k := by
    intro L
    induction L with
    | nil => intro _; exact ⟨0, rfl⟩
    | cons p L ih =>
      intro hL
      obtain ⟨k, hk⟩ := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
      obtain ⟨w, b⟩ := p
      have hw : w = y := hL _ List.mem_cons_self
      subst hw
      rw [← List.singleton_append, ← FreeGroup.mul_mk, hk]
      cases b
      · refine ⟨-1 + k, ?_⟩
        rw [_root_.zpow_add, zpow_neg_one]
        congr 1
      · refine ⟨1 + k, ?_⟩
        rw [_root_.zpow_add, zpow_one]
        rfl
  obtain ⟨k, hk⟩ := key r.toWord h
  exact ⟨k, by rw [← hk, FreeGroup.mk_toWord]⟩

private theorem coh_freeGroup (Y : Type*) : Coh (FreeGroup Y) := by
  intro Q hQ
  have : Group.FG Q := (Group.fg_iff_subgroup_fg Q).mpr hQ
  exact isFinitelyPresented_of_free

omit [DecidableEq X] in
private theorem coh_of_zpow (y : X) (k : ℤ) (hk : k ≠ 0) :
    Coh (PresentedGroup ({FreeGroup.of y ^ k} : Set (FreeGroup X))) := by
  classical
  set G := PresentedGroup ({FreeGroup.of y ^ k} : Set (FreeGroup X))
  let m := k.natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr hk
  let C := OneRel ((FreeGroup.of (0 : Fin 1)) ^ m)
  have hC : Finite C := finite_cyclicOneRel m hm
  let c₀ : C := PresentedGroup.of 0
  have hc₀ : c₀ ^ k = 1 := by
    have h1 : c₀ ^ m = 1 := by
      rw [show c₀ = PresentedGroup.mk _ (FreeGroup.of 0) from rfl, ← _root_.map_pow]
      exact PresentedGroup.one_of_mem (Set.mem_singleton _)
    exact pow_natAbs_eq_one.mp h1
  let y₀ : G := PresentedGroup.of y
  have hy₀k : y₀ ^ k = 1 := by
    rw [show y₀ = PresentedGroup.mk _ (FreeGroup.of y) from rfl, ← map_zpow]
    exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  have hy₀ : y₀ ^ m = 1 := pow_natAbs_eq_one.mpr hy₀k
  let s : C →* G := PresentedGroup.toGroup (f := fun _ => y₀) (by
    intro w hw
    rw [Set.mem_singleton_iff.mp hw, _root_.map_pow, FreeGroup.lift_apply_of]
    exact hy₀)
  have hs : s c₀ = y₀ := PresentedGroup.toGroup.of _
  let Y := {w : X // w ≠ y}
  let E := Letter Y C
  let f : G →* SD C E := PresentedGroup.toGroup
    (f := fun w => if h : w = y then SemidirectProduct.inr c₀
      else SemidirectProduct.inl (FreeGroup.of ⟨⟨w, h⟩, 1⟩)) (by
    intro w hw
    rw [Set.mem_singleton_iff.mp hw, map_zpow, FreeGroup.lift_apply_of]
    simp only [dite_true]
    rw [← map_zpow, hc₀, _root_.map_one])
  let fn : FreeGroup E →* G := FreeGroup.lift fun e =>
    s e.2 * PresentedGroup.of e.1.1 * (s e.2)⁻¹
  let g : SD C E →* G := SemidirectProduct.lift fn s (by
    intro c
    apply FreeGroup.ext_hom
    rintro ⟨w, d⟩
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, actAut_apply, actHom_of, fn,
      FreeGroup.lift_apply_of, MulAut.conj_apply]
    change s (c * d) * PresentedGroup.of w.1 * (s (c * d))⁻¹ =
      s c * (s d * PresentedGroup.of w.1 * (s d)⁻¹) * (s c)⁻¹
    rw [_root_.map_mul]
    group)
  have hgf : g.comp f = MonoidHom.id G := by
    apply PresentedGroup.ext
    intro w
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, PresentedGroup.toGroup.of]
    by_cases hw : w = y
    · subst hw
      simp only [dite_true, g, SemidirectProduct.lift_inr]
      exact hs
    · simp only [hw, dite_false, g, SemidirectProduct.lift_inl, fn, FreeGroup.lift_apply_of]
      rw [_root_.map_one, one_mul, inv_one, mul_one]
  have hf : Function.Injective f := by
    have h : Function.Injective (g ∘ f) := by
      rw [← MonoidHom.coe_comp, hgf]
      exact Function.injective_id
    exact h.of_comp
  let ρ : G →* C := SemidirectProduct.rightHom.comp f
  -- the kernel is free
  let l : ρ.ker →* FreeGroup E :=
    { toFun := fun a => (f a).left
      map_one' := by simp
      map_mul' := fun a b => by
        have ha : (f a).right = 1 := a.2
        change (f (a * b)).left = _
        rw [_root_.map_mul, SemidirectProduct.mul_left, ha, _root_.map_one]
        rfl }
  have hl : Function.Injective l := by
    intro a b hab
    have ha : (f a).right = 1 := a.2
    have hb : (f b).right = 1 := b.2
    exact Subtype.ext (hf (SemidirectProduct.ext hab (ha.trans hb.symm)))
  have : IsFreeGroup l.range := inferInstance
  have : IsFreeGroup ρ.ker := IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hl).symm
  exact coh_of_free_ker ρ

end OneLetter

section Main

universe u

variable (K : Type u) [Field K] [CharZero K]

private theorem coh_of_isCyclicallyReduced
    (hK : ∀ (Y : Type) [DecidableEq Y] [Finite Y] (s : FreeGroup Y),
      KerFG (MonoidAlgebra K (PresentedGroup ({s} : Set (FreeGroup Y))))) (n : ℕ) :
    ∀ (X : Type) [DecidableEq X] [Finite X] (r : FreeGroup X), IsCyclicallyReduced r.toWord →
      r.toWord.length = n → Coh (PresentedGroup ({r} : Set (FreeGroup X))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X _ _ r hr hn
    rcases hw : r.toWord with _ | ⟨p₀, w⟩
    · -- the trivial relator
      have hr1 : r = 1 := FreeGroup.toWord_eq_nil_iff.mp hw
      subst hr1
      exact (coh_freeGroup X).of_injective trivialEquiv.symm.toMonoidHom trivialEquiv.symm.injective
    · have hp₀ : p₀ ∈ r.toWord := by rw [hw]; exact List.mem_cons_self
      set y := p₀.1 with hy
      have hyocc : Occurs r y := ⟨p₀.2, hp₀⟩
      by_cases honly : ∀ p ∈ r.toWord, p.1 = y
      · -- one letter
        obtain ⟨k, rfl⟩ := exists_zpow_of_only r y honly
        have hk : k ≠ 0 := by
          rintro rfl
          rw [zpow_zero, FreeGroup.toWord_one] at hw
          exact absurd hw (by simp)
        exact coh_of_zpow y k hk
      · push Not at honly
        obtain ⟨p, hp, hpy⟩ := honly
        by_cases hzero : ∃ t, Occurs r t ∧ (toSplit t r).right = 1
        · -- a letter with exponent sum zero
          obtain ⟨t, ⟨c, hc⟩, hσ⟩ := hzero
          have hx : ∃ q ∈ r.toWord, q.1 ≠ t := by
            by_cases ht : t = y
            · exact ⟨p, hp, by rw [ht]; exact hpy⟩
            · exact ⟨p₀, hp₀, fun h => ht (h.symm.trans hy.symm)⟩
          refine coh_step K hK r hr t hσ hx fun W _ _ s hs hlen => ?_
          exact ih s.toWord.length (by
            rw [hlen, ← hn]
            exact countP_ne_lt t _ ⟨c, hc⟩) W s hs rfl
        · -- no letter with exponent sum zero
          push Not at hzero
          have hxocc : Occurs r p.1 := ⟨p.2, hp⟩
          set x := p.1 with hx
          set α := Multiplicative.toAdd (expSumHom x r) with hαdef
          set β := Multiplicative.toAdd (expSumHom y r) with hβdef
          have hβ : β ≠ 0 := by
            intro h
            apply hzero y hyocc
            rw [toSplit_right_eq]
            have : expSumHom y r = Multiplicative.ofAdd β := rfl
            rw [this, h]
            rfl
          obtain ⟨v, c, hvcr, hvc, hvsub⟩ := exists_cyclicallyReduced_conj (psi x y α β r)
          have hσv : (toSplit none v).right = 1 := by
            rw [toSplit_right_eq, ← expSumHom_conj none c v, ← hvc,
              expSumHom_none_psi x y α β hpy]
            have h1 : expSumHom x r = Multiplicative.ofAdd α := rfl
            have h2 : expSumHom y r = Multiplicative.ofAdd β := rfl
            rw [h1, h2, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
            simp only [smul_eq_mul]
            rw [show β * α + -α * β = 0 by ring]
            rfl
          have hyv : Occurs v (some y) := by
            apply occurs_of_expSumHom_ne
            rw [← expSumHom_conj (some y) c v, ← hvc, expSumHom_some_psi x y α β hpy]
            intro h
            apply hzero y hyocc
            rw [toSplit_right_eq, h]
          have hlt := shorter_rewriting x y α β r v hxocc hvsub n hn
          rw [length_rewriteAux_eq_countP] at hlt
          have hcohv : Coh (PresentedGroup ({v} : Set (FreeGroup (Option X)))) := by
            obtain ⟨d, hd⟩ := hyv
            refine coh_step K hK v hvcr none hσv ⟨_, hd, Option.some_ne_none y⟩
              fun W _ _ s hs hlen => ?_
            exact ih s.toWord.length (by rw [hlen]; exact hlt) W s hs rfl
          have hcoh : Coh (PresentedGroup ({psi x y α β r} : Set (FreeGroup (Option X)))) := by
            rw [hvc]
            exact hcohv.of_injective (conjEquiv v c).symm.toMonoidHom (conjEquiv v c).symm.injective
          exact hcoh.of_injective _ (caseBRho_injective x y α β hβ r)

-- Group coherence from the relation criterion for all one-relator group algebras over a fixed
-- characteristic-zero field.
theorem coh_oneRel
    (hK : ∀ (n : ℕ) (rel : FreeGroup (Fin n)), KerFG (MonoidAlgebra K (OneRel rel)))
    {n : ℕ} (rel : FreeGroup (Fin n)) : Coh (OneRel rel) := by
  classical
  have hK' : ∀ (Y : Type) [DecidableEq Y] [Finite Y] (s : FreeGroup Y),
      KerFG (MonoidAlgebra K (PresentedGroup ({s} : Set (FreeGroup Y)))) := by
    intro Y _ _ s
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin Y
    have e' := PresentedGroup.equivPresentedGroup ({s} : Set (FreeGroup Y)) e
    rw [Set.image_singleton] at e'
    exact kerFG_of_ringEquiv (MonoidAlgebra.domCongr K K e'.symm).toRingEquiv (hK m _)
  obtain ⟨v, c, hvcr, hvc, -⟩ := exists_cyclicallyReduced_conj rel
  have hcohv := coh_of_isCyclicallyReduced K hK' _ (Fin n) v hvcr rfl
  change Coh (PresentedGroup ({rel} : Set (FreeGroup (Fin n))))
  rw [hvc]
  exact hcohv.of_injective (conjEquiv v c).symm.toMonoidHom (conjEquiv v c).symm.injective

end Main

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal.GroupCoherence
