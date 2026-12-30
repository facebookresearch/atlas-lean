/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Tactic.Group

/-!
# Endomorphisms of a free group that permute a basis up to conjugacy

## Main definitions

* `shF`, `piF`: the shift `X_k ↦ X_{k+1}`, and the map that kills `X₀` and shifts the other
  generators back.
* `thF`: the homomorphism that sends the basis element `g`, a word in the free generators, to the
  conjugate `g' X₀ g'⁻¹` for the shifted word `g'`. It is injective (`thF_injective`).
* `splitF`: the homomorphism to the semidirect product that inverts `thF` and `shF`
  (`splitF_thF`, `splitF_shF`).

## Main statements

* `fixed_eq_conj`: let each member of a family of endomorphisms map the free generators injectively
  to conjugates of free generators. A word fixed by the whole family is trivial or a conjugate of a
  power of a free generator, if at most one of the generators that occur is periodic under the whole
  family.
* `fixed_eq_shF`: if an endomorphism fixes `X₁, X₂, …` and conjugates `X₀` by a nontrivial word in
  them, then every word that it fixes is a word in `X₁, X₂, …`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

open FreeGroup (of)
open SemidirectProduct (inl inr)

/-! ### Fixed elements of maps permuting a basis up to conjugacy -/

section Retract

variable {I : Type*}

theorem exists_support {Q : Set I} {w : FreeGroup I} (hw : w ∈ Subgroup.closure (of '' Q)) :
    ∃ Φ : Finset I, (Φ : Set I) ⊆ Q ∧ w ∈ Subgroup.closure (of '' (Φ : Set I)) := by
  classical
  have mono : ∀ {Φ Ψ : Finset I}, Φ ⊆ Ψ → Subgroup.closure (of '' (Φ : Set I)) ≤
      Subgroup.closure (of '' (Ψ : Set I)) := fun h =>
    Subgroup.closure_mono (Set.image_mono (by exact_mod_cast h))
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨{i}, by simpa using hi, Subgroup.subset_closure ⟨i, by simp, rfl⟩⟩
  | one => exact ⟨∅, by simp, one_mem _⟩
  | inv x _ ih => obtain ⟨Φ, h, h'⟩ := ih; exact ⟨Φ, h, inv_mem h'⟩
  | mul x y _ _ hx hy =>
    obtain ⟨Φ, h1, h⟩ := hx
    obtain ⟨Ψ, h2, h'⟩ := hy
    exact ⟨Φ ∪ Ψ, by simpa using ⟨h1, h2⟩,
      mul_mem (mono Finset.subset_union_left h) (mono Finset.subset_union_right h')⟩

theorem exists_iterate (θ : I → I) (hθ : Function.Injective θ) (Φ : Finset I) :
    ∃ m, 0 < m ∧ ∀ g ∈ Φ, ((∃ n, 0 < n ∧ θ^[n] g = g) → θ^[m] g = g) ∧
      (¬ (∃ n, 0 < n ∧ θ^[n] g = g) → θ^[m] g ∉ Φ) := by
  classical
  have h1 : ∃ L, 0 < L ∧ ∀ g ∈ Φ, (∃ n, 0 < n ∧ θ^[n] g = g) → θ^[L] g = g := by
    induction Φ using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a Φ _ ih =>
      obtain ⟨L, hL, h⟩ := ih
      by_cases ha : ∃ n, 0 < n ∧ θ^[n] a = a
      · obtain ⟨n, hn, hna⟩ := ha
        refine ⟨L * n, Nat.mul_pos hL hn, fun g hg hp => ?_⟩
        rcases Finset.mem_insert.1 hg with rfl | hg
        · rw [mul_comm, Function.iterate_mul]
          exact Function.iterate_fixed hna L
        · rw [Function.iterate_mul]
          exact Function.iterate_fixed (h g hg hp) n
      · refine ⟨L, hL, fun g hg hp => ?_⟩
        rcases Finset.mem_insert.1 hg with rfl | hg
        · exact absurd hp ha
        · exact h g hg hp
  obtain ⟨L, hL, h1⟩ := h1
  have h2 : ∀ᶠ t in Filter.atTop, ∀ g ∈ Φ, ¬ (∃ n, 0 < n ∧ θ^[n] g = g) → θ^[L * t] g ∉ Φ := by
    rw [Filter.eventually_all_finset]
    intro g _
    by_cases hp : ∃ n, 0 < n ∧ θ^[n] g = g
    · exact Filter.Eventually.of_forall fun t h => absurd hp h
    · have hinj : Function.Injective fun t : ℕ => θ^[L * t] g := by
        intro a b hab
        by_contra hne
        have key : ∀ a b : ℕ, a < b → θ^[L * a] g = θ^[L * b] g → False := by
          intro a b hlt he
          refine hp ⟨L * (b - a), Nat.mul_pos hL (by omega), ?_⟩
          apply hθ.iterate (L * a)
          rw [← Function.iterate_add_apply, ← Nat.mul_add, show a + (b - a) = b by omega]
          exact he.symm
        rcases lt_or_gt_of_ne hne with h | h
        · exact key a b h hab
        · exact key b a h hab.symm
      have := hinj.tendsto_cofinite.eventually (Φ.finite_toSet.compl_mem_cofinite)
      rw [Nat.cofinite_eq_atTop] at this
      exact this.mono fun t ht _ => by simpa using ht
  obtain ⟨t, ht, ht1⟩ := (h2.and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨L * t, Nat.mul_pos hL ht1, fun g hg => ⟨fun hp => ?_, ht g hg⟩⟩
  rw [Function.iterate_mul]
  exact Function.iterate_fixed (h1 g hg hp) t

/- If `w` is fixed by a family of endomorphisms that map a basis injectively into itself up to
conjugacy, and at most one basis element that occurs in `w` is periodic for the whole family, then
`w` is trivial or conjugate to a power of that basis element. -/
theorem fixed_eq_conj {ι : Type*} (X : ι → FreeGroup I →* FreeGroup I) (θ : ι → I → I)
    (hθ : ∀ i, Function.Injective (θ i)) (hX : ∀ i g, ∃ k, X i (of g) = k * of (θ i g) * k⁻¹)
    {w : FreeGroup I} (hw : ∀ i, X i w = w) {Q : Set I} (hQ : w ∈ Subgroup.closure (of '' Q))
    (huniq : ∀ g ∈ Q, ∀ g' ∈ Q, (∀ i, ∃ n, 0 < n ∧ (θ i)^[n] g = g) →
      (∀ i, ∃ n, 0 < n ∧ (θ i)^[n] g' = g') → g = g') :
    w = 1 ∨ ∃ g k, ∃ M : ℤ, (∀ i, ∃ n, 0 < n ∧ (θ i)^[n] g = g) ∧ w = k * of g ^ M * k⁻¹ := by
  classical
  obtain ⟨Φ, hΦQ, hΦ⟩ := exists_support hQ
  let r : FreeGroup I →* FreeGroup I := FreeGroup.lift fun g => if g ∈ Φ then of g else 1
  have hr : ∀ g, r (of g) = if g ∈ Φ then of g else 1 := fun g => FreeGroup.lift_apply_of
  have hrw : ∀ x ∈ Subgroup.closure (of '' (Φ : Set I)), r x = x := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; rw [hr, ite_eq_left (by exact_mod_cast hg)]
    | one => exact map_one r
    | mul x y _ _ h1 h2 => rw [map_mul, h1, h2]
    | inv x _ h1 => rw [map_inv, h1]
  -- one step for each member of the family
  have step : ∀ i, ∃ h : FreeGroup I →* FreeGroup I, h w = w ∧ ∀ g ∈ Φ,
      (h (of g) = 1 ∨ ∃ k, h (of g) = k * of g * k⁻¹) ∧
      (¬ (∃ n, 0 < n ∧ (θ i)^[n] g = g) → h (of g) = 1) := by
    intro i
    obtain ⟨m, _, hm⟩ := exists_iterate (θ i) (hθ i) Φ
    have hpow : ∀ m, ∃ Y : FreeGroup I →* FreeGroup I, Y w = w ∧
        ∀ g, ∃ k, Y (of g) = k * of ((θ i)^[m] g) * k⁻¹ := by
      intro m
      induction m with
      | zero => exact ⟨MonoidHom.id _, rfl, fun g => ⟨1, by simp⟩⟩
      | succ m ih =>
        obtain ⟨Y, h1, h2⟩ := ih
        refine ⟨(X i).comp Y, by rw [MonoidHom.comp_apply, h1, hw], fun g => ?_⟩
        obtain ⟨k, hk⟩ := h2 g
        obtain ⟨l, hl⟩ := hX i ((θ i)^[m] g)
        refine ⟨X i k * l, ?_⟩
        rw [MonoidHom.comp_apply, hk, map_mul, map_mul, map_inv, hl, Function.iterate_succ_apply']
        group
    obtain ⟨Y, hY1, hY2⟩ := hpow m
    refine ⟨r.comp Y, by rw [MonoidHom.comp_apply, hY1, hrw _ hΦ], fun g hg => ?_⟩
    obtain ⟨k, hk⟩ := hY2 g
    have hval : (r.comp Y) (of g) = r k * (if (θ i)^[m] g ∈ Φ then of ((θ i)^[m] g) else 1) *
        (r k)⁻¹ := by rw [MonoidHom.comp_apply, hk, map_mul, map_mul, map_inv, hr]
    by_cases hp : ∃ n, 0 < n ∧ (θ i)^[n] g = g
    · refine ⟨Or.inr ⟨r k, ?_⟩, fun h => absurd hp h⟩
      rw [hval, (hm g hg).1 hp, ite_eq_left hg]
    · have h1 : (r.comp Y) (of g) = 1 := by
        rw [hval, ite_eq_right ((hm g hg).2 hp), mul_one, mul_inv_cancel]
      exact ⟨Or.inl h1, fun _ => h1⟩
  have main : ∀ Ψ ⊆ Φ, ∃ h : FreeGroup I →* FreeGroup I, h w = w ∧
      (∀ g ∈ Φ, h (of g) = 1 ∨ ∃ k, h (of g) = k * of g * k⁻¹) ∧
      ∀ g ∈ Ψ, ¬ (∀ i, ∃ n, 0 < n ∧ (θ i)^[n] g = g) → h (of g) = 1 := by
    intro Ψ
    induction Ψ using Finset.induction_on with
    | empty => exact fun _ => ⟨MonoidHom.id _, rfl, fun g _ => Or.inr ⟨1, by simp⟩, by simp⟩
    | insert a Ψ _ ih =>
      intro hsub
      obtain ⟨h, h1, h2, h3⟩ := ih ((Finset.subset_insert _ _).trans hsub)
      by_cases ha : ∀ i, ∃ n, 0 < n ∧ (θ i)^[n] a = a
      · refine ⟨h, h1, h2, fun g hg hn => ?_⟩
        rcases Finset.mem_insert.1 hg with rfl | hg
        · exact absurd ha hn
        · exact h3 g hg hn
      · obtain ⟨i, hi⟩ := not_forall.1 ha
        obtain ⟨h', h1', h2'⟩ := step i
        have hcomp : ∀ g ∈ Φ, (h'.comp h) (of g) = 1 ∨
            ∃ k, (h'.comp h) (of g) = k * of g * k⁻¹ := by
          intro g hg
          rcases h2 g hg with h4 | ⟨k, hk⟩
          · left; rw [MonoidHom.comp_apply, h4, map_one]
          · rcases (h2' g hg).1 with h5 | ⟨l, hl⟩
            · left
              rw [MonoidHom.comp_apply, hk, map_mul, map_mul, map_inv, h5, mul_one, mul_inv_cancel]
            · right
              refine ⟨h' k * l, ?_⟩
              rw [MonoidHom.comp_apply, hk, map_mul, map_mul, map_inv, hl]
              group
        refine ⟨h'.comp h, by rw [MonoidHom.comp_apply, h1, h1'], hcomp, fun g hg hn => ?_⟩
        rcases Finset.mem_insert.1 hg with rfl | hg
        · have h5 := (h2' g (hsub hg)).2 hi
          rcases h2 g (hsub hg) with h4 | ⟨k, hk⟩
          · rw [MonoidHom.comp_apply, h4, map_one]
          · rw [MonoidHom.comp_apply, hk, map_mul, map_mul, map_inv, h5, mul_one, mul_inv_cancel]
        · rw [MonoidHom.comp_apply, h3 g hg hn, map_one]
  obtain ⟨h, h1, h2, h3⟩ := main Φ subset_rfl
  by_cases hex : ∃ g ∈ Φ, h (of g) ≠ 1
  · obtain ⟨g, hg, hne⟩ := hex
    have hper : ∀ i, ∃ n, 0 < n ∧ (θ i)^[n] g = g := by
      by_contra hn; exact hne (h3 g hg hn)
    obtain ⟨k, hk⟩ := (h2 g hg).resolve_left hne
    have hall : ∀ x ∈ Subgroup.closure (of '' (Φ : Set I)), ∃ M : ℤ, h x = k * of g ^ M * k⁻¹ := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨g', hg', rfl⟩ := hx
        by_cases he : g' = g
        · subst he; exact ⟨1, by rw [hk, zpow_one]⟩
        · refine ⟨0, ?_⟩
          rw [zpow_zero, mul_one, mul_inv_cancel]
          refine h3 g' (by exact_mod_cast hg') fun hp => he (huniq _ (hΦQ hg') _ (hΦQ hg) hp hper)
      | one => exact ⟨0, by simp⟩
      | mul x y _ _ hx hy =>
        obtain ⟨M, hM⟩ := hx
        obtain ⟨N, hN⟩ := hy
        exact ⟨M + N, by rw [map_mul, hM, hN, zpow_add]; group⟩
      | inv x _ hx =>
        obtain ⟨M, hM⟩ := hx
        exact ⟨-M, by rw [map_inv, hM, zpow_neg]; group⟩
    obtain ⟨M, hM⟩ := hall w hΦ
    exact Or.inr ⟨g, k, M, hper, by rw [← hM, h1]⟩
  · left
    push Not at hex
    have hall : ∀ x ∈ Subgroup.closure (of '' (Φ : Set I)), h x = 1 := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem x hx => obtain ⟨g', hg', rfl⟩ := hx; exact hex g' (by exact_mod_cast hg')
      | one => exact map_one h
      | mul x y _ _ hx hy => rw [map_mul, hx, hy, one_mul]
      | inv x _ hx => rw [map_inv, hx, inv_one]
    rw [← h1, hall w hΦ]

end Retract

/-! ### Splitting off the first free generator -/

/- The shift `X_k ↦ X_{k+1}`. -/
def shF : FreeGroup ℕ →* FreeGroup ℕ := FreeGroup.map (· + 1)

theorem shF_of (k : ℕ) : shF (of k) = of (k + 1) := FreeGroup.map.of

/- Kill `X_0` and shift the other generators down. -/
def piF : FreeGroup ℕ →* FreeGroup ℕ := FreeGroup.lift fun k => if k = 0 then 1 else of (k - 1)

theorem piF_zero : piF (of 0) = 1 := by simp [piF]

theorem piF_succ (k : ℕ) : piF (of (k + 1)) = of k := by simp [piF]

theorem piF_shF (w : FreeGroup ℕ) : piF (shF w) = w := by
  have : piF.comp shF = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun k => by
    rw [MonoidHom.comp_apply, shF_of, piF_succ]; rfl
  exact DFunLike.congr_fun this w

/- The homomorphism that sends the basis element `g` to `X₀` conjugated by the shift of `g`. -/
def thF : FreeGroup (FreeGroup ℕ) →* FreeGroup ℕ := FreeGroup.lift fun g => shF g * of 0 * (shF g)⁻¹

theorem thF_of (g : FreeGroup ℕ) : thF (of g) = shF g * of 0 * (shF g)⁻¹ := FreeGroup.lift_apply_of

/- Left translation on the basis. -/
def transl : FreeGroup ℕ →* MulAut (FreeGroup (FreeGroup ℕ)) where
  toFun g := FreeGroup.freeGroupCongr (Equiv.mulLeft g)
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    have : ∀ y, FreeGroup.freeGroupCongr (Equiv.mulLeft (g * h)) y =
        FreeGroup.freeGroupCongr (Equiv.mulLeft g)
          (FreeGroup.freeGroupCongr (Equiv.mulLeft h) y) := by
      intro y
      induction y using FreeGroup.induction_on with
      | one => simp
      | of i => simp [mul_assoc]
      | inv_of i ih => simp [mul_assoc]
      | mul x y hx hy => simp only [map_mul, hx, hy]
    rw [this]; rfl

theorem transl_of (g h : FreeGroup ℕ) : transl g (of h) = of (g * h) := by
  change FreeGroup.freeGroupCongr (Equiv.mulLeft g) (of h) = _
  simp

/- The homomorphism that splits a word into its parts along `thF` and `shF`. -/
def splitF : FreeGroup ℕ →* FreeGroup (FreeGroup ℕ) ⋊[transl] FreeGroup ℕ :=
  FreeGroup.lift fun k => if k = 0 then inl (of 1) else inr (of (k - 1))

theorem splitF_shF (g : FreeGroup ℕ) : splitF (shF g) = inr g := by
  have : splitF.comp shF = inr := FreeGroup.ext_hom _ _ fun k => by
    rw [MonoidHom.comp_apply, shF_of]; simp [splitF]
  exact DFunLike.congr_fun this g

theorem splitF_thF (x : FreeGroup (FreeGroup ℕ)) : splitF (thF x) = inl x := by
  have : splitF.comp thF = inl := FreeGroup.ext_hom _ _ fun g => by
    rw [MonoidHom.comp_apply, thF_of, map_mul, map_mul, map_inv, splitF_shF,
      show splitF (of 0) = inl (of 1) by simp [splitF], ← map_inv, ← SemidirectProduct.inl_aut,
      transl_of, mul_one]
  exact DFunLike.congr_fun this x

theorem thF_injective : Function.Injective thF := fun x y h =>
  SemidirectProduct.inl_injective (by rw [← splitF_thF, ← splitF_thF, h])

theorem thF_transl (g : FreeGroup ℕ) (x : FreeGroup (FreeGroup ℕ)) :
    thF (transl g x) = shF g * thF x * (shF g)⁻¹ := by
  have : thF.comp (transl g).toMonoidHom = (MulAut.conj (shF g)).toMonoidHom.comp thF :=
    FreeGroup.ext_hom _ _ fun h => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, transl_of, thF_of,
        MulAut.conj_apply, map_mul]
      group
  exact DFunLike.congr_fun this x

theorem split_right (w : FreeGroup ℕ) : (splitF w).right = piF w := by
  have : SemidirectProduct.rightHom.comp splitF = piF := FreeGroup.ext_hom _ _ fun k => by
    rcases k with _ | k <;> simp [splitF, piF]
  exact DFunLike.congr_fun this w

theorem split_eq (w : FreeGroup ℕ) : w = thF (splitF w).left * shF (piF w) := by
  let Θ : FreeGroup (FreeGroup ℕ) ⋊[transl] FreeGroup ℕ →* FreeGroup ℕ :=
    SemidirectProduct.lift thF shF fun g => by
      ext x; simpa using thF_transl g (of x)
  have h : Θ.comp splitF = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun k => by
    rcases k with _ | k
    · simp [splitF, Θ, thF]
    · simp [splitF, Θ, shF]
  have h1 := DFunLike.congr_fun h w
  rw [MonoidHom.comp_apply, ← SemidirectProduct.inl_left_mul_inr_right (splitF w), map_mul,
    SemidirectProduct.lift_inl, SemidirectProduct.lift_inr, split_right] at h1
  exact h1.symm

/- The fixed elements of an endomorphism that conjugates `X₀` by a nontrivial element of the
subgroup of the other generators and fixes these generators. -/
theorem fixed_eq_shF {f : FreeGroup ℕ →* FreeGroup ℕ} {g : FreeGroup ℕ} (hg : g ≠ 1)
    (h0 : f (of 0) = shF g * of 0 * (shF g)⁻¹) (h1 : ∀ k, f (of (k + 1)) = of (k + 1))
    {w : FreeGroup ℕ} (hw : f w = w) : w = shF (piF w) := by
  have hsh : ∀ x, f (shF x) = shF x := by
    intro x
    have : f.comp shF = shF := FreeGroup.ext_hom _ _ fun k => by
      rw [MonoidHom.comp_apply, shF_of, h1]
    exact DFunLike.congr_fun this x
  set κ := (splitF w).left
  have hκ : f (thF κ) = thF κ := by
    have h2 := split_eq w
    rw [h2, map_mul, hsh] at hw
    exact mul_right_cancel hw
  let X : Unit → FreeGroup (FreeGroup ℕ) →* FreeGroup (FreeGroup ℕ) := fun _ =>
    FreeGroup.lift fun h => of (h * g)
  have hX : ∀ x, thF (X () x) = f (thF x) := by
    intro x
    have : thF.comp (X ()) = f.comp thF := FreeGroup.ext_hom _ _ fun h => by
      simp only [X, MonoidHom.comp_apply, FreeGroup.lift_apply_of, thF_of, map_mul, map_inv,
        hsh, h0]
      group
    exact DFunLike.congr_fun this x
  have hper : ∀ h : FreeGroup ℕ, ¬ ∃ n, 0 < n ∧ (fun h => h * g)^[n] h = h := by
    rintro h ⟨n, hn, e⟩
    rw [mul_right_iterate] at e
    simp only [mul_eq_left] at e
    exact hg ((pow_eq_one_iff_left (by omega)).1 e)
  have h3 := fixed_eq_conj X (fun _ h => h * g) (fun _ => mul_left_injective g)
    (fun _ h => ⟨1, by simp [X]⟩) (w := κ) (fun _ => thF_injective (by rw [hX, hκ]))
    (Q := Set.univ) (by rw [Set.image_univ, FreeGroup.closure_range_of]; trivial)
    (fun a _ _ _ ha _ => absurd (ha ()) (hper a))
  have h4 : κ = 1 := by
    rcases h3 with h3 | ⟨a, _, _, ha, _⟩
    · exact h3
    · exact absurd (ha ()) (hper a)
  conv_lhs => rw [split_eq w]
  change thF κ * _ = _
  rw [h4, map_one, one_mul]

end MathlibExt.GroupTheory.BraidGroup
