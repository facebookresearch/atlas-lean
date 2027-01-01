/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
import MathlibExt.GroupTheory.BoundedBurnside.ClassCyclic
import MathlibExt.GroupTheory.BoundedBurnsideProblem
import MathlibExt.GroupTheory.WordMetricComparison
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Schreier
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.GroupTheory.FixedPointFree
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic

/-!
# A cyclic permutation with trivial fixed subgroup in a free Burnside group

At rank three the relabeling of the generators preserves the successive metrics of the
bounded Burnside construction. A nontrivial fixed point in the next quotient would give
a class preserved by this relabeling. Such a class is infinite cyclic, so it cannot
support a fixed-point-free action of order three.
-/

namespace MathlibExt.GroupTheory.FreeBurnsideCyclicAutomorphismFixedPointKourovka17Problem70Wanted

open MathlibExt.GroupTheory.BoundedBurnside
open Subgroup

variable {Γ : Type} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ} {σ : Γ ≃* Γ}

private structure Turn (d : Γ → Γ → ℝ) (σ : Γ ≃* Γ) : Prop where
  iso : ∀ x y, d (σ x) (σ y) = d x y
  cube : ∀ x, σ (σ (σ x)) = x
  free : MonoidHom.FixedPointFree σ

/-! ### Comparing the signed projections

Write `pos d 1 x y` for the product of `x` and `y` based at the identity. If the two
products with `x` differ by more than one, the smaller is within one of the product
of the other two points. We apply this to a pair of witnesses and its reversed image.
-/

private theorem fork (H : Hyp d 2) (x y z : Γ) :
    pos d 1 x y ≤ pos d 1 y z + 1 ∨ pos d 1 x z ≤ pos d 1 y z + 1 := by
  unfold pos
  have hxy := H.symm x y
  have hx := H.symm 1 x
  have hy := H.symm 1 y
  have hz := H.symm 1 z
  rcases H.four y x z 1 with h | h
  · left; linarith
  · right; linarith

private theorem split_pos (H : Hyp d 2) {x y z : Γ} (h : pos d 1 x z + 1 < pos d 1 x y) :
    pos d 1 x z ≤ pos d 1 y z + 1 ∧ pos d 1 y z ≤ pos d 1 x z + 1 := by
  have he : pos d 1 y x = pos d 1 x y := by unfold pos; rw [H.symm y x]; ring
  constructor
  · rcases fork H x y z with h' | h' <;> linarith
  · rcases fork H y x z with h' | h' <;> linarith

private theorem compare_tw (H : Hyp d 2) {x y y' z z' : Γ} (hΔ : 1 ≤ Δ)
    (h₁ : 21 * Δ ≤ pos d 1 x y - pos d 1 x y')
    (h₂ : 21 * Δ ≤ pos d 1 x z - pos d 1 x z')
    (he : pos d 1 y y' = pos d 1 z z') : 2 * Δ < tw d z z' y y' := by
  have A := split_pos H (x := x) (y := y) (z := y') (by linarith)
  have B := split_pos H (x := x) (y := z) (z := z') (by linarith)
  have C : pos d 1 y y' + 21 * Δ - 2 ≤ pos d 1 z y := by
    rcases fork H x z y with h | h <;> linarith
  have D : pos d 1 y y' - 2 ≤ pos d 1 z' y' := by
    rcases fork H x z' y' with h | h <;> linarith
  have F : pos d 1 z' y ≤ pos d 1 y y' + 2 := by
    have e : pos d 1 y z' = pos d 1 z' y := by unfold pos; rw [H.symm y z']; ring
    have e' : pos d 1 y x = pos d 1 x y := by unfold pos; rw [H.symm y x]; ring
    rcases fork H y x z' with h | h <;> linarith
  have G : pos d 1 z y' ≤ pos d 1 y y' + 2 := by
    have e : pos d 1 z x = pos d 1 x z := by unfold pos; rw [H.symm z x]; ring
    rcases fork H z x y' with h | h <;> linarith
  have e : tw d z z' y y' = pos d 1 z y + pos d 1 z' y' - pos d 1 z' y - pos d 1 z y' := by
    rw [tw_eq]; unfold pos; ring
  linarith only [e, C, D, F, G, hΔ]

/-! ### Classes and their axes under an isometric automorphism -/

private theorem pull_class (hi : ∀ x y, d (σ x) (σ y) = d x y) {E : Subgroup Γ}
    (he : IsClass d n L E) : IsClass d n L (E.comap σ.toMonoidHom) := by
  obtain ⟨h, p, hp, hn, rfl⟩ := he
  refine ⟨σ.symm h, σ.symm p, ?_, ?_, ?_⟩
  · rwa [← hi, map_mul, σ.apply_symm_apply, σ.apply_symm_apply]
  · intro h'
    apply hn
    simpa only [map_pow, σ.apply_symm_apply, map_one] using congrArg σ h'
  · ext x
    rw [mem_comap, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
    change σ x * h = h * σ x ↔ x * σ.symm h = σ.symm h * x
    rw [← σ.injective.eq_iff (a := x * σ.symm h), map_mul, map_mul, σ.apply_symm_apply]

private theorem pull_axis (hi : ∀ x y, d (σ x) (σ y) = d x y) {E : Subgroup Γ}
    {y : Γ} (hy : y ∈ ax d E) : σ.symm y ∈ ax d (E.comap σ.toMonoidHom) := by
  obtain ⟨g, hg, h⟩ := hy
  refine ⟨σ.symm g, show σ (σ.symm g) ∈ E by rwa [σ.apply_symm_apply], ?_⟩
  constructor
  · simpa only [← hi (σ.symm y) (σ.symm g * σ.symm y), map_mul, σ.apply_symm_apply]
      using h.far
  · rw [← hi (σ.symm y), ← hi (σ.symm y), map_mul, map_mul, map_pow, σ.apply_symm_apply,
      σ.apply_symm_apply]
    exact h.line

private theorem no_class (hs : Stage n L Δ τ d) (hc : Const n L Δ τ) (ht : Turn d σ)
    {E : Subgroup Γ} (he : IsClass d n L E) : E ≠ E.comap σ.toMonoidHom := by
  intro h
  obtain ⟨x, hx, ho⟩ := hs.class_zpowers hc he
  have hm : x ∈ E := hx.symm ▸ mem_zpowers x
  have hσ : σ x ∈ E := show x ∈ E.comap σ.toMonoidHom from h ▸ hm
  rw [hx] at hσ
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hσ
  have hpow : k ^ 3 = 1 := by
    apply injective_zpow_iff_not_isOfFinOrder.mpr ho
    change x ^ (k ^ 3) = x ^ (1 : ℤ)
    rw [show k ^ 3 = k * (k * k) by ring, zpow_mul, hk, ← map_zpow, zpow_mul, hk,
      ← map_zpow, hk, ht.cube, zpow_one]
  have hk1 : k = 1 := (show Odd 3 by decide).pow_injective (hpow.trans (one_pow 3).symm)
  have hx1 : x = 1 := ht.free x (by rw [← hk, hk1, zpow_one])
  exact ho (hx1.symm ▸ IsOfFinOrder.one)

private theorem no_crossing (hs : Stage n L Δ τ d) (hc : Const n L Δ τ) (ht : Turn d σ)
    {E : Subgroup Γ} (he : IsClass d n L E) {x y y' : Γ} (hy : y ∈ ax d E) (hy' : y' ∈ ax d E)
    (ha : 21 * Δ ≤ tw d x 1 y y') (hb : 21 * Δ ≤ tw d 1 (σ x) y y') : False := by
  have h₁ : 21 * Δ ≤ pos d 1 x y - pos d 1 x y' := by rwa [tw_swap] at ha
  have h₂ : 21 * Δ ≤ pos d 1 x (σ.symm y') - pos d 1 x (σ.symm y) := by
    have hi (z : Γ) : pos d 1 x (σ.symm z) = pos d 1 (σ x) z := by
      unfold pos
      rw [← ht.iso 1 (σ.symm z), ← ht.iso x (σ.symm z), ← ht.iso 1 x, map_one,
        σ.apply_symm_apply]
    rw [hi, hi]; exact hb
  have heq : pos d 1 y y' = pos d 1 (σ.symm y') (σ.symm y) := by
    unfold pos
    rw [← ht.iso 1 (σ.symm y), ← ht.iso (σ.symm y') (σ.symm y), ← ht.iso 1 (σ.symm y'),
      map_one, σ.apply_symm_apply, σ.apply_symm_apply, hs.lhyp.hyp.symm y' y]
    ring
  exact (compare_tw hs.lhyp.hyp (by linarith [hc.L_ge, hc.Δ_ge]) h₁ h₂ heq).not_ge
    (hs.tw_le_of_ne hc he (pull_class ht.iso he) (no_class hs hc ht he) hy hy'
      (pull_axis ht.iso hy') (pull_axis ht.iso hy))

private theorem normalized_fixed (hs : Stage n L Δ τ d) (hc : Scale n L Δ τ ρ) (ht : Turn d σ)
    {w : Γ} (ha : Nrm d n L 1 w) (hb : Nrm d n L 1 (σ w))
    (hk : σ w * w⁻¹ ∈ rel d n L) : w = 1 := by
  have hd : 2000 * Δ ≤ τ * n := by linarith [hc.L_ge, hc.Δ_ge, hc.ρ_ge, hc.T_ge]
  apply ht.free
  refine hs.relator_induction hc.toConst hd w (P := fun k => k * w = σ w → σ w = w)
    (fun h => h.symm.trans (one_mul w)) ?_ hk (inv_mul_cancel_right _ _)
  rintro k E r he hr hn ⟨y, hy, y', hy', h⟩ _ heq
  obtain ⟨p, hp⟩ := hs.ax_nonempty hc.toConst he
  specialize h p hp
  rw [heq, tw_add w 1 (σ w)] at h
  have h₁ := ha E he r hr hn y' hy' y hy p hp
  rw [tw_swap] at h₁
  have h₂ := hb E he r hr hn y hy y' hy' p hp
  have hw := hs.le_rot hc.toSConst he hr hn p
  exact (no_crossing hs hc.toConst ht he (x := w) hy hy'
    (by linarith [hc.L_ge, hc.Δ_ge, hc.ρ_ge]) (by linarith [hc.L_ge, hc.Δ_ge, hc.ρ_ge])).elim

private theorem normal_image (hs : Stage n L Δ τ d) (hc : Const n L Δ τ) (ht : Turn d σ)
    {w : Γ} (hw : Nrm d n L 1 w) : Nrm d n L 1 (σ w) := by
  intro E he r hr hn y hy y' hy' t htm
  have he' := pull_class ht.iso he
  have hr' : σ.symm r ∈ rotE d n L (E.comap σ.toMonoidHom) := by
    obtain ⟨x, hx, rfl⟩ := hs.mem_rotE hc he hr
    rw [map_pow]
    exact hs.pow_mem_rotE hc he' (show σ (σ.symm x) ∈ E by rwa [σ.apply_symm_apply])
  have hn' : σ.symm r ≠ 1 := fun h => hn (σ.symm.injective (h.trans (map_one σ.symm).symm))
  have h := hw _ he' _ hr' hn' _ (pull_axis ht.iso hy) _ (pull_axis ht.iso hy') _
    (pull_axis ht.iso htm)
  rw [tw_eq] at h ⊢
  simpa only [← ht.iso 1 (σ.symm y), ← ht.iso 1 (σ.symm y'), ← ht.iso w (σ.symm y),
    ← ht.iso w (σ.symm y'), ← ht.iso (σ.symm t) (σ.symm r * σ.symm t), map_one, map_mul,
    σ.apply_symm_apply] using h

private theorem fixed_lift (hs : Stage n L Δ τ d) (hc : Scale n L Δ τ ρ) (ht : Turn d σ)
    [(rel d n L).Normal] {σ' : (Γ ⧸ rel d n L) ≃* (Γ ⧸ rel d n L)}
    (he : ∀ x : Γ, σ' (QuotientGroup.mk x) = QuotientGroup.mk (σ x)) :
    MonoidHom.FixedPointFree σ' := by
  let q := QuotientGroup.mk' (rel d n L)
  have hq : Function.Surjective q := QuotientGroup.mk_surjective
  intro a ha
  obtain ⟨x, rfl⟩ := hq a
  obtain ⟨k, hk, -, hw⟩ := hs.exists_nrm hc.toSConst 1 x
  have heq : q (k * x) = q x := by
    rw [map_mul, show q k = 1 from (QuotientGroup.eq_one_iff _).mpr hk, one_mul]
  have hfix : q (σ (k * x)) = q (k * x) := by
    rw [← (show σ' (q (k * x)) = q (σ (k * x)) from he _), heq, ha]
  have hm : σ (k * x) * (k * x)⁻¹ ∈ rel d n L := by
    rw [← div_eq_mul_inv]; exact QuotientGroup.eq_iff_div_mem.mp hfix
  rw [← heq, normalized_fixed hs hc ht hw (normal_image hs hc.toConst ht hw) hm, map_one]

/-! ### Equivariance of the quotient metric -/

private theorem iso_symm (hi : ∀ x y, d (σ x) (σ y) = d x y) (x y : Γ) :
    d (σ.symm x) (σ.symm y) = d x y := by
  rw [← hi (σ.symm x), σ.apply_symm_apply, σ.apply_symm_apply]

private theorem map_rel (hi : ∀ x y, d (σ x) (σ y) = d x y) {k : Γ} (hk : k ∈ rel d n L) :
    σ k ∈ rel d n L := by
  suffices h : rel d n L ≤ (rel d n L).comap σ.toMonoidHom from h hk
  refine (closure_le _).mpr ?_
  rintro _ ⟨x, ⟨p, hp⟩, rfl⟩
  change σ (x ^ n) ∈ rel d n L
  rw [map_pow]
  exact subset_closure ⟨σ x, ⟨σ p, by rwa [← map_mul, hi]⟩, rfl⟩

private theorem map_chain (hi : ∀ x y, d (σ x) (σ y) = d x y) {x z : Γ} {c : ℝ}
    (h : Chain d ρ {E | IsClass d n L E} x z c) :
    Chain d ρ {E | IsClass d n L E} (σ x) (σ z) c := by
  induction h with
  | nil => exact .nil _
  | @step y c z _ ih => rw [← hi y z]; exact .step _ ih
  | @cone y z c E he hy hz _ ih =>
    exact .cone (E := E.comap σ.symm.toMonoidHom) (pull_class (iso_symm hi) he)
      (pull_axis (iso_symm hi) hy) (pull_axis (iso_symm hi) hz) ih

private theorem dq_image_le (H : LHyp d 2) (hρ : 0 ≤ ρ)
    (hi : ∀ x y, d (σ x) (σ y) = d x y) (x z : Γ) :
    dq d n L ρ (σ x) (σ z) ≤ dq d n L ρ x z := by
  refine le_dq fun k hk => (dq_le H hρ (map_rel hi hk)).trans ?_
  rw [← map_mul]
  exact le_df_of_chain fun _ h => df_le_of_chain H hρ (map_chain hi h)

private theorem rotate_quotient (hs : Stage n L Δ τ d) (hc : Scale n L Δ τ ρ)
    (ht : Turn d σ)
    [(rel d n L).Normal] :
    ∃ (δ : (Γ ⧸ rel d n L) → (Γ ⧸ rel d n L) → ℝ) (σ' : (Γ ⧸ rel d n L) ≃* (Γ ⧸ rel d n L)),
      Stage n L Δ τ δ ∧ Turn δ σ' ∧ (∀ x : Γ, σ' (QuotientGroup.mk x) = QuotientGroup.mk (σ x)) ∧
      ∀ x y : Γ, δ (QuotientGroup.mk x) (QuotientGroup.mk y) ≤ d x y / 2 := by
  have hrel : (rel d n L).map σ.toMonoidHom = rel d n L := by
    ext k
    rw [mem_map_equiv]
    exact ⟨fun h => by simpa only [σ.apply_symm_apply] using map_rel ht.iso h,
      map_rel (iso_symm ht.iso)⟩
  let σ' := QuotientGroup.congr _ _ σ hrel
  let q := QuotientGroup.mk' (rel d n L)
  have hq : Function.Surjective q := QuotientGroup.mk_surjective
  have he (x : Γ) : σ' (q x) = q (σ x) := rfl
  obtain ⟨δ, hδ, hd, hl⟩ := hs.next_stage_eq hc
  refine ⟨δ, σ', hδ, ⟨?_, ?_, fixed_lift hs hc ht he⟩, he, hl⟩
  · intro x y
    obtain ⟨x, rfl⟩ := hq x
    obtain ⟨y, rfl⟩ := hq y
    have hρ : 0 ≤ ρ := by linarith [hc.L_ge, hc.Δ_ge, hc.ρ_ge]
    have h : dq d n L ρ (σ x) (σ y) = dq d n L ρ x y := by
      apply le_antisymm (dq_image_le hs.lhyp hρ ht.iso x y)
      simpa only [σ.symm_apply_apply] using
        dq_image_le (n := n) (L := L) hs.lhyp hρ (iso_symm ht.iso) (σ x) (σ y)
    rw [he, he]
    exact (hd _ _).trans ((congrArg (· / (10 * ρ)) h).trans (hd _ _).symm)
  · intro x
    obtain ⟨x, rfl⟩ := hq x
    rw [he, he, he, ht.cube]

/-! ### Rotating the three free generators -/

open MathlibExt.GroupTheory.BoundedBurnsideProblem

private abbrev Three := FreeGroup (Fin 3)
private def spin : Three ≃* Three := FreeGroup.freeGroupCongr (finRotate 3)

private theorem spin_word (w : Three) :
    (spin w).toWord = w.toWord.map (fun a => (finRotate 3 a.1, a.2)) := by
  have h : FreeGroup.IsReduced (w.toWord.map (fun a => (finRotate 3 a.1, a.2))) := by
    apply List.isChain_map_of_isChain _ _ (FreeGroup.isReduced_toWord (x := w))
    exact fun _ _ ha he => ha ((finRotate 3).injective he)
  change (FreeGroup.map (finRotate 3) w).toWord = _
  conv_lhs => rw [← FreeGroup.mk_toWord (x := w), FreeGroup.map.mk, FreeGroup.toWord_mk]
  exact h.reduce_eq

private theorem spin_turn : Turn (wordDist (r := 3)) spin where
  iso x y := by
    let P := Group.Generators.mk FreeGroup.of (FreeGroup.closure_range_of (Fin 3))
    have h (e : Equiv.Perm (Fin 3)) (w : Three) :
        P.wordLength (FreeGroup.map e w) ≤ P.wordLength w := by
      obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic w
      rw [hl.eq]
      have hgen (i : Fin 3) : P.wordLength (FreeGroup.map e (P.val i)) ≤ 1 :=
        (P.wordLength_le_iff _).mpr ⟨[(e i, true)], le_rfl,
          by simp [Group.Generators.wordProd, P]⟩
      simpa only [one_mul] using P.wordLength_map_wordProd_le_mul P (FreeGroup.map e) 1 hgen l
    have eq (w : Three) : P.wordLength (spin w) = P.wordLength w := by
      apply le_antisymm (h (finRotate 3) w)
      have hh : P.wordLength (spin.symm (spin w)) ≤ P.wordLength (spin w) :=
        h (finRotate 3).symm (spin w)
      rwa [spin.symm_apply_apply] at hh
    rw [wordDist, wordDist, ← map_inv, ← map_mul]
    exact congrArg Nat.cast (eq _)
  cube w := by
    have h : spin.toMonoidHom.comp (spin.toMonoidHom.comp spin.toMonoidHom) =
        MonoidHom.id Three := by
      apply FreeGroup.ext_hom
      intro i
      change FreeGroup.of (finRotate 3 (finRotate 3 (finRotate 3 i))) = FreeGroup.of i
      have h : ∀ j, finRotate 3 (finRotate 3 (finRotate 3 j)) = j := by decide
      exact congrArg FreeGroup.of (h i)
    exact DFunLike.congr_fun h w
  free w hw := by
    have he := spin_word w
    rw [hw] at he
    apply FreeGroup.toWord_injective
    rw [FreeGroup.toWord_one]
    cases hl : w.toWord with
    | nil => rfl
    | cons a l =>
      rw [hl, List.map_cons] at he
      have ha := congrArg Prod.fst (List.cons.inj he).1
      exact ((by decide : ∀ i : Fin 3, i ≠ finRotate 3 i) a.1 ha).elim

-- Increasing the odd exponent affects only two lower bounds in the scale assumptions.
private theorem prime_scale : ∃ (p : ℕ) (L Δ τ ρ : ℝ), p.Prime ∧ Scale p L Δ τ ρ ∧ τ ≤ 1 := by
  obtain ⟨m, L, Δ, τ, ρ, hc, hτ⟩ := exists_scale
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (m + 3)
  have h : τ * m ≤ τ * p := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (show m ≤ p by omega)) hc.τ_pos.le
  exact ⟨p, L, Δ, τ, ρ, hp', ⟨⟨⟨hp'.odd_of_ne_two (by omega), hc.L_ge, hc.Δ_ge,
    hc.τ_pos, hc.tube⟩, hc.ρ_ge, hc.T_ge.trans h⟩, hc.large, hc.long.trans h, hc.small⟩, hτ⟩

/-! ### Keeping track of the full power subgroup

At every stage a word fixed modulo the kernel belongs to the kernel. To transfer this
fact to the free Burnside group we need equality between the union of the kernels and
the normal closure of all powers, not just containment of those powers.
-/

private abbrev powers (n : ℕ) : Subgroup Three := normalClosure (Set.range fun x : Three => x ^ n)

private abbrev Data := (Three → ℝ) × Subgroup Three

private def Model (n : ℕ) (L Δ τ : ℝ) (a : Data) :=
  a.2 ≤ powers n ∧ ∃ (G : Type) (_ : Group G) (d : G → G → ℝ) (σ : G ≃* G) (f : Three →* G),
    Stage n L Δ τ d ∧ Turn d σ ∧ Function.Surjective f ∧ (∀ x, σ (f x) = f (spin x)) ∧
    (∀ x, a.1 x = d 1 (f x)) ∧ a.2 = f.ker

private def Follows (n : ℕ) (L : ℝ) (a b : Data) :=
  a.2 ≤ b.2 ∧ (∀ x, a.1 x ≤ L → x ^ n ∈ b.2) ∧ ∀ x, b.1 x ≤ a.1 x / 2

private theorem advance (hc : Scale n L Δ τ ρ) (a : Data) (ha : Model n L Δ τ a) :
    ∃ b, Model n L Δ τ b ∧ Follows n L a b := by
  obtain ⟨hle, G, _, d, σ, f, hs, ht, hf, he, hl, hk⟩ := ha
  have _ : (rel d n L).Normal := rel_normal hs.lhyp
  obtain ⟨δ, σ', hs', ht', he', hhalf⟩ := rotate_quotient hs hc ht
  let q := QuotientGroup.mk' (rel d n L)
  have hq : Function.Surjective q := QuotientGroup.mk_surjective
  have sub : rel d n L ≤ (powers n).map f := by
    refine (closure_le _).mpr ?_
    rintro _ ⟨x, -, rfl⟩
    obtain ⟨w, rfl⟩ := hf x
    exact ⟨w ^ n, subset_normalClosure (Set.mem_range_self w), map_pow f w n⟩
  refine ⟨(fun w => δ 1 (q (f w)), (q.comp f).ker), ⟨?_, _, _, δ, σ', q.comp f,
    hs', ht', hq.comp hf, ?_, fun _ => rfl, rfl⟩, ?_, ?_, ?_⟩
  · rw [hk] at hle
    intro w hw
    have h : w ∈ ((powers n).map f).comap f :=
      sub ((QuotientGroup.eq_one_iff (f w)).mp hw)
    rwa [Subgroup.comap_map_eq_self hle] at h
  · intro x
    exact (he' (f x)).trans (congrArg q (he x))
  · rw [hk]
    intro g hg
    change q (f g) = 1
    rw [show f g = 1 from hg, map_one]
  · intro g hg
    change q (f (g ^ n)) = 1
    rw [map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_closure
      ⟨f g, ⟨1, by rwa [mul_one, ← hl]⟩, rfl⟩)
  · intro g
    change δ 1 (q (f g)) ≤ _
    rw [hl, ← map_one q]
    exact hhalf 1 (f g)

private theorem stage_properties {a : Data} (ha : Model n L Δ τ a) :
    a.2.Normal ∧ a.2.index = 0 ∧ ∀ x, spin x * x⁻¹ ∈ a.2 → x ∈ a.2 := by
  obtain ⟨-, G, _, d, σ, f, hs, ht, hf, he, -, hk⟩ := ha
  rw [hk]
  refine ⟨inferInstance, ?_, ?_⟩
  · have h : Infinite G := by
      refine ⟨fun _ => ?_⟩
      obtain ⟨R, hR⟩ := (Set.finite_range (d 1)).bddAbove
      obtain ⟨g, hg⟩ := hs.unbounded R
      exact hg.not_ge (hR ⟨g, rfl⟩)
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top]
    exact Nat.card_eq_zero_of_infinite
  · intro x hx
    apply ht.free
    rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, ← he] at hx

private theorem power_limit (hc : Scale n L Δ τ ρ) (hτ : τ ≤ 1) :
    (powers n).index = 0 ∧ ∀ x, spin x * x⁻¹ ∈ powers n → x ∈ powers n := by
  let a : Data := (wordDist 1, ⊥)
  have ha : Model n L Δ τ a := ⟨bot_le, Three, _, wordDist, spin, MonoidHom.id _,
    stage_zero_rank hc.toConst hτ, spin_turn, Function.surjective_id, fun _ => rfl,
    fun _ => rfl, by simp [a]⟩
  obtain ⟨f, -, hf⟩ := exists_seq (Model n L Δ τ) (Follows n L) a ha (advance hc)
  let N := fun i => (f i).2
  have hm : Monotone N := monotone_nat_of_le_succ fun i => (hf i).2.1
  have hstage (i : ℕ) := stage_properties (hf i).1
  have _ : ∀ i, (N i).Normal := fun i => (hstage i).1
  have hle (i : ℕ) : N i ≤ powers n := (hf i).1.1
  have hV : powers n ≤ ⨆ i, N i := by
    refine normalClosure_le_normal ?_
    rintro _ ⟨x, rfl⟩
    have hL : 0 < L := by linarith [hc.L_ge]
    have hd (i : ℕ) : (f i).1 x * 2 ^ i ≤ (f 0).1 x := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, mul_comm (2 ^ i), ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right (le_div_iff₀ (by norm_num : (0 : ℝ) < 2) |>.mp
          ((hf i).2.2.2 x)) (by positivity)).trans ih
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ((f 0).1 x / L) (show (1 : ℝ) < 2 by norm_num)
    have hx : (f i).1 x ≤ L := by
      rw [div_lt_iff₀ hL, mul_comm _ L] at hi
      exact le_of_mul_le_mul_right ((hd i).trans hi.le) (by positivity)
    exact le_iSup N (i + 1) ((hf i).2.2.1 x hx)
  have seen (x : Three) (hx : x ∈ powers n) := (mem_iSup_of_directed hm.directed_le).mp (hV hx)
  have _ : Group.FG Three := Group.fg_iff.mpr
    ⟨Set.range FreeGroup.of, FreeGroup.closure_range_of _, Set.finite_range _⟩
  refine ⟨index_eq_zero_of_tower _ N hm hle seen (fun i => (hstage i).2.1), ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := seen _ hx
  exact hle i ((hstage i).2.2 x hi)

@[expose] public section

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 17.70 (V. D. Mazurov). UnsolvedMath record
UM-00701372 (`KOU-17.70`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`B(m, n)` is `Fₘ` modulo the normal subgroup generated by all `n`-th powers. The automorphism is the
one induced by `xᵢ ↦ xᵢ₊₁ (mod q)` (`finRotate q`); any other cyclic permutation of the `q`
generators is conjugate to it by a permutation of the generators, which induces an automorphism of
`B(q, p)` carrying fixed points to fixed points. Fixed points are written through representatives `w
∈ F_q` of elements of `B(q, p)`.
-/

/-- **Free Burnside group.** For natural numbers $m$ and $n$, the free Burnside group $B(m, n)$ is
the quotient of the free group $F_m$ on $m$ generators by the normal subgroup generated by all
$n$-th powers $w^n$ with $w \in F_m$. -/
abbrev FreeBurnsideGroup (m n : ℕ) : Type :=
  FreeGroup (Fin m) ⧸ Subgroup.normalClosure (Set.range fun w : FreeGroup (Fin m) => w ^ n)

/-- **Mazurov's fixed-point question for free Burnside groups (Kourovka 17.70).** The assertion
that for all primes $q$ and $p$ such that the free Burnside group $B(q, p)$ of rank $q$ and
exponent $p$ is infinite, the automorphism of $B(q, p)$ induced by the cyclic permutation
$x_i \mapsto x_{i+1}$ (indices mod $q$) of its free generators $x_0, \dots, x_{q-1}$ fixes some
nontrivial element of $B(q, p)$. -/
def cyclicAutomorphismFixesNontrivial : Prop :=
  ∀ q p : ℕ, q.Prime → p.Prime → Infinite (FreeBurnsideGroup q p) →
    ∃ w : FreeGroup (Fin q), (w : FreeBurnsideGroup q p) ≠ 1 ∧
      ((FreeGroup.map (finRotate q) w : FreeGroup (Fin q)) : FreeBurnsideGroup q p) = w

/--
**Negation of Kourovka Problem 17.70, as a statement to prove.**
The statement that it is not the case that for all primes $q$ and $p$ such that the free Burnside
group $B(q, p)$ of rank $q$ and exponent $p$ is infinite, the automorphism of $B(q, p)$ induced by
the cyclic permutation $x_i \mapsto x_{i+1}$ (indices mod $q$) of its free generators
$x_0, \dots, x_{q-1}$ fixes some nontrivial element of $B(q, p)$.

Source: Kourovka Notebook, Problem 17.70 (V. D. Mazurov);
resolution: V. S. Atabekyan, Mazurov's question on fixed points of automorphisms of free Burnside
groups, preprint, arXiv:2609.33941 (2026), Theorem 1.1 (for every odd m ≥ 3 there is q_m such that
for every prime q > q_m the automorphism of B(m, q) of order m cyclically permuting the free
generators has no nontrivial fixed points; B(m, n) is infinite for all odd n ≥ 665 and m > 1 by
Adian's theorem, as recalled there),
https://arxiv.org/abs/2609.33941.
-/
public theorem cyclicAutomorphismFixesNontrivial_refuted :
    ¬ cyclicAutomorphismFixesNontrivial := by
  intro h
  obtain ⟨p, L, Δ, τ, ρ, hp, hc, hτ⟩ := prime_scale
  obtain ⟨hi, hfix⟩ := power_limit hc hτ
  obtain ⟨w, hn, he⟩ := h 3 p (by decide) hp (index_eq_zero_iff_infinite.mp hi)
  apply hn
  apply (QuotientGroup.eq_one_iff w).mpr
  apply hfix
  rw [← div_eq_mul_inv]
  exact QuotientGroup.eq_iff_div_mem.mp he

end

end MathlibExt.GroupTheory.FreeBurnsideCyclicAutomorphismFixedPointKourovka17Problem70Wanted
