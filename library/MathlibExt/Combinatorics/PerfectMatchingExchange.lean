/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm

/-!
# Exchanges of partners in perfect matchings

A perfect matching of a type `H` is a fixed-point-free involution of `H` (`Pairing`). Let `F` be a
union of pairs of a perfect matching `σ₀` of a finite type (`Pairing.Closed σ₀ F`). Exchanging the
partners of two elements of `F` (`Pairing.conj`) permutes the matchings that agree with `σ₀` outside
`F` (`Pairing.agree`, `Pairing.conj_mem_agree`), that is, those that contain the pairs of `σ₀`
outside `F`. So, in a uniform matching that contains these pairs, the partner of an element of `F`
is uniform on the other elements of `F` (`Pairing.card_agree_eq`): this is the step-by-step
exploration of a uniform perfect matching, such as the half-edge pairing of the configuration model,
whose namespace the declarations share: its matchings (`Matching`) are the case where `H` is the
type of half-edges.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The perfect matchings of a type, as fixed-point-free involutions: `σ h` is the partner of
`h`. -/
abbrev Pairing (H : Type*) : Type _ := {σ : Equiv.Perm H // ∀ h, σ h ≠ h ∧ σ (σ h) = h}

namespace Pairing

/-- The matching obtained from `σ` by exchanging the partners of `a` and `b`: the conjugate of `σ`
by the transposition of `a` and `b`. It is `σ` itself if `a` and `b` are partners or equal. -/
def conj (σ : Pairing H) (a b : H) : Pairing H :=
  ⟨Equiv.swap a b * σ.1 * Equiv.swap a b, fun h => by
    refine ⟨fun hh => ?_, ?_⟩
    · have h1 : σ.1 (Equiv.swap a b h) = Equiv.swap a b h := by
        have := congrArg (Equiv.swap a b) hh
        simpa [Equiv.Perm.mul_apply] using this
      exact (σ.2 _).1 h1
    · simp [Equiv.Perm.mul_apply, (σ.2 _).2]⟩

omit [Fintype H] in
/-- The partner of `h` after exchanging the partners of `a` and `b`, as a composition with the
transposition of `a` and `b`. -/
theorem conj_apply (σ : Pairing H) (a b h : H) :
    (σ.conj a b).1 h = Equiv.swap a b (σ.1 (Equiv.swap a b h)) := rfl

omit [Fintype H] in
/-- Exchanging the partners of `a` and `b` twice gives back the matching. -/
theorem conj_conj (σ : Pairing H) (a b : H) : (σ.conj a b).conj a b = σ := by
  ext h
  simp [conj_apply]

omit [Fintype H] [DecidableEq H] in
/-- If the partner of `a` is `b`, then the partner of `b` is `a`. -/
theorem apply_eq_comm (σ : Pairing H) {a b : H} (h : σ.1 a = b) : σ.1 b = a := by
  rw [← h, (σ.2 a).2]

omit [Fintype H] in
/-- Exchanging the partners of `σ h` and of an element `k ≠ h` makes `k` the partner of `h`. -/
theorem conj_partner (σ : Pairing H) {h k : H} (hk : k ≠ h) :
    (σ.conj (σ.1 h) k).1 h = k := by
  rw [conj_apply, Equiv.swap_apply_of_ne_of_ne (σ.2 h).1.symm hk.symm, Equiv.swap_apply_left]

omit [Fintype H] in
/-- Exchange the partner of `h` with another element `k`. If `g` and its new partner are both
different from `h` and from the old partner of `h`, then the partner of `g` has not changed. -/
theorem conj_apply_of_ne (σ : Pairing H) {h k g : H} (hk : k ≠ h) (hg : g ≠ h)
    (hg' : g ≠ σ.1 h) (hσg : (σ.conj (σ.1 h) k).1 g ≠ h)
    (hσg' : (σ.conj (σ.1 h) k).1 g ≠ σ.1 h) : (σ.conj (σ.1 h) k).1 g = σ.1 g := by
  have h1 := σ.conj_partner hk
  have hgk : g ≠ k := by
    rintro rfl
    exact hσg (apply_eq_comm _ h1)
  rw [conj_apply, Equiv.swap_apply_of_ne_of_ne hg' hgk] at hσg' ⊢
  have h2 : σ.1 g ≠ k := by
    intro h2
    rw [h2, Equiv.swap_apply_right] at hσg'
    exact hσg' rfl
  have h3 : σ.1 g ≠ σ.1 h := fun h3 => hg (σ.1.injective h3)
  rw [Equiv.swap_apply_of_ne_of_ne h3 h2]

/-- The matchings that agree with `σ₀` outside the set `F` of free half-edges. -/
def agree (σ₀ : Pairing H) (F : Finset H) : Finset (Pairing H) :=
  univ.filter fun σ => ∀ h, h ∉ F → σ.1 h = σ₀.1 h

/-- A matching `σ` belongs to `agree σ₀ F` exactly if every `h ∉ F` has the same partner in `σ` as
in `σ₀`. -/
theorem mem_agree {σ₀ σ : Pairing H} {F : Finset H} :
    σ ∈ agree σ₀ F ↔ ∀ h, h ∉ F → σ.1 h = σ₀.1 h := by
  simp [agree]

private theorem self_mem_agree (σ₀ : Pairing H) (F : Finset H) : σ₀ ∈ agree σ₀ F := by
  simp [agree]

/-- Every perfect matching agrees with `σ₀` outside the whole type. -/
theorem agree_univ (σ₀ : Pairing H) : agree σ₀ univ = univ := by
  ext σ; simp [agree]

/-- `F` is a union of pairs of `σ₀`. -/
def Closed (σ₀ : Pairing H) (F : Finset H) : Prop := ∀ h ∈ F, σ₀.1 h ∈ F

omit [DecidableEq H] in
/-- The whole type is a union of pairs of any perfect matching. -/
theorem closed_univ (σ₀ : Pairing H) : Closed σ₀ univ := fun _ _ => mem_univ _

omit [Fintype H] [DecidableEq H] in
/-- If `F` is a union of pairs of `σ₀`, then the partner in `σ₀` of an element outside `F` is
outside `F`. -/
theorem Closed.apply_notMem {σ₀ : Pairing H} {F : Finset H} (hF : Closed σ₀ F) {h : H}
    (hh : h ∉ F) : σ₀.1 h ∉ F := fun h1 => hh (by simpa [(σ₀.2 h).2] using hF _ h1)

/-- If `F` is a union of pairs of `σ₀`, then it is a union of pairs of every matching that agrees
with `σ₀` outside `F`. -/
theorem Closed.of_agree {σ₀ σ : Pairing H} {F : Finset H} (hF : Closed σ₀ F)
    (hσ : σ ∈ agree σ₀ F) : Closed σ F := by
  intro h hh
  by_contra h1
  have h2 := mem_agree.1 hσ _ h1
  rw [(σ.2 h).2] at h2
  exact hF.apply_notMem h1 (h2 ▸ hh)

/-- Let `F` be a union of pairs of `σ₀`. If `σ` agrees with `σ₀` outside `F`, then so does the
matching obtained from `σ` by exchanging the partners of two elements of `F`. -/
theorem conj_mem_agree {σ₀ σ : Pairing H} {F : Finset H} (hF : Closed σ₀ F)
    (hσ : σ ∈ agree σ₀ F) {a b : H} (ha : a ∈ F) (hb : b ∈ F) : σ.conj a b ∈ agree σ₀ F := by
  rw [mem_agree]
  intro h hh
  have h1 := mem_agree.1 hσ h hh
  have h2 := hF.apply_notMem hh
  have h3 : ∀ {c d : H}, c ∉ F → d ∈ F → c ≠ d := fun hc hd e => hc (e ▸ hd)
  rw [conj_apply, Equiv.swap_apply_of_ne_of_ne (h3 hh ha) (h3 hh hb), h1,
    Equiv.swap_apply_of_ne_of_ne (h3 h2 ha) (h3 h2 hb)]

/-- If `σ₁` agrees with `σ₀` outside `F` and pairs `h` with `h'`, then the matchings that agree with
`σ₀` outside `F` and pair `h` with `h'` are those that agree with `σ₁` outside `F \ {h, h'}`. -/
theorem filter_agree_eq {σ₀ σ₁ : Pairing H} {F : Finset H} {h h' : H}
    (h1 : σ₁ ∈ agree σ₀ F) (h2 : σ₁.1 h = h') :
    (agree σ₀ F).filter (fun σ => σ.1 h = h') = agree σ₁ (F \ {h, h'}) := by
  ext σ
  rw [mem_filter, mem_agree, mem_agree]
  rw [mem_agree] at h1
  constructor
  · rintro ⟨h3, h4⟩ g hg
    by_cases hgF : g ∈ F
    · have : g = h ∨ g = h' := by
        by_contra h5
        exact hg (by simpa [hgF, not_or] using h5)
      rcases this with rfl | rfl
      · rw [h4, h2]
      · rw [apply_eq_comm _ h4, apply_eq_comm _ h2]
    · rw [h3 g hgF, h1 g hgF]
  · intro h3
    refine ⟨fun g hg => ?_, ?_⟩
    · rw [h3 g (by simp [hg]), h1 g hg]
    · rw [h3 h (by simp), h2]

/-- Let `F` be a union of pairs of `σ₀`. If `σ₁` agrees with `σ₀` outside `F` and pairs `h` with
`h'`, then `F \ {h, h'}` is a union of pairs of `σ₁`. -/
theorem Closed.sdiff_pair {σ₀ σ₁ : Pairing H} {F : Finset H} (hF : Closed σ₀ F) {h h' : H}
    (h1 : σ₁ ∈ agree σ₀ F) (h2 : σ₁.1 h = h') : Closed σ₁ (F \ {h, h'}) := by
  intro g hg
  have hF' := hF.of_agree h1
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hg ⊢
  refine ⟨hF' g hg.1, fun e => hg.2.2 ?_, fun e => hg.2.1 ?_⟩
  · rw [← h2, ← e, (σ₁.2 g).2]
  · exact σ₁.1.injective (by rw [e, h2])

/-- Let `F` be a union of pairs of `σ₀`, and let `h'` and `h''` be elements of `F` other than `h`.
Among the matchings that agree with `σ₀` outside `F`, as many pair `h` with `h'` as with `h''`. -/
theorem card_filter_agree_eq {σ₀ : Pairing H} {F : Finset H} (hF : Closed σ₀ F) {h h' h'' : H}
    (h1 : h' ∈ F) (h1' : h' ≠ h) (h2 : h'' ∈ F) (h2' : h'' ≠ h) :
    #((agree σ₀ F).filter (fun σ => σ.1 h = h')) =
      #((agree σ₀ F).filter (fun σ => σ.1 h = h'')) := by
  refine card_bij' (fun σ _ => σ.conj h' h'') (fun σ _ => σ.conj h' h'') ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [mem_filter] at hσ ⊢
    refine ⟨conj_mem_agree hF hσ.1 h1 h2, ?_⟩
    rw [← hσ.2]
    exact conj_partner σ h2'
  · intro σ hσ
    rw [mem_filter] at hσ ⊢
    refine ⟨conj_mem_agree hF hσ.1 h1 h2, ?_⟩
    rw [conj_apply, Equiv.swap_apply_of_ne_of_ne h1'.symm h2'.symm, hσ.2,
      Equiv.swap_apply_right]
  · intro σ _; exact conj_conj σ _ _
  · intro σ _; exact conj_conj σ _ _

/-- Let `F` be a union of pairs of `σ₀` and let `h ∈ F`. A sum over the matchings that agree with
`σ₀` outside `F` splits according to the partner `h'` of `h`, which is an element of `F` other than
`h`. -/
theorem sum_agree_fiber {σ₀ : Pairing H} {F : Finset H} (hF : Closed σ₀ F) {h : H} (hh : h ∈ F)
    (Φ : Pairing H → ℝ) :
    ∑ σ ∈ agree σ₀ F, Φ σ =
      ∑ h' ∈ F.erase h, ∑ σ ∈ (agree σ₀ F).filter (fun σ => σ.1 h = h'), Φ σ := by
  refine (sum_fiberwise_of_maps_to (fun σ hσ => ?_) _).symm
  exact mem_erase.2 ⟨(σ.2 h).1, hF.of_agree hσ h hh⟩

/-- Let `F` be a union of pairs of `σ₀`, and let `h` and `h'` be two different elements of `F`. The
matchings that agree with `σ₀` outside `F` are `#F - 1` times as many as those of them that pair `h`
with `h'`: the partner of `h` is uniform on the other elements of `F`. -/
theorem card_agree_eq {σ₀ : Pairing H} {F : Finset H} (hF : Closed σ₀ F) {h h' : H} (hh : h ∈ F)
    (h1 : h' ∈ F) (h1' : h' ≠ h) :
    (#(agree σ₀ F) : ℝ) =
      ((#F : ℝ) - 1) * #((agree σ₀ F).filter (fun σ => σ.1 h = h')) := by
  have h2 := sum_agree_fiber hF hh (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h2
  rw [h2, sum_congr rfl fun h'' h3 => ?_, sum_const, card_erase_of_mem hh, nsmul_eq_mul,
    Nat.cast_pred (card_pos.2 ⟨h, hh⟩)]
  rw [mem_erase] at h3
  rw [card_filter_agree_eq hF h3.2 h3.1 h1 h1']

/-- Let `F` be a union of pairs of `σ₀`, and let `h` and `h'` be two different elements of `F`. Some
matching agrees with `σ₀` outside `F` and pairs `h` with `h'`. -/
theorem exists_agree_partner {σ₀ : Pairing H} {F : Finset H} (hF : Closed σ₀ F) {h h' : H}
    (hh : h ∈ F) (h1 : h' ∈ F) (h1' : h' ≠ h) : ∃ σ₁ ∈ agree σ₀ F, σ₁.1 h = h' :=
  ⟨σ₀.conj (σ₀.1 h) h', conj_mem_agree hF (self_mem_agree _ _) (hF h hh) h1,
    conj_partner σ₀ h1'⟩

end Pairing

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
