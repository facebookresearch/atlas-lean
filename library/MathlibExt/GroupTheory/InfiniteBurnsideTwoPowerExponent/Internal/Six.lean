/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.TorsionBall
public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.Quarter
import Mathlib.Tactic

/-!
# Six consecutive conjugates

A relation on the middle four terms of a chain of six conjugates yields the finite-subgroup chain
condition. For a full stage with `EScale`, `4 ∣ n` and `ChainSix G`, the relation holds for a
quotient chain satisfying the `ChainSix` hypotheses when both end extensions admit sections.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {G Q : Type} [Group G] [Group Q]

/-- An element normalising `F` whose square lies in `F`. -/
structure EndOf (F : Subgroup G) (s : G) : Prop where
  act : Preserves F s
  sq : s * s ∈ F

/-- The five conjugation equations for a six-term chain. -/
structure ShiftSix (g x a b c d y : G) : Prop where
  first : g * x * g⁻¹ = a
  second : g * a * g⁻¹ = b
  third : g * b * g⁻¹ = c
  fourth : g * c * g⁻¹ = d
  last : g * d * g⁻¹ = y

/-- If `x, a, b, c, d, y` are successive conjugates by `g`, the terms `a, b, c, d` lie in a
finite subgroup `F`, and `x` and `y` normalise `F` with squares in `F`, then `d = b * a⁻¹ * c`. -/
def ChainSix (G : Type) [Group G] : Prop :=
  ∀ (F : Subgroup G), Finite F → ∀ g x a b c d y : G, ShiftSix g x a b c d y →
    a ∈ F → b ∈ F → c ∈ F → d ∈ F → EndOf F x → EndOf F y → d = b * a⁻¹ * c

/-- A coset consisting of elements with finite-order lifts. -/
def OldEnd (π : G →* Q) (F : Subgroup Q) (x : Q) : Prop := ∀ f ∈ F, Old π (x * f)

/-- Reversing the order of the six terms replaces the shifting element by its inverse. -/
theorem ShiftSix.reverse {g x a b c d y : G} (h : ShiftSix g x a b c d y) :
    ShiftSix g⁻¹ y d c b a x := by
  have aux : ∀ u v : G, g * u * g⁻¹ = v → g⁻¹ * v * g⁻¹⁻¹ = u := by
    rintro u _ rfl; group
  exact ⟨aux _ _ h.last, aux _ _ h.fourth, aux _ _ h.third, aux _ _ h.second, aux _ _ h.first⟩

/-- The six-term property of the free group. -/
theorem free_chainSix : ChainSix (FreeGroup (Fin 2)) := by
  intro F hfin g x a b c d y _ ha hb hc hd _ _
  have key : ∀ z ∈ F, z = 1 := by
    intro z hz
    obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨z, hz⟩ : F))
    exact pow_left_injective hm.ne' (by simpa using congrArg Subtype.val he)
  rw [key a ha, key b hb, key c hc, key d hd]; simp

/-- A window of radius four suffices under the six-term property. -/
theorem ChainSix.weak (h : ChainSix G) {k : ℕ} (hk : 4 ≤ k) : WeakChain G k := by
  intro S hS g a hmem
  have h0 := conjInter_le S g k hmem
  have pos : ∀ i : ℕ, i ≤ 4 → g ^ i * a * (g ^ i)⁻¹ ∈ S := by
    intro i hi
    have hm := hmem (i : ℤ) (by rw [abs_of_nonneg (by simp : (0 : ℤ) ≤ i)]; omega)
    rwa [zpow_natCast] at hm
  have hneg : g⁻¹ * a * g ∈ S := by simpa using hmem (-1) (by norm_num; omega)
  have h1 : g * a * g⁻¹ ∈ S := by simpa using pos 1 (by omega)
  have hx : ∀ z ∈ S, EndOf S z := fun z hz => ⟨fun _ hy => S.mul_mem (S.mul_mem hz hy)
    (S.inv_mem hz), S.mul_mem hz hz⟩
  have shift : ShiftSix g (g⁻¹ * a * g) a (g * a * g⁻¹) (g ^ 2 * a * (g ^ 2)⁻¹)
      (g ^ 3 * a * (g ^ 3)⁻¹) (g ^ 4 * a * (g ^ 4)⁻¹) := by
    constructor <;> simp [pow_succ, mul_assoc]
  have he := h S hS _ _ _ _ _ _ _ shift h0 h1 (pos 2 (by omega)) (pos 3 (by omega))
    (hx _ hneg) (hx _ (pos 4 le_rfl))
  have hle : conjThree a g ≤ S := by
    rw [conjThree, Subgroup.closure_le]
    rintro z (rfl | rfl | rfl)
    · exact h0
    · exact h1
    · exact pos 2 (by omega)
  have : Finite (conjThree a g) := Finite.of_injective _ (Subgroup.inclusion_injective hle)
  exact mem_elemOf_of_conjThree he

private theorem preserve_range {F : Subgroup Q} {x : Q} (hx : EndOf F x)
    {T : Subgroup Q} (hf : F ≤ T) (ht : x ∈ T) (σ : T →* G) :
    EndOf (σ.comp (Subgroup.inclusion hf)).range (σ ⟨x, ht⟩) := by
  let ι := Subgroup.inclusion hf
  constructor
  · rintro _ ⟨f, rfl⟩
    refine ⟨⟨_, hx.act _ f.2⟩, ?_⟩
    change σ _ = σ _ * σ (ι f) * (σ _)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul]; rfl
  · exact ⟨⟨x * x, hx.sq⟩, (map_mul σ ⟨x, ht⟩ ⟨x, ht⟩)⟩

namespace EStageFull

variable {n : ℕ} {d : G → G → ℝ} {L Δ τ ρ : ℝ}
  (hS : EStageFull n L Δ τ d) (hC : EScale n L Δ τ ρ) [(rel d n L).Normal]
local notation "π" => QuotientGroup.mk' (rel d n L)
local notation "B" => G ⧸ rel d n L
include hS hC

private theorem chain_of_sections (h4 : 4 ∣ n) (hchain : ChainSix G)
    {F : Subgroup B} [Finite F] {g x a b c u y : B} (h : ShiftSix g x a b c u y)
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hu : u ∈ F) (hx : EndOf F x) (hy : EndOf F y)
    {S T : Subgroup B} [Finite S] (hfs : F ≤ S) (hft : F ≤ T) (hxs : x ∈ S) (hyt : y ∈ T)
    (hσ : SplitsOn π S) (hμ : SplitsOn π T) : u = b * a⁻¹ * c := by
  obtain ⟨σ, hs⟩ := hσ
  obtain ⟨μ, ht⟩ := hμ
  let ι := Subgroup.inclusion hfs
  let κ := Subgroup.inclusion hft
  let f := σ.comp ι
  have ef : ∀ z : F, π ((μ.comp κ) z) = π (f z) := fun z => (ht (κ z)).trans (hs (ι z)).symm
  obtain ⟨r, er⟩ := hS.conjugate_of_map_eq hC.toESConst h4 _ _ ef
  let ν := (MulAut.conj r).toMonoidHom.comp μ
  have en : ν.comp κ = f := MonoidHom.ext er
  let D := S ⊓ T.comap (MulAut.conj g).toMonoidHom
  have : Finite D := Finite.of_injective _
    (Subgroup.inclusion_injective (show D ≤ S from inf_le_left))
  let l := Subgroup.inclusion (show D ≤ S from inf_le_left)
  let t : D →* T := ((MulAut.conj g).toMonoidHom.comp D.subtype).codRestrict T (fun z => z.2.2)
  obtain ⟨v, hv⟩ := (show Function.Surjective π from QuotientGroup.mk_surjective) g
  let m := (MulAut.conj v).toMonoidHom.comp (σ.comp l)
  have em : ∀ z : D, π (m z) = π ((μ.comp t) z) := by
    intro z
    change π (v * σ (l z) * v⁻¹) = π (μ (t z))
    rw [map_mul, map_mul, map_inv, hs, ht, hv]; rfl
  obtain ⟨w, ew⟩ := hS.conjugate_of_map_eq hC.toESConst h4 _ _ em
  let z := r * w * v
  have eq : ∀ p q : B, ∀ hp : p ∈ S, ∀ hq : q ∈ T, g * p * g⁻¹ = q →
      z * σ ⟨p, hp⟩ * z⁻¹ = ν ⟨q, hq⟩ := by
    rintro p _ hp hq rfl
    let j : D := ⟨p, hp, hq⟩
    have e : w * (v * σ ⟨p, hp⟩ * v⁻¹) * w⁻¹ = μ (t j) := ew j
    change z * σ _ * z⁻¹ = r * μ (t j) * r⁻¹
    rw [← e]; dsimp [z]; group
  let X := σ ⟨x, hxs⟩
  let Y := ν ⟨y, hyt⟩
  have shift : ShiftSix z X (f ⟨a, ha⟩) (f ⟨b, hb⟩) (f ⟨c, hc⟩) (f ⟨u, hu⟩) Y := by
    have e : ∀ q (hq : q ∈ F), f ⟨q, hq⟩ = ν ⟨q, hft hq⟩ := fun q hq =>
      (DFunLike.congr_fun en (⟨q, hq⟩ : F)).symm
    exact ⟨(eq _ _ hxs (hft ha) h.first).trans (e _ ha).symm,
      (eq _ _ (hfs ha) (hft hb) h.second).trans (e _ hb).symm,
      (eq _ _ (hfs hb) (hft hc) h.third).trans (e _ hc).symm,
      (eq _ _ (hfs hc) (hft hu) h.fourth).trans (e _ hu).symm, eq _ _ (hfs hu) hyt h.last⟩
  have hY : EndOf f.range Y := by
    rw [← en]; exact preserve_range hy hft hyt ν
  have hfin := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have h' := hchain _ hfin _ _ _ _ _ _ _ shift ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩
    (preserve_range hx hfs hxs σ) hY
  have eπ : ∀ z : F, π (f z) = z := fun z => hs (ι z)
  have h'' := congrArg π h'
  rw [map_mul, map_mul, map_inv, eπ, eπ, eπ, eπ] at h''
  exact h''

/-- For a full stage with `EScale`, `4 ∣ n` and `ChainSix G`, the relation holds for a quotient
chain satisfying the `ChainSix` hypotheses when both end extensions consist of old elements. -/
theorem chain_of_old_ends (h4 : 4 ∣ n) (hchain : ChainSix G)
    {F : Subgroup B} [Finite F] {g x a b c u y : B} (h : ShiftSix g x a b c u y)
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hu : u ∈ F) (hx : EndOf F x) (hy : EndOf F y)
    (ho : ∀ t ∈ F, Old π t) (hl : OldEnd π F x) (hr : OldEnd π F y) : u = b * a⁻¹ * c := by
  obtain ⟨S, hS', hfs, hxs, hSx⟩ := two_cosets hx.act hx.sq
  obtain ⟨T, hT', hft, hyt, hTy⟩ := two_cosets hy.act hy.sq
  refine hS.chain_of_sections hC h4 hchain h ha hb hc hu hx hy hfs hft hxs hyt
    (hS.splitsOn_old hC.toESConst h4 hC.small S ?_) (hS.splitsOn_old hC.toESConst h4 hC.small T ?_)
  · intro t ht
    rcases hSx t ht with h' | ⟨v, hv, rfl⟩
    · exact ho t h'
    · exact hl _ hv
  · intro t ht
    rcases hTy t ht with h' | ⟨v, hv, rfl⟩
    · exact ho t h'
    · exact hr _ hv

end EStageFull
end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
