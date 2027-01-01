/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.NilpotentReduction
public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.Splitting
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Canonical

/-!
# Reduction to nilpotent displacement groups, bounded by the number of fixed points

Let `σ` be an automorphism with `σ⁴ = 1` and at most `m` fixed points of a finite soluble group `G`.
On some `σ`-stable subgroup of index bounded in terms of `m` alone, the elements `x⁻¹ σ²(x)`
generate a nilpotent subgroup (`nilpotent_reduction_bounded`).

The proof is by induction on the number of fixed points. Let `Y` be a largest stable normal subgroup
whose quotient has as many fixed points as `G`. The norm `y σ(y) σ²(y) σ³(y)` is trivial on `Y`, and
this makes `σ²` trivial on `Y` modulo the second term `F₂` of its Fitting series. Hence the elements
`x⁻¹ σ²(x)`, for `x` in `G`, centralize `Y / F₂`, and only the two nilpotent factors of `F₂` remain.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.ReductionBound

open Subgroup InvertedAbelian Splitting Automorphisms NilpotentReduction FiniteFitting CoprimePart
open MathlibExt.GroupTheory.NilpotentThreeConjugatesFittingKourovka17Problem40Wanted
  (fittingSubgroup)
open MathlibExt.GroupTheory.BaerSuzukiWanted.GroupTheory.Defs (pCore)
open HeinekenWitness.Key (charCore core_isP coreNormal)
open scoped IsMulCommutative commutatorElement Automorphisms CoprimePart

section Action

/-- Let `σ` be an automorphism of a group of odd order whose norm `x σ(x) σ²(x) σ³(x)` is trivial.
Then the identity is the only fixed point of `σ`. -/
private theorem eq_one_of_fixed {Q : Type*} [Group Q] (hodd : Odd (Nat.card Q)) (σ : MulAut Q)
    (hN : ∀ x, x * σ x * σ (σ x) * σ (σ (σ x)) = 1) {x : Q} (hx : σ x = x) : x = 1 := by
  have h1 := hN x
  rw [hx, hx, hx] at h1
  have h4 : x ^ 4 = 1 := by
    rw [pow_succ, pow_succ, pow_succ, pow_one]
    exact h1
  have h2 : x ^ Nat.card Q = 1 := pow_card_eq_one'
  have hcop4 : Nat.Coprime (Nat.card Q) 4 := (Nat.coprime_two_right.mpr hodd).pow_right 2
  have h3 := pow_gcd_eq_one.mpr ⟨h2, h4⟩
  rwa [hcop4.gcd_eq_one, pow_one] at h3

/-- Let a finite `q`-group `Q`, for an odd prime `q`, act faithfully on a finite abelian group `V`
of coprime order, compatibly with an automorphism `σ` of `Q` and an endomorphism `φ` of `V`, with
`σ⁴ = φ⁴ = 1`. If the norm `x σ(x) σ²(x) σ³(x)` is trivial on `Q` and the norm of `φ` is zero on
`V`, then `σ² = 1` on `Q`. -/
private theorem square_eq_of_norms_odd {Q : Type*} [Group Q] [Finite Q] {q : ℕ} [Fact q.Prime]
    (hq2 : q ≠ 2) (hQ : IsPGroup q Q) (σ : MulAut Q) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x)
    (hNσ : ∀ x, x * σ x * σ (σ x) * σ (σ (σ x)) = 1) {V : Type*} [AddCommGroup V] [Finite V]
    [DistribMulAction Q V] [FaithfulSMul Q V] (hcop : (Nat.card Q).Coprime (Nat.card V))
    (φ : V →+ V) (hφ : ∀ v, φ (φ (φ (φ v))) = v)
    (hc : ∀ (x : Q) (v : V), φ (x • v) = σ x • φ v) (hN : ∀ v, normMap φ v = 0) (x : Q) :
    σ (σ x) = x := by
  have hodd := odd_card_of_isPGroup hq2 hQ
  have hD : ∀ x ∈ disp σ ⊤, σ x ∈ disp σ ⊤ := fun _ hx => map_mem_disp (fun _ _ => mem_top _) hx
  have h1 : x⁻¹ * σ (σ x) = 1 := FaithfulSMul.eq_of_smul_eq_smul (α := V) fun v => by
    rw [one_smul]
    exact trivial_of_normMap_eq_zero (Q := disp σ ⊤) (V := V) hq2 (hQ.to_subgroup _)
      (restrictAut σ _ hD) (fun y => Subtype.ext (hσ4 y)) (eq_top_of_disp hodd σ hσ4 hD)
      (fun y hy => Subtype.ext (eq_one_of_fixed hodd σ hNσ (congrArg Subtype.val hy)))
      (Nat.Coprime.coprime_dvd_left (card_subgroup_dvd_card _) hcop) φ hφ (fun y v => hc y v) hN
      ⟨x⁻¹ * σ (σ x), mem_disp (mem_top x)⟩ v
  exact (inv_mul_eq_one.mp h1).symm

/-- **Vanishing norms, all primes.** Let a finite group `S` act on a finite abelian group `V` of
order coprime to a prime `p`, so that for every `s ∈ S` some power `s ^ p ^ k` acts trivially,
compatibly with an automorphism `ρ` of `S` and an endomorphism `φ` of `V` with `ρ⁴ = 1` and
`φ⁴ = 1`. If the norms `s ρ(s) ρ²(s) ρ³(s)` act trivially, and the norms of all the maps
`v ↦ s • φ v` vanish, then the elements `s⁻¹ ρ²(s)` act trivially. -/
private theorem square_smul_of_norms {S : Type*} [Group S] [Finite S] {V : Type*} [AddCommGroup V]
    [Finite V] [DistribMulAction S V] {p : ℕ} [hp : Fact p.Prime]
    (hSp : ∀ s : S, ∃ k : ℕ, ∀ v : V, (s ^ p ^ k) • v = v) (hVp : (Nat.card V).Coprime p)
    (ρ : MulAut S) (hρ4 : ∀ s, ρ (ρ (ρ (ρ s))) = s) (φ : V →+ V)
    (hφ : ∀ v, φ (φ (φ (φ v))) = v) (hc : ∀ (s : S) (v : V), φ (s • v) = ρ s • φ v)
    (hNS : ∀ (s : S) (v : V), (s * ρ s * ρ (ρ s) * ρ (ρ (ρ s))) • v = v)
    (hN : ∀ (s : S) (v : V),
      v + s • φ v + s • φ (s • φ v) + s • φ (s • φ (s • φ v)) = 0) (s : S) (v : V) :
    (s⁻¹ * ρ (ρ s)) • v = v := by
  have hKρ : ∀ x ∈ actKer S V, ρ x ∈ actKer S V := map_mem_actKer hφ hc
  let α := quotientAut ρ (actKer S V) hKρ
  have hα : ∀ x : S, α (x : S ⧸ actKer S V) = ((ρ x : S) : S ⧸ actKer S V) := fun x => rfl
  have hQp : IsPGroup p (S ⧸ actKer S V) := isPGroup_quotient_actKer hSp
  have hα4 : ∀ x, α (α (α (α x))) = x := fun x => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    rw [hα, hα, hα, hα, hρ4]
  have hcα : ∀ (x : S ⧸ actKer S V) (v : V), φ (x • v) = α x • φ v := fun x v => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    rw [hα, mk_actKer_smul, mk_actKer_smul, hc]
  have hNα : ∀ x : S ⧸ actKer S V, x * α x * α (α x) * α (α (α x)) = 1 := fun x => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    rw [hα, hα, hα, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (mem_actKer.2 (hNS x))
  have hN1 : ∀ v, normMap φ v = 0 := fun v => by simpa [normMap_apply] using hN 1 v
  have key : ∀ x : S ⧸ actKer S V, α (α x) = x := by
    by_cases hp2 : p = 2
    · subst hp2
      exact square_eq_of_norms hQp α hα4 (Nat.coprime_two_right.mp hVp) φ hφ hcα fun x v => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
        exact hN x v
    · exact square_eq_of_norms_odd hp2 hQp α hα4 hNα (coprime_card_of_isPGroup hQp hVp) φ hφ hcα
        hN1
  have h1 := key (s : S ⧸ actKer S V)
  rw [hα, hα, eq_comm, QuotientGroup.eq] at h1
  exact mem_actKer.1 h1 v

/-- Suppose that `a * s` and `s` both have trivial norm `x σ(x) σ²(x) σ³(x)`. Then the product of
the images of `a` under the powers `0`, `1`, `2`, `3` of the map `x ↦ s σ(x) s⁻¹` is trivial. -/
private theorem norm_mul_eq {G : Type*} [Group G] (σ : MulAut G) {a s : G}
    (h1 : a * s * σ (a * s) * σ (σ (a * s)) * σ (σ (σ (a * s))) = 1)
    (h2 : s * σ s * σ (σ s) * σ (σ (σ s)) = 1) :
    a * (s * σ a * s⁻¹) * (s * σ (s * σ a * s⁻¹) * s⁻¹) *
      (s * σ (s * σ (s * σ a * s⁻¹) * s⁻¹) * s⁻¹) = 1 := by
  simp only [map_mul, map_inv] at h1 ⊢
  calc a * (s * σ a * s⁻¹) * (s * (σ s * σ (σ a) * (σ s)⁻¹) * s⁻¹) *
        (s * (σ s * (σ (σ s) * σ (σ (σ a)) * (σ (σ s))⁻¹) * (σ s)⁻¹) * s⁻¹)
      = a * s * (σ a * σ s) * (σ (σ a) * σ (σ s)) * (σ (σ (σ a)) * σ (σ (σ s))) *
          (s * σ s * σ (σ s) * σ (σ (σ s)))⁻¹ := by group
    _ = 1 := by rw [h1, h2, inv_one, one_mul]

end Action

section Norm

variable {G : Type*} [Group G] [Finite G]

/-- **Vanishing norms and an abelian normal subgroup.** Let `σ` be an automorphism of a finite group
`G` with `σ⁴ = 1` and trivial norm `x σ(x) σ²(x) σ³(x)`. Let `A` be a `σ`-stable abelian normal
subgroup, `p` a prime, and `S` a `σ`-stable normal subgroup every element of which has some
`p ^ k`-th power in `A`. Then `x⁻¹ σ²(x)` lies in the Fitting subgroup of `G` for every `x ∈ S`. -/
private theorem disp_mem_fit_of_comm (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x)
    (hN : ∀ x, x * σ x * σ (σ x) * σ (σ (σ x)) = 1) (A : Subgroup G) [hAn : A.Normal]
    [IsMulCommutative A] (hAσ : ∀ x ∈ A, σ x ∈ A) (S : Subgroup G) [hSn : S.Normal]
    (hSσ : ∀ x ∈ S, σ x ∈ S) (p : ℕ) [hp : Fact p.Prime]
    (hSp : ∀ x ∈ S, ∃ k : ℕ, x ^ p ^ k ∈ A) {x : G} (hx : x ∈ S) :
    x⁻¹ * σ (σ x) ∈ fittingSubgroup G := by
  refine mem_fittingSubgroup_of_smul (s := (⟨x, hx⟩ : S)⁻¹ * restrictAut σ S hSσ
    (restrictAut σ S hSσ ⟨x, hx⟩)) hSp ?_
  refine square_smul_of_norms (V := Additive (coprimePart A p)) (p := p)
    (fun s => by
      obtain ⟨k, hk⟩ := hSp s s.2
      refine ⟨k, smul_eq_self ?_⟩
      rw [SubmonoidClass.coe_pow]
      exact hk)
    card_coprimePart_coprime (restrictAut σ S hSσ) (fun s => Subtype.ext (hσ4 s))
    (coprimeMap p σ hAσ) (coprimeMap_four hσ4 hAσ) (coprimeMap_smul hAσ hSσ)
    (fun s v => ?_) (fun s v => ?_) _
  · have h : s * restrictAut σ S hSσ s * restrictAut σ S hSσ (restrictAut σ S hSσ s) *
        restrictAut σ S hSσ (restrictAut σ S hSσ (restrictAut σ S hSσ s)) = 1 :=
      Subtype.ext (hN s)
    rw [h, one_smul]
  · -- the norms, computed in `G`
    let φ := coprimeMap p σ hAσ
    have hφ : ∀ v, ((φ v).toMul : G) = σ (v.toMul : G) := fun v => rfl
    refine congrArg Additive.ofMul (Subtype.ext ?_ :
      (v + s • φ v + s • φ (s • φ v) + s • φ (s • φ (s • φ v))).toMul = 1)
    change (v.toMul : G) * ((s • φ v).toMul : G) * ((s • φ (s • φ v)).toMul : G) *
      ((s • φ (s • φ (s • φ v))).toMul : G) = 1
    simp only [coe_conjAction, hφ]
    exact norm_mul_eq σ (hN _) (hN _)

/-- **Vanishing norms and a nilpotent normal subgroup.** Let `σ` be an automorphism of a finite
group `G` with `σ⁴ = 1` and trivial norm `x σ(x) σ²(x) σ³(x)`. Let `A` be a `σ`-stable nilpotent
normal subgroup, `p` a prime, and `S` a `σ`-stable normal subgroup every element of which has some
`p ^ k`-th power in `A`. Then `x⁻¹ σ²(x)` lies in the Fitting subgroup of `G` for every `x ∈ S`. -/
private theorem disp_mem_fit_of_nilpotent (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x)
    (hN : ∀ x, x * σ x * σ (σ x) * σ (σ (σ x)) = 1) (A : Subgroup G) [hAn : A.Normal]
    [hAnil : Group.IsNilpotent A] (hAσ : ∀ x ∈ A, σ x ∈ A) (S : Subgroup G) [hSn : S.Normal]
    (hSσ : ∀ x ∈ S, σ x ∈ S) (p : ℕ) [hp : Fact p.Prime]
    (hSp : ∀ x ∈ S, ∃ k : ℕ, x ^ p ^ k ∈ A) {x : G} (hx : x ∈ S) :
    x⁻¹ * σ (σ x) ∈ fittingSubgroup G := by
  let K : Subgroup G := ⁅A, A⁆
  have hKn : K.Normal := commutator_normal A A
  have hKσ : ∀ x ∈ K, σ x ∈ K := map_mem_commutator hAσ
  let π := QuotientGroup.mk' K
  let τ := quotientAut σ K hKσ
  have hτ : ∀ x : G, τ (x : G ⧸ K) = ((σ x : G) : G ⧸ K) := fun x => rfl
  let Ab : Subgroup (G ⧸ K) := A.map π
  have hAbn : Ab.Normal := hAn.map π (QuotientGroup.mk'_surjective K)
  have hAbc : IsMulCommutative Ab := isMulCommutative_map_mk A
  let Sb : Subgroup (G ⧸ K) := S.map π
  have hSbn : Sb.Normal := hSn.map π (QuotientGroup.mk'_surjective K)
  have hτ4 : ∀ c, τ (τ (τ (τ c))) = c := fun c => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective c
    rw [hτ, hτ, hτ, hτ, hσ4]
  have hNτ : ∀ c, c * τ c * τ (τ c) * τ (τ (τ c)) = 1 := fun c => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective c
    rw [hτ, hτ, hτ, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    refine (QuotientGroup.eq_one_iff _).mpr ?_
    rw [hN]
    exact one_mem _
  have hAbτ : ∀ c ∈ Ab, τ c ∈ Ab := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨σ a, hAσ a ha, rfl⟩
  have hSbτ : ∀ c ∈ Sb, τ c ∈ Sb := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨σ a, hSσ a ha, rfl⟩
  have hSbp : ∀ c ∈ Sb, ∃ k : ℕ, c ^ p ^ k ∈ Ab := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨k, hk⟩ := hSp a ha
    exact ⟨k, a ^ p ^ k, hk, map_pow π a _⟩
  have h3 : (x : G ⧸ K)⁻¹ * τ (τ (x : G ⧸ K)) ∈ fittingSubgroup (G ⧸ K) :=
    disp_mem_fit_of_comm τ hτ4 hNτ Ab hAbτ Sb hSbτ p hSbp ⟨x, hx, rfl⟩
  exact comap_fittingSubgroup_le A h3

omit [Finite G] in
/-- If `σ²` fixes the Fitting subgroup of a soluble group `G` pointwise, then that subgroup contains
every `x⁻¹ σ²(x)`. -/
private theorem disp_mem_fit_of_fixed [Group.IsSolvable G] (σ : MulAut G)
    (h : ∀ f ∈ fittingSubgroup G, σ (σ f) = f) (x : G) : x⁻¹ * σ (σ x) ∈ fittingSubgroup G := by
  refine centralizer_fittingSubgroup_le (mem_centralizer_iff.mpr fun f hf => ?_)
  have h1 := h _ (fittingSubgroup_normal.conj_mem f hf x)
  rw [map_mul, map_mul, map_mul, map_mul, h f hf, map_inv, map_inv] at h1
  calc f * (x⁻¹ * σ (σ x)) = x⁻¹ * (x * f * x⁻¹) * σ (σ x) := by group
    _ = x⁻¹ * σ (σ x) * f := by rw [← h1]; group

/-- **Vanishing norms.** Let `σ` be an automorphism of a finite soluble group `G` with `σ⁴ = 1` and
trivial norm `x σ(x) σ²(x) σ³(x)`. Then the class of every `x⁻¹ σ²(x)` lies in the Fitting subgroup
of the quotient of `G` by its Fitting subgroup. -/
private theorem disp_mem_fit_two [Group.IsSolvable G] (σ : MulAut G)
    (hσ4 : ∀ x, σ (σ (σ (σ x))) = x)
    (hN : ∀ x, x * σ x * σ (σ x) * σ (σ (σ x)) = 1) (x : G) :
    x⁻¹ * σ (σ x) ∈
      (fittingSubgroup (G ⧸ fittingSubgroup G)).comap (QuotientGroup.mk' (fittingSubgroup G)) := by
  let F : Subgroup G := fittingSubgroup G
  have hFn : F.Normal := fittingSubgroup_normal
  have hTσ : ∀ x ∈ F, σ x ∈ F := fun x hx => map_mem_fittingSubgroup σ hx
  let τ := quotientAut σ (F) hTσ
  have hτ : ∀ x : G, τ (x : G ⧸ F) = ((σ x : G) : G ⧸ F) := fun x => rfl
  let π := QuotientGroup.mk' (F)
  have hle : fittingSubgroup (G ⧸ F) ≤ fixedSq τ := by
    refine fittingSubgroup_le fun p hpp => ?_
    have hp : Fact p.Prime := ⟨hpp⟩
    let Pb : Subgroup (G ⧸ F) := pCore p (G ⧸ F)
    have hPb : Pb.Normal := coreNormal p
    let S : Subgroup G := Pb.comap π
    have hSn : S.Normal := hPb.comap π
    have hSσ : ∀ x ∈ S, σ x ∈ S := fun x hx =>
      characteristic_iff_le_comap.mp (charCore p) τ hx
    have hSp : ∀ x ∈ S, ∃ k : ℕ, x ^ p ^ k ∈ F := fun x hx => by
      obtain ⟨k, hk⟩ := core_isP (G := G ⧸ F) p ⟨π x, hx⟩
      refine ⟨k, (QuotientGroup.eq_one_iff _).mp ?_⟩
      exact congrArg Subtype.val hk
    intro c hc
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective c
    have hy : y ∈ S := hc
    have h1 := disp_mem_fit_of_nilpotent σ hσ4 hN (F) hTσ S hSσ p hSp hy
    rw [mem_fixedSq, hτ, hτ, eq_comm, QuotientGroup.eq]
    exact h1
  have h2 := disp_mem_fit_of_fixed τ (fun f hf => hle hf) (x : G ⧸ F)
  exact h2

end Norm

section Series

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
/-- Let `N` be a normal subgroup of `G`. If the image of `K` in `G ⧸ N` lies in a subgroup with
trivial `γ_{n+1}`, then `γ_{n+1}(K)` lies in `N`. -/
theorem lowerCentralSeries_le_of_map_le {N : Subgroup G} [N.Normal] {K : Subgroup G}
    {L : Subgroup (G ⧸ N)} {n : ℕ} (hKL : K.map (QuotientGroup.mk' N) ≤ L)
    (hL : L.lowerCentralSeries n = ⊥) : K.lowerCentralSeries n ≤ N := by
  rw [← QuotientGroup.ker_mk' N, ← Subgroup.map_eq_bot_iff, map_lowerCentralSeries]
  exact le_bot_iff.mp ((lowerCentralSeries_mono n hKL).trans hL.le)

/-- Let `N` be a normal subgroup of a finite group `G`. Some term of the lower central series of the
preimage in `G` of the Fitting subgroup of `G ⧸ N` lies in `N`. -/
private theorem exists_lowerCentralSeries_comap_fit (N : Subgroup G) [N.Normal] :
    ∃ c, ((fittingSubgroup (G ⧸ N)).comap (QuotientGroup.mk' N)).lowerCentralSeries c ≤ N := by
  obtain ⟨c, hc⟩ :=
    (isNilpotent_iff_lowerCentralSeries (fittingSubgroup (G ⧸ N))).mp fittingSubgroup_nilpotent
  exact ⟨c, lowerCentralSeries_le_of_map_le (map_comap_le _ _) hc⟩

/-- Let `N` be a `σ`-stable normal subgroup of a finite group `G`, and `Hb` a subgroup of `G ⧸ N`.
The image in `G ⧸ N` of the displacement subgroup of the preimage of `Hb` lies in the displacement
subgroup of `Hb` for the automorphism induced by `σ`. -/
theorem map_disp_comap_le (σ : MulAut G) (N : Subgroup G) [N.Normal] (hNσ : ∀ x ∈ N, σ x ∈ N)
    (Hb : Subgroup (G ⧸ N)) :
    (disp σ (Hb.comap (QuotientGroup.mk' N))).map (QuotientGroup.mk' N) ≤
      disp (quotientAut σ N hNσ) Hb := by
  rw [map_le_iff_le_comap]
  refine (closure_le _).mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_disp (x := (x : G ⧸ N)) hx

/-- **Lifting the reduction by one nilpotent factor.** Let `σ` be an automorphism of a finite group
`G` with `σ⁴ = 1` and at most `m` fixed points. Let `N` and `A` be `σ`-stable normal subgroups such
that some term of the lower central series of `A` lies in `N`. If for some `σ`-stable subgroup `H`
of index at most `b` some term of the lower central series of `disp σ H` lies in `A`, then for some
`σ`-stable subgroup `H` of index at most `costStep m * b` some term of the lower central series of
`disp σ H` lies in `N`. -/
private theorem lift_reduction_mod (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {m b : ℕ}
    (hm : Nat.card {x : G // σ x = x} ≤ m) (N A : Subgroup G) [hNn : N.Normal] [hAn : A.Normal]
    (hNσ : ∀ x ∈ N, σ x ∈ N) (hAσ : ∀ x ∈ A, σ x ∈ A) (hAN : ∃ c, A.lowerCentralSeries c ≤ N)
    (h : ∃ H : Subgroup G, H.index ≤ b ∧ (∀ x ∈ H, σ x ∈ H) ∧
      ∃ n, (disp σ H).lowerCentralSeries n ≤ A) :
    ∃ H : Subgroup G, H.index ≤ costStep m * b ∧ (∀ x ∈ H, σ x ∈ H) ∧
      ∃ n, (disp σ H).lowerCentralSeries n ≤ N := by
  obtain ⟨c, hc⟩ := hAN
  obtain ⟨H₁, hH₁, hH₁σ, n, hn⟩ := h
  let π := QuotientGroup.mk' N
  let τ := quotientAut σ N hNσ
  have hτ : ∀ x : G, τ (x : G ⧸ N) = ((σ x : G) : G ⧸ N) := fun x => rfl
  have hτ4 : ∀ c, τ (τ (τ (τ c))) = c := fun c => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective c
    rw [hτ, hτ, hτ, hτ, hσ4]
  let Ab : Subgroup (G ⧸ N) := A.map π
  have hAbn : Ab.Normal := hAn.map π (QuotientGroup.mk'_surjective N)
  have hAbnil : Group.IsNilpotent Ab := (isNilpotent_iff_lowerCentralSeries Ab).mpr ⟨c, by
    rw [← map_lowerCentralSeries, eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact (QuotientGroup.eq_one_iff x).mpr (hc hx)⟩
  have hAbτ : ∀ x ∈ Ab, τ x ∈ Ab := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨σ a, hAσ a ha, rfl⟩
  let q : G →* (G ⧸ N) ⧸ Ab := (QuotientGroup.mk' Ab).comp π
  have hq : Function.Surjective q :=
    (QuotientGroup.mk'_surjective Ab).comp (QuotientGroup.mk'_surjective N)
  have hb : ∃ Hb : Subgroup ((G ⧸ N) ⧸ Ab), Hb.index ≤ b ∧
      (∀ x ∈ Hb, quotientAut τ Ab hAbτ x ∈ Hb) ∧
      Group.IsNilpotent (disp (quotientAut τ Ab hAbτ) Hb) := by
    refine ⟨H₁.map q, ?_, ?_, ?_⟩
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite)
        (index_map_dvd H₁ hq)).trans hH₁
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨σ x, hH₁σ x hx, rfl⟩
    · refine (isNilpotent_iff_lowerCentralSeries _).mpr ⟨n, eq_bot_iff.mpr ?_⟩
      have h1 : disp (quotientAut τ Ab hAbτ) (H₁.map q) ≤ (disp σ H₁).map q := by
        refine (closure_le _).mpr ?_
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x⁻¹ * σ (σ x), mem_disp hx, rfl⟩
      have h2 : ((disp σ H₁).map q).lowerCentralSeries n ≤ ⊥ := by
        rw [← map_lowerCentralSeries]
        rintro _ ⟨x, hx, rfl⟩
        exact (QuotientGroup.eq_one_iff (π x)).mpr ⟨x, hn hx, rfl⟩
      exact (lowerCentralSeries_mono n h1).trans h2
  obtain ⟨H, hH, hHτ, hHn⟩ :=
    lift_reduction τ hτ4 ((card_fixed_quotient_le σ N hNσ).trans hm) Ab hAbτ hb
  obtain ⟨k, hk⟩ := (isNilpotent_iff_lowerCentralSeries _).mp hHn
  refine ⟨H.comap π, ?_, fun x hx => hHτ _ hx, k,
    lowerCentralSeries_le_of_map_le (map_disp_comap_le σ N hNσ H) hk⟩
  rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)]
  exact hH

omit [Finite G] in
/-- Let `Y` be a normal subgroup and `f` a homomorphism with `f (σ²(y)) = f(y)` for every `y ∈ Y`.
Then `f(y)` commutes with the images of the elements of `disp σ H`, for every `y ∈ Y`. -/
private theorem commute_disp (σ : MulAut G) {G' : Type*} [Group G'] (f : G →* G') (Y : Subgroup G)
    [hYn : Y.Normal] (h : ∀ y ∈ Y, f (σ (σ y)) = f y) (H : Subgroup G) {y d : G} (hy : y ∈ Y)
    (hd : d ∈ disp σ H) : f y * f d = f d * f y := by
  have hle : disp σ H ≤ (centralizer {f y}).comap f := by
    refine (closure_le _).mpr ?_
    rintro _ ⟨x, -, rfl⟩
    change f (x⁻¹ * σ (σ x)) ∈ centralizer {f y}
    rw [mem_centralizer_singleton_iff]
    have h1 := h _ (hYn.conj_mem y hy x)
    simp only [map_mul, map_inv] at h1 ⊢
    rw [h y hy] at h1
    calc (f x)⁻¹ * f (σ (σ x)) * f y =
          (f x)⁻¹ * (f (σ (σ x)) * f y * (f (σ (σ x)))⁻¹) * f (σ (σ x)) := by group
      _ = f y * ((f x)⁻¹ * f (σ (σ x))) := by rw [h1]; group
  have h2 : f d ∈ centralizer {f y} := hle hd
  exact (mem_centralizer_singleton_iff.mp h2).symm

omit [Finite G] in
/-- Let `Y` and `L` be normal subgroups with `y⁻¹ σ²(y) ∈ L` for every `y ∈ Y`. Then the commutator
subgroup of `Y` and `disp σ H` lies in `L`. -/
private theorem commutator_disp_le (σ : MulAut G) (Y L : Subgroup G) [Y.Normal] [L.Normal]
    (h : ∀ y ∈ Y, y⁻¹ * σ (σ y) ∈ L) (H : Subgroup G) : ⁅Y, disp σ H⁆ ≤ L := by
  rw [commutator_le]
  intro y hy d hd
  rw [← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' L ⁅y, d⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact commute_disp σ (QuotientGroup.mk' L) Y
    (fun y hy => (QuotientGroup.eq.mpr (h y hy)).symm) H hy hd

end Series

section Induction

/-- **The induction step.** Let `σ` be an automorphism of a finite soluble group `G` with `σ⁴ = 1`,
at most `m` fixed points, and exactly `r + 1` of them. Suppose that, for every `σ`-stable normal
subgroup `N` such that the automorphism of `G / N` induced by `σ` has at most `r` fixed points, some
stable subgroup of `G / N` of index at most `b` has a nilpotent displacement subgroup. Then some
`σ`-stable subgroup of `G` of index at most `costStep m * (costStep m * (costStep m * (b + 1)))` has
a nilpotent displacement subgroup. -/
private theorem reduction_succ {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] (σ : MulAut G)
    (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {m r b : ℕ} (hm : Nat.card {x : G // σ x = x} ≤ m)
    (hr : Nat.card {x : G // σ x = x} = r + 1)
    (hb : ∀ (N : Subgroup G) [N.Normal] (hN : ∀ x ∈ N, σ x ∈ N),
      Nat.card {c : G ⧸ N // quotientAut σ N hN c = c} ≤ r →
        ∃ H : Subgroup (G ⧸ N), H.index ≤ b ∧ (∀ x ∈ H, quotientAut σ N hN x ∈ H) ∧
          Group.IsNilpotent (disp (quotientAut σ N hN) H)) :
    ∃ H : Subgroup G, H.index ≤ costStep m * (costStep m * (costStep m * (b + 1))) ∧
      (∀ x ∈ H, σ x ∈ H) ∧ Group.IsNilpotent (disp σ H) := by
  classical
  -- a stable normal subgroup of least index whose quotient has as many fixed points as `G`
  let P : Subgroup G → Prop := fun N => ∃ (_ : N.Normal) (hN : ∀ x ∈ N, σ x ∈ N),
    r + 1 ≤ Nat.card {c : G ⧸ N // quotientAut σ N hN c = c}
  have hbσ : ∀ x ∈ (⊥ : Subgroup G), σ x ∈ (⊥ : Subgroup G) := fun x hx => by
    rw [mem_bot] at hx ⊢
    rw [hx, map_one]
  have hbot : P ⊥ := by
    change ∃ (_ : (⊥ : Subgroup G).Normal) (hN : ∀ x ∈ (⊥ : Subgroup G), σ x ∈ (⊥ : Subgroup G)),
      r + 1 ≤ Nat.card {c : G ⧸ (⊥ : Subgroup G) // quotientAut σ ⊥ hN c = c}
    refine ⟨inferInstance, hbσ, ?_⟩
    rw [← hr]
    refine Nat.card_le_card_of_injective (fun s : {x : G // σ x = x} =>
      (⟨((s.1 : G) : G ⧸ (⊥ : Subgroup G)), by rw [quotientAut_mk, s.2]⟩ :
        {c : G ⧸ (⊥ : Subgroup G) // quotientAut σ ⊥ hbσ c = c})) fun s t h => ?_
    have h1 : ((s.1 : G) : G ⧸ (⊥ : Subgroup G)) = ((t.1 : G) : G ⧸ (⊥ : Subgroup G)) :=
      congrArg Subtype.val h
    have h2 := QuotientGroup.eq.mp h1
    rw [mem_bot, inv_mul_eq_one] at h2
    exact Subtype.ext h2
  have hex : ∃ i, ∃ N, P N ∧ N.index = i := ⟨_, ⊥, hbot, rfl⟩
  obtain ⟨Y, hYP, hYi⟩ := Nat.find_spec hex
  have hmin : ∀ N, P N → Y.index ≤ N.index := fun N hN => by
    rw [hYi]
    exact Nat.find_min' hex ⟨N, hN, rfl⟩
  obtain ⟨hYn, hYσ, hYc⟩ := hYP
  have hNY : ∀ y ∈ Y, y * σ y * σ (σ y) * σ (σ (σ y)) = 1 := fun y hy =>
    norm_eq_one_of_card_eq σ hσ4 Y hYσ (hr.le.trans hYc) hy
  -- the next term
  let Z : Subgroup G := (fittingSubgroup (G ⧸ Y)).comap (QuotientGroup.mk' Y)
  have hZn : Z.Normal := fittingSubgroup_normal.comap _
  have hZσ : ∀ x ∈ Z, σ x ∈ Z := fun x hx => map_mem_fittingSubgroup (quotientAut σ Y hYσ) hx
  have hYZ : Y ≤ Z := fun y hy => by
    change (y : G ⧸ Y) ∈ fittingSubgroup (G ⧸ Y)
    rw [(QuotientGroup.eq_one_iff y).mpr hy]
    exact one_mem _
  have h₁ : ∃ H : Subgroup G, H.index ≤ b + 1 ∧ (∀ x ∈ H, σ x ∈ H) ∧
      ∃ n, (disp σ H).lowerCentralSeries n ≤ Z := by
    by_cases hZ : r + 1 ≤ Nat.card {c : G ⧸ Z // quotientAut σ Z hZσ c = c}
    · -- then `Z = Y`, and this is the whole group
      have h1 : Nat.card Z ≤ Nat.card Y := by
        have h2 := hmin Z ⟨hZn, hZσ, hZ⟩
        refine Nat.le_of_mul_le_mul_right ?_
          (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := Z)))
        rw [Subgroup.card_mul_index, ← Subgroup.card_mul_index Y]
        exact Nat.mul_le_mul_left _ h2
      have h2 : Y = Z := Subgroup.eq_of_le_of_card_ge hYZ h1
      have h3 : ∀ g : G, g ∈ Z := fun g => by
        change (g : G ⧸ Y) ∈ fittingSubgroup (G ⧸ Y)
        refine centralizer_fittingSubgroup_le (mem_centralizer_iff.mpr fun c hc => ?_)
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
        have hx' : x ∈ Z := hc
        have hx : x ∈ Y := h2.symm.le hx'
        rw [(QuotientGroup.eq_one_iff x).mpr hx, one_mul, mul_one]
      exact ⟨⊤, by rw [index_top]; exact Nat.le_add_left _ _, fun _ _ => mem_top _, 0,
        fun x _ => h3 x⟩
    · -- otherwise the quotient has fewer fixed points
      obtain ⟨Hb, h1, h2, h3⟩ := hb Z hZσ (Nat.le_of_lt_succ (Nat.not_le.mp hZ))
      obtain ⟨n, hn⟩ := (isNilpotent_iff_lowerCentralSeries _).mp h3
      refine ⟨Hb.comap (QuotientGroup.mk' Z), ?_, fun x hx => h2 _ hx, n,
        lowerCentralSeries_le_of_map_le (map_disp_comap_le σ Z hZσ Hb) hn⟩
      rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective Z)]
      exact h1.trans (Nat.le_succ b)
  obtain ⟨H₂, hH₂, hH₂σ, n₂, hn₂⟩ :=
    lift_reduction_mod σ hσ4 hm Y Z hYσ hZσ (exists_lowerCentralSeries_comap_fit Y) h₁
  -- the first two terms of the Fitting series of `Y`
  let σY := restrictAut σ Y hYσ
  let F₁ : Subgroup Y := fittingSubgroup Y
  have hF₁n : F₁.Normal := fittingSubgroup_normal
  let F₂ : Subgroup Y := (fittingSubgroup (Y ⧸ F₁)).comap (QuotientGroup.mk' F₁)
  have hF₁ : ∀ (α : MulAut Y), ∀ y ∈ F₁, α y ∈ F₁ := fun α y hy =>
    map_mem_fittingSubgroup α hy
  have hF₂ : ∀ (α : MulAut Y), ∀ y ∈ F₂, α y ∈ F₂ := fun α y hy =>
    map_mem_fittingSubgroup (quotientAut α F₁ (hF₁ α)) hy
  let L₁ : Subgroup G := F₁.map Y.subtype
  let L₂ : Subgroup G := F₂.map Y.subtype
  have hF₁c : F₁.Characteristic := characteristic_iff_le_comap.mpr hF₁
  have hF₂c : F₂.Characteristic := characteristic_iff_le_comap.mpr hF₂
  have hL₁n : L₁.Normal := ConjAct.normal_of_characteristic_of_normal
  have hL₂n : L₂.Normal := ConjAct.normal_of_characteristic_of_normal
  have hL₁σ : ∀ x ∈ L₁, σ x ∈ L₁ := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨σY y, hF₁ σY y hy, rfl⟩
  have hL₂σ : ∀ x ∈ L₂, σ x ∈ L₂ := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨σY y, hF₂ σY y hy, rfl⟩
  have hL₂c : ∃ c, L₂.lowerCentralSeries c ≤ L₁ := by
    obtain ⟨c, hc⟩ := exists_lowerCentralSeries_comap_fit F₁
    refine ⟨c, ?_⟩
    change (F₂.map Y.subtype).lowerCentralSeries c ≤ F₁.map Y.subtype
    rw [← map_lowerCentralSeries]
    exact map_mono hc
  have hL₁c : ∃ c, L₁.lowerCentralSeries c ≤ ⊥ := by
    obtain ⟨c, hc⟩ := (isNilpotent_iff_lowerCentralSeries F₁).mp fittingSubgroup_nilpotent
    refine ⟨c, ?_⟩
    change (F₁.map Y.subtype).lowerCentralSeries c ≤ ⊥
    rw [← map_lowerCentralSeries, hc, Subgroup.map_bot]
  -- the displacements centralize `Y` modulo the second term
  have hsq : ∀ y ∈ Y, y⁻¹ * σ (σ y) ∈ L₂ := fun y hy =>
    ⟨(⟨y, hy⟩ : Y)⁻¹ * σY (σY ⟨y, hy⟩), disp_mem_fit_two σY (fun y => Subtype.ext (hσ4 y))
      (fun y => Subtype.ext (hNY y y.2)) ⟨y, hy⟩, rfl⟩
  have h₂ : ∃ H : Subgroup G, H.index ≤ costStep m * (b + 1) ∧ (∀ x ∈ H, σ x ∈ H) ∧
      ∃ n, (disp σ H).lowerCentralSeries n ≤ L₂ := by
    refine ⟨H₂, hH₂, hH₂σ, n₂ + 1, ?_⟩
    rw [lowerCentralSeries_succ]
    exact (commutator_mono hn₂ le_rfl).trans (commutator_disp_le σ Y L₂ hsq H₂)
  have h₃ := lift_reduction_mod σ hσ4 hm L₁ L₂ hL₁σ hL₂σ hL₂c h₂
  obtain ⟨H, h1, h2, n, hn⟩ := lift_reduction_mod σ hσ4 hm ⊥ L₁ hbσ hL₁σ hL₁c h₃
  exact ⟨H, h1, h2, (isNilpotent_iff_lowerCentralSeries _).mpr ⟨n, le_bot_iff.mp hn⟩⟩

universe u

/-- For all `m` and `r` there is a bound `b` such that every automorphism `σ` of a finite soluble
group with `σ⁴ = 1`, at most `m` fixed points and at most `r` fixed points has a stable subgroup of
index at most `b` whose displacement subgroup is nilpotent. -/
private theorem exists_reduction (m r : ℕ) : ∃ b : ℕ, ∀ (G : Type u) [Group G] [Finite G]
    [Group.IsSolvable G] (σ : MulAut G), (∀ x, σ (σ (σ (σ x))) = x) →
    Nat.card {x : G // σ x = x} ≤ m → Nat.card {x : G // σ x = x} ≤ r →
    ∃ H : Subgroup G, H.index ≤ b ∧ (∀ x ∈ H, σ x ∈ H) ∧ Group.IsNilpotent (disp σ H) := by
  induction r with
  | zero =>
    refine ⟨0, fun G _ _ _ σ _ _ h => absurd h (Nat.not_le.mpr ?_)⟩
    exact Nat.card_pos_iff.mpr ⟨⟨⟨1, map_one σ⟩⟩, inferInstance⟩
  | succ r ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨costStep m * (costStep m * (costStep m * (b + 1))) + b, ?_⟩
    intro G _ _ _ σ hσ4 hm hr
    by_cases hr' : Nat.card {x : G // σ x = x} ≤ r
    · obtain ⟨H, h1, h2, h3⟩ := hb G σ hσ4 hm hr'
      exact ⟨H, h1.trans (Nat.le_add_left _ _), h2, h3⟩
    · obtain ⟨H, h1, h2, h3⟩ := reduction_succ (r := r) (b := b) σ hσ4 hm
        (le_antisymm hr (Nat.succ_le_of_lt (Nat.not_le.mp hr')))
        (fun N _ hN h => hb (G ⧸ N) (quotientAut σ N hN) (fun c => by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
          simp only [quotientAut_mk, hσ4]) ((card_fixed_quotient_le σ N hN).trans hm) h)
      exact ⟨H, h1.trans (Nat.le_add_right _ _), h2, h3⟩

/-- **Reduction to nilpotent displacement groups.** For every `m` there is a bound `b` such that
every automorphism `σ` of a finite soluble group with `σ⁴ = 1` and at most `m` fixed points has a
stable subgroup `H` of index at most `b` for which the elements `x⁻¹ σ²(x)`, `x ∈ H`, generate a
nilpotent subgroup. -/
theorem nilpotent_reduction_bounded (m : ℕ) : ∃ b : ℕ, ∀ (G : Type u) [Group G] [Finite G]
    [Group.IsSolvable G] (σ : MulAut G), (∀ x, σ (σ (σ (σ x))) = x) →
    Nat.card {x : G // σ x = x} ≤ m →
    ∃ H : Subgroup G, H.index ≤ b ∧ (∀ x ∈ H, σ x ∈ H) ∧ Group.IsNilpotent (disp σ H) := by
  obtain ⟨b, hb⟩ := exists_reduction m m
  exact ⟨b, fun G _ _ _ σ hσ4 hm => hb G σ hσ4 hm hm⟩

end Induction

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.ReductionBound
