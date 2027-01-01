/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Data.List.GetD
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import MathlibExt.GroupTheory.SL2ZVirtuallyFree

/-!
# The congruence kernel of SL₂(ℤ) is free profinite (Kourovka Notebook Problem 3.40)

Kourovka Notebook, Archive of Solved Problems, Problem 3.40 (I. R. Shafarevich; V. P. Platonov): let
`SL₂(ℤ)^` and `SL₂(ℤ)^-` denote the completions of `SL₂(ℤ)` determined by all subgroups of finite
index and all congruence subgroups, respectively, and let `ψ : SL₂(ℤ)^ → SL₂(ℤ)^-` be the natural
homomorphism. Is `Ker ψ` a free profinite group?

## Main statement

* `congruenceKernelFreeProfinite_holds`: the kernel of `ψ` is a free profinite group.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CongruenceKernelFreeProfiniteKourovka3Problem40Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.40 (I. R.
Shafarevich; V. P. Platonov). UnsolvedMath record UM-00700189 (`KOU-3.40`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`SL₂(ℤ)^` is Mathlib's profinite completion `ProfiniteGrp.ProfiniteCompletion.completion` (the limit
of the quotients by normal subgroups of finite index, with the projections of
`ProfiniteGrp.limitCone`). The principal congruence subgroups `Γ(n)` are cofinal among the
congruence subgroups, so `Ker ψ` consists of the elements with trivial image in every `SL₂(ℤ) /
Γ(n)`. Free profinite groups are not in Mathlib; freeness is stated by the universal property on a
family `ι : X → K` converging to `1`, tested against finite groups, which suffices for a profinite
`K` (a closed subgroup of the profinite completion).
-/

open CategoryTheory

/-- The principal congruence subgroup `Γ(n + 1)` of `SL₂(ℤ)` (the kernel of reduction modulo
`n + 1`), as a normal subgroup of finite index. -/
def principalCongruenceSubgroup (n : ℕ) :
    FiniteIndexNormalSubgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) where
  toSubgroup := CongruenceSubgroup.Gamma (n + 1)
  isNormal' := CongruenceSubgroup.Gamma_normal _

/-- The profinite completion `SL₂(ℤ)^`: Mathlib's `ProfiniteGrp.ProfiniteCompletion.completion`,
the limit of the finite quotients `SL₂(ℤ) / N` over the normal subgroups `N` of finite index. -/
noncomputable abbrev profiniteCompletionSL2 : ProfiniteGrp :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Matrix.SpecialLinearGroup (Fin 2) ℤ))

/-- The kernel of the natural map `ψ : SL₂(ℤ)^ → SL₂(ℤ)^-` onto the congruence completion: the
elements whose image in `SL₂(ℤ) / Γ(n + 1)` (under the projection of the limit cone
`ProfiniteGrp.limitCone` that defines the completion) is trivial for every `n`, since the
principal congruence subgroups are cofinal among the congruence subgroups. -/
noncomputable def congruenceKernel : Subgroup profiniteCompletionSL2 :=
  ⨅ n : ℕ, MonoidHom.ker ((ProfiniteGrp.limitCone (ProfiniteGrp.ProfiniteCompletion.diagram
    (GrpCat.of (Matrix.SpecialLinearGroup (Fin 2) ℤ)))).π.app
      (principalCongruenceSubgroup n)).hom.toMonoidHom

/-- Kourovka 3.40 (I. R. Shafarevich; V. P. Platonov): the kernel `K` of the natural homomorphism
from the profinite completion of `SL₂(ℤ)` onto its congruence completion is a free profinite group:
it has a family `ι : X → K` converging to `1` (outside each open neighbourhood of `1` lie only
finitely many `ι x`) such that every map `f : X → Q` into a finite group with `f x = 1` for almost
all `x` extends uniquely to a continuous homomorphism `K → Q` (one with open kernel). For the
profinite group `K`, testing finite groups `Q` suffices. -/
def congruenceKernelFreeProfinite : Prop :=
  ∃ (X : Type) (ι : X → congruenceKernel),
    (∀ U : Set congruenceKernel, IsOpen U → 1 ∈ U → {x | ι x ∉ U}.Finite) ∧
    ∀ (Q : Type) [Group Q] [Finite Q] (f : X → Q), {x | f x ≠ 1}.Finite →
      ∃! φ : congruenceKernel →* Q, IsOpen (φ.ker : Set congruenceKernel) ∧ ∀ x, φ (ι x) = f x

end MathlibExt.GroupTheory.CongruenceKernelFreeProfiniteKourovka3Problem40Wanted

end

namespace MathlibExt.GroupTheory.CongruenceKernelFreeProfiniteKourovka3Problem40Wanted

open CategoryTheory CongruenceSubgroup
open scoped MatrixGroups commutatorElement

section CongruenceSubgroups

/-- A matrix `γ` lies in `Γ(N)` if and only if `N` divides every entry of `γ - 1`. -/
private theorem mem_gamma_iff {N : ℕ} {g : SL(2, ℤ)} :
    g ∈ Gamma N ↔
      (N : ℤ) ∣ g 0 0 - 1 ∧ (N : ℤ) ∣ g 0 1 ∧ (N : ℤ) ∣ g 1 0 ∧ (N : ℤ) ∣ g 1 1 - 1 := by
  simp only [Gamma_mem, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one,
    sub_eq_zero]

/-- If `N` divides `M`, then `Γ(M) ≤ Γ(N)`. -/
private theorem gamma_le_of_dvd {M N : ℕ} (h : N ∣ M) : Gamma M ≤ Gamma N := by
  intro g hg
  rw [mem_gamma_iff] at hg ⊢
  have h' : (N : ℤ) ∣ M := Int.natCast_dvd_natCast.mpr h
  exact ⟨h'.trans hg.1, h'.trans hg.2.1, h'.trans hg.2.2.1, h'.trans hg.2.2.2⟩

/-- If `s` and `t` are coprime, then `Γ(Ns) ∩ Γ(Nt) ≤ Γ(Nst)`. -/
private theorem gamma_inf_le {N s t : ℕ} (h : s.Coprime t) :
    Gamma (N * s) ⊓ Gamma (N * t) ≤ Gamma (N * (s * t)) := by
  have key (x : ℤ) (h₁ : ((N * s : ℕ) : ℤ) ∣ x) (h₂ : ((N * t : ℕ) : ℤ) ∣ x) :
      ((N * (s * t) : ℕ) : ℤ) ∣ x := by
    have := lcm_dvd h₁ h₂
    rwa [← Int.coe_lcm, Int.lcm_natCast_natCast, Nat.lcm_mul_left, h.lcm_eq_mul] at this
  intro g hg
  obtain ⟨hg₁, hg₂⟩ := Subgroup.mem_inf.mp hg
  rw [mem_gamma_iff] at hg₁ hg₂
  exact mem_gamma_iff.mpr ⟨key _ hg₁.1 hg₂.1, key _ hg₁.2.1 hg₂.2.1, key _ hg₁.2.2.1 hg₂.2.2.1,
    key _ hg₁.2.2.2 hg₂.2.2.2⟩

/-- For a positive multiple `N` of `6`, the homomorphism `Γ(N) → ℤ/6` that sends a matrix with upper
right entry `N * b` to the class of `b`. -/
private def shift {N : ℕ} (hN : 0 < N) (h6 : 6 ∣ N) : Gamma N →* Multiplicative (ZMod 6) where
  toFun g := Multiplicative.ofAdd (((g : SL(2, ℤ)) 0 1 / (N : ℤ) : ℤ) : ZMod 6)
  map_one' := by simp
  map_mul' g h := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, -, -⟩ := mem_gamma_iff.mp g.2
    obtain ⟨-, ⟨b', hb'⟩, -, ⟨d', hd'⟩⟩ := mem_gamma_iff.mp h.2
    have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have h0 : ((N : ℤ) : ZMod 6) = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff N 6).mpr h6
    have hgh : ((g * h : Gamma N) : SL(2, ℤ)) 0 1 = N * (b + b' + N * (a * b' + b * d')) := by
      rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (h : SL(2, ℤ)) 0 1 * ha + (h : SL(2, ℤ)) 1 1 * hb +
        (1 + N * a) * hb' + N * b * hd'
    rw [← ofAdd_add, hgh, hb, hb', Int.mul_ediv_cancel_left _ hN', Int.mul_ediv_cancel_left _ hN',
      Int.mul_ediv_cancel_left _ hN']
    congr 1
    push_cast at h0 ⊢
    rw [h0]
    ring

/-- The homomorphism `shift` is trivial on `Γ(6N)`. -/
private theorem shift_eq_one {N : ℕ} (hN : 0 < N) (h6 : 6 ∣ N) {g : Gamma N}
    (hg : (g : SL(2, ℤ)) ∈ Gamma (N * 6)) : shift hN h6 g = 1 := by
  obtain ⟨-, ⟨b, hb⟩, -, -⟩ := mem_gamma_iff.mp hg
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  change Multiplicative.ofAdd (((g : SL(2, ℤ)) 0 1 / (N : ℤ) : ℤ) : ZMod 6) = 1
  rw [hb, Nat.cast_mul, mul_assoc, Int.mul_ediv_cancel_left _ hN', ofAdd_eq_one]
  push_cast
  rw [show (6 : ZMod 6) = 0 from rfl, zero_mul]

/-- Let `N` be a positive multiple of `6` and let `s` be positive and even. Then there are
`g, h ∈ Γ(N)` such that `g`, `h` and `g * h` have nontrivial images under `shift` and `⁅⁅f, g⁆, h⁆`
lies in `Γ(Ns)` for every `f ∈ Γ(N)`. -/
private theorem exists_shift_pair {N s : ℕ} (hN : 0 < N) (h6 : 6 ∣ N) (hs : 0 < s) (h2 : 2 ∣ s) :
    ∃ g h : Gamma N, shift hN h6 g ≠ 1 ∧ shift hN h6 h ≠ 1 ∧ shift hN h6 g * shift hN h6 h ≠ 1 ∧
      ∀ f : Gamma N, ((⁅⁅f, g⁆, h⁆ : Gamma N) : SL(2, ℤ)) ∈ Gamma (N * s) := by
  obtain ⟨a, t, ht, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hs.ne'
  have ht' : ¬ 2 ∣ t := ht.not_two_dvd_nat
  have ha : 2 ∣ 2 ^ a := dvd_pow_self 2 <| by
    rintro rfl
    exact ht' (by simpa using h2)
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hT (k : ℕ) : ModularGroup.T ^ ((N * k : ℕ) : ℤ) ∈ Gamma (N * k) := by
    simpa using ModularGroup_T_pow_mem_Gamma ((N * k : ℕ) : ℤ) _ dvd_rfl
  let u (k : ℕ) : Gamma N :=
    ⟨ModularGroup.T ^ ((N * k : ℕ) : ℤ), gamma_le_of_dvd (dvd_mul_right N k) (hT k)⟩
  have hu (k : ℕ) : shift hN h6 (u k) = Multiplicative.ofAdd (k : ZMod 6) := by
    change Multiplicative.ofAdd
      (((ModularGroup.T ^ ((N * k : ℕ) : ℤ) : SL(2, ℤ)) 0 1 / (N : ℤ) : ℤ) : ZMod 6) = _
    have : (ModularGroup.T ^ ((N * k : ℕ) : ℤ) : SL(2, ℤ)) 0 1 = N * k := by
      rw [ModularGroup.coe_T_zpow]
      simp
    rw [this, Int.mul_ediv_cancel_left _ hN', Int.cast_natCast]
  have hne (k : ℕ) (hk : ¬ 6 ∣ k) : Multiplicative.ofAdd (k : ZMod 6) ≠ 1 := by
    rwa [Ne, ofAdd_eq_one, ZMod.natCast_eq_zero_iff]
  refine ⟨u (2 ^ a), u t, ?_, ?_, ?_, fun f => ?_⟩
  · rw [hu]
    refine hne _ fun h => ?_
    have h3 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow ((by decide : 3 ∣ 6).trans h)
    omega
  · rw [hu]
    exact hne _ (by omega)
  · rw [hu, hu, ← ofAdd_add, ← Nat.cast_add]
    exact hne _ (by omega)
  · have h₁ : (Gamma (N * 2 ^ a)).Normal := Gamma_normal _
    have h₂ : (Gamma (N * t)).Normal := Gamma_normal _
    have hf : ((⁅f, u (2 ^ a)⁆ : Gamma N) : SL(2, ℤ)) ∈ Gamma (N * 2 ^ a) :=
      Subgroup.commutator_le_right ⊤ _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top (f : SL(2, ℤ))) (hT _))
    exact gamma_inf_le (Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ht)) (Subgroup.mem_inf.mpr
      ⟨Subgroup.commutator_le_left _ ⊤ (Subgroup.commutator_mem_commutator hf
          (Subgroup.mem_top (u t : SL(2, ℤ)))),
        Subgroup.commutator_le_right ⊤ _ (Subgroup.commutator_mem_commutator
          (Subgroup.mem_top ((⁅f, u (2 ^ a)⁆ : Gamma N) : SL(2, ℤ))) (hT t))⟩)

end CongruenceSubgroups

section FreeBases

/-- If a group `F` with a finite free basis of at least two elements has a subgroup `H` of finite
index with a finite free basis `Y`, then the index of `H` is at most the cardinality of `Y`. -/
private theorem index_le_card_basis {F X Y : Type} [Group F] (b : FreeGroupBasis X F)
    (H : Subgroup F) [H.FiniteIndex] (c : FreeGroupBasis Y H) [Finite X] [Finite Y]
    (hX : 2 ≤ Nat.card X) : H.index ≤ Nat.card Y := by
  classical
  let Bit := Multiplicative (ZMod 2)
  have : Finite Bit := inferInstanceAs (Finite (ZMod 2))
  have hBit : Nat.card Bit = 2 := Nat.card_zmod 2
  let ρ (l : X → F ⧸ H → Bit) : F →* (F ⧸ H → Bit) ⋊[mulAutArrow] F := b.lift fun x => ⟨l x, b x⟩
  have hρ (l) (x : X) : ρ l (b x) = ⟨l x, b x⟩ := congrFun (b.lift.symm_apply_apply _) x
  have hright (l) (g : F) : (ρ l g).right = g := by
    have : SemidirectProduct.rightHom.comp (ρ l) = MonoidHom.id F :=
      b.ext_hom _ _ fun x => by simp [hρ]
    exact DFunLike.congr_fun this g
  -- `C l` restricts to a character of `H`, and it determines `l`.
  let C (l) (g : F) : Bit := (ρ l g).left (g : F ⧸ H)
  have hmul (l) (g h : F) : C l (g * h) = (ρ l g).left ((g * h : F) : F ⧸ H) * C l h := by
    change (ρ l (g * h)).left _ = _
    rw [map_mul, SemidirectProduct.mul_left, Pi.mul_apply, hright]
    congr 1
    change (ρ l h).left ((g⁻¹ * (g * h) : F) : F ⧸ H) = _
    rw [inv_mul_cancel_left]
  have hH (l) (g : F) (h : H) : C l (g * h) = C l g * C l h := by
    rw [hmul]
    exact congrArg (fun ω => (ρ l g).left ω * C l h) (QuotientGroup.mk_mul_of_mem g h.2)
  let Φ (l) : (H →* Bit) × (F ⧸ H → Bit) :=
    (MonoidHom.mk' (fun h => C l h) fun g h => hH l g h, fun ω => C l ω.out)
  have hΦ : Function.Injective Φ := by
    intro l l' h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have hC (g : F) : C l g = C l' g := by
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H g
      have e : g = (g : F ⧸ H).out * (k⁻¹ : H) := by simp [hk]
      rw [e, hH, hH]
      exact congr_arg₂ _ (congrFun h₂ _) (DFunLike.congr_fun h₁ _)
    funext x ω
    have e (m : X → F ⧸ H → Bit) : m x ω * C m ((b x)⁻¹ * ω.out) = C m ω.out := by
      have := hmul m (b x) ((b x)⁻¹ * ω.out)
      rw [mul_inv_cancel_left, QuotientGroup.out_eq', hρ] at this
      exact this.symm
    have := (e l).trans ((hC _).trans (e l').symm)
    rw [hC] at this
    exact mul_right_cancel this
  have : Finite (H →* Bit) := Finite.of_equiv _ c.lift
  have hcard := Nat.card_le_card_of_injective Φ hΦ
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, hBit, ← Nat.card_congr c.lift, Nat.card_fun, hBit,
    ← pow_mul, ← pow_add, Nat.pow_le_pow_iff_right (by norm_num)] at hcard
  change Nat.card (F ⧸ H) ≤ _
  nlinarith

/-- For `N > 0`, the index of `Γ(N)` in `SL₂(ℤ)` is at least `N`. -/
private theorem le_index_gamma (N : ℕ) [NeZero N] : N ≤ (Gamma N).index := by
  let f (i : Fin N) : SL(2, ℤ) ⧸ Gamma N := (ModularGroup.T ^ ((i : ℕ) : ℤ) : SL(2, ℤ))
  have hf : Function.Injective f := by
    intro i j h
    have h' := QuotientGroup.eq.mp h
    rw [← zpow_neg, ← zpow_add, Gamma_mem, ModularGroup.coe_T_zpow] at h'
    have h₁ := h'.2.1
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at h₁
    have := Int.eq_zero_of_abs_lt_dvd h₁ (by rw [abs_lt]; omega)
    exact Fin.ext (by omega)
  exact (Nat.card_fin N).symm.trans_le (Nat.card_le_card_of_injective f hf)

/-- For all positive `n` and all `r`, some positive multiple `N` of `n` is such that `Γ(N)` has a
free basis with at least `r` elements. -/
private theorem exists_large_basis {n : ℕ} (hn : 0 < n) (r : ℕ) :
    ∃ N, 0 < N ∧ n ∣ N ∧ ∃ (Y : Type) (_ : FreeGroupBasis Y (Gamma N)), Nonempty (Fin r ↪ Y) := by
  obtain ⟨F, -, hF, -, -, -, -, hindex, -, ⟨b⟩⟩ :=
    MathlibExt.GroupTheory.SL2ZVirtuallyFreeWanted.sl2ZVirtuallyFree_holds
  let N := 12 * (r + 1) * n
  have hN : NeZero N := ⟨by positivity⟩
  have hle : Gamma N ≤ F := by
    intro g hg
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ :=
      mem_gamma_iff.mp (gamma_le_of_dvd (N := 4) ⟨3 * (r + 1) * n, by simp only [N]; ring⟩ hg)
    push_cast at ha hb hc hd
    exact (hF g).mpr ⟨a, d, 2 * b, 2 * c, by omega, by omega, by omega, by omega⟩
  have : IsFreeGroup F := b.isFreeGroup
  let H := (Gamma N).subgroupOf F
  have hr : r ≤ H.index := by
    have h₁ := le_index_gamma N
    rw [← Subgroup.relIndex_mul_index hle, hindex] at h₁
    change r ≤ (Gamma N).relIndex F
    have h₂ : 12 * (r + 1) ≤ N := Nat.le_mul_of_pos_right _ hn
    omega
  let c := IsFreeGroup.basis H
  refine ⟨N, NeZero.pos N, Dvd.intro_left _ rfl, _, c.map (Subgroup.subgroupOfEquivOfLe hle), ?_⟩
  cases finite_or_infinite (IsFreeGroup.Generators H) with
  | inl h =>
    have := index_le_card_basis b H c (by simp)
    have := Fintype.ofFinite (IsFreeGroup.Generators H)
    exact Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      omega)
  | inr h => exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding _)⟩

end FreeBases

section WreathProducts

/-- Let `T` and `B` be finite, with `B` nonempty, and let `X` have at least `|T| + |B|` elements.
For every map `θ : X → T` there are an injection `u : B → X` and a map `v : B → X` with disjoint
ranges such that `θ ∘ u = θ ∘ v`. -/
private theorem exists_paired_points {X T B : Type} [Finite T] [Finite B] [Nonempty B] {n : ℕ}
    (hn : Nat.card T + Nat.card B ≤ n) (θ : X → T) (e : Fin n ↪ X) :
    ∃ u v : B → X, Function.Injective u ∧ (∀ c d, u c ≠ v d) ∧ ∀ c, θ (u c) = θ (v c) := by
  classical
  have := Fintype.ofFinite T
  have := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hn
  have : Nonempty (Fin n) := ⟨⟨0, by have := Fintype.card_pos (α := B); omega⟩⟩
  let r : T → Fin n := Function.invFun (θ ∘ e)
  have hr (i) : θ (e (r (θ (e i)))) = θ (e i) := Function.invFun_eq (f := θ ∘ e) ⟨i, rfl⟩
  have hcard : Fintype.card B ≤ Fintype.card {i // i ∉ Finset.univ.image r} := by
    have := Finset.card_image_le (s := Finset.univ) (f := r)
    rw [Finset.card_univ] at this
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun c => e (w c), fun c => e (r (θ (e (w c)))),
    fun c d h => w.injective (Subtype.ext (e.injective h)), fun c d h => ?_, fun c => (hr _).symm⟩
  exact (w c).2 (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, (e.injective h).symm⟩)

/-- Let `α : B → A` be a surjection of finite groups, let `J` be a finite group and let `G` have a
free basis with at least `|A × J| + |B|` elements. For all homomorphisms `φ : G → A` and `p : G → J`
there is a homomorphism `ψ : G → B ≀ᵣ J` with three properties: `ψ g` maps to `p g` in `J`; the
function `J → B` of `ψ g` becomes constantly `φ g` in `A`; and for every `c ∈ ker α` the range of
`ψ` contains the function with value `c` at `1` and trivial elsewhere. -/
private theorem exists_wreath_lift {G A B J X : Type} [Group G] [Group A] [Group B] [Group J]
    [Finite A] [Finite B] [Finite J] [DecidableEq J] (α : B →* A) (hα : Function.Surjective α)
    (φ : G →* A) (p : G →* J) (b : FreeGroupBasis X G)
    (e : Fin (Nat.card (A × J) + Nat.card B) ↪ X) :
    ∃ ψ : G →* B ≀ᵣ J, (∀ g, (ψ g).right = p g) ∧ (∀ g j, α ((ψ g).left j) = φ g) ∧
      ∀ c, α c = 1 → ∃ g, ψ g = ⟨Pi.mulSingle 1 c, 1⟩ := by
  classical
  obtain ⟨u, v, hu, huv, hθ⟩ := exists_paired_points le_rfl (fun x => (φ (b x), p (b x))) e
  let w (a : A) (j : J) : B ≀ᵣ J := ⟨fun _ => Function.surjInv hα a, j⟩
  let ψ : G →* B ≀ᵣ J := b.lift <| Function.extend u
    (fun c => w (φ (b (u c))) (p (b (u c))) * ⟨Pi.mulSingle 1 (if α c = 1 then c else 1), 1⟩)
    fun x => w (φ (b x)) (p (b x))
  have hψu (c) : ψ (b (u c)) =
      w (φ (b (u c))) (p (b (u c))) * ⟨Pi.mulSingle 1 (if α c = 1 then c else 1), 1⟩ :=
    (congrFun (b.lift.symm_apply_apply _) (u c)).trans (hu.extend_apply _ _ c)
  have hψ (x) (hx : ¬ ∃ c, u c = x) : ψ (b x) = w (φ (b x)) (p (b x)) :=
    (congrFun (b.lift.symm_apply_apply _) x).trans (Function.extend_apply' _ _ _ hx)
  let α' : B ≀ᵣ J →* A ≀ᵣ J :=
    { toFun x := ⟨α ∘ x.left, x.right⟩
      map_one' := by ext <;> simp
      map_mul' x y := by ext <;> simp }
  let φ' : G →* A ≀ᵣ J :=
    { toFun g := ⟨fun _ => φ g, p g⟩
      map_one' := by ext <;> simp
      map_mul' x y := by ext <;> simp }
  have h : α'.comp ψ = φ' := by
    apply b.ext_hom
    intro x
    by_cases hx : ∃ c, u c = x
    · obtain ⟨c, rfl⟩ := hx
      rw [MonoidHom.comp_apply, hψu]
      ext j
      · by_cases hj : p (b (u c)) = j <;> by_cases hc : α c = 1 <;>
          simp [α', φ', w, Function.surjInv_eq hα, Pi.mulSingle_apply, hc, inv_mul_eq_one, hj]
      · simp [α', φ', w]
    · rw [MonoidHom.comp_apply, hψ x hx]
      ext j <;> simp [α', φ', w, Function.surjInv_eq hα]
  refine ⟨ψ, fun g => congrArg RegularWreathProduct.right (DFunLike.congr_fun h g),
    fun g j => congrFun (congrArg RegularWreathProduct.left (DFunLike.congr_fun h g)) j,
    fun c hc => ⟨(b (v c))⁻¹ * b (u c), ?_⟩⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hθ c)
  rw [map_mul, map_inv, hψu, hψ (v c) fun ⟨d, hd⟩ => huv d c hd, ← h₁, ← h₂, ite_eq_left hc,
    inv_mul_cancel_left]

/-- The commutator in `B ≀ᵣ J` of an element `u` with trivial image in `J` and an element `h`. -/
private theorem wreath_commutator {B J : Type} [Group B] [Group J] {u h : B ≀ᵣ J}
    (hu : u.right = 1) : ⁅u, h⁆ =
      ⟨fun x => u.left x * h.left x * (u.left (h.right⁻¹ * x))⁻¹ * (h.left x)⁻¹, 1⟩ := by
  ext x <;> simp [commutatorElement_def, hu, mul_assoc]

/-- Let `f ∈ B ≀ᵣ J` be the function with value `c` at `1` and trivial elsewhere. If `g`, `h` and
`g * h` have nontrivial images in `J`, then the function of `⁅⁅f, g⁆, h⁆` has value `c` at `1`. -/
private theorem wreath_commutator_left_one {B J : Type} [Group B] [Group J] [DecidableEq J]
    {f g h : B ≀ᵣ J} {c : B} (hf : f = ⟨Pi.mulSingle 1 c, 1⟩) (hg : g.right ≠ 1) (hh : h.right ≠ 1)
    (hgh : g.right * h.right ≠ 1) : (⁅⁅f, g⁆, h⁆).left 1 = c := by
  have hhg : g.right⁻¹ * h.right⁻¹ ≠ 1 := by
    rwa [← mul_inv_rev, Ne, inv_eq_one, mul_eq_one_comm]
  rw [wreath_commutator (wreath_commutator (u := f) (h := g) (by rw [hf]) ▸ rfl),
    wreath_commutator (by rw [hf])]
  simp [hf, hg, hh, hhg]

end WreathProducts

/-- Let `α : B → A` be a surjection of finite groups and let `φ : Γ(N) → A` map every `Γ(N) ∩ Γ(k)`
with `k > 0` onto `A`. Then some multiple `M > 0` of `N` admits a homomorphism `ψ : Γ(M) → B` with
`α ∘ ψ = φ` on `Γ(M)` that maps every `Γ(M) ∩ Γ(k)` with `k > 0` onto `B`. -/
private theorem gamma_embedding {A B : Type} [Group A] [Group B] [Finite B] (α : B →* A)
    (hα : Function.Surjective α) {N : ℕ} (hN : 0 < N) (φ : Gamma N →* A)
    (hφ : ∀ k, 0 < k → ∀ a, ∃ g : Gamma N, (g : SL(2, ℤ)) ∈ Gamma k ∧ φ g = a) :
    ∃ (M : ℕ) (_ : 0 < M) (hNM : N ∣ M) (ψ : Gamma M →* B),
      (∀ g, α (ψ g) = φ (Subgroup.inclusion (gamma_le_of_dvd hNM) g)) ∧
      ∀ k, 0 < k → ∀ b, ∃ g : Gamma M, (g : SL(2, ℤ)) ∈ Gamma k ∧ ψ g = b := by
  classical
  have : Finite A := Finite.of_surjective α hα
  have : Finite (Multiplicative (ZMod 6)) := inferInstanceAs (Finite (ZMod 6))
  obtain ⟨L, hL, hd, X, b, ⟨e⟩⟩ := exists_large_basis (n := 6 * N) (by omega)
    (Nat.card (A × Multiplicative (ZMod 6)) + Nat.card B)
  have h6 : 6 ∣ L := (dvd_mul_right 6 N).trans hd
  have hNL : N ∣ L := (dvd_mul_left N 6).trans hd
  obtain ⟨ψ, hr, hl, hc⟩ := exists_wreath_lift α hα
    (φ.comp (Subgroup.inclusion (gamma_le_of_dvd hNL))) (shift hL h6) b e
  have hLM : L ∣ L * 6 := dvd_mul_right L 6
  let ι : Gamma (L * 6) →* Gamma L := Subgroup.inclusion (gamma_le_of_dvd hLM)
  have hι (g) : (ψ (ι g)).right = 1 := (hr _).trans (shift_eq_one hL h6 g.2)
  let Ψ : Gamma (L * 6) →* B := MonoidHom.mk' (fun g => (ψ (ι g)).left 1) fun g h => by simp [hι]
  have hΨ (g) : α (Ψ g) = φ (Subgroup.inclusion (gamma_le_of_dvd (hNL.trans hLM)) g) := hl (ι g) 1
  refine ⟨L * 6, by omega, hNL.trans hLM, Ψ, hΨ, fun k hk y => ?_⟩
  obtain ⟨g₁, g₂, h₁, h₂, h₁₂, hcomm⟩ :=
    exists_shift_pair hL h6 (s := 6 * k) (by omega) (Dvd.intro (3 * k) (by ring))
  have hM : Gamma (L * (6 * k)) ≤ Gamma (L * 6) := gamma_le_of_dvd ⟨k, by ring⟩
  have hk' : Gamma (L * (6 * k)) ≤ Gamma k := gamma_le_of_dvd ⟨L * 6, by ring⟩
  obtain ⟨g₀, hg₀, hφg₀⟩ := hφ (L * (6 * k)) (by positivity) (α y)
  let g₀' : Gamma (L * 6) := ⟨g₀, hM hg₀⟩
  have hg₀' : α (Ψ g₀') = α y := (hΨ g₀').trans hφg₀
  obtain ⟨f, hf⟩ := hc (y * (Ψ g₀')⁻¹) (by rw [map_mul, map_inv, hg₀', mul_inv_cancel])
  let v : Gamma (L * 6) := ⟨(⁅⁅f, g₁⁆, g₂⁆ : Gamma L), hM (hcomm f)⟩
  have hv : Ψ v = y * (Ψ g₀')⁻¹ := by
    change (ψ ⁅⁅f, g₁⁆, g₂⁆).left 1 = _
    rw [map_commutatorElement, map_commutatorElement]
    exact wreath_commutator_left_one hf (by rwa [hr]) (by rwa [hr]) (by rwa [hr, hr])
  exact ⟨v * g₀', hk' (mul_mem (hcomm f) hg₀), by rw [map_mul, hv, inv_mul_cancel_right]⟩

/-- Every finite embedding problem for the topological group `K` has a surjective solution: for
every surjection `α : B → A` of finite groups and every surjective homomorphism `q : K → A` with
open kernel there is a surjective homomorphism `γ : K → B` with open kernel and `α ∘ γ = q`. -/
private def SolvesEmbeddingProblems (K : Type) [Group K] [TopologicalSpace K] : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite B] (α : B →* A), Function.Surjective α →
    ∀ q : K →* A, IsOpen (q.ker : Set K) → Function.Surjective q →
      ∃ γ : K →* B, IsOpen (γ.ker : Set K) ∧ Function.Surjective γ ∧ ∀ x, α (γ x) = q x

section CongruenceKernel

/-- The projection of the congruence kernel to the finite quotient `SL₂(ℤ) / N`. -/
private noncomputable def proj (N : FiniteIndexNormalSubgroup SL(2, ℤ)) :
    congruenceKernel →* SL(2, ℤ) ⧸ N.toSubgroup where
  toFun x := x.1.1 N
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Elements of the congruence kernel are trivial modulo `Γ(n + 1)`. -/
private theorem proj_principal (n : ℕ) (x : congruenceKernel) :
    proj (principalCongruenceSubgroup n) x = 1 :=
  Subgroup.mem_iInf.mp x.2 n

/-- If `N ≤ N'` and `x` has the image of `g ∈ SL₂(ℤ)` modulo `N`, then it does so modulo `N'`. -/
private theorem proj_of_le {N N' : FiniteIndexNormalSubgroup SL(2, ℤ)} (h : N ≤ N')
    {x : congruenceKernel} {g : SL(2, ℤ)} (hx : proj N x = g) : proj N' x = g := by
  have h' : QuotientGroup.map N.toSubgroup N'.toSubgroup (MonoidHom.id _) (fun _ hy => h hy)
    (proj N x) = proj N' x := x.1.2 (homOfLE h)
  rw [← h', hx]
  rfl

/-- The projections of the congruence kernel to finite quotients of `SL₂(ℤ)` have open kernels. -/
private theorem isOpen_ker_proj (N : FiniteIndexNormalSubgroup SL(2, ℤ)) :
    IsOpen ((proj N).ker : Set congruenceKernel) := by
  have h : Continuous fun x : congruenceKernel => x.1.1 N :=
    (continuous_apply N).comp (continuous_subtype_val.comp continuous_subtype_val)
  have : DiscreteTopology ((ProfiniteGrp.ProfiniteCompletion.diagram
    (GrpCat.of SL(2, ℤ))).obj N) := ⟨rfl⟩
  exact (isOpen_discrete {1}).preimage h

/-- Every open neighbourhood of `1` in the congruence kernel contains the kernel of a projection to
a finite quotient of `SL₂(ℤ)`. -/
private theorem exists_ker_proj_subset {U : Set congruenceKernel} (hU : IsOpen U) (h1 : 1 ∈ U) :
    ∃ N : FiniteIndexNormalSubgroup SL(2, ℤ), ((proj N).ker : Set congruenceKernel) ⊆ U := by
  obtain ⟨V, ⟨W, hW, rfl⟩, rfl⟩ := hU
  obtain ⟨J, u, hu, hJ⟩ := isOpen_pi_iff.mp hW _ h1
  let M : Subgroup SL(2, ℤ) := ⨅ j : J, j.1.toSubgroup
  have hM : M.Normal := Subgroup.normal_iInf_normal fun j => inferInstance
  have hM' : M.FiniteIndex := Subgroup.finiteIndex_iInf fun j => inferInstance
  refine ⟨.ofSubgroup M, fun x hx => hJ fun j hj => ?_⟩
  have h : proj j x = ((1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ j.toSubgroup) :=
    proj_of_le (N := .ofSubgroup M) (iInf_le (fun j : J => j.1.toSubgroup) ⟨j, hj⟩) hx
  change proj j x ∈ u j
  rw [h]
  exact (hu j hj).2

/-- For every `n > 0`, every element of the congruence kernel has the same image in `SL₂(ℤ) / N` as
some element of `Γ(n)`. -/
private theorem exists_mem_gamma_proj_eq (N : FiniteIndexNormalSubgroup SL(2, ℤ)) {n : ℕ}
    (hn : 0 < n) (x : congruenceKernel) : ∃ g ∈ Gamma n, proj N x = (g : SL(2, ℤ)) := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (proj (N ⊓ principalCongruenceSubgroup (n - 1)) x)
  refine ⟨g, ?_, proj_of_le inf_le_left hg.symm⟩
  have h := (proj_of_le inf_le_right hg.symm).symm.trans (proj_principal (n - 1) x)
  have h' : g ∈ Gamma (n - 1 + 1) :=
    (QuotientGroup.eq_one_iff (N := (principalCongruenceSubgroup (n - 1)).toSubgroup) g).mp h
  rwa [Nat.sub_add_cancel hn] at h'

/-- The elements of `SL₂(ℤ)^` with a given image in `SL₂(ℤ) / N` form a closed set. -/
private theorem isClosed_val_eq (N : FiniteIndexNormalSubgroup SL(2, ℤ))
    (c : SL(2, ℤ) ⧸ N.toSubgroup) : IsClosed {x : profiniteCompletionSL2 | x.1 N = c} := by
  let c' : (ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of SL(2, ℤ))).obj N := c
  have h : Continuous fun x : profiniteCompletionSL2 => x.1 N :=
    (continuous_apply N).comp continuous_subtype_val
  exact (isClosed_singleton (x := c')).preimage h

/-- A class in `SL₂(ℤ) / N` that meets every `Γ(n)` with `n > 0` is the image of an element of the
congruence kernel. -/
private theorem exists_proj_eq (N : FiniteIndexNormalSubgroup SL(2, ℤ))
    (c : SL(2, ℤ) ⧸ N.toSubgroup) (hc : ∀ n, 0 < n → ∃ g ∈ Gamma n, (g : SL(2, ℤ)) = c) :
    ∃ x, proj N x = c := by
  let S (m : ℕ) : Set profiniteCompletionSL2 :=
    {x | x.1 N = c} ∩ ⋂ i ∈ Set.Iio m, {x | x.1 (principalCongruenceSubgroup i) = 1}
  have hS (m) : IsClosed (S m) := (isClosed_val_eq N c).inter
    (isClosed_biInter fun i _ => isClosed_val_eq _ 1)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun m => Set.inter_subset_inter_right _
      (Set.biInter_subset_biInter_left fun i (hi : i < m) => Nat.lt_succ_of_lt hi))
    (fun m => by
      obtain ⟨g, hg, hgc⟩ := hc m.factorial m.factorial_pos
      refine ⟨ProfiniteGrp.ProfiniteCompletion.etaFn _ g, hgc, Set.mem_iInter₂.mpr fun i hi => ?_⟩
      exact (QuotientGroup.eq_one_iff g).mpr
        (gamma_le_of_dvd (Nat.dvd_factorial i.succ_pos (Nat.succ_le_of_lt hi)) hg))
    (hS 0).isCompact hS
  rw [Set.mem_iInter] at hx
  exact ⟨⟨x, Subgroup.mem_iInf.mpr fun n =>
    Set.mem_iInter₂.mp (hx (n + 1)).2 n (Nat.lt_succ_self n)⟩, (hx 0).1⟩

/-- For some `n > 0`, the image of `Γ(n)` in `SL₂(ℤ) / N` is contained in that of the congruence
kernel. -/
private theorem exists_level (N : FiniteIndexNormalSubgroup SL(2, ℤ)) :
    ∃ n, 0 < n ∧ ∀ g ∈ Gamma n, ∃ x, proj N x = (g : SL(2, ℤ)) := by
  classical
  have := Fintype.ofFinite (SL(2, ℤ) ⧸ N.toSubgroup)
  have h (c : SL(2, ℤ) ⧸ N.toSubgroup) : ∃ n, 0 < n ∧
      ((∃ g ∈ Gamma n, (g : SL(2, ℤ)) = c) → ∃ x, proj N x = c) := by
    by_cases hc : ∀ n, 0 < n → ∃ g ∈ Gamma n, (g : SL(2, ℤ)) = c
    · exact ⟨1, one_pos, fun _ => exists_proj_eq N c hc⟩
    · push Not at hc
      obtain ⟨n, hn, h⟩ := hc
      exact ⟨n, hn, fun ⟨g, hg, hgc⟩ => (h g hg hgc).elim⟩
  choose n hn h using h
  exact ⟨∏ c, n c, Finset.prod_pos fun c _ => hn c, fun g hg =>
    h _ ⟨g, gamma_le_of_dvd (Finset.dvd_prod_of_mem n (Finset.mem_univ _)) hg, rfl⟩⟩

/-- Every finite embedding problem for the congruence kernel has a surjective solution. -/
private theorem solvesEmbeddingProblems_congruenceKernel :
    SolvesEmbeddingProblems congruenceKernel := by
  intro A B _ _ _ α hα q hq hqs
  obtain ⟨N₁, hN₁⟩ := exists_ker_proj_subset hq (one_mem _)
  obtain ⟨n, hn, hlev⟩ := exists_level N₁
  choose! s hs using hlev
  have hq' {x y} (h : proj N₁ x = proj N₁ y) : q x = q y := by
    have : x⁻¹ * y ∈ q.ker := hN₁ (by simp [h])
    rwa [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
  -- the homomorphism `Γ(n) → A` induced by `q`
  let φ : Gamma n →* A := MonoidHom.mk' (fun g => q (s g)) fun g h => by
    rw [← map_mul]
    exact hq' (by rw [map_mul, hs _ g.2, hs _ h.2, hs _ (g * h).2]; rfl)
  have hφ (g : Gamma n) (x) (hx : proj N₁ x = (g : SL(2, ℤ))) : φ g = q x :=
    hq' ((hs _ g.2).trans hx.symm)
  obtain ⟨M, hM, hnM, ψ, hψ, hψs⟩ := gamma_embedding α hα hn φ fun k hk a => by
    obtain ⟨x, rfl⟩ := hqs a
    obtain ⟨g, hg, hx⟩ := exists_mem_gamma_proj_eq N₁ (n := n * k) (by positivity) x
    exact ⟨⟨g, gamma_le_of_dvd (dvd_mul_right n k) hg⟩, gamma_le_of_dvd (dvd_mul_left k n) hg,
      hφ _ x hx⟩
  have : NeZero M := ⟨hM.ne'⟩
  have hfin : (ψ.ker.map (Gamma M).subtype).FiniteIndex :=
    ⟨by rw [Subgroup.index_map_subtype]
        exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  let N₂ : FiniteIndexNormalSubgroup SL(2, ℤ) :=
    .ofSubgroup (ψ.ker.map (Gamma M).subtype).normalCore
  have hN₂ {g h : Gamma M} (hgh : ((g : SL(2, ℤ)) : SL(2, ℤ) ⧸ N₂.toSubgroup) = (h : SL(2, ℤ))) :
      ψ g = ψ h := by
    obtain ⟨u, hu, hu'⟩ := Subgroup.normalCore_le _ (QuotientGroup.eq.mp hgh)
    have : u = g⁻¹ * h := Subtype.ext hu'
    rwa [this, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hu
  -- the homomorphism `K → B` induced by `ψ`
  have ht (x) : ∃ g : Gamma M, proj N₂ x = (g : SL(2, ℤ)) := by
    obtain ⟨g, hg, hx⟩ := exists_mem_gamma_proj_eq N₂ hM x
    exact ⟨⟨g, hg⟩, hx⟩
  choose t ht using ht
  let γ : congruenceKernel →* B := MonoidHom.mk' (fun x => ψ (t x)) fun x y => by
    rw [← map_mul]
    exact hN₂ (by rw [← ht, map_mul, ht, ht]; rfl)
  have hγ {x} {g : Gamma M} (hx : proj N₂ x = (g : SL(2, ℤ))) : γ x = ψ g :=
    hN₂ ((ht x).symm.trans hx)
  refine ⟨γ, Subgroup.isOpen_mono (fun x hx => ?_) (isOpen_ker_proj N₂), fun b => ?_, fun x => ?_⟩
  · exact (hγ (g := 1) hx).trans (map_one ψ)
  · obtain ⟨k, hk, hlev⟩ := exists_level N₂
    obtain ⟨g, hg, rfl⟩ := hψs k hk b
    obtain ⟨x, hx⟩ := hlev g hg
    exact ⟨x, hγ hx⟩
  · obtain ⟨g, hg, hx⟩ := exists_mem_gamma_proj_eq (N₁ ⊓ N₂) hM x
    rw [hγ (g := ⟨g, hg⟩) (proj_of_le inf_le_right hx), hψ]
    exact hφ _ x (proj_of_le inf_le_left hx)

/-- The group `SL₂(ℤ)` has countably many normal subgroups of finite index. -/
private theorem countable_finiteIndexNormalSubgroup :
    Countable (FiniteIndexNormalSubgroup SL(2, ℤ)) := by
  have : Group.FG SL(2, ℤ) :=
    Group.fg_iff.mpr ⟨_, SpecialLinearGroup.SL2Z_generators, Set.toFinite _⟩
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.countable
  have h (N : FiniteIndexNormalSubgroup SL(2, ℤ)) :
      ∃ S : Finset SL(2, ℤ), Subgroup.closure (S : Set SL(2, ℤ)) = N.toSubgroup := by
    obtain ⟨S, hS, hfin⟩ := (Subgroup.fg_iff _).mp
      ((Group.fg_iff_subgroup_fg _).mp N.toSubgroup.fg_of_index_ne_zero)
    exact ⟨hfin.toFinset, by simpa using hS⟩
  choose S hS using h
  exact Function.Injective.countable (f := S) fun N N' h =>
    FiniteIndexNormalSubgroup.toSubgroup_injective (by simp only [← hS, h])

end CongruenceKernel

section ConvergingBases

variable {K : Type} [Group K] [TopologicalSpace K]

/-- An open normal subgroup `V` of `K` and a sequence `f` in `K` that has almost all its terms in
`V` and generates `K` modulo `V`. -/
private structure Stage (K : Type) [Group K] [TopologicalSpace K] where
  V : Subgroup K
  normal : V.Normal
  isOpen : IsOpen (V : Set K)
  f : ℕ → K
  finite : {n | f n ∉ V}.Finite
  sup_eq : Subgroup.closure (Set.range f) ⊔ V = ⊤

variable [IsTopologicalGroup K] [CompactSpace K]

/-- For every stage `s` and every open normal subgroup `W`, there is a stage whose subgroup lies in
`s.V` and in `W` and whose sequence agrees with that of `s` modulo `s.V`. -/
private theorem Stage.exists_le (s : Stage K) {W : Subgroup K} (hW : W.Normal)
    (hWo : IsOpen (W : Set K)) :
    ∃ t : Stage K, t.V ≤ s.V ∧ t.V ≤ W ∧ ∀ n, (s.f n)⁻¹ * t.f n ∈ s.V := by
  classical
  have := s.normal
  let V := s.V ⊓ W
  have hV : IsOpen (V : Set K) := s.isOpen.inter hWo
  have : Finite (K ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  -- `c` runs through representatives of the cosets of `V` in `s.V`.
  let r := Nat.card (K ⧸ V)
  let e : K ⧸ V ≃ Fin r := Finite.equivFin _
  let c (i : ℕ) : K := if h : i < r then
    if (e.symm ⟨i, h⟩).out ∈ s.V then (e.symm ⟨i, h⟩).out else 1 else 1
  have hc (i) : c i ∈ s.V := by
    dsimp only [c]
    split_ifs with h₁ h₂
    exacts [h₂, one_mem _, one_mem _]
  have hc' (i) (hi : r ≤ i) : c i = 1 := dite_eq_right hi.not_gt
  have hcv (v) (hv : v ∈ s.V) : ∃ i, (c i)⁻¹ * v ∈ V := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul V v
    have hu' : (v : K ⧸ V).out ∈ s.V := hu ▸ mul_mem hv u.2.1
    have : c (e (v : K ⧸ V)) = (v : K ⧸ V).out := by simp [c, hu']
    exact ⟨e (v : K ⧸ V), by simp [this, hu]⟩
  obtain ⟨m, hm⟩ := s.finite.bddAbove
  let f (n : ℕ) : K := if n ≤ m then s.f n else c (n - (m + 1))
  have hf (n) : (s.f n)⁻¹ * f n ∈ s.V := by
    dsimp only [f]
    split_ifs with h
    · simp
    · exact mul_mem (inv_mem (not_not.mp fun h' => h (hm h'))) (hc _)
  have hle : s.V ≤ Subgroup.closure (Set.range f) ⊔ V := fun v hv => by
    obtain ⟨i, hi⟩ := hcv v hv
    have hfi : f (m + 1 + i) = c i := by simp [f, show ¬ m + 1 + i ≤ m by omega]
    have := Subgroup.mul_mem_sup
      (Subgroup.subset_closure (Set.mem_range_self (f := f) (m + 1 + i))) hi
    rwa [hfi, mul_inv_cancel_left] at this
  refine ⟨⟨V, inferInstance, hV, f, (Set.finite_le_nat (m + r)).subset fun n hn => ?_, ?_⟩,
    inf_le_left, inf_le_right, hf⟩
  · by_contra h
    have hn' : m + r < n := not_le.mp h
    refine hn ?_
    rw [show f n = 1 by simp [f, show ¬ n ≤ m by omega, hc' (n - (m + 1)) (by omega)]]
    exact one_mem _
  · rw [eq_top_iff, ← s.sup_eq, sup_le_iff, Subgroup.closure_le]
    refine ⟨?_, hle⟩
    rintro _ ⟨n, rfl⟩
    have := mul_mem (Subgroup.mem_sup_left (T := V) (Subgroup.subset_closure
      (Set.mem_range_self (f := f) n))) (hle (inv_mem (hf n)))
    simpa using this

/-- Let every finite embedding problem for `K` have a surjective solution, and let `g` be a sequence
in a finite group `Q` with almost all terms trivial. For every stage `s` there are a stage `t`,
whose subgroup lies in `s.V` and whose sequence agrees with that of `s` modulo `s.V`, and a
homomorphism `K → Q` that is trivial on `t.V` and maps the sequence of `t` to `g`. -/
private theorem Stage.exists_hom (hK : SolvesEmbeddingProblems K) (s : Stage K) {Q : Type} [Group Q]
    [Finite Q] (g : ℕ → Q) (hg : {n | g n ≠ 1}.Finite) :
    ∃ t : Stage K, t.V ≤ s.V ∧ (∀ n, (s.f n)⁻¹ * t.f n ∈ s.V) ∧
      ∃ h : K →* Q, t.V ≤ h.ker ∧ ∀ n, h (t.f n) = g n := by
  have := s.normal
  have : Finite (K ⧸ s.V) := Subgroup.quotient_finite_of_isOpen _ s.isOpen
  let a (n : ℕ) : (K ⧸ s.V) × Q := (s.f n, g n)
  let B : Subgroup ((K ⧸ s.V) × Q) := Subgroup.closure (Set.range a)
  let b (n : ℕ) : B := ⟨a n, Subgroup.subset_closure (Set.mem_range_self n)⟩
  let q := QuotientGroup.mk' s.V
  let α : B →* K ⧸ s.V := (MonoidHom.fst _ _).comp B.subtype
  have hα : Function.Surjective α := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← MonoidHom.range_eq_top.mpr
      (QuotientGroup.mk'_surjective s.V), MonoidHom.range_eq_map, ← s.sup_eq, Subgroup.map_sup,
      sup_le_iff, MonoidHom.map_closure, Subgroup.closure_le]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨b n, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨1, ((QuotientGroup.eq_one_iff v).mpr hv).symm⟩
  obtain ⟨γ, hγo, hγs, hγ⟩ := hK _ _ α hα q (by rw [QuotientGroup.ker_mk']; exact s.isOpen)
    (QuotientGroup.mk'_surjective _)
  choose f hf using fun n => hγs (b n)
  refine ⟨⟨γ.ker, inferInstance, hγo, f, (s.finite.union hg).subset fun n hn => ?_, ?_⟩,
    fun x hx => ?_, fun n => ?_, (MonoidHom.snd _ _).comp (B.subtype.comp γ), fun x hx => ?_,
    fun n => ?_⟩
  · by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    refine hn ((hf n).trans (Subtype.ext (Prod.ext ?_ h.2)))
    exact (QuotientGroup.eq_one_iff _).mpr h.1
  · have hb : Subgroup.closure (Set.range b) = ⊤ := by
      rw [← Subgroup.closure_closure_coe_preimage (k := Set.range a)]
      congr 1
      ext x
      exact exists_congr fun n => Subtype.ext_iff
    rw [← Subgroup.comap_map_eq, MonoidHom.map_closure, ← Set.range_comp,
      show γ ∘ f = b from funext hf, hb, Subgroup.comap_top]
  · rw [← QuotientGroup.eq_one_iff]
    change q x = 1
    rw [← hγ, MonoidHom.mem_ker.mp hx, map_one]
  · rw [← QuotientGroup.eq]
    change _ = q (f n)
    rw [← hγ, hf]
    rfl
  · change (γ x).1.2 = 1
    rw [MonoidHom.mem_ker.mp hx]
    rfl
  · change (γ (f n)).1.2 = _
    rw [hf]

/-- Let `K` be a compact group for which every finite embedding problem has a surjective solution
and whose neighbourhoods of `1` each contain one of countably many open normal subgroups `W i`. Then
`K` has a sequence `ι` converging to `1` such that every sequence `f` in a finite group `Q` with
almost all terms trivial is `φ ∘ ι` for a unique homomorphism `φ : K → Q` with open kernel. -/
private theorem exists_converging_basis (hK : SolvesEmbeddingProblems K) (W : ℕ → Subgroup K)
    (hWn : ∀ i, (W i).Normal) (hWo : ∀ i, IsOpen (W i : Set K))
    (hW : ∀ U : Set K, IsOpen U → 1 ∈ U → ∃ i, (W i : Set K) ⊆ U) :
    ∃ ι : ℕ → K, (∀ U : Set K, IsOpen U → 1 ∈ U → {n | ι n ∉ U}.Finite) ∧
      ∀ (Q : Type) [Group Q] [Finite Q] (f : ℕ → Q), {n | f n ≠ 1}.Finite →
        ∃! φ : K →* Q, IsOpen (φ.ker : Set K) ∧ ∀ n, φ (ι n) = f n := by
  -- `e` lists the finite sequences in the groups `Perm (Fin m)`, extended by `1`.
  let E := Σ m : ℕ, List (Equiv.Perm (Fin m))
  obtain ⟨e, he⟩ := exists_surjective_nat E
  have hstep (s : Stage K) (i : ℕ) : ∃ t : Stage K, t.V ≤ s.V ∧ t.V ≤ W i ∧
      (∀ n, (s.f n)⁻¹ * t.f n ∈ s.V) ∧
      ∃ h : K →* Equiv.Perm (Fin (e i).1), t.V ≤ h.ker ∧ ∀ n, h (t.f n) = (e i).2.getD n 1 := by
    obtain ⟨t, h₁, h₂, h₃⟩ := s.exists_le (hWn i) (hWo i)
    obtain ⟨u, k₁, k₂, k₃⟩ := t.exists_hom hK (fun n => (e i).2.getD n 1)
      ((Set.finite_lt_nat (e i).2.length).subset fun n hn =>
        not_le.mp fun h => hn (List.getD_eq_default _ _ h))
    exact ⟨u, k₁.trans h₁, k₁.trans h₂, fun n => by
      simpa [mul_assoc] using mul_mem (h₃ n) (h₁ (k₂ n)), k₃⟩
  choose next hV hVW hf hh using hstep
  let s₀ : Stage K := ⟨⊤, inferInstance, isOpen_univ, fun _ => 1, by simp, by simp⟩
  let s (i : ℕ) : Stage K := Nat.rec s₀ (fun i t => next t i) i
  have hanti (i) : (s (i + 1)).V ≤ (s i).V := hV (s i) i
  have hs (i n) : ((s i).f n)⁻¹ * (s (i + 1)).f n ∈ (s i).V := hf (s i) i n
  have hι (n : ℕ) : ∃ x, ∀ i, ((s i).f n)⁻¹ * x ∈ (s i).V := by
    let C (i : ℕ) : Set K := {x | ((s i).f n)⁻¹ * x ∈ (s i).V}
    have hC (i) : IsClosed (C i) :=
      ((s i).V.isClosed_of_isOpen (s i).isOpen).preimage (continuous_const_mul _)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun i x hx => by simpa [C, mul_assoc] using mul_mem (hs i n) (hanti i hx))
      (fun i => ⟨(s i).f n, by simp [C]⟩) (hC 0).isCompact hC
    exact ⟨x, Set.mem_iInter.mp hx⟩
  choose ι hι using hι
  have hsup (i) : Subgroup.closure (Set.range ι) ⊔ (s i).V = ⊤ := by
    rw [eq_top_iff, ← (s i).sup_eq, sup_le_iff, Subgroup.closure_le]
    refine ⟨?_, le_sup_right⟩
    rintro _ ⟨n, rfl⟩
    have := Subgroup.mul_mem_sup (Subgroup.subset_closure (Set.mem_range_self (f := ι) n))
      (inv_mem (hι n i))
    simpa using this
  have hhom (x : E) : ∃ i, ∃ h : K →* Equiv.Perm (Fin x.1), (s (i + 1)).V ≤ h.ker ∧
      ∀ n, h ((s (i + 1)).f n) = x.2.getD n 1 := by
    obtain ⟨i, rfl⟩ := he x
    exact ⟨i, hh (s i) i⟩
  refine ⟨ι, fun U hU h1 => ?_, fun Q _ _ f hfin => existsUnique_of_exists_of_unique ?_ ?_⟩
  · obtain ⟨i, hi⟩ := hW U hU h1
    refine (s (i + 1)).finite.subset fun n hn h => hn (hi (hVW (s i) i ?_))
    simpa using mul_mem h (hι n (i + 1))
  · obtain ⟨m, κ, hκ⟩ : ∃ (m : ℕ) (κ : Q →* Equiv.Perm (Fin m)), Function.Injective κ :=
      ⟨_, (Finite.equivFin Q).permCongrHom.toMonoidHom.comp (MulAction.toPermHom Q Q),
        (Finite.equivFin Q).permCongrHom.injective.comp MulAction.toPerm_injective⟩
    obtain ⟨k, hk⟩ := hfin.bddAbove
    obtain ⟨i, h, hker, hh⟩ := hhom ⟨m, (List.range (k + 1)).map fun n => κ (f n)⟩
    have hhι (n) : h (ι n) = κ (f n) := by
      have h₁ : h (ι n) = h ((s (i + 1)).f n) := by
        rw [eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul]
        exact hker (hι n (i + 1))
      rw [h₁, hh]
      by_cases hn : n < k + 1
      · simp [hn]
      · have : f n = 1 := not_not.mp fun h => hn (Nat.lt_succ_of_le (hk h))
        rw [List.getD_eq_default _ _ (by simpa using hn), this, map_one]
    have hrange (x) : h x ∈ κ.range := by
      have : (⊤ : Subgroup K) ≤ κ.range.comap h := by
        rw [← hsup (i + 1), sup_le_iff, Subgroup.closure_le]
        refine ⟨?_, fun x hx => ⟨1, by rw [map_one, MonoidHom.mem_ker.mp (hker hx)]⟩⟩
        rintro _ ⟨n, rfl⟩
        exact ⟨f n, (hhι n).symm⟩
      exact this (Subgroup.mem_top x)
    choose φ hφ using hrange
    exact ⟨MonoidHom.mk' φ fun x y => hκ (by rw [map_mul, hφ, hφ, hφ, map_mul]),
      Subgroup.isOpen_mono (fun x hx => hκ ((hφ x).trans ((hker hx).trans (map_one κ).symm)))
        (s (i + 1)).isOpen, fun n => hκ ((hφ _).trans (hhι n))⟩
  · rintro φ ψ ⟨hφ, hφι⟩ ⟨hψ, hψι⟩
    obtain ⟨i, hi⟩ := hW _ (hφ.inter hψ) ⟨one_mem _, one_mem _⟩
    have : (⊤ : Subgroup K) ≤ φ.eqLocus ψ := by
      rw [← hsup (i + 1), sup_le_iff, Subgroup.closure_le]
      refine ⟨?_, fun x hx => ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact (hφι n).trans (hψι n).symm
      · obtain ⟨h₁, h₂⟩ := hi (hVW (s i) i hx)
        exact (MonoidHom.mem_ker.mp h₁).trans (MonoidHom.mem_ker.mp h₂).symm
    exact MonoidHom.ext fun x => this (Subgroup.mem_top x)

end ConvergingBases

/--
Resolved true: the Kourovka Archive answers 3.40 "Yes, it is", citing Mel'nikov (Soviet Math. Dokl.
17 (1976)): the kernel of the natural map from the profinite completion of `SL₂(ℤ)` to its
congruence completion is a free profinite group. Source: E. I. Khukhro and V. D. Mazurov (eds.),
Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026),
Archive of Solved Problems, Problem 3.40 (I. R. Shafarevich; V. P. Platonov); resolution: O. V.
Mel'nikov, Soviet Math. Dokl. 17 (1976), 867-870, Kourovka Archive, Problem 3.40: Yes, it is,
https://arxiv.org/abs/1401.0300v49.
-/
public theorem congruenceKernelFreeProfinite_holds : congruenceKernelFreeProfinite := by
  have hK : IsClosed (congruenceKernel : Set profiniteCompletionSL2) := by
    rw [congruenceKernel, Subgroup.coe_iInf]
    exact isClosed_iInter fun n => isClosed_val_eq (principalCongruenceSubgroup n) 1
  have : CompactSpace congruenceKernel := isCompact_iff_compactSpace.mp hK.isCompact
  have := countable_finiteIndexNormalSubgroup
  have : Nonempty (FiniteIndexNormalSubgroup SL(2, ℤ)) := ⟨principalCongruenceSubgroup 0⟩
  obtain ⟨N, hN⟩ := exists_surjective_nat (FiniteIndexNormalSubgroup SL(2, ℤ))
  obtain ⟨ι, hι⟩ := exists_converging_basis solvesEmbeddingProblems_congruenceKernel
    (fun i => (proj (N i)).ker) (fun _ => inferInstance) (fun _ => isOpen_ker_proj _)
    fun U hU h1 => by
      obtain ⟨M, hM⟩ := exists_ker_proj_subset hU h1
      obtain ⟨i, rfl⟩ := hN M
      exact ⟨i, hM⟩
  exact ⟨ℕ, ι, hι⟩

end MathlibExt.GroupTheory.CongruenceKernelFreeProfiniteKourovka3Problem40Wanted
