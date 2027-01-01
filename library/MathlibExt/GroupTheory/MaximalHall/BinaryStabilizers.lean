/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MaximalHall.BinaryOrbits
public import MathlibExt.GroupTheory.MaximalHall.PrimeDegree
public import Mathlib.LinearAlgebra.Transvection.Basic
import MathlibExt.Combinatorics.Enumerative.SubspaceCount
import Mathlib.Algebra.Module.Submodule.Pointwise

/-!
# Subspace and point stabilizers over the binary field

In dimension five we count the orbit of a subspace by its dimension.
When the stabilizer of a nonzero vector has order divisible by five, we use
the fixed points of a Sylow 5-subgroup to study the kernel of the action on
the quotient by the fixed line.
-/

namespace MaximalHall

open Module MulAction Submodule
open scoped Pointwise
local notation "F" => ZMod 2
local instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {V : Type*} [AddCommGroup V] [Module F V] [Finite V]

/-- In a binary space of dimension five, a maximal subgroup of the general
linear group stabilizing a nonzero proper subspace has index 31 or 155. -/
public theorem reducible_index (dim : finrank F V = 5)
    (H : Subgroup (V ≃ₗ[F] V)) (h : IsCoatom H) (W : Submodule F V)
    (stable : ∀ g : H, ∀ x ∈ W, g • x ∈ W) (hb : W ≠ ⊥) (ht : W ≠ ⊤) :
    H.index = 31 ∨ H.index = 155 := by
  classical
  let S := stabilizer (V ≃ₗ[F] V) W
  have he : orbit (V ≃ₗ[F] V) W = {U : Submodule F V | finrank F U = finrank F W} := by
    ext U
    constructor
    · rintro ⟨g, rfl⟩
      exact (g.submoduleMap W).finrank_eq.symm
    · intro hu
      let e := LinearEquiv.ofFinrankEq (R := F) W U (Eq.symm hu)
      obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
      refine ⟨g, ?_⟩
      change W.map g.toLinearMap = U
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact (hg ⟨x, hx⟩) ▸ (e ⟨x, hx⟩).property
      · intro y hy
        obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
        exact ⟨x, x.2, (hg x).symm.trans (congrArg Subtype.val hx)⟩
  have idx : S.index = 31 ∨ S.index = 155 := by
    have h₁ : finrank F W ≠ 0 := mt Submodule.finrank_eq_zero.mp hb
    have h₂ := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
    rw [finrank_top, dim] at h₂
    unfold S
    rw [index_stabilizer, he, ← Nat.card_coe_set_eq]
    have eq := Submodule.card_submodule_finrank_eq_gaussBinom F V (finrank F W)
    rw [dim, Nat.card_zmod] at eq
    erw [eq]
    have : 1 ≤ finrank F W := by omega
    interval_cases finrank F W <;> decide +kernel
  have le : H ≤ S := by
    intro g hg
    change W.map g.toLinearMap = W
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact stable ⟨g, hg⟩ x hx
    · intro y hy
      exact ⟨g.symm y, stable (⟨g, hg⟩ : H)⁻¹ y hy, g.apply_symm_apply y⟩
  rcases le.eq_or_lt with rfl | lt
  · exact idx
  · have : S.index = 1 := Subgroup.index_eq_one.mpr (h.2 S lt)
    omega

section Fixed

variable {P : Type*} [Group P] [DistribMulAction P V]

omit [Finite V] [Module F V] in
private def fixedAdd (P : Type*) [Group P] [DistribMulAction P V] : AddSubgroup V where
  carrier := fixedPoints P V
  zero_mem' := fun g => smul_zero g
  add_mem' := fun {x y} hx hy g => by rw [smul_add, hx g, hy g]
  neg_mem' := fun {x} hx g => by rw [smul_neg, hx g]

omit [Module F V] in
private theorem fixed_count (hp : IsPGroup 5 P) (hc : Nat.card V = 16 ∨ Nat.card V = 32)
    (S : AddSubgroup V) (hs : S ≠ ⊤) (stable : ∀ g : P, ∀ x ∈ S, g • x ∈ S)
    (contains : fixedAdd P ≤ S) : Nat.card S = Nat.card V % 5 := by
  let A : SubMulAction P V := ⟨S, fun g _ hx => stable g _ hx⟩
  have he : Nat.card (fixedPoints P A) = Nat.card (fixedPoints P V) := by
    let f : fixedPoints P A → fixedPoints P V := fun x =>
      ⟨x.val.val, fun g => congrArg Subtype.val (x.property g)⟩
    apply Nat.card_congr (Equiv.ofBijective f ?_)
    constructor
    · exact fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : fixedPoints P V => z.val) h))
    · exact fun x => ⟨⟨⟨x.val, contains x.2⟩, fun g => Subtype.ext (x.2 g)⟩, rfl⟩
  have hm := hp.card_modEq_card_fixedPoints A
  rw [he] at hm
  have hmod : Nat.card S % 5 = Nat.card V % 5 :=
    hm.trans (hp.card_modEq_card_fixedPoints V).symm
  have hd : Nat.card S ∣ Nat.card V := ⟨S.index, S.card_mul_index.symm⟩
  have hn : Nat.card S ≠ Nat.card V := mt (AddSubgroup.eq_top_of_card_eq S) hs
  have hle := Nat.le_of_dvd Nat.card_pos hd
  have small : ∀ n : Fin 33, ∀ m ∈ ({16, 32} : Finset ℕ),
      n.val ∣ m → n.val ≠ m → n.val % 5 = m % 5 → n.val = m % 5 := by decide +kernel
  exact small ⟨Nat.card S, by omega⟩ (Nat.card V) (by simpa using hc) hd hn hmod

omit [Module F V] in
private theorem fixed_small [FaithfulSMul P V] [Nontrivial P] (hp : IsPGroup 5 P)
    (hc : Nat.card V = 16 ∨ Nat.card V = 32) :
    Nat.card (fixedAdd P : AddSubgroup V) = Nat.card V % 5 := by
  refine fixed_count hp hc _ ?_ ?_ le_rfl
  · intro h
    obtain ⟨g, hg⟩ := exists_ne (1 : P)
    apply hg
    apply eq_of_smul_eq_smul (α := V)
    intro x
    have hx : x ∈ (fixedAdd P : AddSubgroup V) := by rw [h]; trivial
    exact (hx g).trans (one_smul P x).symm
  · intro g x hx
    rw [show g • x = x from hx g]
    exact hx

end Fixed

private instance finiteLinear : Finite (V ≃ₗ[F] V) :=
  Finite.of_injective (fun g : V ≃ₗ[F] V => (g : V → V)) (fun _ _ h => LinearEquiv.ext (congrFun h))

/-- In a binary space of order 16 no subgroup of the linear group has order 160. -/
public theorem no_subgroup_160 (hc : Nat.card V = 16) (H : Subgroup (V ≃ₗ[F] V)) :
    Nat.card H ≠ 160 := by
  intro h
  obtain ⟨N, hn, hne, hp⟩ := normal_two_of_card h
  let P : Sylow 5 H := default
  have : Nontrivial P := (P : Subgroup H).nontrivial_iff_ne_bot.mpr
    (P.ne_bot_of_dvd_card (by rw [h]; decide))
  have sz : Nat.card (fixedAdd P : AddSubgroup V) = 1 :=
    (fixed_small P.isPGroup (Or.inl hc)).trans (by rw [hc])
  have eq : (fixedAdd P : AddSubgroup V) = ⊥ := AddSubgroup.eq_bot_of_card_eq _ sz
  have proper : (fixedAdd N : AddSubgroup V) ≠ ⊤ := by
    intro he
    apply hne
    apply bot_unique
    intro g hg
    rw [Subgroup.mem_bot]
    apply eq_of_smul_eq_smul (α := V)
    intro x
    have hx : x ∈ (fixedAdd N : AddSubgroup V) := by rw [he]; trivial
    exact (hx ⟨g, hg⟩).trans (one_smul H x).symm
  have stable (g : P) (x : V) (hx : x ∈ (fixedAdd N : AddSubgroup V)) :
      g • x ∈ (fixedAdd N : AddSubgroup V) := by
    intro n
    have hn' := hx (⟨_, hn.conj_mem _ n.property g.val⁻¹⟩ : N)
    change (g.val⁻¹ * n.val * (g.val⁻¹)⁻¹) • x = x at hn'
    change n.val • g.val • x = g.val • x
    simpa [mul_smul] using congrArg (fun z : V => g.val • z) hn'
  have card := fixed_count P.isPGroup (Or.inl hc) _ proper stable (by rw [eq]; exact bot_le)
  rw [hc] at card
  have bot := AddSubgroup.eq_bot_of_card_eq _ card
  obtain ⟨b, hb, hne⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point V
    (by rw [hc]; decide) (show (0 : V) ∈ fixedPoints N V from fun g => smul_zero g)
  change b ∈ (fixedAdd N : AddSubgroup V) at hb
  rw [bot, AddSubgroup.mem_bot] at hb
  exact hne hb.symm

open LinearEquiv (transvection)

omit [Finite V] in
private theorem conjugate_shear {x : V} {f : Dual F V} (hf : f x = 0)
    (g : V ≃ₗ[F] V) {y : V} (hy : g y = x) :
    g⁻¹ * transvection hf * g =
      transvection (show (f.comp g.toLinearMap) y = 0 from (congrArg f hy).trans hf) := by
  ext z
  change g.symm (g z + f (g z) • x) = z + f (g z) • y
  rw [← hy, map_add, map_smul, g.symm_apply_apply, g.symm_apply_apply]

omit [Finite V] in
private def shears (H : Subgroup (V ≃ₗ[F] V)) (x : V) : Submodule F (Dual F V) where
  carrier := {f | ∃ h : f x = 0, transvection h ∈ H}
  zero_mem' := ⟨rfl, by rw [LinearEquiv.transvection.of_left_eq_zero]; exact H.one_mem⟩
  add_mem' := by
    rintro f g ⟨hf, h⟩ ⟨hg, k⟩
    refine ⟨by simp [hf, hg], ?_⟩
    rw [← LinearEquiv.transvection.trans_of_right_eq hf hg]
    exact H.mul_mem h k
  smul_mem' := by
    rintro a f hf
    rcases (show ∀ a : F, a = 0 ∨ a = 1 by decide) a with rfl | rfl
    · rw [zero_smul]
      exact ⟨rfl, by rw [LinearEquiv.transvection.of_left_eq_zero]; exact H.one_mem⟩
    · rwa [one_smul]

-- If one shear is missing then the common fixed space of the available shears
-- cannot be just the fixed line. The fixed point count forces it to be all of V.
private theorem no_shears (hc : Nat.card V = 32) (H : Subgroup (V ≃ₗ[F] V)) {x : V}
    (hx : x ≠ 0) (hd : 5 ∣ Nat.card (stabilizer H x))
    (missing : ∃ f : Dual F V, ∃ h : f x = 0, transvection h ∉ H) :
    shears H x = ⊥ := by
  let P : Sylow 5 (stabilizer H x) := default
  have : Nontrivial P := (P : Subgroup (stabilizer H x)).nontrivial_iff_ne_bot.mpr
    (P.ne_bot_of_dvd_card hd)
  let L := F ∙ x
  let S := (shears H x).dualCoannihilator
  have hl : Nat.card L = 2 := (Nat.card_congr
    (LinearEquiv.toSpanNonzeroSingleton F V x hx).symm.toEquiv).trans (Nat.card_zmod _)
  have inc : L ≤ S := by
    rw [show L = F ∙ x from rfl, span_singleton_le_iff_mem]
    exact (mem_dualCoannihilator _).mpr fun _ hf => hf.choose
  have hfix : L.toAddSubgroup = fixedAdd P := by
    have sz := fixed_small P.isPGroup (Or.inr hc)
    rw [hc] at sz
    refine AddSubgroup.eq_of_le_of_card_ge ?_ (by change _ ≤ Nat.card L; omega)
    intro v hv g
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp (show v ∈ L from hv)
    change g.val.val.val (a • x) = a • x
    rw [map_smul, show g.val.val.val x = x from g.val.property]
  have stable (g : P) (v : V) (hv : v ∈ S) : g • v ∈ S := by
    apply (mem_dualCoannihilator _).mpr
    intro f hf
    let a := g.val.val.val
    have ha : a x = x := g.val.property
    have h : a ∈ H := g.val.val.property
    obtain ⟨hfx, hmem⟩ := hf
    have ht := H.mul_mem (H.mul_mem (H.inv_mem h) hmem) h
    rw [conjugate_shear hfx a ha] at ht
    exact (mem_dualCoannihilator _).mp hv (f.comp a.toLinearMap) ⟨_, ht⟩
  have top : S.toAddSubgroup = ⊤ := by
    by_contra hne
    have eq := fixed_count P.isPGroup (Or.inr hc) S.toAddSubgroup hne stable
      (by rw [← hfix]; exact inc)
    rw [hc] at eq
    have e : L.toAddSubgroup = S.toAddSubgroup :=
      AddSubgroup.eq_of_le_of_card_ge inc (by change _ ≤ Nat.card L; omega)
    have el : L = S := by exact SetLike.ext fun z => SetLike.ext_iff.mp e z
    obtain ⟨f, hf, hmiss⟩ := missing
    have mem : f ∈ S.dualAnnihilator := by
      rw [← el, mem_dualAnnihilator]
      intro v hv
      obtain ⟨a, rfl⟩ := mem_span_singleton.mp hv
      simp [hf]
    unfold S at mem
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at mem
    exact hmiss mem.choose_spec
  apply bot_unique
  intro f hf
  rw [Submodule.mem_bot]
  ext v
  exact (mem_dualCoannihilator v).mp (show v ∈ S.toAddSubgroup by rw [top]; trivial) f hf

/-- Let a subgroup of the linear group of a binary space of order 32 have
a stabilizer of order divisible by five at a nonzero vector.
If the subgroup acts transitively on nonzero vectors and omits some transvection
along a nonzero vector, the point stabilizer embeds in the linear group of the
quotient by the fixed line. -/
public theorem stabilizer_embedding (hc : Nat.card V = 32) (H : Subgroup (V ≃ₗ[F] V))
    {x : V} (hx : x ≠ 0) (hd : 5 ∣ Nat.card (stabilizer H x))
    (tr : ∀ y : V, y ≠ 0 → ∃ g : H, g • y = x)
    (omitOne : ∃ y : V, y ≠ 0 ∧ ∃ f : Dual F V, ∃ h : f y = 0, transvection h ∉ H) :
    ∃ ρ : stabilizer H x →* ((V ⧸ F ∙ x) ≃ₗ[F] (V ⧸ F ∙ x)), Function.Injective ρ := by
  have missing : ∃ f : Dual F V, ∃ h : f x = 0, transvection h ∉ H := by
    obtain ⟨y, hy, f, hf, hn⟩ := omitOne
    obtain ⟨g, hg⟩ := tr y hy
    have h : g.val.symm x = y := g.val.symm_apply_eq.mpr (Eq.symm hg)
    refine ⟨f.comp g.val.symm.toLinearMap, (congrArg f h).trans hf, fun he => hn ?_⟩
    rw [← conjugate_shear hf g.val.symm h] at he
    change (g.val⁻¹)⁻¹ * transvection hf * g.val⁻¹ ∈ H at he
    simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem g.2) he) g.2
  let L := F ∙ x
  have inv (g : stabilizer H x) : L.map g.val.val.toLinearMap = L := by
    unfold L
    rw [Submodule.map_span, Set.image_singleton, show g.val.val.toLinearMap x = x from g.2]
  let ρ : stabilizer H x →* ((V ⧸ L) ≃ₗ[F] (V ⧸ L)) :=
    { toFun := fun g => Submodule.Quotient.equiv L L g.val.val (inv g)
      map_one' := by
        ext v
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective L v
        rfl
      map_mul' := by
        intro g k
        ext v
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective L v
        rfl }
  refine ⟨ρ, (MonoidHom.ker_eq_bot_iff ρ).mp (bot_unique ?_)⟩
  intro g hg
  have diff (v : V) : g.val.val v - v ∈ L :=
    (Submodule.Quotient.eq L).mp (DFunLike.congr_fun (show ρ g = 1 from hg)
      (Submodule.Quotient.mk v))
  let e := LinearEquiv.toSpanNonzeroSingleton F V x hx
  let f := e.symm.toLinearMap.comp
    ((g.val.val.toLinearMap - LinearMap.id).codRestrict L diff)
  have fdef (v : V) : f v • x = g.val.val v - v := by
    exact congrArg Subtype.val (e.apply_symm_apply (⟨_, diff v⟩ : L))
  have fx : f x = 0 := by
    have h := fdef x
    rw [show g.val.val x = x from g.2, sub_self] at h
    exact (smul_eq_zero.mp h).resolve_right hx
  have he : transvection fx = g.val.val := by
    ext v
    rw [LinearEquiv.transvection.apply, fdef, add_sub_cancel]
  have hf : f ∈ shears H x := ⟨fx, he.symm ▸ g.val.property⟩
  rw [no_shears hc H hx hd missing, Submodule.mem_bot] at hf
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply Subtype.ext
  ext v
  change g.val.val v = v
  exact sub_eq_zero.mp (by rw [← fdef, hf, LinearMap.zero_apply, zero_smul])

end MaximalHall
