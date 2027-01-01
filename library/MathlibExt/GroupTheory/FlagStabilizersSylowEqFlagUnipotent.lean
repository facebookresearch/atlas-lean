/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.Flag
import Mathlib.LinearAlgebra.Dual.Lemmas
import MathlibExt.GroupTheory.UnitriangularSylow

/-!
# Complete flags and Sylow subgroups of the general linear group

For a complete flag in a finite-dimensional space over $\mathbb{F}_p$, the linear automorphisms
acting trivially on its successive quotients form a Sylow $p$-subgroup of the general linear group.
Every Sylow $p$-subgroup arises this way, and conjugation transports the flag.

## References

* [J. S. Milne, *Group Theory* (v4.01, Chapter 5, Example 5.10, p. 81)][milne2025gt]
-/

namespace WantedExt.GroupTheory.FlagStabilizersWanted

open Module

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {n : ℕ}

/-- Flag-lowering endomorphisms which vanish on the `i`-th subspace. -/
private def layer (V : Fin (n + 1) → Submodule K W) (i : Fin (n + 1)) :
    Submodule K (W →ₗ[K] W) where
  carrier := {f | V i ≤ f.ker ∧ ∀ j : Fin n, ∀ x ∈ V j.succ, f x ∈ V j.castSucc}
  zero_mem' := ⟨by simp, fun j _ _ => (V j.castSucc).zero_mem⟩
  add_mem' := fun ⟨hf, h⟩ ⟨hg, h'⟩ =>
    ⟨fun x hx => by simp [LinearMap.mem_ker.mp (hf hx), LinearMap.mem_ker.mp (hg hx),
      LinearMap.mem_ker], fun j x hx => (V j.castSucc).add_mem (h j x hx) (h' j x hx)⟩
  smul_mem' := fun a _ ⟨hf, h⟩ =>
    ⟨fun x hx => by simp [LinearMap.mem_ker.mp (hf hx), LinearMap.mem_ker],
      fun j x hx => (V j.castSucc).smul_mem a (h j x hx)⟩

variable {V : Fin (n + 1) → Submodule K W}

/-- Evaluation on one new vector spans the entire preceding subspace. -/
private lemma range_eval_layer (hV : Monotone V) (i : Fin n) {e : W}
    (he : e ∈ V i.succ) (hne : e ∉ V i.castSucc) :
    LinearMap.range ((LinearMap.applyₗ (R := K) e).comp (layer V i.castSucc).subtype) =
      V i.castSucc := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    exact f.property.2 i e he
  intro y hy
  let H := V i.castSucc
  have he' : H.mkQ e ≠ 0 := fun h => hne ((Submodule.Quotient.mk_eq_zero H).mp h)
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one K he'
  let f := (φ.comp H.mkQ).smulRight y
  have hz (x : W) (hx : x ∈ H) : f x = 0 := by
    simp [f, (Submodule.Quotient.mk_eq_zero H).mpr hx]
  refine ⟨⟨f, fun x hx => hz x hx, fun j x hx => ?_⟩, ?_⟩
  · by_cases hj : j < i
    · rw [hz x (hV (show j.succ ≤ i.castSucc from hj) hx)]
      exact (V j.castSucc).zero_mem
    · exact (V j.castSucc).smul_mem _ (hV (Fin.castSucc_le_castSucc_iff.mpr (le_of_not_gt hj)) hy)
  · change φ (H.mkQ e) • y = y
    rw [hφ, one_smul]

private lemma ker_eval_layer (hV : Monotone V) (i : Fin n) {e : W}
    (he : e ∈ V i.succ) (hspan : V i.castSucc ⊔ K ∙ e = V i.succ) :
    (((LinearMap.applyₗ (R := K) e).comp (layer V i.castSucc).subtype).ker.map
      (layer V i.castSucc).subtype) = layer V i.succ := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    refine ⟨?_, f.property.2⟩
    rw [← hspan]
    apply sup_le f.property.1
    rwa [Submodule.span_singleton_le_iff_mem]
  · intro f hf
    have hf' : f ∈ layer V i.succ := hf
    exact ⟨⟨f, le_trans (hV i.castSucc_le_succ) hf'.1, hf'.2⟩, hf'.1 he, rfl⟩

variable [FiniteDimensional K W]

private lemma finrank_layer_step (hV : Monotone V) (hdim : ∀ j, finrank K (V j) = j.val)
    (i : Fin n) :
    i.val + finrank K (layer V i.succ) = finrank K (layer V i.castSucc) := by
  have hle := hV i.castSucc_le_succ
  have hlt : V i.castSucc < V i.succ := lt_of_le_of_ne hle fun h => by
    have := congrArg (fun S : Submodule K W => finrank K S) h
    simp [hdim] at this
  obtain ⟨e, he, hne⟩ := IsConcreteLE.not_le_iff_exists.mp hlt.not_ge
  have hspan : V i.castSucc ⊔ K ∙ e = V i.succ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply sup_le hle
      rwa [Submodule.span_singleton_le_iff_mem]
    · rw [Submodule.finrank_sup_span_singleton hne, hdim, hdim]
      rfl
  have h := ((LinearMap.applyₗ (R := K) e).comp
    (layer V i.castSucc).subtype).finrank_range_add_finrank_ker
  rwa [range_eval_layer hV i he hne, hdim, ← Submodule.finrank_map_subtype_eq,
    ker_eval_layer hV i he hspan] at h

private lemma finrank_layer_zero (hV : Monotone V) (hdim : ∀ j, finrank K (V j) = j.val)
    (htop : V (Fin.last n) = ⊤) : finrank K (layer V 0) = n * (n - 1) / 2 := by
  have ht : layer V (Fin.last n) = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    have hker := hf.1
    rw [htop, top_le_iff, LinearMap.ker_eq_top] at hker
    exact hker
  have partialSum (i : Fin (n + 1)) :
      (∑ j ∈ Finset.range i.val, j) + finrank K (layer V i) = finrank K (layer V 0) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [Fin.val_succ, Finset.sum_range_succ, add_assoc, finrank_layer_step hV hdim]
      exact ih
  have h := partialSum (Fin.last n)
  rw [ht, finrank_bot, add_zero, Fin.val_last, Finset.sum_range_id] at h
  exact h.symm

private lemma isUnit_one_add_layer {f : W →ₗ[K] W} (hf : f ∈ layer V 0)
    (hzero : V 0 = ⊥) (htop : V (Fin.last n) = ⊤) : IsUnit (1 + f) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, eq_bot_iff]
  intro x hx
  have hx' : x + f x = 0 := hx
  have step (i : Fin (n + 1)) : x ∈ V i → x = 0 := by
    induction i using Fin.induction with
    | zero => simp [hzero]
    | succ j ih =>
      intro h
      apply ih
      have he : x = -(f x) := eq_neg_of_add_eq_zero_left hx'
      exact he ▸ (V j.castSucc).neg_mem (hf.2 j x h)
  exact step (Fin.last n) (htop.symm ▸ Submodule.mem_top)

private def flagSet (V : Fin (n + 1) → Submodule K W) : Set (LinearMap.GeneralLinearGroup K W) :=
  {g | (∀ i, ∀ x ∈ V i, g.val x ∈ V i) ∧
    ∀ i : Fin n, ∀ x ∈ V i.succ, g.val x - x ∈ V i.castSucc}

private def flagGroup [Finite (LinearMap.GeneralLinearGroup K W)]
    (V : Fin (n + 1) → Submodule K W) : Subgroup (LinearMap.GeneralLinearGroup K W) :=
  let S : Submonoid (LinearMap.GeneralLinearGroup K W) :=
    { carrier := flagSet V
      one_mem' := ⟨fun _ _ hx => hx, fun _ _ _ => by simp⟩
      mul_mem' := fun {g h} hg hh => ⟨fun i x hx => hg.1 i _ (hh.1 i x hx), fun i x hx => by
        change g.val (h.val x) - x ∈ V i.castSucc
        rw [← sub_add_sub_cancel (g.val (h.val x)) (h.val x) x]
        exact (V i.castSucc).add_mem (hg.2 i _ (hh.1 _ x hx)) (hh.2 i x hx)⟩ }
  subgroupOfIdempotent S ⟨1, S.one_mem⟩ S.coe_mul_self_eq

/-- Subtracting the identity identifies the flag group with the first layer. -/
private noncomputable def flagGroupEquivLayer [Finite (LinearMap.GeneralLinearGroup K W)]
    (hV : Monotone V) (hzero : V 0 = ⊥) (htop : V (Fin.last n) = ⊤) :
    flagGroup V ≃ layer V 0 := by
  let diff (g : flagGroup V) : layer V 0 :=
    ⟨g.val.val - 1, hzero.symm ▸ bot_le, g.property.2⟩
  refine Equiv.ofBijective diff ⟨fun a b h => ?_, fun f => ?_⟩
  · exact Subtype.ext (Units.ext (sub_left_inj.mp (congrArg Subtype.val h :
      a.val.val - 1 = b.val.val - 1)))
  · obtain ⟨u, hu⟩ := isUnit_one_add_layer f.property hzero htop
    have ha (x : W) : u.val x = x + f.val x := by rw [hu]; rfl
    have hmem : u ∈ flagGroup V := by
      refine ⟨?_, fun i x hx => ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simp [hzero]
        | succ j =>
          intro x hx
          rw [ha]
          exact (V j.succ).add_mem hx (hV j.castSucc_le_succ (f.property.2 j x hx))
      · simpa [ha] using f.property.2 i x hx
    refine ⟨⟨u, hmem⟩, Subtype.ext ?_⟩
    change u.val - 1 = f.val
    simp [hu]

omit [FiniteDimensional K W] in
private lemma conj_mem_flagSet_map (g h : LinearMap.GeneralLinearGroup K W) :
    g * h * g⁻¹ ∈ flagSet (fun i => (V i).map g.val) ↔ h ∈ flagSet V := by
  have act (x : W) : (g * h * g⁻¹).val (g.val x) = g.val (h.val x) :=
    congrArg (fun y => g.val (h.val y)) (g.toLinearEquiv.symm_apply_apply x)
  have allMap (S : Submodule K W) (A : W → Prop) :
      (∀ x ∈ S.map g.val, A x) ↔ ∀ x ∈ S, A (g.val x) := Set.forall_mem_image
  have mem (S : Submodule K W) (x : W) : g.val x ∈ S.map g.val ↔ x ∈ S :=
    g.toLinearEquiv.injective.mem_set_image
  simp only [flagSet, Set.mem_ofPred_eq, allMap, act, ← map_sub, mem]

omit [FiniteDimensional K W] in
private lemma flagSet_map (g : LinearMap.GeneralLinearGroup K W) :
    flagSet (fun i => (V i).map g.val) = MulAut.conj g '' flagSet V := by
  ext x
  obtain ⟨h, rfl⟩ := (MulAut.conj g).surjective x
  exact (conj_mem_flagSet_map g h).trans ((MulAut.conj g).injective.mem_set_image).symm

private lemma finrank_basis_flag (b : Basis (Fin n) K W) (i : Fin (n + 1)) :
    finrank K (b.flag i) = i.val := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [b.flag_succ, sup_comm, Submodule.finrank_sup_span_singleton (by simp), ih]
    rfl

private lemma exists_sylow_flagSet (p : ℕ) [Fact p.Prime] [Module (ZMod p) W]
    [FiniteDimensional (ZMod p) W]
    {V : Fin (finrank (ZMod p) W + 1) → Submodule (ZMod p) W} (hV : Monotone V)
    (hdim : ∀ i, finrank (ZMod p) (V i) = i.val) :
    ∃ P : Sylow p (LinearMap.GeneralLinearGroup (ZMod p) W), (P : Set _) = flagSet V := by
  let e := Matrix.GeneralLinearGroup.toLin' (Module.finBasis (ZMod p) W)
  have hfin : Finite (LinearMap.GeneralLinearGroup (ZMod p) W) := Finite.of_equiv _ e.toEquiv
  have hzero := Submodule.finrank_eq_zero.mp (hdim 0)
  have htop := Submodule.eq_top_of_finrank_eq (hdim (Fin.last _))
  refine ⟨Sylow.ofCard (flagGroup V) ?_, rfl⟩
  rw [Nat.card_congr (flagGroupEquivLayer hV hzero htop), Module.natCard_eq_pow_finrank
    (K := ZMod p), Nat.card_zmod, finrank_layer_zero hV hdim htop, ← Nat.card_congr e.toEquiv,
    (Matrix.GeneralLinearGroup.upperUnitriangular_sylow p _).2.1]

/-- **Sylow $p$-subgroups of $\mathrm{GL}(V)$ from complete flags.** Let $p$ be a prime and $W$ a
finite-dimensional vector space over $\mathbb{F}_p$ of dimension $n$. For a complete flag
$F = (V_i)_{0 \le i \le n}$ of $W$ (monotone, with $\dim V_i = i$), let $U(F)$ be the set of
$g \in \mathrm{GL}(W)$ that map every $V_i$ into itself and induce the identity on every quotient
$V_i / V_{i-1}$. Then every $U(F)$ is a Sylow $p$-subgroup of $\mathrm{GL}(W)$, every Sylow
$p$-subgroup is $U(F)$ for some complete flag $F$, and for $g \in \mathrm{GL}(W)$, writing $gF$
for the flag of images $g(V_i)$, $U(gF) = g\,U(F)\,g^{-1}$.

Source: J. S. Milne, *Group Theory*, v4.01 (2025), Chapter 5, Example 5.10, p. 81, which shows
that the groups $U(F)$ are Sylow $p$-subgroups, that $U(gF) = g\,U(F)\,g^{-1}$, and that the
Sylow $p$-subgroups are precisely these groups. -/
public theorem sylow_eq_flagUnipotent (p : ℕ) [Fact p.Prime] (W : Type*)
    [AddCommGroup W] [Module (ZMod p) W] [FiniteDimensional (ZMod p) W] :
    let IsFlag : (Fin (finrank (ZMod p) W + 1) → Submodule (ZMod p) W) → Prop :=
      fun V => Monotone V ∧ ∀ i, finrank (ZMod p) (V i) = i
    let U : (Fin (finrank (ZMod p) W + 1) → Submodule (ZMod p) W) →
        Set (LinearMap.GeneralLinearGroup (ZMod p) W) :=
      fun V => {g | (∀ i, ∀ v ∈ V i, (g : W →ₗ[ZMod p] W) v ∈ V i) ∧
        ∀ i : Fin (finrank (ZMod p) W), ∀ v ∈ V i.succ,
          (g : W →ₗ[ZMod p] W) v - v ∈ V i.castSucc}
    (∀ V, IsFlag V → ∃ P : Sylow p (LinearMap.GeneralLinearGroup (ZMod p) W),
        (P : Set (LinearMap.GeneralLinearGroup (ZMod p) W)) = U V) ∧
      (∀ P : Sylow p (LinearMap.GeneralLinearGroup (ZMod p) W), ∃ V, IsFlag V ∧
        (P : Set (LinearMap.GeneralLinearGroup (ZMod p) W)) = U V) ∧
      ∀ (g : LinearMap.GeneralLinearGroup (ZMod p) W) V, IsFlag V →
        U (fun i => (V i).map (g : W →ₗ[ZMod p] W)) = {x | ∃ h ∈ U V, x = g * h * g⁻¹} := by
  refine ⟨fun V h => exists_sylow_flagSet p h.1 h.2, ?_, ?_⟩
  · intro P
    let b := Module.finBasis (ZMod p) W
    have hfin : Finite (LinearMap.GeneralLinearGroup (ZMod p) W) :=
      Finite.of_equiv _ (Matrix.GeneralLinearGroup.toLin' b).toEquiv
    obtain ⟨Q, hQ⟩ := exists_sylow_flagSet p b.flag_mono (finrank_basis_flag b)
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (LinearMap.GeneralLinearGroup (ZMod p) W) Q P
    refine ⟨fun i => (b.flag i).map g.val, ⟨fun i j hij => Submodule.map_mono (b.flag_mono hij),
      fun i => (g.toLinearEquiv.finrank_map_eq _).trans (finrank_basis_flag b i)⟩, ?_⟩
    change MulAut.conj g '' (Q : Set _) = flagSet _
    rw [hQ, flagSet_map]
  · intro g V _
    change flagSet _ = _
    rw [flagSet_map]
    ext x
    exact exists_congr fun h => and_congr_right fun _ => eq_comm

end WantedExt.GroupTheory.FlagStabilizersWanted
