/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Trace

/-!
# Modulus of the multiplier of a semi-invariant form

Let `V` be a finite-dimensional complex vector space and `G` a set of linear automorphisms of `V`
whose only common invariant subspaces are `0` and `V`. If every element of `G` multiplies a
nonzero multilinear form `Φ` on `V` by a scalar, then every endomorphism of `V` whose determinant
has modulus one and which multiplies `Φ` by a scalar `c` has `‖c‖ = 1`.

## Main results

* `MultilinearMap.norm_eq_one_of_irreducible`: the scalar `c` has modulus one.
-/

@[expose] public noncomputable section

open Module Function

namespace SemiInvariantForm

attribute [local instance 100] LieRing.ofAssociativeRing

section Invariant

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private def IsIrreducible (G : Set (V ≃ₗ[ℂ] V)) : Prop :=
  ∀ W : Submodule ℂ V, (∀ g ∈ G, ∀ v ∈ W, g v ∈ W) → W = ⊥ ∨ W = ⊤

variable [FiniteDimensional ℂ V] [Nontrivial V] {G : Set (V ≃ₗ[ℂ] V)}

private lemma nilpotent_zero (hG : IsIrreducible G) (L : LieSubalgebra ℂ (End ℂ V))
    (hn : ∀ g ∈ G, ∀ T ∈ L, g.symm.conj T ∈ L)
    (h : ∀ T ∈ L, _root_.IsNilpotent T) : ∀ T ∈ L, T = 0 := by
  have : LieModule.IsNilpotent L V := (LieModule.isNilpotent_iff_forall' (R := ℂ)).mpr
    (fun T => h T.val T.property)
  let W := LieModule.maxTrivSubmodule ℂ L V
  have hw : W ≠ ⊥ := by
    have h₀ := LieModule.nontrivial_lowerCentralSeriesLast ℂ L V
    rw [LieSubmodule.nontrivial_iff_ne_bot] at h₀
    exact ne_bot_of_le_ne_bot h₀ (LieModule.lowerCentralSeriesLast_le_max_triv ℂ L V)
  have ht : W.toSubmodule = ⊤ := by
    apply (hG W.toSubmodule ?_).resolve_left (mt (LieSubmodule.toSubmodule_eq_bot W).mp hw)
    intro g hg v hv
    apply (LieModule.mem_maxTrivSubmodule ℂ L V _).mpr
    intro T
    have he := (LieModule.mem_maxTrivSubmodule ℂ L V v).mp hv
      ⟨_, hn g hg T.val T.property⟩
    change (g.symm.conj T.val) v = 0 at he
    change T.val (g v) = 0
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm] at he
    exact g.symm.map_eq_zero_iff.mp he
  intro T hT
  ext v
  exact (LieModule.mem_maxTrivSubmodule ℂ L V v).mp
    (show v ∈ W.toSubmodule by rw [ht]; trivial) ⟨T, hT⟩

private lemma schur (hG : IsIrreducible G) (T : End ℂ V) (ht : LinearMap.trace ℂ V T = 0)
    (hc : ∀ g ∈ G, g.conj T = T) : T = 0 := by
  obtain ⟨a, ha⟩ := T.exists_eigenvalue
  have he : T.eigenspace a = ⊤ := by
    apply (hG _ ?_).resolve_left ha
    intro g hg x hx
    rw [End.mem_eigenspace_iff] at hx ⊢
    calc
      T (g x) = g.conj T (g x) := by rw [hc g hg]
      _ = a • g x := by rw [LinearEquiv.conj_apply_apply, g.symm_apply_apply, hx, map_smul]
  have ha' : T = a • 1 := by
    ext v
    exact End.mem_eigenspace_iff.mp (show v ∈ T.eigenspace a by rw [he]; trivial)
  rw [ha', map_smul, LinearMap.trace_one, smul_eq_mul] at ht
  have hp : (finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [ha', (mul_eq_zero.mp ht).resolve_right hp, zero_smul]

private def radical (L : LieSubalgebra ℂ (End ℂ V)) : LieSubalgebra ℂ (End ℂ V) where
  carrier := {T | T ∈ L ∧ ∀ U ∈ L, LinearMap.trace ℂ V (T * U) = 0}
  zero_mem' := ⟨L.zero_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨L.add_mem ha hb, fun c hc => by rw [add_mul, map_add, ha' c hc, hb' c hc, add_zero]⟩
  smul_mem' := by
    rintro t a ⟨ha, ha'⟩
    exact ⟨L.smul_mem t ha, fun c hc => by rw [smul_mul_assoc, map_smul, ha' c hc, smul_zero]⟩
  lie_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, -⟩
    refine ⟨L.lie_mem ha hb, fun c hc => ?_⟩
    have he := ha' _ (L.lie_mem hb hc)
    rw [LieRing.of_associative_ring_bracket, mul_sub, map_sub, ← mul_assoc a c,
      LinearMap.trace_mul_comm _ (a * c) b, ← mul_assoc a b] at he
    rwa [LieRing.of_associative_ring_bracket, sub_mul, map_sub, mul_assoc b a]

omit [FiniteDimensional ℂ V] [Nontrivial V] in
private lemma trace_move (g : V ≃ₗ[ℂ] V) (T U : End ℂ V) :
    LinearMap.trace ℂ V (g.conj T * U) = LinearMap.trace ℂ V (T * g.symm.conj U) := by
  rw [← LinearMap.trace_conj' (T * g.symm.conj U) g]
  congr 1
  ext v
  simp [LinearEquiv.conj_apply_apply]

private theorem invariant_zero (hG : IsIrreducible G) (L : LieSubalgebra ℂ (End ℂ V))
    (hn : ∀ g ∈ G, ∀ T ∈ L, g.conj T ∈ L ∧ g.symm.conj T ∈ L)
    (ht : ∀ T ∈ L, LinearMap.trace ℂ V T = 0)
    (hr : ∀ T ∈ L, (∀ U ∈ L, LinearMap.trace ℂ V (T * U) = 0) → IsNilpotent T)
    (f : Dual ℂ L) (hf : ∀ g, ∀ hg : g ∈ G, ∀ T : L,
      f ⟨g.symm.conj T.val, (hn g hg _ T.property).2⟩ = f T) : f = 0 := by
  have h₀ : ∀ T ∈ radical L, T = 0 := by
    refine nilpotent_zero hG _ ?_ (fun T hT => hr T hT.1 hT.2)
    intro g hg T hT
    refine ⟨(hn g hg T hT.1).2, fun U hU => ?_⟩
    rw [trace_move, LinearEquiv.symm_symm]
    exact hT.2 _ (hn g hg U hU).1
  let B := LieModule.traceForm ℂ L V
  have hi : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro T hT
    rw [LinearMap.mem_ker] at hT
    apply Subtype.ext
    refine h₀ T.val ⟨T.property, fun U hU => ?_⟩
    exact LinearMap.congr_fun hT (⟨U, hU⟩ : L)
  have hnd : B.Nondegenerate := LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
    (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨A, hA⟩ := (B.toDual hnd).surjective f
  change B A = f at hA
  have he : A.val = 0 := by
    apply schur hG _ (ht _ A.property)
    intro g hg
    let C : L := ⟨_, (hn g hg _ A.property).1⟩
    suffices C = A from congrArg Subtype.val this
    apply hi
    rw [hA]
    ext T
    rw [← hf g hg T, ← hA]
    exact trace_move g A.val T.val
  have h : A = 0 := Subtype.ext he
  rw [← hA, h, map_zero]

end Invariant

section Stabiliser

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ}
  (Φ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m => V) ℂ)

private def action (v : Fin m → V) : (End ℂ V) →ₗ[ℂ] ℂ where
  toFun T := ∑ i, Φ (update v i (T (v i)))
  map_add' T U := by simp only [LinearMap.add_apply, Φ.map_update_add, Finset.sum_add_distrib]
  map_smul' a T := by
    simp only [LinearMap.smul_apply, Φ.map_update_smul, RingHom.id_apply, Finset.smul_sum]

private def Scales (T : End ℂ V) (c : ℂ) : Prop := ∀ v, action Φ v T = c * Φ v

private lemma bracket (T U : End ℂ V) (v : Fin m → V) :
    action Φ v ⁅T, U⁆ = (∑ i, action Φ (update v i (U (v i))) T) -
      ∑ i, action Φ (update v i (T (v i))) U := by
  let a (S : End ℂ V) (i : Fin m) (w : Fin m → V) := update w i (S (w i))
  change (∑ i, Φ (a ⁅T, U⁆ i v)) = (∑ i, ∑ j, Φ (a T j (a U i v))) -
    ∑ j, ∑ i, Φ (a U i (a T j v))
  rw [Finset.sum_comm (f := fun j i => Φ (a U i (a T j v))), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [a, update_self, update_idem, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, mul_apply_eq_comp, Φ.map_update_sub]
  · intro j _ hji
    simp only [a, update_of_ne hji, update_of_ne hji.symm, update_comm hji, sub_self]

private lemma scales_lie {T U : End ℂ V} {c d : ℂ} (h : Scales Φ T c) (k : Scales Φ U d) :
    Scales Φ ⁅T, U⁆ 0 := by
  intro v
  rw [bracket, zero_mul]
  simp only [h _, k _, ← Finset.mul_sum]
  change c * action Φ v U - d * action Φ v T = 0
  rw [h, k, mul_left_comm c, sub_self]

private def stabiliser : LieSubalgebra ℂ (End ℂ V) where
  carrier := {T | LinearMap.trace ℂ V T = 0 ∧ ∃ c, Scales Φ T c}
  zero_mem' := ⟨map_zero _, 0, fun v => by rw [map_zero, zero_mul]⟩
  add_mem' := by
    rintro T U ⟨ht, c, hc⟩ ⟨hu, d, hd⟩
    exact ⟨by rw [map_add, ht, hu, add_zero], c + d,
      fun v => by rw [map_add, hc, hd, add_mul]⟩
  smul_mem' := by
    rintro a T ⟨ht, c, hc⟩
    exact ⟨by rw [map_smul, ht, smul_zero], a * c,
      fun v => by rw [map_smul, hc, smul_eq_mul, mul_assoc]⟩
  lie_mem' := by
    rintro T U ⟨-, c, hc⟩ ⟨-, d, hd⟩
    exact ⟨by rw [LieRing.of_associative_ring_bracket, map_sub, LinearMap.trace_mul_comm,
      sub_self], 0, scales_lie Φ hc hd⟩

private lemma conjugate {g : V ≃ₗ[ℂ] V} {a : ℂ} (ha : a ≠ 0)
    (hg : ∀ v : Fin m → V, Φ (g ∘ v) = a * Φ v)
    {T : End ℂ V} {c : ℂ} (ht : Scales Φ T c) : Scales Φ (g.symm.conj T) c := by
  intro v
  apply mul_left_cancel₀ ha
  rw [mul_left_comm a, ← hg, ← ht]
  change a * (∑ i, Φ (update v i _)) = ∑ i, Φ (update (g ∘ v) i _)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hg, comp_update, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
    g.apply_symm_apply, comp_apply]

private theorem scales_zero [FiniteDimensional ℂ V] [Nontrivial V] {G : Set (V ≃ₗ[ℂ] V)}
    (hG : IsIrreducible G) (hΦ : Φ ≠ 0)
    (hg : ∀ g ∈ G, ∃ a : ℂ, a ≠ 0 ∧ ∀ v : Fin m → V, Φ (g ∘ v) = a * Φ v)
    (hr : ∀ T ∈ stabiliser Φ, (∀ U ∈ stabiliser Φ, LinearMap.trace ℂ V (T * U) = 0) →
      IsNilpotent T) {T : End ℂ V} (ht : LinearMap.trace ℂ V T = 0) {c : ℂ}
    (hc : Scales Φ T c) : c = 0 := by
  have hn (g) (h : g ∈ G) (S) (hs : S ∈ stabiliser Φ) :
      g.conj S ∈ stabiliser Φ ∧ g.symm.conj S ∈ stabiliser Φ := by
    obtain ⟨a, ha, he⟩ := hg g h
    obtain ⟨hs, b, hb⟩ := hs
    have he' (v : Fin m → V) : Φ (g.symm ∘ v) = a⁻¹ * Φ v := by
      apply mul_left_cancel₀ ha
      rw [mul_inv_cancel_left₀ ha, ← he]
      simp [Function.comp_def]
    exact ⟨⟨by rw [LinearMap.trace_conj', hs], b, conjugate Φ (inv_ne_zero ha) he' hb⟩,
      ⟨by rw [LinearMap.trace_conj', hs], b, conjugate Φ ha he hb⟩⟩
  obtain ⟨v, hv⟩ : ∃ v, Φ v ≠ 0 := by
    by_contra! h
    exact hΦ (MultilinearMap.ext h)
  let f := (action Φ v).domRestrict (stabiliser Φ).toSubmodule
  have he : f = 0 := by
    refine invariant_zero hG (stabiliser Φ) hn (fun _ h => h.1) hr f ?_
    intro g h S
    obtain ⟨a, ha, he⟩ := hg g h
    obtain ⟨b, hb⟩ := S.property.2
    exact ((conjugate Φ ha he hb) v).trans (hb v).symm
  have hz : action Φ v T = 0 := LinearMap.congr_fun he ⟨T, ht, c, hc⟩
  rw [hc] at hz
  exact (mul_eq_zero.mp hz).resolve_right hv

end Stabiliser

section EigenTuple

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ}
  (Φ : (Fin m → V) →ₘₗ[ℂ] ℂ) (T : End ℂ V) (μ : Fin m → ℂ)

private lemma minimal_tuple {x : Fin m → V} (hx : ∀ i, x i ∈ T.maxGenEigenspace (μ i))
    (h : Φ x ≠ 0) : ∃ v : Fin m → V, Φ v ≠ 0 ∧
      ∀ w : Fin m → V, (∀ i, ∃ a : ℂ, w i = a • v i ∨ w i = T (v i) - μ i • v i) →
        (∃ i, w i = T (v i) - μ i • v i) → Φ w = 0 := by
  classical
  let A := fun i => T - μ i • (1 : End ℂ V)
  let P := fun n : ℕ => ∃ (v : Fin m → V) (k : Fin m → ℕ),
    Φ v ≠ 0 ∧ (∑ i, k i) = n ∧ ∀ i, (A i ^ k i) (v i) = 0
  choose k hk using fun i => (T.mem_maxGenEigenspace (μ i) (x i)).mp (hx i)
  have he : ∃ n, P n := ⟨_, x, k, h, rfl, hk⟩
  obtain ⟨v, d, hv, hd, h₀⟩ := Nat.find_spec he
  refine ⟨v, hv, fun w hw hne => ?_⟩
  obtain ⟨j, hj⟩ := hne
  have hj' : d j ≠ 0 := by
    intro hzero
    have hvj := h₀ j
    rw [hzero, pow_zero, one_apply_eq_self] at hvj
    exact hv (Φ.map_coord_zero _ hvj)
  let e := update d j (d j - 1)
  have hlt : (∑ i, e i) < Nat.find he := by
    rw [← hd]
    refine Finset.sum_lt_sum ?_ ⟨j, Finset.mem_univ _, by simp [e]; omega⟩
    intro i _
    by_cases hi : i = j
    · subst i; simp [e]
    simp [e, hi]
  by_contra hn
  apply Nat.find_min he hlt
  refine ⟨w, e, hn, rfl, fun i => ?_⟩
  by_cases hi : i = j
  · subst i
    have ha : w j = A j (v j) := hj
    rw [ha, show e j = d j - 1 by simp [e], ← mul_apply_eq_comp, ← pow_succ,
      Nat.sub_add_cancel (by omega)]
    exact h₀ j
  rw [show e i = d i from update_of_ne hi ..]
  obtain ⟨a, ha | ha⟩ := hw i
  · rw [ha, map_smul, h₀ i, smul_zero]
  · have he : w i = A i (v i) := ha
    rw [he, ← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, h₀ i, map_zero]

private lemma scales_sum {c : ℂ} (hc : Scales Φ T c) {x : Fin m → V}
    (hx : ∀ i, x i ∈ T.maxGenEigenspace (μ i)) (h : Φ x ≠ 0) : ∑ i, μ i = c := by
  obtain ⟨v, hv, hw⟩ := minimal_tuple Φ T μ hx h
  apply mul_right_cancel₀ hv
  rw [← hc v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht : Φ (update v i (T (v i) - μ i • v i)) = 0 := by
    refine hw _ (fun j => ?_) ⟨i, update_self ..⟩
    by_cases he : j = i
    · subst j; exact ⟨0, Or.inr (update_self ..)⟩
    exact ⟨1, Or.inl (by rw [update_of_ne he, one_smul])⟩
  rw [Φ.map_update_sub, Φ.map_update_smul, update_eq_self, RingHom.id_apply, smul_eq_mul,
    sub_eq_zero] at ht
  exact ht.symm

private lemma scales_prod {c : ℂ} (hc : ∀ v, Φ (T ∘ v) = c * Φ v) {x : Fin m → V}
    (hx : ∀ i, x i ∈ T.maxGenEigenspace (μ i)) (h : Φ x ≠ 0) : ∏ i, μ i = c := by
  obtain ⟨v, hv, hw⟩ := minimal_tuple Φ T μ hx h
  let w := fun i => T (v i) - μ i • v i
  let y := fun i => μ i • v i
  have he : T ∘ v = w + y := by ext i; simp [w, y]
  apply mul_right_cancel₀ hv
  rw [← hc v, he, Φ.map_add_univ, Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)]
  · simp only [Finset.piecewise_empty, y, Φ.map_smul_univ, RingHom.id_apply, smul_eq_mul]
  · intro s _ hs
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    refine hw _ (fun i => ⟨μ i, ?_⟩) ⟨j, by rw [Finset.piecewise_eq_of_mem _ _ _ hj]⟩
    by_cases hi : i ∈ s
    · exact Or.inr (by simp [hi, w])
    exact Or.inl (by simp [hi, y])

end EigenTuple

section Diagonal

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private lemma roots_of_basis {ι : Type*} [Fintype ι] (b : Basis ι ℂ V) (T : End ℂ V)
    (μ : ι → ℂ) (h : ∀ i, b i ∈ T.maxGenEigenspace (μ i)) :
    T.charpoly.roots = Finset.univ.val.map μ := by
  classical
  symm
  apply Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr ?_)
  · rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, LinearMap.charpoly_natDegree,
      Multiset.card_map, Finset.card_val, Finset.card_univ, finrank_eq_card_basis b]
  intro z
  rw [Multiset.count_map, Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]
  let J := {i : ι // z = μ i}
  let v : J → T.maxGenEigenspace z := fun i =>
    ⟨b i.val, by simpa only [← i.property] using h i.val⟩
  have hv : LinearIndependent ℂ v := LinearIndependent.of_comp (T.maxGenEigenspace z).subtype
    (b.linearIndependent.comp _ (Subtype.val_injective (p := fun i => z = μ i)))
  have he := hv.fintype_card_le_finrank
  rw [Fintype.card_subtype] at he
  exact he

omit [FiniteDimensional ℂ V] in
private lemma scalar_product (T U : End ℂ V) (f : ℂ → ℂ)
    (h : ∀ z, ∀ v ∈ T.maxGenEigenspace z, U v = f z • v) (z : ℂ)
    (v : V) (hv : v ∈ T.maxGenEigenspace z) :
    v ∈ (T * U).maxGenEigenspace (f z * z) := by
  let D := T - z • (1 : End ℂ V)
  have hm : Set.MapsTo D (T.maxGenEigenspace z) (T.maxGenEigenspace z) :=
    End.mapsTo_maxGenEigenspace_of_comm
      ((Commute.refl T).sub_right ((Commute.one_right T).smul_right z)) z
  have hpow (n : ℕ) : (D ^ n) v ∈ T.maxGenEigenspace z := by
    induction n with
    | zero => simpa using hv
    | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hm ih
  have he (n : ℕ) : ((T * U - (f z * z) • 1) ^ n) v = f z ^ n • (D ^ n) v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply, mul_apply_eq_comp,
        h z _ (hpow n), map_smul, LinearMap.smul_apply, one_apply_eq_self, mul_smul,
        ← smul_sub, ← mul_smul, ← pow_succ, pow_succ' D, mul_apply_eq_comp]
      rfl
  obtain ⟨k, hk⟩ := (T.mem_maxGenEigenspace z v).mp hv
  exact ((T * U).mem_maxGenEigenspace _ v).mpr ⟨k, by rw [he, show (D ^ k) v = 0 from hk,
    smul_zero]⟩

private theorem diagonal (T : End ℂ V) (f : ℂ → ℂ) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℂ V) (μ : ι → ℂ) (U : End ℂ V),
      (∀ i, b i ∈ T.maxGenEigenspace (μ i)) ∧ (∀ i, U (b i) = f (μ i) • b i) ∧
      T.charpoly.roots = Finset.univ.val.map μ ∧
      LinearMap.trace ℂ V U = ∑ i, f (μ i) ∧
      LinearMap.trace ℂ V (T * U) = ∑ i, f (μ i) * μ i := by
  classical
  let h := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    T.independent_maxGenEigenspace T.iSup_maxGenEigenspace_eq_top
  let I := (z : ℂ) × Fin (finrank ℂ (T.maxGenEigenspace z))
  let b : Basis I ℂ V := h.collectedBasis fun z => finBasis ℂ (T.maxGenEigenspace z)
  let := FiniteDimensional.fintypeBasisIndex b
  let μ : I → ℂ := Sigma.fst
  have hb (i : I) : b i ∈ T.maxGenEigenspace (μ i) := h.collectedBasis_mem _ i
  let U := b.constr ℂ (fun i => f (μ i) • b i)
  have hu (i : I) : U (b i) = f (μ i) • b i := b.constr_basis ℂ _ _
  have H (z : ℂ) (v : V) (hv : v ∈ T.maxGenEigenspace z) : U v = f z • v := by
    let M := T.maxGenEigenspace z
    have he : U.comp M.subtype = f z • M.subtype := by
      apply (finBasis ℂ M).ext
      intro i
      have hi : b ⟨z, i⟩ = M.subtype (finBasis ℂ M i) := congrFun
        (h.collectedBasis_coe fun a => finBasis ℂ (T.maxGenEigenspace a)) ⟨z, i⟩
      have hu' := hu ⟨z, i⟩
      rw [hi] at hu'
      exact hu'
    exact LinearMap.congr_fun he ⟨v, hv⟩
  refine ⟨I, inferInstance, b, μ, U, hb, hu, roots_of_basis b T μ hb, ?_, ?_⟩
  · rw [LinearMap.trace_eq_matrix_trace _ b, Matrix.trace]
    simp [LinearMap.toMatrix_apply, hu]
  · rw [End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _),
      roots_of_basis b _ (fun i => f (μ i) * μ i) (fun i => scalar_product T U f H _ _ (hb i))]
    rfl

end Diagonal

section TensorLine

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ}
  (Φ : (Fin m → V) →ₘₗ[ℂ] ℂ)

private lemma scales_diag {ι : Type*} (b : Basis ι ℂ V) (μ : ι → ℂ) (U : End ℂ V)
    (hu : ∀ i, U (b i) = μ i • b i) (d : ℂ)
    (hd : ∀ j : Fin m → ι, Φ (b ∘ j) ≠ 0 → ∑ k, μ (j k) = d) : Scales Φ U d := by
  let Y (i : Fin m) := Φ.compLinearMap (update (fun _ => (1 : End ℂ V)) i U)
  have he (v : Fin m → V) : (∑ i, Y i) v = action Φ v U := by
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Y i = _ from rfl, MultilinearMap.compLinearMap_apply]
    congr 1
    funext j
    by_cases h : j = i
    · subst j; simp
    simp [h]
  have h : (∑ i, Y i) = d • Φ := by
    apply Basis.ext_multilinear (fun _ => b)
    intro j
    rw [he, smul_apply, smul_eq_mul]
    change (∑ i, Φ (update (b ∘ j) i (U (b (j i))))) = d * Φ (b ∘ j)
    simp only [hu, Φ.map_update_smul, RingHom.id_apply, smul_eq_mul,
      show ∀ i, update (b ∘ j) i (b (j i)) = b ∘ j from fun i => update_eq_self i (b ∘ j),
      ← Finset.sum_mul]
    by_cases h₀ : Φ (b ∘ j) = 0
    · rw [h₀, mul_zero, mul_zero]
    rw [hd j h₀]
  intro v
  rw [← he, h, smul_apply, smul_eq_mul]

variable [FiniteDimensional ℂ V]

private lemma radical_nilpotent (T : End ℂ V) (ht : T ∈ stabiliser Φ)
    (hr : ∀ U ∈ stabiliser Φ, LinearMap.trace ℂ V (T * U) = 0) : IsNilpotent T := by
  obtain ⟨ι, _, b, μ, U, hb, hu, he, hU, hTU⟩ := diagonal T (starRingEnd ℂ)
  obtain ⟨ht, c, hc⟩ := ht
  have hs : U ∈ stabiliser Φ := by
    refine ⟨?_, starRingEnd ℂ c, scales_diag Φ b (fun i => starRingEnd ℂ (μ i)) U hu _ ?_⟩
    · rw [hU, ← map_sum]
      rw [End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _), he] at ht
      exact (congrArg (starRingEnd ℂ) ht).trans (map_zero _)
    · intro j hj
      rw [← map_sum]
      exact congrArg (starRingEnd ℂ) (scales_sum Φ T (μ ∘ j) hc (fun i => hb (j i)) hj)
  have hn := (hr U hs).symm.trans hTU
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum] at hn
  have hz : ∑ i, ‖μ i‖ ^ 2 = 0 := by exact_mod_cast hn.symm
  have hm (i) : μ i = 0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hz i (Finset.mem_univ _)))
  have hd : Fintype.card ι = finrank ℂ V := (finrank_eq_card_basis b).symm
  rw [LinearMap.isNilpotent_iff_charpoly,
    (IsAlgClosed.splits _).eq_prod_roots_of_monic T.charpoly_monic, he, Multiset.map_map]
  simp [hm, hd]

private theorem character_norm [Nontrivial V] {G : Set (V ≃ₗ[ℂ] V)} (hG : IsIrreducible G)
    (hΦ : Φ ≠ 0) (hg : ∀ g ∈ G, ∃ a : ℂ, a ≠ 0 ∧ ∀ v : Fin m → V, Φ (g ∘ v) = a * Φ v)
    (T : End ℂ V) (ht : ‖T.det‖ = 1) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ v, Φ (T ∘ v) = c * Φ v) : ‖c‖ = 1 := by
  let f := fun x : ℂ => (Real.log ‖x‖ : ℂ)
  obtain ⟨ι, _, b, μ, U, hb, hu, he, hU, -⟩ := diagonal T f
  rw [End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), he] at ht
  change ‖∏ i, μ i‖ = 1 at ht
  rw [norm_prod] at ht
  have hm (i) : ‖μ i‖ ≠ 0 := (Finset.prod_ne_zero_iff.mp (ht.symm ▸ one_ne_zero)) i
    (Finset.mem_univ _)
  have h₀ : LinearMap.trace ℂ V U = 0 := by
    rw [hU]
    simp only [f, ← Complex.ofReal_sum, ← Real.log_prod (fun i _ => hm i), ht, Real.log_one,
      Complex.ofReal_zero]
  have hs : Scales Φ U (f c) := by
    refine scales_diag Φ b (fun i => f (μ i)) U hu _ (fun j hj => ?_)
    have hp : (∏ i, μ (j i)) = c := scales_prod Φ T (μ ∘ j) h (fun i => hb (j i)) hj
    rw [← hp]
    simp only [f, norm_prod, Real.log_prod (fun i _ => hm (j i)), Complex.ofReal_sum]
  have hz := scales_zero Φ hG hΦ hg (radical_nilpotent Φ) h₀ hs
  have hl : Real.log ‖c‖ = 0 := Complex.ofReal_eq_zero.mp hz
  rw [← Real.exp_log (norm_pos_iff.mpr hc), hl, Real.exp_zero]

end TensorLine

end SemiInvariantForm

namespace MultilinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {m : ℕ}

/-- **Modulus of the multiplier of a semi-invariant form.** Let $V$ be a finite-dimensional
complex vector space, $m \ge 0$ an integer, $\Phi : V^m \to \mathbb{C}$ a nonzero $m$-linear form
and $G$ a set of invertible linear maps $V \to V$. Suppose that the only subspaces
$W \subseteq V$ with $g(W) \subseteq W$ for every $g \in G$ are $0$ and $V$, and that for every
$g \in G$ there is $a_g \in \mathbb{C}$ with
$\Phi(g v_1, \ldots, g v_m) = a_g \, \Phi(v_1, \ldots, v_m)$ for all $v_1, \ldots, v_m \in V$.
If a linear map $T : V \to V$ with $|\det T| = 1$ and a complex number $c$ satisfy
$\Phi(T v_1, \ldots, T v_m) = c \, \Phi(v_1, \ldots, v_m)$ for all $v_1, \ldots, v_m \in V$,
then $|c| = 1$. The set $G$ need not be a group and need not contain $T$; for $m = 0$, $\Phi$ is
a nonzero constant. -/
theorem norm_eq_one_of_irreducible (Φ : (Fin m → V) →ₘₗ[ℂ] ℂ) (hΦ : Φ ≠ 0)
    {G : Set (V ≃ₗ[ℂ] V)}
    (hG : ∀ W : Submodule ℂ V, (∀ g ∈ G, ∀ v ∈ W, g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hg : ∀ g ∈ G, ∃ a : ℂ, ∀ v : Fin m → V, Φ (g ∘ v) = a * Φ v)
    (T : Module.End ℂ V) (hT : ‖LinearMap.det T‖ = 1) {c : ℂ}
    (h : ∀ v : Fin m → V, Φ (T ∘ v) = c * Φ v) : ‖c‖ = 1 := by
  obtain ⟨w, hw⟩ : ∃ w, Φ w ≠ 0 := by
    by_contra! h₀
    exact hΦ (MultilinearMap.ext h₀)
  rcases subsingleton_or_nontrivial V with hV | hV
  · have hc : c * Φ w = 1 * Φ w := by rw [← h, Subsingleton.elim (T ∘ w) w, one_mul]
    rw [mul_right_cancel₀ hw hc, norm_one]
  have hu : IsUnit (LinearMap.det T) := isUnit_iff_ne_zero.mpr fun h₀ => by
    rw [h₀, norm_zero] at hT
    exact zero_ne_one hT
  have hc : c ≠ 0 := by
    rintro rfl
    have he : ⇑T ∘ (⇑(LinearMap.equivOfIsUnitDet hu).symm ∘ w) = w := funext fun i => by
      rw [Function.comp_apply, Function.comp_apply, ← LinearMap.equivOfIsUnitDet_apply hu,
        LinearEquiv.apply_symm_apply]
    apply hw
    rw [← he, h, zero_mul]
  refine SemiInvariantForm.character_norm Φ hG hΦ (fun g hg' => ?_) T hT hc h
  obtain ⟨a, ha⟩ := hg g hg'
  refine ⟨a, fun h₀ => hw ?_, ha⟩
  have he : ⇑g ∘ (⇑g.symm ∘ w) = w := funext fun i => g.apply_symm_apply (w i)
  have hs := ha (g.symm ∘ w)
  rwa [he, h₀, zero_mul] at hs

end MultilinearMap
