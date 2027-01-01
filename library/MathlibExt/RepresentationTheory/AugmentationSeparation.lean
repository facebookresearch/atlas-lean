/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import MathlibExt.RepresentationTheory.AugmentationFiltration
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Nat.Prime.Int
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import MathlibExt.RepresentationTheory.CentralChainNoetherian

/-!
# Separation by the augmentation filtration of a subgroup of finite index

For a representation `ρ` of a group `Q` on a module `V`, `AugmentationSeparated a ρ` says that every
nonzero vector lies outside some term of the augmentation filtration of `V` with scalar `a`. The
results below concern representations on abelian groups that are generated, as representations, by a
finitely generated subgroup. They apply when some subgroup of `Q` that acts trivially has a central
chain (`MathlibExt.GroupTheory.CentralChain`), for example when `Q` is finitely generated and
nilpotent.

## Main results

* `finite_setOf_not_exists_augmentationSeparated`: if `V` is torsion-free and the trivial subgroup
  of `Q` has a central chain, then for all but finitely many primes `p` the augmentation filtration
  of `V` with scalar `p`, as a representation of some subgroup of finite index of `Q`, separates
  points.
* `finite_quotient_augmentationFiltration`: for every subgroup of finite index of `Q` and every
  nonzero natural number `p`, the quotients of `V` by the terms of this filtration are finite.
-/

@[expose] public section

namespace MathlibExt.RepresentationTheory

open MathlibExt.GroupTheory Subgroup
open scoped commutatorElement

/-- **Separation by the augmentation filtration.** For a representation `ρ` of a group `Q` on a
`T`-module `V` and a scalar `a : T`, the property that every nonzero vector of `V` lies outside some
term of the augmentation filtration of `V` with scalar `a` (`augmentationFiltration`). -/
def AugmentationSeparated {T Q V : Type*} [CommRing T] [Group Q] [AddCommGroup V] [Module T V]
    (a : T) (ρ : Representation T Q V) : Prop :=
  ∀ v : V, v ≠ 0 → ∃ k, v ∉ augmentationFiltration a (⊤ : Subrepresentation ρ) k

/-! ### Comparing augmentation filtrations -/

section Comparison

variable {T Q Q' V V' : Type*} [CommRing T] [Group Q] [Group Q'] [AddCommGroup V] [Module T V]
  [AddCommGroup V'] [Module T V'] {a : T} {ρ : Representation T Q V}
  {ρ' : Representation T Q' V'} {φ : V →ₗ[T] V'}

/-- If `φ` intertwines the action of every element of `Q` with that of some element of `Q'`, then it
maps the augmentation filtration of `N` into that of any `N'` containing the image of `N`. -/
private theorem map_augmentationFiltration_le_of_forall_exists
    (h : ∀ g, ∃ g', ∀ v, φ (ρ g v) = ρ' g' (φ v)) {N : Subrepresentation ρ}
    {N' : Subrepresentation ρ'} (hN : N.toSubmodule.map φ ≤ N'.toSubmodule) (k : ℕ) :
    (augmentationFiltration a N k).toSubmodule.map φ ≤
      (augmentationFiltration a N' k).toSubmodule := by
  induction k with
  | zero => exact hN
  | succ k ih =>
    rw [augmentationFiltration_succ, augmentationFiltration_succ, Submodule.map_le_iff_le_comap]
    refine augmentationStep_le_iff.mpr ⟨fun v hv ↦ ?_, fun g v hv ↦ ?_⟩
    · rw [Submodule.mem_comap, map_smul]
      exact smul_mem_augmentationStep (ih (Submodule.mem_map_of_mem hv))
    · obtain ⟨g', hg'⟩ := h g
      rw [Submodule.mem_comap, map_sub, hg']
      exact sub_mem_augmentationStep (ih (Submodule.mem_map_of_mem hv)) g'

/-- If `φ` intertwines the action of some element of `Q` with that of every element of `Q'`, then
the image of the augmentation filtration of `N` contains that of any `N'` contained in the image of
`N`. -/
private theorem augmentationFiltration_le_map_of_forall_exists
    (h : ∀ g', ∃ g, ∀ v, ρ' g' (φ v) = φ (ρ g v)) {N : Subrepresentation ρ}
    {N' : Subrepresentation ρ'} (hN : N'.toSubmodule ≤ N.toSubmodule.map φ) (k : ℕ) :
    (augmentationFiltration a N' k).toSubmodule ≤
      (augmentationFiltration a N k).toSubmodule.map φ := by
  induction k with
  | zero => exact hN
  | succ k ih =>
    rw [augmentationFiltration_succ, augmentationFiltration_succ]
    refine augmentationStep_le_iff.mpr ⟨fun v hv ↦ ?_, fun g v hv ↦ ?_⟩
    · obtain ⟨w, hw, rfl⟩ := ih hv
      rw [← map_smul]
      exact Submodule.mem_map_of_mem (smul_mem_augmentationStep hw)
    · obtain ⟨w, hw, rfl⟩ := ih hv
      obtain ⟨g', hg'⟩ := h g
      rw [hg', ← map_sub]
      exact Submodule.mem_map_of_mem (sub_mem_augmentationStep hw g')

end Comparison

/-! ### Finitely generated representations -/

section FiniteGeneration

variable {T Q V : Type*} [CommRing T] [Group Q] [AddCommGroup V] [Module T V]
  {ρ : Representation T Q V}

variable (ρ) in
/-- The translates of some finitely generated submodule span the representation. -/
private def IsFG : Prop := ∃ S : Submodule T V, S.FG ∧ ⨆ g : Q, S.map (ρ g) = ⊤

private theorem IsFG.of_surjective {V' : Type*} [AddCommGroup V'] [Module T V']
    {ρ' : Representation T Q V'} (h : IsFG ρ) {φ : V →ₗ[T] V'} (hφ : Function.Surjective φ)
    (hcomm : ∀ g v, φ (ρ g v) = ρ' g (φ v)) : IsFG ρ' := by
  obtain ⟨S, hS, hgen⟩ := h
  refine ⟨S.map φ, hS.map φ, ?_⟩
  have h : ∀ g : Q, (S.map φ).map (ρ' g) = (S.map (ρ g)).map φ := fun g ↦ by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    ext v
    exact (hcomm g v).symm
  simp only [h, ← Submodule.map_iSup, hgen, Submodule.map_top, LinearMap.range_eq_top.mpr hφ]

private theorem IsFG.comp_subtype (h : IsFG ρ) (R : Subgroup Q) [R.FiniteIndex] :
    IsFG (ρ.comp R.subtype) := by
  obtain ⟨S, hS, hgen⟩ := h
  refine ⟨⨆ q : Q ⧸ R, S.map (ρ q.out⁻¹), Submodule.fg_iSup _ fun q ↦ hS.map _, ?_⟩
  rw [eq_top_iff, ← hgen]
  refine iSup_le fun g ↦ ?_
  obtain ⟨r, hr⟩ := QuotientGroup.mk_out_eq_mul R g⁻¹
  refine le_iSup_of_le r ?_
  have he : g = (r : Q) * ((g⁻¹ : Q) : Q ⧸ R).out⁻¹ := by rw [hr]; group
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨ρ ((g⁻¹ : Q) : Q ⧸ R).out⁻¹ v, Submodule.mem_iSup_of_mem _ ⟨v, hv, rfl⟩, ?_⟩
  change ρ (r : Q) _ = _
  rw [← mul_apply_eq_comp, ← map_mul, ← he]

private theorem isFG_toRepresentation [WellFoundedGT (Subrepresentation ρ)]
    (W : Subrepresentation ρ) : IsFG W.toRepresentation := by
  -- Choose a finitely generated submodule of `W` whose translates span as much as possible.
  let gen (S : Submodule T W.toSubmodule) : Subrepresentation ρ :=
    { toSubmodule := (⨆ g : Q, S.map (W.toRepresentation g)).map W.toSubmodule.subtype
      apply_mem_toSubmodule g v hv := by
        obtain ⟨w, hw, rfl⟩ := hv
        refine ⟨W.toRepresentation g w, ?_, rfl⟩
        have hle : ⨆ h : Q, S.map (W.toRepresentation h) ≤
            (⨆ h : Q, S.map (W.toRepresentation h)).comap (W.toRepresentation g) := by
          refine iSup_le fun h ↦ ?_
          rintro _ ⟨s, hs, rfl⟩
          refine Submodule.mem_iSup_of_mem (g * h) ⟨s, hs, ?_⟩
          rw [map_mul, mul_apply_eq_comp]
        exact hle hw }
  obtain ⟨_, ⟨S, hS, rfl⟩, hmax⟩ := WellFounded.has_min
    (wellFounded_gt (α := Subrepresentation ρ)) {E | ∃ S, S.FG ∧ gen S = E}
    ⟨_, ⊥, Submodule.fg_bot, rfl⟩
  refine ⟨S, hS, eq_top_iff.mpr fun w _ ↦ ?_⟩
  have hSw : (S ⊔ Submodule.span T {w}).FG := hS.sup (Submodule.fg_span_singleton w)
  have hle : gen S ≤ gen (S ⊔ Submodule.span T {w}) :=
    Submodule.map_mono (iSup_mono fun g ↦ Submodule.map_mono le_sup_left)
  have hge : gen (S ⊔ Submodule.span T {w}) ≤ gen S := by
    by_contra h
    exact hmax _ ⟨_, hSw, rfl⟩ (lt_of_le_not_ge hle h)
  have hw : (w : V) ∈ gen (S ⊔ Submodule.span T {w}) := by
    refine ⟨w, Submodule.mem_iSup_of_mem 1 ⟨w, ?_, ?_⟩, rfl⟩
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    · rw [map_one, one_apply_eq_self]
  obtain ⟨w', hw', he⟩ := hge hw
  rwa [Subtype.ext he] at hw'

private theorem IsFG.wellFoundedGT [IsNoetherianRing T] (h : IsFG ρ) {n : ℕ} {K : Subgroup Q}
    (hch : CentralChain n K) (hK : ∀ k ∈ K, ρ k = 1) : WellFoundedGT (Subrepresentation ρ) := by
  obtain ⟨S, hS, hgen⟩ := h
  exact wellFoundedGT_subrepresentation_of_centralChain hch hK hS hgen

end FiniteGeneration

/-! ### Passing to the quotient by an injective endomorphism -/

section Endomorphism

variable {T Q V : Type*} [CommRing T] [Group Q] [AddCommGroup V] [Module T V] {a : T}
  {ρ : Representation T Q V}

/-- The range of an endomorphism that commutes with the action. -/
private def rangeRep {φ : Module.End T V} (hφ : ∀ g v, φ (ρ g v) = ρ g (φ v)) :
    Subrepresentation ρ where
  toSubmodule := LinearMap.range φ
  apply_mem_toSubmodule := by
    rintro g _ ⟨w, rfl⟩
    exact ⟨ρ g w, hφ g w⟩

/-- Let `φ` be an injective endomorphism of the representation and `R` a subgroup of `Q`. Suppose
that the augmentation filtration of some representation on `V ⧸ range φ`, among whose operators are
those of `R`, separates points. Then the augmentation filtration of `V`, as a representation of `R`,
separates from zero every vector that does not lie in the range of all powers of `φ`. -/
private theorem exists_notMem_of_injective {n : ℕ} {K : Subgroup Q} (h : CentralChain n K)
    (hK : ∀ k ∈ K, ρ k = 1) {R : Subgroup Q}
    [WellFoundedGT (Subrepresentation (ρ.comp R.subtype))] {φ : Module.End T V}
    (hφ : ∀ g v, φ (ρ g v) = ρ g (φ v)) (hinj : Function.Injective φ) {Q' : Type*} [Group Q']
    {ρ' : Representation T Q' (V ⧸ (rangeRep hφ).toSubmodule)}
    (hρ' : ∀ r : R, ∃ g, ρ' g = (rangeRep hφ).quotient r) (hsep : AugmentationSeparated a ρ')
    {v : V} (hv : ¬ ∀ k : ℕ, ∃ w, v = (φ ^ k) w) :
    ∃ k, v ∉ augmentationFiltration a (⊤ : Subrepresentation (ρ.comp R.subtype)) k := by
  classical
  -- Write `v = (φ ^ i) y` with `y` outside the range of `φ`.
  push Not at hv
  have hpos : Nat.find hv ≠ 0 := fun h0 ↦ Nat.find_spec hv v (by simp [h0])
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have h1 := Nat.find_spec hv
  rw [hi] at h1
  obtain ⟨y, rfl⟩ : ∃ y, v = (φ ^ i) y := by
    by_contra! h2
    exact Nat.find_min hv (m := i) (by omega) h2
  have hy : y ∉ LinearMap.range φ := by
    rintro ⟨w, rfl⟩
    exact h1 w (by rw [Nat.succ_eq_add_one, pow_succ, mul_apply_eq_comp])
  have hφi (g : Q) (v : V) : (φ ^ i) (ρ g v) = ρ g ((φ ^ i) v) :=
    LinearMap.congr_fun ((show Commute φ (ρ g) from LinearMap.ext (hφ g)).pow_left i) v
  have hinji : Function.Injective (φ ^ i) := by
    rw [FunLike.coe_pow_eq_iterate]
    exact hinj.iterate i
  obtain ⟨k, hk⟩ := hsep (Submodule.Quotient.mk y) fun h0 ↦
    hy ((Submodule.Quotient.mk_eq_zero _).mp h0)
  let σ := ρ.comp R.subtype
  let mapRep (M : Subrepresentation σ) : Subrepresentation σ :=
    { toSubmodule := M.toSubmodule.map (φ ^ i)
      apply_mem_toSubmodule := by
        rintro r _ ⟨w, hw, rfl⟩
        exact ⟨σ r w, M.apply_mem_toSubmodule r hw, hφi r w⟩ }
  let B : Subrepresentation σ :=
    ⟨LinearMap.range φ, fun r _ hw ↦ (rangeRep hφ).apply_mem_toSubmodule r hw⟩
  refine exists_notMem_augmentationFiltration (h.subgroupOf R)
    (fun k hk ↦ hK _ (mem_subgroupOf.mp hk)) (N := mapRep ⊤)
    (D := mapRep (augmentationFiltration a ⊤ k ⊔ B)) (j := k) ?_ ⟨y, trivial, rfl⟩ ?_
  · have hle := augmentationFiltration_le_map_of_forall_exists (a := a) (ρ := σ) (ρ' := σ)
      (φ := φ ^ i) (N := ⊤) (N' := mapRep ⊤) (fun r ↦ ⟨r, fun v ↦ (hφi r v).symm⟩) le_rfl k
    exact hle.trans (Submodule.map_mono le_sup_left)
  · rintro ⟨w, hw, hwv⟩
    rw [hinji hwv] at hw
    obtain ⟨u, hu, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
    have hle := map_augmentationFiltration_le_of_forall_exists (a := a) (ρ := σ) (ρ' := ρ')
      (φ := (rangeRep hφ).toSubmodule.mkQ) (N := ⊤) (N' := ⊤) (fun r ↦ by
        obtain ⟨g, hg⟩ := hρ' r
        exact ⟨g, fun w ↦ by rw [hg]; rfl⟩) le_top k
    have he : (Submodule.Quotient.mk (u + b) : V ⧸ (rangeRep hφ).toSubmodule) =
        Submodule.Quotient.mk u :=
      (Submodule.Quotient.eq _).mpr (by rw [add_sub_cancel_left]; exact hb)
    refine hk ?_
    rw [he]
    exact hle ⟨u, hu, rfl⟩

end Endomorphism

/-! ### Representations killed by a prime -/

section Prime

open Polynomial

/-- Every nonzero polynomial over a finite prime field divides `X ^ (m + e) - X ^ m` for some `m`
and some positive `e`. -/
private theorem exists_dvd_X_pow_sub {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} (hf : f ≠ 0) :
    ∃ m e : ℕ, 0 < e ∧ f ∣ X ^ (m + e) - X ^ m := by
  have : Module.Finite (ZMod p) (AdjoinRoot f) := (AdjoinRoot.powerBasis hf).finite
  have : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod p)
  obtain ⟨i, j, hij, h⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun i : ℕ ↦ AdjoinRoot.mk f (X ^ i)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm (by omega)
  refine ⟨i, j - i, by omega, ?_⟩
  rw [← AdjoinRoot.mk_eq_zero, map_sub, sub_eq_zero, show i + (j - i) = j by omega]
  exact h.symm

variable {p : ℕ} [Fact p.Prime]

/-- Let `ρ` be a finitely generated representation killed by `p`, and let `z` act on it by an
endomorphism of the representation. Some power `z ^ e` acts trivially both on a subrepresentation
`W` and on the cokernel of an injective endomorphism `φ` of the representation, where `W` contains
every vector lying in the range of all powers of `φ`. -/
private theorem exists_endomorphism_of_commute {Q V : Type*} [Group Q] [AddCommGroup V]
    {ρ : Representation ℤ Q V} {n : ℕ} {K : Subgroup Q} (h : CentralChain n K)
    (hK : ∀ k ∈ K, ρ k = 1) (hp : ∀ v : V, (p : ℤ) • v = 0) (hfg : IsFG ρ)
    {z : Q} (hz : ∀ g, Commute (ρ g) (ρ z)) :
    ∃ (φ : Module.End ℤ V) (W : Subrepresentation ρ) (e : ℕ), 0 < e ∧
      (∀ g v, φ (ρ g v) = ρ g (φ v)) ∧ Function.Injective φ ∧
      (∀ v, (∀ k : ℕ, ∃ w, v = (φ ^ k) w) → v ∈ W) ∧ (∀ v ∈ W, ρ (z ^ e) v = v) ∧
      ∀ v, ρ (z ^ e) v - v ∈ LinearMap.range φ := by
  classical
  -- Regard `V` as a module over `(ZMod p)[X]`, with `X` acting as `z`.
  have hp' (v : V) : p • v = 0 := by simpa using hp v
  let instV : Module (ZMod p) V := AddCommGroup.zmodModule (n := p) hp'
  let ζ : Module.End (ZMod p) V := (ρ z).toAddMonoidHom.toZModLinearMap p
  let ev : (ZMod p)[X] →ₐ[ZMod p] Module.End (ZMod p) V := Polynomial.aeval ζ
  let instXV : Module (ZMod p)[X] V := Module.compHom V ev.toRingHom
  have hsmul (f : (ZMod p)[X]) (v : V) : f • v = ev f v := rfl
  have hcomm (g : Q) (f : (ZMod p)[X]) (v : V) : ρ g (f • v) = f • ρ g v := by
    let ρg : Module.End (ZMod p) V := (ρ g).toAddMonoidHom.toZModLinearMap p
    have hmem : ev f ∈ Subalgebra.centralizer (ZMod p) {ρg} := by
      refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
        (Polynomial.aeval_mem_adjoin_singleton (ZMod p) ζ)
      refine (Subalgebra.mem_centralizer_iff _).mpr fun x hx ↦ ?_
      rw [Set.mem_singleton_iff.mp hx]
      exact LinearMap.ext fun w ↦ LinearMap.congr_fun (hz g).eq w
    exact LinearMap.congr_fun ((Subalgebra.mem_centralizer_iff _).mp hmem ρg rfl) v
  have hX (i : ℕ) (v : V) : (X ^ i : (ZMod p)[X]) • v = ρ (z ^ i) v := by
    induction i generalizing v with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, mul_smul, ih, pow_succ, map_mul, mul_apply_eq_comp]
      congr 1
      rw [hsmul, show ev X = ζ from aeval_X ζ]
      rfl
  let ρ' : Representation (ZMod p)[X] Q V :=
    { toFun g := { toFun := ρ g, map_add' := map_add _, map_smul' := hcomm g }
      map_one' := LinearMap.ext fun v ↦ by simp
      map_mul' g h := LinearMap.ext fun v ↦ by simp }
  have hK' : ∀ k ∈ K, ρ' k = 1 := fun k hk ↦
    LinearMap.ext fun v ↦ LinearMap.congr_fun (hK k hk) v
  obtain ⟨_, ⟨t, rfl⟩, hgen⟩ := hfg
  have hgen' : ⨆ g : Q, (Submodule.span (ZMod p)[X] (t : Set V)).map (ρ' g) = ⊤ := by
    have hle : ⨆ g : Q, (Submodule.span ℤ (t : Set V)).map (ρ g) ≤
        (⨆ g : Q, (Submodule.span (ZMod p)[X] (t : Set V)).map (ρ' g)).restrictScalars ℤ := by
      refine iSup_le fun g ↦ Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
      exact fun v hv ↦ Submodule.mem_iSup_of_mem g ⟨v, Submodule.subset_span hv, rfl⟩
    exact eq_top_iff.mpr fun v _ ↦ hle (hgen ▸ Submodule.mem_top)
  have hS' : (Submodule.span (ZMod p)[X] (t : Set V)).FG := ⟨t, rfl⟩
  -- The polynomial `f = X * g + 1` is coprime to `g` and not a unit.
  obtain ⟨g, hg₀, hg⟩ := exists_separating_of_centralChain h hK' hS' hgen'
  have hdeg : (X * g + 1).natDegree = g.natDegree + 1 := by
    rw [← C_1, natDegree_add_C, natDegree_X_mul hg₀]
  have hf₀ : X * g + 1 ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  obtain ⟨hinj, htors⟩ := hg (X * g + 1) hf₀ ⟨1, -X, by ring⟩ fun hu ↦ by
    rw [natDegree_eq_zero_of_isUnit hu] at hdeg
    omega
  set f := X * g + 1
  -- A single nonzero polynomial `t₀` kills all torsion vectors.
  have : WellFoundedGT (Subrepresentation ρ') :=
    wellFoundedGT_subrepresentation_of_centralChain h hK' hS' hgen'
  let tor (t : (ZMod p)[X]) : Subrepresentation ρ' :=
    { toSubmodule := LinearMap.ker (LinearMap.lsmul (ZMod p)[X] V t)
      apply_mem_toSubmodule g v hv := by
        have hv' : t • v = 0 := hv
        change t • ρ g v = 0
        rw [← hcomm, hv', map_zero] }
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hmax⟩ := WellFounded.has_min
    (wellFounded_gt (α := Subrepresentation ρ')) {E | ∃ t, t ≠ 0 ∧ tor t = E}
    ⟨_, 1, one_ne_zero, rfl⟩
  have htor (v : V) (hv : ∃ t : (ZMod p)[X], t ≠ 0 ∧ t • v = 0) : t₀ • v = 0 := by
    obtain ⟨t, ht, htv⟩ := hv
    have hle : tor t₀ ≤ tor (t * t₀) := fun w hw ↦ by
      have hw' : t₀ • w = 0 := hw
      change (t * t₀) • w = 0
      rw [mul_smul, hw', smul_zero]
    have hge : tor (t * t₀) ≤ tor t₀ := by
      by_contra hlt
      exact hmax _ ⟨_, mul_ne_zero ht ht₀, rfl⟩ (lt_of_le_not_ge hle hlt)
    refine hge (x := v) ?_
    change (t * t₀) • v = 0
    rw [mul_comm, mul_smul, htv, smul_zero]
  let W : Subrepresentation ρ :=
    { toSubmodule := (tor t₀).toSubmodule.restrictScalars ℤ
      apply_mem_toSubmodule g v hv := (tor t₀).apply_mem_toSubmodule g hv }
  let φ : Module.End ℤ V := (DistribSMul.toAddMonoidHom V f).toIntLinearMap
  have hφ (v : V) : φ v = f • v := rfl
  have hφk (k : ℕ) (v : V) : (φ ^ k) v = f ^ k • v := by
    induction k generalizing v with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_apply_eq_comp, ih, hφ, pow_succ, mul_smul]
  -- Some positive power of `z` acts as the identity modulo any given nonzero polynomial.
  have hper {t : (ZMod p)[X]} (ht : t ≠ 0) :
      ∃ e : ℕ, 0 < e ∧ ∃ s : (ZMod p)[X], ∀ v, ∃ g : Q, ρ (z ^ e) v - v = s • t • ρ g v := by
    obtain ⟨m, e, he, s, hs⟩ := exists_dvd_X_pow_sub ht
    refine ⟨e, he, s, fun v ↦ ⟨(z ^ m)⁻¹, ?_⟩⟩
    rw [← mul_smul, mul_comm s, ← hs, sub_smul, hX, hX, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← map_mul, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self, add_comm m e, pow_add,
      mul_inv_cancel_right]
  obtain ⟨e₁, he₁, s₁, hs₁⟩ := hper ht₀
  obtain ⟨e₂, he₂, s₂, hs₂⟩ := hper hf₀
  refine ⟨φ, W, e₁ * e₂, Nat.mul_pos he₁ he₂, fun g v ↦ (hcomm g f v).symm, ?_, ?_, ?_, ?_⟩
  · exact (injective_iff_map_eq_zero φ).mpr fun v hv ↦ hinj v hv
  · exact fun v hv ↦ htor v (htors v fun k ↦ (hv k).imp fun w hw ↦ hw.trans (hφk k w))
  · intro v hv
    have hv' : t₀ • v = 0 := hv
    have h1 : ρ (z ^ e₁) v = v := by
      obtain ⟨g, hg⟩ := hs₁ v
      rwa [← hcomm, hv', map_zero, smul_zero, sub_eq_zero] at hg
    rw [pow_mul]
    generalize e₂ = j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, map_mul, mul_apply_eq_comp, h1, ih]
  · intro v
    rw [mul_comm e₁, pow_mul]
    generalize e₁ = j
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨g, hg⟩ := hs₂ (ρ ((z ^ e₂) ^ j) v)
      have he : ρ ((z ^ e₂) ^ (j + 1)) v - v =
          (ρ (z ^ e₂) (ρ ((z ^ e₂) ^ j) v) - ρ ((z ^ e₂) ^ j) v) + (ρ ((z ^ e₂) ^ j) v - v) := by
        rw [pow_succ', map_mul, mul_apply_eq_comp]
        abel
      rw [he, hg, smul_comm s₂]
      exact add_mem ⟨_, rfl⟩ ih

/-- If a finitely generated representation of `Q` is killed by `p` and some subgroup that acts
trivially has a central chain, then for some subgroup of finite index the augmentation filtration
with scalar `p` separates points. -/
private theorem exists_finiteIndex_of_isFG.{u, v} (n : ℕ) :
    ∀ {Q : Type u} [Group Q] {K : Subgroup Q}, CentralChain n K →
      ∀ {V : Type v} [AddCommGroup V] (ρ : Representation ℤ Q V), (∀ k ∈ K, ρ k = 1) →
        (∀ v : V, (p : ℤ) • v = 0) → IsFG ρ →
          ∃ R : Subgroup Q, R.FiniteIndex ∧ AugmentationSeparated (p : ℤ) (ρ.comp R.subtype) := by
  induction n with
  | zero =>
    intro Q _ K h V _ ρ hK hp _
    cases h
    refine ⟨⊤, inferInstance, fun v hv ↦ ⟨1, fun hmem ↦ hv ?_⟩⟩
    have hle : augmentationStep (p : ℤ) (ρ.comp (⊤ : Subgroup Q).subtype) ⊤ ≤ ⊥ :=
      augmentationStep_le_iff.mpr
        ⟨fun w _ ↦ (Submodule.mem_bot ℤ).mpr (hp w), fun g w _ ↦ by
          rw [Submodule.mem_bot, MonoidHom.comp_apply, hK _ (mem_top _), one_apply_eq_self,
            sub_self]⟩
    exact (Submodule.mem_bot ℤ).mp (hle hmem)
  | succ n ih =>
    intro Q _ K hchain V _ ρ hK hp hfg
    obtain _ | ⟨hKn, z, hz, h⟩ := id hchain
    have hcomm (g : Q) : Commute (ρ g) (ρ z) := by
      have he : g * z = ⁅g, z⁆ * (z * g) := by simp [commutatorElement_def, mul_assoc]
      rw [commute_iff_eq, ← map_mul, he, map_mul, hK _ (hz g), one_mul, map_mul]
    obtain ⟨φ, W, e, he, hφ, hinj, hW, hWe, hφe⟩ :=
      exists_endomorphism_of_commute hchain hK hp hfg hcomm
    -- A subgroup `R` of finite index that meets `K ⊔ zpowers z` in `K ⊔ zpowers (z ^ e)`.
    obtain ⟨R, hR, hRE⟩ := h.exists_finiteIndex_inf_eq hKn hz he
    have hRmem {r : R} (hr : r ∈ (K ⊔ zpowers z).subgroupOf R) :
        (r : Q) ∈ K ⊔ zpowers (z ^ e) := hRE ▸ ⟨r.2, mem_subgroupOf.mp hr⟩
    -- The elements of `K ⊔ zpowers (z ^ e)` act trivially on `W` and on `V ⧸ range φ`.
    have hWtriv {g : Q} (hg : g ∈ K ⊔ zpowers (z ^ e)) : W.toRepresentation g = 1 := by
      have hS : K ⊔ zpowers (z ^ e) ≤ W.toRepresentation.ker := by
        refine sup_le (fun k hk ↦ ?_) (zpowers_le.mpr ?_)
        · exact MonoidHom.mem_ker.mpr (LinearMap.ext fun w ↦
            Subtype.ext (LinearMap.congr_fun (hK k hk) (w : V)))
        · exact MonoidHom.mem_ker.mpr (LinearMap.ext fun w ↦ Subtype.ext (hWe w w.2))
      exact MonoidHom.mem_ker.mp (hS hg)
    have hφtriv {g : Q} (hg : g ∈ K ⊔ zpowers (z ^ e)) : (rangeRep hφ).quotient g = 1 := by
      have hS : K ⊔ zpowers (z ^ e) ≤ (rangeRep hφ).quotient.ker := by
        refine sup_le (fun k hk ↦ ?_) (zpowers_le.mpr ?_) <;>
          refine MonoidHom.mem_ker.mpr (LinearMap.ext fun x ↦ ?_) <;>
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        · exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun (hK k hk) v)
        · exact (Submodule.Quotient.eq _).mpr (hφe v)
      exact MonoidHom.mem_ker.mp (hS hg)
    -- Apply the induction hypothesis to `R` acting on `W` and on `V ⧸ range φ`.
    have hwf := hfg.wellFoundedGT hchain hK
    obtain ⟨R₁, hR₁, hsep₁⟩ := ih (h.subgroupOf R) (W.toRepresentation.comp R.subtype)
      (fun r hr ↦ hWtriv (hRmem hr)) (fun w ↦ Subtype.ext (hp w))
      ((isFG_toRepresentation W).comp_subtype R)
    obtain ⟨R₂, hR₂, hsep₂⟩ := ih (h.subgroupOf R) ((rangeRep hφ).quotient.comp R.subtype)
      (fun r hr ↦ hφtriv (hRmem hr))
      (fun x ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rw [← Submodule.Quotient.mk_smul, hp v, Submodule.Quotient.mk_zero])
      ((hfg.of_surjective (φ := (rangeRep hφ).toSubmodule.mkQ) (Submodule.mkQ_surjective _)
        fun _ _ ↦ rfl).comp_subtype R)
    let R₃ : Subgroup Q := (R₁ ⊓ R₂).map R.subtype
    have hR₃ : R₃.FiniteIndex :=
      ⟨by rw [index_map_subtype]; exact mul_ne_zero FiniteIndex.index_ne_zero hR.index_ne_zero⟩
    have hmem₃ (r : R₃) : ∃ s : R, s ∈ R₁ ∧ s ∈ R₂ ∧ (s : Q) = r := by
      obtain ⟨s, hs, hsr⟩ := r.2
      exact ⟨s, hs.1, hs.2, hsr⟩
    refine ⟨R₃, hR₃, fun v hv ↦ ?_⟩
    have hK₃ : ∀ k ∈ K.subgroupOf R₃, (ρ.comp R₃.subtype) k = 1 :=
      fun k hk ↦ hK _ (mem_subgroupOf.mp hk)
    have hwf₃ := (hfg.comp_subtype R₃).wellFoundedGT (hchain.subgroupOf R₃) hK₃
    by_cases hall : ∀ k : ℕ, ∃ w, v = (φ ^ k) w
    · -- The vector `v` lies in `W`.
      have hvW := hW v hall
      obtain ⟨k, hk⟩ := hsep₁ ⟨v, hvW⟩ fun h0 ↦ hv (congrArg Subtype.val h0)
      let W₃ : Subrepresentation (ρ.comp R₃.subtype) :=
        ⟨W.toSubmodule, fun r _ hw ↦ W.apply_mem_toSubmodule r hw⟩
      refine exists_notMem_augmentationFiltration (hchain.subgroupOf R₃) hK₃
        (N := W₃) (D := augmentationFiltration (p : ℤ) W₃ k) le_rfl hvW fun hmem ↦ hk ?_
      have hle := augmentationFiltration_le_map_of_forall_exists (a := (p : ℤ))
        (ρ := (W.toRepresentation.comp R.subtype).comp R₁.subtype) (ρ' := ρ.comp R₃.subtype)
        (φ := W.toSubmodule.subtype) (N := ⊤) (N' := W₃) (fun r ↦ by
          obtain ⟨s, hs₁, _, hsr⟩ := hmem₃ r
          exact ⟨⟨s, hs₁⟩, fun w ↦ by
            change ρ (r : Q) (w : V) = ρ (s : Q) (w : V)
            rw [hsr]⟩) (fun w hw ↦ ⟨⟨w, hw⟩, trivial, rfl⟩) k
      obtain ⟨w, hw, hwv⟩ := hle hmem
      rwa [← Subtype.ext (a1 := w) (a2 := ⟨v, hvW⟩) hwv]
    · exact exists_notMem_of_injective hchain hK hφ hinj (fun r ↦ by
        obtain ⟨s, _, hs₂, hsr⟩ := hmem₃ r
        exact ⟨⟨s, hs₂⟩, by rw [← hsr]; rfl⟩) hsep₂ hall

end Prime

/-! ### Representations on torsion-free groups -/

/-- **Virtual separation for almost all primes.** Let `Q` be a group whose trivial subgroup has a
central chain (`CentralChain`), for example a finitely generated nilpotent group, and let `ρ` be a
representation of `Q` on a torsion-free abelian group `V`, generated as a representation by a
finitely generated subgroup `S`: the translates of `S` generate `V`. Then for all but finitely many
primes `p`, `Q` has a subgroup `R` of finite index, depending on `p`, such that every nonzero
element of `V` lies outside some term of the augmentation filtration of `V`, with scalar `p`, as a
representation of `R` (`AugmentationSeparated`). -/
theorem finite_setOf_not_exists_augmentationSeparated {Q V : Type*} [Group Q] [AddCommGroup V]
    [IsAddTorsionFree V] {n : ℕ} (h : CentralChain n (⊥ : Subgroup Q)) (ρ : Representation ℤ Q V)
    {S : Submodule ℤ V} (hS : S.FG) (hgen : ⨆ g : Q, S.map (ρ g) = ⊤) :
    {p : ℕ | p.Prime ∧ ¬ ∃ R : Subgroup Q, R.FiniteIndex ∧
      AugmentationSeparated (p : ℤ) (ρ.comp R.subtype)}.Finite := by
  have hK : ∀ k ∈ (⊥ : Subgroup Q), ρ k = 1 := fun k hk ↦ by rw [mem_bot.mp hk, map_one]
  have hfg : IsFG ρ := ⟨S, hS, hgen⟩
  obtain ⟨g, hg₀, hg⟩ := exists_separating_of_centralChain h hK hS hgen
  refine (Set.finite_Iic g.natAbs).subset fun p ⟨hprime, hp⟩ ↦ ?_
  by_contra hgp
  have hdvd : ¬ (p : ℤ) ∣ g := fun hdvd ↦
    hgp (Nat.le_of_dvd (Int.natAbs_pos.mpr hg₀) (Int.natCast_dvd.mp hdvd))
  have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hprime
  obtain ⟨hinj, htors⟩ := hg p hpint.ne_zero
    ((Prime.coprime_iff_not_dvd hpint).mpr hdvd) hpint.not_isUnit
  have : Fact p.Prime := ⟨hprime⟩
  let φ : Module.End ℤ V := (p : ℤ) • LinearMap.id
  have hφk (k : ℕ) (v : V) : (φ ^ k) v = (p : ℤ) ^ k • v := by
    induction k generalizing v with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, ih, pow_succ, mul_smul]
      rfl
  have hφ (g : Q) (v : V) : φ (ρ g v) = ρ g (φ v) := (map_smul (ρ g) (p : ℤ) v).symm
  obtain ⟨R, hR, hsep⟩ := exists_finiteIndex_of_isFG (p := p) n h (rangeRep hφ).quotient
    (fun k hk ↦ by rw [mem_bot.mp hk, map_one])
    (fun x ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [← Submodule.Quotient.mk_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩)
    (hfg.of_surjective (φ := (rangeRep hφ).toSubmodule.mkQ) (Submodule.mkQ_surjective _)
      fun _ _ ↦ rfl)
  refine hp ⟨R, hR, fun v hv ↦ ?_⟩
  have hwf := (hfg.comp_subtype R).wellFoundedGT (h.subgroupOf R)
    fun k hk ↦ hK _ (mem_subgroupOf.mp hk)
  refine exists_notMem_of_injective h hK hφ ((injective_iff_map_eq_zero φ).mpr hinj)
    (fun r ↦ ⟨r, rfl⟩) hsep fun hall ↦ hv ?_
  obtain ⟨t, ht₀, ht⟩ := htors v fun k ↦ (hall k).imp fun w hw ↦ hw.trans (hφk k w)
  exact (IsAddTorsionFree.zsmul_eq_zero_iff_right ht₀).mp ht

/-! ### Finite quotients -/

/-- **Finite quotients of the augmentation filtration.** Let `ρ` be a representation of a group `Q`
on an abelian group `V`, generated as a representation by a finitely generated subgroup `S`: the
translates of `S` generate `V`. Suppose that some subgroup `K` of `Q` that acts trivially on `V` has
a central chain (`CentralChain`), and let `R` be a subgroup of finite index of `Q` and `p` a nonzero
natural number. Then the quotient of `V` by each term of its augmentation filtration, with scalar
`p`, as a representation of `R` (`augmentationFiltration`) is finite. -/
theorem finite_quotient_augmentationFiltration {Q V : Type*} [Group Q] [AddCommGroup V] {n : ℕ}
    {K : Subgroup Q} (h : CentralChain n K) {ρ : Representation ℤ Q V} (hK : ∀ k ∈ K, ρ k = 1)
    {S : Submodule ℤ V} (hS : S.FG) (hgen : ⨆ g : Q, S.map (ρ g) = ⊤) (R : Subgroup Q)
    [R.FiniteIndex] {p : ℕ} (hp : p ≠ 0) (k : ℕ) :
    Finite (V ⧸ (augmentationFiltration (p : ℤ)
      (⊤ : Subrepresentation (ρ.comp R.subtype)) k).toSubmodule) := by
  let F := augmentationFiltration (p : ℤ) (⊤ : Subrepresentation (ρ.comp R.subtype))
  have hwf := ((show IsFG ρ from ⟨S, hS, hgen⟩).comp_subtype R).wellFoundedGT (h.subgroupOf R)
    fun k hk ↦ hK _ (mem_subgroupOf.mp hk)
  -- A finitely generated subgroup of `V` spans `V` modulo the `k`-th term.
  have hfg : ∃ S : Submodule ℤ V, S.FG ∧ S ⊔ (F k).toSubmodule = ⊤ := by
    induction k with
    | zero => exact ⟨⊥, Submodule.fg_bot, bot_sup_eq _⟩
    | succ k ih =>
      obtain ⟨S, hS, hSk⟩ := ih
      obtain ⟨S', hS', hgen⟩ := isFG_toRepresentation (F k)
      refine ⟨S ⊔ S'.map (F k).toSubmodule.subtype, hS.sup (hS'.map _), eq_top_iff.mpr ?_⟩
      have hle : ⨆ r : R, S'.map ((F k).toRepresentation r) ≤ (S'.map (F k).toSubmodule.subtype ⊔
          (F (k + 1)).toSubmodule).comap (F k).toSubmodule.subtype := by
        refine iSup_le fun r ↦ ?_
        rintro _ ⟨s, hs, rfl⟩
        have h1 : ρ r (s : V) - s ∈ (F (k + 1)).toSubmodule := by
          rw [augmentationFiltration_succ]
          exact sub_mem_augmentationStep s.2 r
        have h2 := add_mem (Submodule.mem_sup_left (T := (F (k + 1)).toSubmodule)
          (Submodule.mem_map_of_mem (f := (F k).toSubmodule.subtype) hs))
          (Submodule.mem_sup_right h1)
        rwa [Submodule.subtype_apply, add_sub_cancel] at h2
      have hFk : (F k).toSubmodule ≤ S'.map (F k).toSubmodule.subtype ⊔ (F (k + 1)).toSubmodule :=
        fun v hv ↦ hle (x := ⟨v, hv⟩) (hgen ▸ Submodule.mem_top)
      rw [sup_assoc]
      exact hSk.ge.trans (sup_le_sup_left hFk S)
  obtain ⟨S, hS, hSk⟩ := hfg
  have htop : S.map (F k).toSubmodule.mkQ = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨s, hs, d, hd, rfl⟩ := Submodule.mem_sup.mp (hSk ▸ Submodule.mem_top (x := v))
    exact ⟨s, hs, ((Submodule.Quotient.eq _).mpr (by simpa using hd)).symm⟩
  have : Module.Finite ℤ (V ⧸ (F k).toSubmodule) := ⟨htop ▸ hS.map _⟩
  -- The quotient is killed by `p ^ k`.
  have hpow (v : V) : (p : ℤ) ^ k • v ∈ (F k).toSubmodule := by
    clear hS hSk htop this
    induction k with
    | zero => trivial
    | succ k ih =>
      rw [augmentationFiltration_succ, pow_succ', mul_smul]
      exact smul_mem_augmentationStep ih
  refine Module.finite_of_fg_torsion _ fun x ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨⟨(p : ℤ) ^ k, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k (by exact_mod_cast hp))⟩,
    (Submodule.Quotient.mk_eq_zero _).mpr (hpow v)⟩

end MathlibExt.RepresentationTheory
