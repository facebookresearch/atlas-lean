/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
import MathlibExt.GroupTheory.AutomorphismFewFixedPointsPGroupKourovka10Problem68
import MathlibExt.GroupTheory.AlmostRegularAutomorphismDerivedLength.Internal.LieDepth
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.CharP.Lemmas

/-!
# Almost regular automorphisms and derived length

For a finite `p`-group with an automorphism of order `p ^ n` fixing exactly `p ^ m` elements,
`boundedIndexSubgroupOfBoundedDerivedLength_holds` bounds the index of a subgroup in terms of
`p, n, m` and its derived length in terms of `m` alone. Here `p` is prime.

## Outline

* `Internal.LieDepth` provides `linearRate` and `compact_expansion`, the depth estimate for
  finite homocyclic Lie rings and its enlargement hypothesis. `window_bound` below gives
  the corresponding estimate for actions on sections with a bilinear bracket.
* `SectionBounds.relIndex_le_orderBound` bounds the size of normal sections of bounded
  exponent under the period and fixed-point hypotheses.
* `FilteredDerived.filtration_bound` bounds the derived length at the start of a sufficiently
  deep power filtration. It uses the abelian sections and brackets from the proof of
  Medvedev's theorem for automorphisms of order `p`.
* `FilteredDerived.finite_bound` combines the two bounds for an automorphism of a finite
  `p`-group. It supplies the index function in the theorem.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 14.96 (E. I.
Khukhro). UnsolvedMath record UM-00701080 (`KOU-14.96`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

"Bounded in terms of" is made explicit by functions `f(p, n, m)` and `g(m)` chosen before `P`, so
the derived-length bound depends on `m` only. Derived length at most `g(m)` is
`Subgroup.derivedSeries H (g m) = ⊥`; the fixed points of `φ` are the `x` with `φ x = x`.
-/

namespace MathlibExt.GroupTheory.AlmostRegularAutomorphismDerivedLength.Internal.LieDepth

open Submodule
open scoped commutatorElement

variable {p : ℕ} [hp : Fact p.Prime] {n m b e : ℕ}

section Action

variable {G : Type} [Group G] {L : Type} [LieRing L] [LieAlgebra ℤ_[p] L]

/-- Every map preserves the Lie product and the submodules of the direct square stable under
simultaneous left brackets. -/
def Inner (A : G →* Module.End ℤ_[p] L) : Prop :=
  (∀ g x y, A g ⁅x, y⁆ = ⁅A g x, A g y⁆) ∧
    ∀ g (R : Submodule ℤ_[p] (L × L)),
      (∀ (x : L) (v : L × L), v ∈ R → (⁅x, v.1⁆, ⁅x, v.2⁆) ∈ R) →
      ∀ v ∈ R, (A g v.1, A g v.2) ∈ R

variable (A : G →* Module.End ℤ_[p] L)

private lemma invariant (hi : Inner A) (I : LieIdeal ℤ_[p] L) (g : G) (x : L) (hx : x ∈ I) :
    A g x ∈ I := by
  let R := I.toSubmodule.prod I.toSubmodule
  exact (hi.2 g R (fun _ _ h => ⟨I.lie_mem h.1, I.lie_mem h.2⟩) (x, x) ⟨hx, hx⟩).1

private lemma commutes_on (hi : Inner A) (I J : LieIdeal ℤ_[p] L)
    (hb : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ ∈ J) (g : G) (hg : ∀ x, A g x - x ∈ I)
    (h : G) (x : L) (hx : x ∈ I) : A g (A h x) - A h (A g x) ∈ J := by
  let R : Submodule ℤ_[p] (L × L) :=
    { carrier := {v | v.1 ∈ I ∧ A g v.1 - v.2 ∈ J}
      zero_mem' := ⟨I.zero_mem, by simp⟩
      add_mem' := by
        rintro ⟨x,y⟩ ⟨z,w⟩ ⟨hx,hy⟩ ⟨hz,hw⟩
        refine ⟨I.add_mem hx hz, ?_⟩
        change A g (x + z) - (y + w) ∈ J
        rw [map_add, add_sub_add_comm]; exact J.add_mem hy hw
      smul_mem' := by
        rintro c ⟨x,y⟩ ⟨hx,hy⟩
        refine ⟨I.toSubmodule.smul_mem c hx, ?_⟩
        change A g (c • x) - c • y ∈ J
        rw [map_smul, ← smul_sub]; exact J.toSubmodule.smul_mem c hy }
  have hs : ∀ (u : L) (v : L × L), v ∈ R → (⁅u, v.1⁆, ⁅u, v.2⁆) ∈ R := by
    rintro u ⟨y,z⟩ ⟨hy,hz⟩
    refine ⟨I.lie_mem hy, ?_⟩
    change A g ⁅u, y⁆ - ⁅u, z⁆ ∈ J
    have h1 := hb _ (hg u) _ (invariant A hi I g _ hy)
    have h2 : ⁅u, A g y - z⁆ ∈ J := J.lie_mem hz
    rw [sub_lie] at h1
    rw [lie_sub] at h2
    rw [hi.1 g, ← sub_add_sub_cancel _ ⁅u, A g y⁆]
    exact J.add_mem h1 h2
  exact (hi.2 h R hs (x, A g x) ⟨hx, by simp⟩).2

private lemma commutator_action (hi : Inner A) (I J : LieIdeal ℤ_[p] L) (H : Subgroup G)
    (hc : ∀ g ∈ H, ∀ h ∈ H, ∀ x ∈ I, A g (A h x) - A h (A g x) ∈ J) :
    ∀ g ∈ ⁅H, H⁆, ∀ x ∈ I, A g x - x ∈ J := by
  let K : Subgroup G :=
    { carrier := {g | ∀ x ∈ I, A g x - x ∈ J}
      one_mem' := by simp
      mul_mem' := by
        intro g h hg hh x hx
        rw [map_mul, mul_apply_eq_comp, ← sub_add_sub_cancel _ (A h x)]
        exact J.add_mem (hg _ (invariant A hi I h x hx)) (hh x hx)
      inv_mem' := by
        intro g hg x hx
        have h := J.neg_mem (hg _ (invariant A hi I g⁻¹ x hx))
        rwa [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
          one_apply_eq_self, neg_sub] at h }
  have hk : ⁅H, H⁆ ≤ K := by
    refine Subgroup.commutator_le.mpr fun g hg h hh x hx => ?_
    have h1 := hc g hg h hh _ (invariant A hi I g⁻¹ _ (invariant A hi I h⁻¹ x hx))
    have h2 : A h (A g (A g⁻¹ (A h⁻¹ x))) = x := by
      rw [← mul_apply_eq_comp (A g), ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self,
        ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [h2] at h1
    rw [commutatorElement_def, map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp]
    exact h1
  exact fun g hg => hk hg

private lemma act_derived (hi : Inner A) (k : ℕ) : ∀ g ∈ Subgroup.derivedSeries G (2 * k),
    ∀ x, A g x - x ∈ LieAlgebra.derivedSeries ℤ_[p] L k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let I := LieAlgebra.derivedSeries ℤ_[p] L k
    let J := LieAlgebra.derivedSeries ℤ_[p] L (k + 1)
    let H := Subgroup.derivedSeries G (2 * k)
    have hb : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ ∈ J := by
      unfold I J
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeries_def,
        LieAlgebra.derivedSeriesOfIdeal_succ]
      exact fun _ hx _ hy => LieSubmodule.lie_mem_lie hx hy
    have h1 := commutator_action A hi I J H (fun g hg h _ => commutes_on A hi I J hb g (ih g hg) h)
    have h2 : ∀ g ∈ ⁅H, H⁆, ∀ h ∈ ⁅H, H⁆, ∀ x ∈ (⊤ : LieIdeal ℤ_[p] L),
        A g (A h x) - A h (A g x) ∈ J := by
      intro g hg h hh x _
      have hu := h1 g hg _ (ih h (H.commutator_le_self hh) x)
      have hv := h1 h hh _ (ih g (H.commutator_le_self hg) x)
      rw [map_sub] at hu hv
      have he : A g (A h x) - A h (A g x) =
          (A g (A h x) - A g x - (A h x - x)) - (A h (A g x) - A h x - (A g x - x)) := by abel
      rw [he]; exact J.sub_mem hu hv
    rw [Nat.mul_succ, show 2 * k + 2 = 2 * k + 1 + 1 by omega, Subgroup.derivedSeries_succ,
      Subgroup.derivedSeries_succ]
    exact fun g hg x => commutator_action A hi ⊤ J _ h2 g hg x (LieSubmodule.mem_top _)

end Action

section Powers

variable {X : Type} [AddCommGroup X] [Module ℤ_[p] X] {R : Submodule ℤ_[p] X}
  {A : Module.End ℤ_[p] X}

private def Moves (A : Module.End ℤ_[p] X) (R : Submodule ℤ_[p] X) (j : ℕ) : Prop :=
  ∀ x ∈ R, ∃ y ∈ R, A x - x = (p : ℤ_[p]) ^ j • y

private lemma first_order {j : ℕ} (hj : 2 ≤ j) (ha : Moves A R j) (k : ℕ) {x : X} (hx : x ∈ R) :
    ∃ y ∈ R, (A ^ k) x - x = k • (A x - x) + (p : ℤ_[p]) ^ (j + 2) • y := by
  obtain ⟨z, hz, hz'⟩ := ha _ hx
  obtain ⟨w, hw, hw'⟩ := ha _ hz
  have hz2 : A (A x - x) = (A x - x) + (p : ℤ_[p]) ^ (j + 2) • (p : ℤ_[p]) ^ (j - 2) • w := by
    rw [hz', map_smul, eq_add_of_sub_eq' hw', smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add,
      show j + 2 + (j - 2) = j + j by omega]
  induction k with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy, he⟩ := ih
    obtain ⟨t, ht, ht'⟩ := ha _ hy
    have hy' : A y ∈ R := (sub_mem_iff_left R hy).mp (ht' ▸ R.smul_mem _ ht)
    refine ⟨k • ((p : ℤ_[p]) ^ (j - 2) • w) + A y,
      R.add_mem (R.nsmul_mem (R.smul_mem _ hw) _) hy', ?_⟩
    rw [pow_succ', mul_apply_eq_comp, ← sub_add_sub_cancel _ (A x), ← map_sub, he, map_add,
      map_nsmul, hz2, nsmul_add, map_smul, smul_add, smul_comm ((p : ℤ_[p]) ^ (j + 2)) k,
      succ_nsmul]
    abel

private lemma large_power (ha : Moves A R 2) (k : ℕ) {x : X} (hx : x ∈ R) :
    ∃ y ∈ R, (A ^ p ^ k) x - x = (p : ℤ_[p]) ^ k • (A x - x) +
      (p : ℤ_[p]) ^ (k + 3) • y := by
  have step (i : ℕ) : Moves (A ^ p ^ i) R (i + 2) := by
    induction i with
    | zero => simpa
    | succ i ih =>
      intro y hy
      obtain ⟨z, hz, he⟩ := first_order (by omega) ih p hy
      obtain ⟨w, hw, hw'⟩ := ih y hy
      refine ⟨w + (p : ℤ_[p]) • z, R.add_mem hw (R.smul_mem _ hz), ?_⟩
      rw [pow_succ, pow_mul, he, hw', ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_add,
        smul_smul, smul_smul, ← pow_succ', ← pow_succ,
        show i + 1 + 2 = i + 2 + 1 by omega]
  induction k with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy, he⟩ := ih
    obtain ⟨z, hz, hz'⟩ := first_order (by omega) (step k) p hx
    refine ⟨y + z, R.add_mem hy hz, ?_⟩
    rw [pow_succ, pow_mul, hz', he, ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_add, smul_add,
      smul_smul, smul_smul, ← pow_succ', ← pow_succ', add_assoc]

private lemma root_stable {h : ℕ} (hu : Uniform p (2 * b) X) (hh : h + 2 ≤ b)
    (hr : depth p X h ≤ R) (ha : ∀ x : X, A x - x ∈ depth p X 2)
    (ht : Moves (A ^ p ^ b) R (b + 2)) : ∀ x ∈ R, A x ∈ R := by
  have step (k : ℕ) : Moves A (R ⊔ depth p X k) 2 := by
    induction k with
    | zero =>
      intro x _
      obtain ⟨y, hy⟩ := mem_depth.mp (ha x)
      exact ⟨y, mem_sup_right (mem_depth.mpr ⟨y, by simp⟩), hy⟩
    | succ k ih =>
      intro x hx
      obtain ⟨u, hu', v, hv, rfl⟩ := mem_sup.mp hx
      obtain ⟨w, rfl⟩ := mem_depth.mp hv
      obtain ⟨z, hz⟩ := mem_depth.mp (ha w)
      obtain ⟨y, hy, he⟩ := large_power ih b (mem_sup_left hu')
      obtain ⟨t, ht', ht''⟩ := ht u hu'
      have h1 : (p : ℤ_[p]) ^ b • (A u - u - (p : ℤ_[p]) ^ 2 • (t - (p : ℤ_[p]) • y)) = 0 := by
        rw [smul_sub, smul_smul, ← pow_add, smul_sub _ t, smul_smul, ← pow_succ, ← ht'', he,
          add_sub_cancel_right, sub_self]
      have h2 := depth_anti (show 2 + h ≤ 2 * b - b by omega)
        (mem_depth.mpr (hu.roots b (by omega) _ h1))
      obtain ⟨d, hd⟩ := mem_depth.mp h2
      rw [pow_add, mul_smul, sub_eq_iff_eq_add] at hd
      have hy' : (p : ℤ_[p]) • y ∈ R ⊔ depth p X (k + 1) := by
        obtain ⟨r, hr', t, ht', rfl⟩ := mem_sup.mp hy
        obtain ⟨l, rfl⟩ := mem_depth.mp ht'
        rw [smul_add]
        exact add_mem (mem_sup_left (R.smul_mem _ hr'))
          (mem_sup_right (mem_depth.mpr ⟨l, by rw [pow_succ', mul_smul]⟩))
      refine ⟨_, add_mem (add_mem (mem_sup_left (hr (mem_depth.mpr ⟨d, rfl⟩)))
        (sub_mem (mem_sup_left ht') hy')) (mem_sup_right (mem_depth.mpr ⟨z, rfl⟩)), ?_⟩
      rw [map_add, map_smul, add_sub_add_comm, ← smul_sub, hz, hd, smul_add, smul_add,
        smul_comm ((p : ℤ_[p]) ^ (k + 1))]
  have h := step h
  rw [sup_eq_left.mpr hr] at h
  intro x hx
  obtain ⟨y, hy, he⟩ := h _ hx
  exact (sub_mem_iff_left R hx).mp (by rw [he]; exact R.smul_mem _ hy)

private lemma pair_stable {h : ℕ} (hu : Uniform p (2 * b) X) (hh : h + 2 ≤ b)
    (ha : ∀ x : X, A x - x ∈ depth p X 2) (Z : X → X)
    (ht : ∀ x, (A ^ p ^ b) x - x = (p : ℤ_[p]) ^ (b + 2) • Z x)
    (P : Submodule ℤ_[p] ((X ⧸ depth p X h) × (X ⧸ depth p X h)))
    (hP : ∀ x y, ((depth p X h).mkQ x, (depth p X h).mkQ y) ∈ P →
      ((depth p X h).mkQ (Z x), (depth p X h).mkQ (Z y)) ∈ P) :
    ∀ x y, ((depth p X h).mkQ x, (depth p X h).mkQ y) ∈ P →
      ((depth p X h).mkQ (A x), (depth p X h).mkQ (A y)) ∈ P := by
  let I := depth p X h
  let M := P.comap (I.mkQ.prodMap I.mkQ)
  let B := A.prodMap A
  have hpw (k : ℕ) (x y : X) : (B ^ k) (x, y) = ((A ^ k) x, (A ^ k) y) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, ih]; rfl
  have hx : Uniform p (2 * b) (X × X) := by
    refine ⟨fun x => Prod.ext (hu.killed _) (hu.killed _), fun a ha x hx => ?_⟩
    obtain ⟨y, hy⟩ := hu.roots a ha x.1 (congrArg Prod.fst hx)
    obtain ⟨z, hz⟩ := hu.roots a ha x.2 (congrArg Prod.snd hx)
    exact ⟨(y,z), Prod.ext hy hz⟩
  have hm : depth p (X × X) h ≤ M := by
    intro x ha
    obtain ⟨y, rfl⟩ := mem_depth.mp ha
    have h0 (u : X) : I.mkQ ((p : ℤ_[p]) ^ h • u) = 0 :=
      (Quotient.mk_eq_zero _).mpr (mem_depth.mpr ⟨u, rfl⟩)
    change (I.mkQ ((p : ℤ_[p]) ^ h • y.1), I.mkQ ((p : ℤ_[p]) ^ h • y.2)) ∈ P
    rw [h0, h0]; exact P.zero_mem
  have hB (x : X × X) : B x - x ∈ depth p (X × X) 2 := by
    obtain ⟨u, hu⟩ := mem_depth.mp (ha x.1)
    obtain ⟨v, hv⟩ := mem_depth.mp (ha x.2)
    exact mem_depth.mpr ⟨(u, v), Prod.ext hu hv⟩
  have hr : Moves (B ^ p ^ b) M (b + 2) := by
    rintro ⟨x,y⟩ hxy
    refine ⟨(Z x, Z y), hP x y hxy, ?_⟩
    rw [hpw]; exact Prod.ext (ht x) (ht y)
  exact fun x y hxy => root_stable hx hh hm hB hr (x,y) hxy

end Powers

section Window

variable {X : Type} [AddCommGroup X] [Module ℤ_[p] X] {h : ℕ}

/-- Bilinear data in a homocyclic section at scale `b`. -/
structure Window (p b : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X] [Module ℤ_[p] X]
    (B : X →ₗ[ℤ_[p]] X →ₗ[ℤ_[p]] X) : Prop where
  unif : Uniform p (2 * b) X
  alt : ∀ x, B x x = 0
  div : ∀ x y, B x y ∈ depth p X (b + 2)
  jac : ∀ x y z u v w, (p : ℤ_[p]) ^ b • u = B y z → (p : ℤ_[p]) ^ b • v = B x y →
    (p : ℤ_[p]) ^ b • w = B x z → B x u = B v z + B y w

variable {B : X →ₗ[ℤ_[p]] X →ₗ[ℤ_[p]] X}

private lemma Window.law (hw : Window p b X B) (hh : h + 4 ≤ b)
    (Z : X → X → X) (hz : ∀ x y, (p : ℤ_[p]) ^ (b + 2) • Z x y = B x y) :
    ∃ D : Law p (X ⧸ depth p X h), ∀ x y,
      D.op ((depth p X h).mkQ x) ((depth p X h).mkQ y) = (depth p X h).mkQ (Z x y) := by
  refine lift_divided ((p : ℤ_[p]) ^ (b + 2) • LinearMap.id) Z B (fun x hx => ?_) hz hw.alt ?_
  · exact hw.unif.cancel (a := b + 2) (by omega) (by
      change (p : ℤ_[p]) ^ (b + 2) • x = 0 at hx
      rw [hx]; exact zero_mem _)
  intro x y z
  have h' (u v : X) : (p : ℤ_[p]) ^ b • (p : ℤ_[p]) ^ 2 • Z u v = B u v := by
    rw [smul_smul, ← pow_add, hz]
  have hj := hw.jac x y z _ _ _ (h' y z) (h' x y) (h' x z)
  rw [map_smul, map_smul, LinearMap.smul_apply, map_smul] at hj
  have he (u v : X) : (p : ℤ_[p]) ^ (b + 4) • Z u v = (p : ℤ_[p]) ^ 2 • B u v := by
    rw [← hz, smul_smul, ← pow_add, show 2 + (b + 2) = b + 4 by omega]
  apply hw.unif.cancel (a := b + 4) (by omega)
  rw [smul_sub, smul_add, he, he, he, hj, sub_self]
  exact zero_mem _

private noncomputable def reduction (h : ℕ) (A : Module.End ℤ_[p] X) :
    Module.End ℤ_[p] (X ⧸ depth p X h) :=
  (depth p X h).mapQ _ A (depth_map A h)

private lemma reduction_mk (A : Module.End ℤ_[p] X) (x : X) :
    reduction h A ((depth p X h).mkQ x) = (depth p X h).mkQ (A x) := rfl

private lemma Window.compat (hw : Window p b X B) (hh : h + 4 ≤ b)
    (Z : X → X → X) (hz : ∀ x y, (p : ℤ_[p]) ^ (b + 2) • Z x y = B x y)
    (D : Law p (X ⧸ depth p X h)) (hd : ∀ x y,
      D.op ((depth p X h).mkQ x) ((depth p X h).mkQ y) = (depth p X h).mkQ (Z x y))
    (A : Module.End ℤ_[p] X) (ha : ∀ x y, A (B x y) = B (A x) (A y)) :
    ∀ x y, reduction h A (D.op x y) = D.op (reduction h A x) (reduction h A y) := by
  intro x y
  obtain ⟨x, rfl⟩ := (depth p X h).mkQ_surjective x
  obtain ⟨y, rfl⟩ := (depth p X h).mkQ_surjective y
  rw [hd, reduction_mk, reduction_mk, reduction_mk, hd, ← sub_eq_zero, ← map_sub,
    mkQ_apply, Quotient.mk_eq_zero]
  apply hw.unif.cancel (a := b + 2) (by omega)
  rw [smul_sub, ← map_smul, hz, ha, hz, sub_self]; exact zero_mem _

variable {G : Type} [Group G]

private noncomputable def reduce_action (h : ℕ) (A : G →* Module.End ℤ_[p] X) :
    G →* Module.End ℤ_[p] (X ⧸ depth p X h) where
  toFun g := reduction h (A g)
  map_one' := by
    rw [map_one]; refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := (depth p X h).mkQ_surjective x; rfl
  map_mul' g k := by
    rw [map_mul]; refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := (depth p X h).mkQ_surjective x; rfl

private lemma drop_depth (he : e ≤ h) {x : X} (hx : (depth p X h).mkQ x ∈
    depth p (X ⧸ depth p X h) e) : x ∈ depth p X e := by
  obtain ⟨y, hy⟩ := mem_depth.mp hx
  obtain ⟨y, rfl⟩ := (depth p X h).mkQ_surjective y
  rw [← map_smul, ← sub_eq_zero, ← map_sub, mkQ_apply, Quotient.mk_eq_zero] at hy
  exact (sub_mem_iff_left _ (mem_depth.mpr ⟨y, rfl⟩)).mp (depth_anti he hy)

/-- For fixed prime `p` and natural `n,m`, on finite windows of scale
`b ≥ rate m * e + 4` with `e` sufficiently large,
if the bracket admits a symmetry of period dividing `p ^ n` with at most `p ^ m` fixed points,
then the `2 * m`-th derived subgroup of a group acting by bracket symmetries congruent to the
identity modulo `p ^ 2`, whose `p ^ b`-th powers differ from the identity by left brackets,
acts trivially modulo `p ^ e`. -/
theorem window_bound (p : ℕ) [Fact p.Prime] (n m : ℕ) : ∃ e₀, ∀ e ≥ e₀, ∀ b,
    rate m * e + 4 ≤ b → ∀ {X : Type} [AddCommGroup X] [Module ℤ_[p] X] [Finite X]
    {B : X →ₗ[ℤ_[p]] X →ₗ[ℤ_[p]] X}, Window p b X B → ∀ φ : Module.End ℤ_[p] X,
    (∀ x y, φ (B x y) = B (φ x) (φ y)) → φ ^ p ^ n = 1 →
    Nat.card (LinearMap.ker (φ - 1)) ≤ p ^ m → ∀ {G : Type} [Group G]
    (A : G →* Module.End ℤ_[p] X), (∀ g x y, A g (B x y) = B (A g x) (A g y)) →
    (∀ g x, A g x - x ∈ depth p X 2) → (∀ g, ∃ v, ∀ x, (A g ^ p ^ b) x - x = B v x) →
    ∀ g ∈ Subgroup.derivedSeries G (2 * m), ∀ x, A g x - x ∈ depth p X e := by
  obtain ⟨e₀, hrate⟩ := linearRate n m (compact_expansion p n)
  refine ⟨e₀, fun e he b hb X _ _ _ B hw φ hφ ht hc G _ A ha h2 hB => ?_⟩
  let h := b - 4
  have hh : h + 4 ≤ b := by omega
  have hm : 1 ≤ rate m := by cases m <;> simp [rate]
  have heh : e ≤ h := (Nat.le_mul_of_pos_left _ hm).trans (by omega)
  have hZ (x y : X) : ∃ z, (p : ℤ_[p]) ^ (b + 2) • z = B x y := hw.div _ _
  choose Z hZ using hZ
  obtain ⟨D, hd⟩ := hw.law hh Z hZ
  let I := depth p X h
  let W := X ⧸ I
  let _ := D.ring
  let _ := D.algebra
  have : Finite W := Finite.of_surjective _ I.mkQ_surjective
  have hun : Uniform p h W := uniform_depth (fun x hx =>
    depth_anti (by omega) (mem_depth.mpr (hw.unif.roots h (by omega) x hx)))
  have hs : Small p n m (reduction h φ) := by
    refine ⟨hw.compat hh Z hZ D hd φ hφ, quotient_period ht _, ?_⟩
    exact (card_ker_quotient φ I (depth_map φ h)).le.trans
      ((index_anti le_sup_left).trans ((index_range _).le.trans hc))
  have hinner : Inner (reduce_action h A) := by
    refine ⟨fun g => hw.compat hh Z hZ D hd (A g) (ha g), fun g R hr v hv => ?_⟩
    obtain ⟨u, hu⟩ := hB g
    obtain ⟨x,y⟩ := v
    obtain ⟨x, rfl⟩ := I.mkQ_surjective x
    obtain ⟨y, rfl⟩ := I.mkQ_surjective y
    refine pair_stable hw.unif (show h + 2 ≤ b by omega) (h2 g) (Z u)
      (fun x => (hu x).trans (hZ _ _).symm) R ?_ x y hv
    intro x y hxy
    rw [← hd, ← hd]; exact hr (I.mkQ u) (I.mkQ x, I.mkQ y) hxy
  intro g hg x
  have hD := hrate e he h (by omega) hun _ hs
  apply drop_depth heh
  rw [map_sub]
  exact hD (act_derived (reduce_action h A) hinner m g hg (I.mkQ x))

end Window

end MathlibExt.GroupTheory.AlmostRegularAutomorphismDerivedLength.Internal.LieDepth

open scoped commutatorElement

namespace MathlibExt.GroupTheory.SectionBounds

open AutomorphismFewFixedPointsPGroupKourovka10Problem68Wanted.Internal

section Abel

variable {V : Type*} [AddCommGroup V]

/-- If `f ^ N = 0` then `|V| ≤ |ker f| ^ N`. -/
lemma card_le_card_ker_pow [Finite V] (f : AddMonoid.End V) (N : ℕ) (hf : f ^ N = 0) :
    Nat.card V ≤ Nat.card (f : V →+ V).ker ^ N := by
  have key : ∀ i, Nat.card ((f ^ i : AddMonoid.End V) : V →+ V).range ≤
      Nat.card (f : V →+ V).ker * Nat.card ((f ^ (i + 1) : AddMonoid.End V) : V →+ V).range := by
    intro i
    let g : ((f ^ i : AddMonoid.End V) : V →+ V).range →+ V :=
      (f : V →+ V).comp (AddSubgroup.subtype _)
    have h1 := AddSubgroup.card_ker_mul_card_range g
    have h2 : Nat.card g.ker ≤ Nat.card (f : V →+ V).ker := by
      refine Nat.card_le_card_of_injective (fun x => ⟨(x.1 : V), x.2⟩) ?_
      intro x y hxy
      have := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext this)
    have h3 : Nat.card g.range ≤ Nat.card ((f ^ (i + 1) : AddMonoid.End V) : V →+ V).range := by
      refine Nat.card_le_card_of_injective (fun x => ⟨(x.1 : V), ?_⟩) ?_
      · obtain ⟨⟨y, ⟨z, rfl⟩⟩, hy⟩ := x.2
        refine ⟨z, ?_⟩
        rw [← hy]
        rw [pow_succ']; rfl
      · intro x y hxy
        have := congrArg Subtype.val hxy
        exact Subtype.ext this
    rw [← h1]
    exact Nat.mul_le_mul h2 h3
  have h0 : Nat.card ((f ^ 0 : AddMonoid.End V) : V →+ V).range = Nat.card V := by
    rw [pow_zero]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun x => ⟨x, rfl⟩)
  have hind : ∀ i, Nat.card V ≤ Nat.card (f : V →+ V).ker ^ i *
      Nat.card ((f ^ i : AddMonoid.End V) : V →+ V).range := by
    intro i
    induction i with
    | zero => rw [h0, pow_zero, one_mul]
    | succ i ih =>
      refine ih.trans ?_
      rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (key i)
  have h4 := hind N
  have h5 : Nat.card ((f ^ N : AddMonoid.End V) : V →+ V).range = 1 := by
    rw [hf]
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => ?_⟩, ⟨⟨0, zero_mem _⟩⟩⟩
    obtain ⟨_, ⟨a, rfl⟩⟩ := x
    obtain ⟨_, ⟨b, rfl⟩⟩ := y
    rfl
  rwa [h5, mul_one] at h4

/-- `(ψ - 1) ^ (p ^ e)` is divisible by `p` when `ψ ^ (p ^ e) = 1`. -/
lemma exists_sub_one_pow_eq {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime) (e : ℕ) (ψ : R)
    (hψ : ψ ^ p ^ e = 1) : ∃ g : R, (ψ - 1) ^ p ^ e = p * g := by
  obtain ⟨r, hr⟩ := (Commute.neg_one_right ψ).exists_add_pow_prime_pow_eq hp e
  rw [← sub_eq_add_neg] at hr
  rcases hp.eq_two_or_odd' with rfl | hodd
  · rcases e with _ | e
    · refine ⟨0, ?_⟩
      rw [pow_zero, pow_one] at hψ ⊢
      rw [hψ, sub_self, mul_zero]
    · have hev : Even (2 ^ (e + 1)) := (Nat.even_pow.mpr ⟨even_two, e.succ_ne_zero⟩)
      refine ⟨1 + ψ * (-1) * r, ?_⟩
      rw [hr, hψ, hev.neg_one_pow]
      simp only [Nat.cast_ofNat, mul_add, mul_one, mul_assoc, one_add_one_eq_two]
  · have hodd' : Odd (p ^ e) := hodd.pow
    refine ⟨ψ * (-1) * r, ?_⟩
    rw [hr, hψ, hodd'.neg_one_pow, add_neg_cancel, zero_add]
    simp only [mul_assoc]

/-- A finite abelian group of exponent dividing `p ^ k` with an automorphism `ψ` satisfying
`ψ ^ (p ^ e) = 1` and fixing at most `p ^ m` elements has order at most `p ^ (m * (p ^ e * k))`. -/
lemma card_le_of_fixed [Finite V] {p : ℕ} (hp : p.Prime) (e k m : ℕ) (ψ : AddMonoid.End V)
    (hψ : ψ ^ p ^ e = 1) (hV : ∀ v : V, p ^ k • v = 0)
    (hfix : Nat.card ((ψ - 1 : AddMonoid.End V) : V →+ V).ker ≤ p ^ m) :
    Nat.card V ≤ p ^ (m * (p ^ e * k)) := by
  obtain ⟨g, hg⟩ := exists_sub_one_pow_eq hp e ψ hψ
  have h0 : (ψ - 1) ^ (p ^ e * k) = 0 := by
    rw [pow_mul, hg, (Nat.cast_commute p g).mul_pow]
    ext v
    change ((p : AddMonoid.End V) ^ k) ((g ^ k) v) = 0
    rw [← Nat.cast_pow, AddMonoid.End.natCast_apply, hV]
  refine (card_le_card_ker_pow _ _ h0).trans ?_
  rw [show p ^ (m * (p ^ e * k)) = (p ^ m) ^ (p ^ e * k) from pow_mul _ _ _]
  exact Nat.pow_le_pow_left hfix _

end Abel

section Section

variable {Γ : Type} [Group Γ]

variable {p : ℕ}

/-- In a finite group, let `A/K` be an abelian section of exponent dividing `p ^ k` with both
subgroups normal and `p` prime. If `t ^ (p ^ e) = 1` and at most `p ^ m` elements of `A` commute
with `t`, the section has order at most `p ^ (m * (p ^ e * k))`. -/
lemma relIndex_le_of_abelian [Finite Γ] (hp : p.Prime) {A K : Subgroup Γ} [hA : A.Normal]
    [hK : K.Normal] (hKA : K ≤ A) (hcomm : ∀ x ∈ A, ∀ y ∈ A, ⁅x, y⁆ ∈ K) {t : Γ} {e : ℕ}
    (ht : t ^ p ^ e = 1) {m k : ℕ} (hfix : Nat.card {x : Γ // x ∈ A ∧ t * x = x * t} ≤ p ^ m)
    (hexp : ∀ x ∈ A, x ^ p ^ k ∈ K) : K.relIndex A ≤ p ^ (m * (p ^ e * k)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S, hS⟩ := nonempty_abelianSection (p := p) k hcomm hexp
  have := S.finite
  let F := Module.toAddMonoidEnd (Module.End ℤ_[p] S.carrier) S.carrier
  have hz (x : S.carrier) : p ^ k • x = 0 := by
    have h := S.pow_smul x
    rwa [hS, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at h
  have hcard := card_le_of_fixed hp e k m (F (S.conj t))
    (by rw [← map_pow, S.conj_pow, ht, S.conj_one, map_one]) hz
    ((S.card_ker_conj_le hKA t).trans hfix)
  refine le_trans ?_ hcard
  refine Nat.card_le_card_of_injective (fun x : A ⧸ K.subgroupOf A => S.proj x.out) ?_
  intro x y hxy
  change S.proj x.out = S.proj y.out at hxy
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  apply (S.proj_eq_zero_iff _ (A.mul_mem (A.inv_mem x.out.2) y.out.2)).mp
  rw [S.proj_mul _ (A.inv_mem x.out.2) _ y.out.2, ← hxy,
    ← S.proj_mul _ (A.inv_mem x.out.2) _ x.out.2, inv_mul_cancel, S.proj_one]

/-- The bound for the order of a section of exponent dividing `p ^ k`. -/
def orderBound (p e m k : ℕ) : ℕ :=
  p ^ (m * (p ^ e * k)) * (p ^ (m * (p ^ e * k))) ^ p ^ (m * (p ^ e * k))

/-- In a finite `p`-group, a section `N/K` of normal subgroups of exponent dividing `p ^ k` has
order at most `orderBound p e m k`, when `t ^ (p ^ e) = 1` and at most `p ^ m` elements of `N`
commute with `t`. -/
lemma relIndex_le_orderBound [Finite Γ] (hp : p.Prime) (hΓ : IsPGroup p Γ) {N K : Subgroup Γ}
    [hN : N.Normal] [hK : K.Normal] (hKN : K ≤ N) {t : Γ} {e : ℕ} (ht : t ^ p ^ e = 1) {m k : ℕ}
    (hfix : Nat.card {x : Γ // x ∈ N ∧ t * x = x * t} ≤ p ^ m) (hexp : ∀ x ∈ N, x ^ p ^ k ∈ K) :
    K.relIndex N ≤ orderBound p e m k := by
  classical
  have hKcomm : ∀ x ∈ K, ∀ y : Γ, ⁅x, y⁆ ∈ K := fun x hx y => by
    have h : ⁅x, y⁆ = x * (y * x⁻¹ * y⁻¹) := by rw [commutatorElement_def]; group
    rw [h]; exact K.mul_mem hx (hK.conj_mem _ (K.inv_mem hx) y)
  -- a maximal normal subgroup between `K` and `N` that is abelian modulo `K`
  let 𝒜 : Set (Subgroup Γ) := {A | A.Normal ∧ K ≤ A ∧ A ≤ N ∧ ∀ x ∈ A, ∀ y ∈ A, ⁅x, y⁆ ∈ K}
  have h𝒜 : 𝒜.Nonempty := ⟨K, hK, le_rfl, hKN, fun x hx y _ => hKcomm x hx y⟩
  obtain ⟨A, ⟨hA, hKA, hAN, hAcomm⟩, hmax⟩ := (Set.toFinite 𝒜).exists_maximal h𝒜
  have hfixA := (card_fixed_mono hAN t).trans hfix
  have hKAidx := relIndex_le_of_abelian hp hKA hAcomm ht hfixA (fun x hx => hexp x (hAN hx))
  -- elements of `N` centralising `A` modulo `K` lie in `A`
  have hcent : ∀ x ∈ N, (∀ a ∈ A, ⁅x, a⁆ ∈ K) → x ∈ A := by
    let C : Subgroup Γ :=
      { carrier := {x | x ∈ N ∧ ∀ a ∈ A, ⁅x, a⁆ ∈ K}
        mul_mem' := by
          rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
          refine ⟨N.mul_mem hx hy, fun a ha => ?_⟩
          have h : ⁅x * y, a⁆ = x * ⁅y, a⁆ * x⁻¹ * ⁅x, a⁆ := by
            simp only [commutatorElement_def]; group
          rw [h]; exact K.mul_mem (hK.conj_mem _ (hy' a ha) x) (hx' a ha)
        one_mem' := ⟨N.one_mem, fun a _ => by simp⟩
        inv_mem' := by
          rintro x ⟨hx, hx'⟩
          refine ⟨N.inv_mem hx, fun a ha => ?_⟩
          have h : ⁅x⁻¹, a⁆ = x⁻¹ * ⁅x, a⁆⁻¹ * x⁻¹⁻¹ := by
            simp only [commutatorElement_def]; group
          rw [h]; exact hK.conj_mem _ (K.inv_mem (hx' a ha)) _ }
    have hCnormal : C.Normal := by
      refine ⟨fun x ⟨hx, hx'⟩ g => ⟨hN.conj_mem x hx g, fun a ha => ?_⟩⟩
      have h : ⁅g * x * g⁻¹, a⁆ = g * ⁅x, g⁻¹ * a * g⁻¹⁻¹⁆ * g⁻¹ := by
        simp only [commutatorElement_def]; group
      rw [h]; exact hK.conj_mem _ (hx' _ (hA.conj_mem a ha g⁻¹)) g
    intro x hx hx'
    by_contra hxA
    have hCA : ¬ C ≤ A := fun h => hxA (h ⟨hx, hx'⟩)
    have := Fact.mk hp
    have : Group.IsNilpotent Γ := hΓ.isNilpotent
    let D : ℕ → Subgroup Γ := fun k => Nat.rec (motive := fun _ => Subgroup Γ) C
      (fun _ D => ⁅D, ⊤⁆) k
    have hDsucc (k : ℕ) : D (k + 1) = ⁅D k, ⊤⁆ := rfl
    have hDnormal (k : ℕ) : (D k).Normal := by
      induction k with
      | zero => exact hCnormal
      | succ k ih => rw [hDsucc]; exact @Subgroup.commutator_normal _ _ (D k) ⊤ ih inferInstance
    have hDC (k : ℕ) : D k ≤ C := by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have := hDnormal k
        rw [hDsucc]; exact (Subgroup.commutator_le_left (D k) ⊤).trans ih
    have hDlow (k : ℕ) : D k ≤ (⊤ : Subgroup Γ).lowerCentralSeries k := by
      induction k with
      | zero => exact le_top
      | succ k ih =>
        rw [hDsucc, Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mono ih le_rfl
    obtain ⟨k₀, hk₀⟩ : ∃ k, D k ≤ A := by
      obtain ⟨k, hk⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp this
      exact ⟨k, ((hDlow k).trans hk.le).trans bot_le⟩
    obtain ⟨k, h1, h2⟩ : ∃ k, ¬ D k ≤ A ∧ D (k + 1) ≤ A := by
      by_contra! h
      have h3 (j : ℕ) : ¬ D j ≤ A := by
        induction j with
        | zero => exact hCA
        | succ j ih => exact h j ih
      exact h3 k₀ hk₀
    obtain ⟨y, hyD, hyA⟩ := Set.not_subset.mp h1
    have hyg (g : Γ) : g * y * g⁻¹ * y⁻¹ ∈ A := by
      have h3 := A.inv_mem (h2 (Subgroup.commutator_mem_commutator hyD (Subgroup.mem_top g)))
      rwa [commutatorElement_inv, commutatorElement_def] at h3
    obtain ⟨hyN, hy'⟩ := hDC k hyD
    let A' : Subgroup Γ := Subgroup.closure (A ∪ {y})
    have hAA' : A ≤ A' := fun a ha => Subgroup.subset_closure (Or.inl ha)
    have hyA' : y ∈ A' := Subgroup.subset_closure (Or.inr rfl)
    have hconj : ∀ g : Γ, ∀ z ∈ A', g * z * g⁻¹ ∈ A' := by
      intro g z hz
      induction hz using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with hz | hz
        · exact hAA' (hA.conj_mem z hz g)
        · rw [Set.mem_singleton_iff.mp hz, ← inv_mul_cancel_right (g * y * g⁻¹) y]
          exact A'.mul_mem (hAA' (hyg g)) hyA'
      | one => simp
      | mul z w _ _ hz hw =>
        have h : g * (z * w) * g⁻¹ = (g * z * g⁻¹) * (g * w * g⁻¹) := by group
        rw [h]; exact A'.mul_mem hz hw
      | inv z _ hz =>
        have h : g * z⁻¹ * g⁻¹ = (g * z * g⁻¹)⁻¹ := by group
        rw [h]; exact A'.inv_mem hz
    have hA'normal : A'.Normal := ⟨fun z hz g => hconj g z hz⟩
    -- commutators of generators lie in `K`
    have hstep : ∀ (B : Set Γ) (z : Γ), (∀ w ∈ B, ⁅w, z⁆ ∈ K) →
        ∀ w ∈ Subgroup.closure B, ⁅w, z⁆ ∈ K := by
      intro B z hB w hw
      induction hw using Subgroup.closure_induction with
      | mem w hw => exact hB w hw
      | one => simp
      | mul u v _ _ hu hv =>
        have h : ⁅u * v, z⁆ = u * ⁅v, z⁆ * u⁻¹ * ⁅u, z⁆ := by
          simp only [commutatorElement_def]; group
        rw [h]; exact K.mul_mem (hK.conj_mem _ hv u) hu
      | inv u _ hu =>
        have h : ⁅u⁻¹, z⁆ = u⁻¹ * ⁅u, z⁆⁻¹ * u⁻¹⁻¹ := by
          simp only [commutatorElement_def]; group
        rw [h]; exact hK.conj_mem _ (K.inv_mem hu) _
    have hgen : ∀ u ∈ (A ∪ {y} : Set Γ), ∀ w ∈ (A ∪ {y} : Set Γ), ⁅u, w⁆ ∈ K := by
      rintro u (hu | hu) w (hw | hw)
      · exact hAcomm u hu w hw
      · rw [Set.mem_singleton_iff.mp hw, ← commutatorElement_inv]
        exact K.inv_mem (hy' u hu)
      · rw [Set.mem_singleton_iff.mp hu]; exact hy' w hw
      · rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hw, commutatorElement_self]
        exact K.one_mem
    have hA'comm : ∀ u ∈ A', ∀ w ∈ A', ⁅u, w⁆ ∈ K := by
      intro u hu w hw
      refine hstep _ w (fun u hu => ?_) u hu
      rw [← commutatorElement_inv]
      exact K.inv_mem (hstep _ u (fun w hw => hgen w hw u hu) w hw)
    have hA'N : A' ≤ N :=
      (Subgroup.closure_le _).mpr (Set.union_subset hAN (Set.singleton_subset_iff.mpr hyN))
    exact hyA (hmax ⟨hA'normal, hKA.trans hAA', hA'N, hA'comm⟩ hAA' hyA')
  -- count
  set s : Subgroup A := K.subgroupOf A with hs
  have hmem (a b : A) : (QuotientGroup.mk a : A ⧸ s) = QuotientGroup.mk b ↔
      (a : Γ)⁻¹ * b ∈ K := by
    rw [QuotientGroup.eq, hs, Subgroup.mem_subgroupOf]; simp
  let cg (g : Γ) : A →* A :=
    { toFun := fun a => ⟨g * a * g⁻¹, hA.conj_mem _ a.2 g⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp [mul_assoc] }
  have hcg (g : Γ) : s ≤ s.comap (cg g) := by
    intro a ha
    change cg g a ∈ s
    rw [hs, Subgroup.mem_subgroupOf] at ha ⊢
    exact hK.conj_mem _ ha g
  let act (g : Γ) : A ⧸ s → A ⧸ s := QuotientGroup.map s s (cg g) (hcg g)
  have hAN' : A.relIndex N ≤ Nat.card (A ⧸ s → A ⧸ s) := by
    refine Nat.card_le_card_of_injective (fun x : N ⧸ A.subgroupOf N => act (x.out : Γ)) ?_
    intro x y hxy
    set g : N := x.out with hg
    set h : N := y.out with hh
    have h3 : (h : Γ)⁻¹ * g ∈ A := by
      refine hcent _ (N.mul_mem (N.inv_mem h.2) g.2) fun a ha => ?_
      have h4 : (QuotientGroup.mk (cg g ⟨a, ha⟩) : A ⧸ s) = QuotientGroup.mk (cg h ⟨a, ha⟩) :=
        congrFun hxy (QuotientGroup.mk ⟨a, ha⟩)
      rw [hmem] at h4
      change ((g : Γ) * a * (g : Γ)⁻¹)⁻¹ * ((h : Γ) * a * (h : Γ)⁻¹) ∈ K at h4
      have h5 := hK.conj_mem _ (K.inv_mem h4) ((g : Γ) * a * (g : Γ)⁻¹)
      have h6 := hK.conj_mem _ h5 (h : Γ)⁻¹
      have h7 : ⁅(h : Γ)⁻¹ * g, a⁆ = (h : Γ)⁻¹ * ((g : Γ) * a * (g : Γ)⁻¹ *
          (((g : Γ) * a * (g : Γ)⁻¹)⁻¹ * ((h : Γ) * a * (h : Γ)⁻¹))⁻¹ *
          ((g : Γ) * a * (g : Γ)⁻¹)⁻¹) * (h : Γ)⁻¹⁻¹ := by
        simp only [commutatorElement_def]; group
      rw [h7]; exact h6
    rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y]
    refine (QuotientGroup.eq (s := A.subgroupOf N)).mpr ?_
    rw [Subgroup.mem_subgroupOf]
    have h8 : ((g⁻¹ * h : N) : Γ) = ((h : Γ)⁻¹ * g)⁻¹ := by simp
    rw [h8]; exact A.inv_mem h3
  have hQ : Nat.card (A ⧸ s) = K.relIndex A := rfl
  rw [← Subgroup.relIndex_mul_relIndex K A N hKA hAN, orderBound]
  refine Nat.mul_le_mul hKAidx (hAN'.trans ?_)
  rw [Nat.card_fun, hQ]
  exact (Nat.pow_le_pow_left hKAidx _).trans (Nat.pow_le_pow_right (pow_pos hp.pos _) hKAidx)

end Section

end MathlibExt.GroupTheory.SectionBounds

namespace MathlibExt.GroupTheory.FilteredDerived

open AutomorphismFewFixedPointsPGroupKourovka10Problem68Wanted.Internal
open AlmostRegularAutomorphismDerivedLength.Internal
open PowerFiltration
open scoped commutatorElement

variable {p : ℕ} [hp : Fact p.Prime] {Γ : Type} [Group Γ] {s α β b n m : ℕ}
  {P : PowerFiltration p s Γ}

private def stage (H : Subgroup Γ) (i : ℕ) : Subgroup Γ :=
  (Subgroup.derivedSeries H i).map H.subtype

private lemma stage_zero (H : Subgroup Γ) : stage H 0 = H := by
  rw [stage, Subgroup.derivedSeries_zero, ← MonoidHom.range_eq_map, H.range_subtype]

private lemma stage_anti (H : Subgroup Γ) : Antitone (stage H) :=
  fun _ _ h => Subgroup.map_mono (Subgroup.derivedSeries_antitone _ h)

private lemma stage_succ (H : Subgroup Γ) (i : ℕ) : stage H (i + 1) = ⁅stage H i, stage H i⁆ := by
  rw [stage, Subgroup.derivedSeries_succ, Subgroup.map_commutator]; rfl

section Brackets

variable {S : AbelianSection p (P.F (α + 2 * b)) (P.F (α + 4 * b))}
  {B : S.carrier →ₗ[ℤ_[p]] S.carrier →ₗ[ℤ_[p]] S.carrier}

private lemma bracket_symmetry (hB : IsBracket S B) (hs : 1 ≤ s) (g : Γ) (x y : S.carrier) :
    S.conj g (B x y) = B (S.conj g x) (S.conj g y) := by
  obtain ⟨x, hx, rfl⟩ := S.exists_proj_eq x
  obtain ⟨y, hy, rfl⟩ := S.exists_proj_eq y
  obtain ⟨u, hu, he⟩ := exists_representative hs hx
  have hv : P.Cong (α + 3 * b) (g * x * g⁻¹) ((g * u * g⁻¹) ^ p ^ (α + b)) := by
    rw [conj_pow]
    exact ((Cong.refl g).mul he).mul (Cong.refl _)
  rw [S.conj_proj _ hx, S.conj_proj _ hy, hB _ (mul_mem_conj hu g) _ (mul_mem_conj hx g) hv _
    (mul_mem_conj hy g), hB _ hu _ hx he _ hy, S.conj_proj _ (commutator_mem_right hy u)]
  exact congrArg S.proj (map_commutatorElement (MulAut.conj g) u y)

private lemma make_window (hB : IsBracket S B) (hS : S.exponent = 2 * b) (hs : 2 ≤ s)
    (hU : P.Uniform α β) (hβ : α + 4 * b ≤ β) (hb : 2 ≤ b) :
    LieDepth.Window p b S.carrier B := by
  have hs1 : 1 ≤ s := by omega
  refine ⟨⟨by have h := S.pow_smul; rwa [hS] at h, fun i hi x hx => ?_⟩, fun x => ?_, fun x y => ?_,
    hB.leibniz hU hs1 hβ⟩
  · exact exists_eq_smul_of_smul_eq_zero S (by ring) (by omega) hU (by omega) hβ hi hx
  · obtain ⟨x, hx, rfl⟩ := S.exists_proj_eq x
    obtain ⟨u, hu, he⟩ := exists_representative hs1 hx
    rw [hB.apply_eq hs1 hx hx hu hu he he, commutatorElement_self, one_pow, S.proj_one]
  · obtain ⟨x, hx, rfl⟩ := S.exists_proj_eq x
    obtain ⟨y, hy, rfl⟩ := S.exists_proj_eq y
    obtain ⟨u, hu, he⟩ := exists_representative hs1 hx
    rw [hB _ hu _ hx he _ hy]
    exact LieDepth.mem_depth.mpr (exists_proj_eq_smul S (L := 2 * b) (by ring) (by omega)
      (by omega) (P.antitone (by omega) (P.commutator_mem _ _ _ hu _ hy)))

private lemma power_action (hB : IsBracket S B) (g : P.F 0) :
    ∃ v, ∀ x, (S.conj g ^ p ^ b) x - x = B v x := by
  have hg : (g : Γ) ^ p ^ b ∈ P.F b := by simpa using P.pow_pow_mem g.property b
  refine ⟨S.proj (((g : Γ) ^ p ^ b) ^ p ^ (α + b)), fun x => ?_⟩
  obtain ⟨x, hx, rfl⟩ := S.exists_proj_eq x
  rw [S.conj_pow, conj_sub_eq hx, add_sub_cancel_left,
    hB _ hg _ (pow_mem_section hg) (Cong.refl _) _ hx]

private lemma move_all (hs : 2 ≤ s) (hU : P.Uniform α β) (hβ : α + 4 * b ≤ β)
    {e : ℕ} (he : e ≤ b) {g : Γ}
    (hg : ∀ x, S.conj g x - x ∈ LieDepth.depth p S.carrier e)
    {i j : ℕ} (hi : α ≤ i) (hij : j ≤ i + e) (hj : j ≤ α + 4 * b)
    {x : Γ} (hx : x ∈ P.F i) : ⁅g, x⁆ ∈ P.F j := by
  have high {x : Γ} {a d : ℕ} (hx : x ∈ P.F (α + 2 * b + a)) (ha : a ≤ 2 * b)
      (had : d ≤ a + e) (hd : d ≤ 2 * b) : ⁅g, x⁆ ∈ P.F (α + 2 * b + d) := by
    have hx' := P.antitone (show α + 2 * b ≤ α + 2 * b + a by omega) hx
    obtain ⟨y, hy⟩ := exists_proj_eq_smul S (L := 2 * b) (by ring) (by omega) ha hx
    obtain ⟨z, hz⟩ := LieDepth.mem_depth.mp (hg y)
    have hsx : S.proj ⁅g, x⁆ ∈ LieDepth.depth p S.carrier d := by
      rw [← add_sub_cancel_left (S.proj x) (S.proj ⁅g, x⁆), ← conj_sub_eq hx', hy, map_smul,
        ← smul_sub, hz, smul_smul, ← pow_add]
      exact LieDepth.depth_anti had (LieDepth.mem_depth.mpr ⟨z, rfl⟩)
    obtain ⟨w, hw⟩ := LieDepth.mem_depth.mp hsx
    exact mem_of_proj_eq_smul S (L := 2 * b) (by ring) hd (commutator_mem_right hx' g) hw
  by_cases h : i ≤ α + 2 * b
  · apply P.antitone hij
    let k := α + 2 * b - i
    have hki : i + k = α + 2 * b := by omega
    apply hU.commutator_mem_of_pow hs hi hx k (by omega)
    have hxk := P.pow_pow_mem hx k
    rw [hki] at hxk ⊢
    exact high (a := 0) hxk (by omega) (by omega) (by omega)
  · let a := min i (α + 4 * b) - (α + 2 * b)
    have h1 : α + 2 * b + a ≤ i := by omega
    have h2 := high (a := a) (d := min (a + e) (2 * b)) (P.antitone h1 hx)
      (by omega) (by omega) (by omega)
    exact P.antitone (by omega) h2

end Brackets

variable [Finite Γ]

private def few (P : PowerFiltration p s Γ) (t : Γ) (m : ℕ) : Prop :=
  Nat.card {x : Γ // x ∈ P.F 0 ∧ t * x = x * t} ≤ p ^ m

private lemma exists_movement (p : ℕ) [Fact p.Prime] (n m : ℕ) : ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ b,
    LieDepth.rate m * e + 4 ≤ b → ∀ {Γ : Type} [Group Γ] [Finite Γ] {s α β : ℕ}
    {P : PowerFiltration p s Γ}, 2 ≤ s → P.Uniform α β → α + 4 * b ≤ β → ∀ {t : Γ},
    t ^ p ^ n = 1 → few P t m → ∀ g ∈ stage (P.F 0) (2 * m), ∀ i j, α ≤ i → j ≤ i + e →
    j ≤ α + 4 * b → ∀ x ∈ P.F i, ⁅g, x⁆ ∈ P.F j := by
  obtain ⟨e₀, himp⟩ := LieDepth.window_bound p n m
  refine ⟨e₀, fun e he b hb Γ _ _ s α β P hs hU hβ t ht hfix => ?_⟩
  have hb2 : 2 ≤ b := by omega
  have hm : 0 < LieDepth.rate m := by cases m <;> simp [LieDepth.rate]
  have heb := (Nat.le_mul_of_pos_left e hm).trans (show LieDepth.rate m * e ≤ b by omega)
  obtain ⟨S, hS⟩ := exists_section (P := P) (show α + 4 * b = α + 2 * b + 2 * b by ring) (by omega)
  obtain ⟨B, hB⟩ := exists_bracket S (by omega)
  change IsBracket S B at hB
  have := S.finite
  let A : P.F 0 →* Module.End ℤ_[p] S.carrier :=
    { toFun := fun g => S.conj g
      map_one' := S.conj_one
      map_mul' := fun g h => S.conj_mul g h }
  have h2 (g : P.F 0) (x : S.carrier) : A g x - x ∈ LieDepth.depth p S.carrier 2 := by
    obtain ⟨x, hx, rfl⟩ := S.exists_proj_eq x
    change S.conj g (S.proj x) - S.proj x ∈ _
    rw [conj_sub_eq hx, add_sub_cancel_left]
    exact LieDepth.mem_depth.mpr (exists_proj_eq_smul S (L := 2 * b) (by ring) (by omega)
      (by omega) (P.antitone (by omega) (P.commutator_mem _ _ _ g.property _ hx)))
  have hφ : S.conj t ^ p ^ n = 1 := by rw [S.conj_pow, ht, S.conj_one]
  have hc := (S.card_ker_conj_le (P.antitone (by omega)) t).trans
    ((card_fixed_mono (P.antitone (Nat.zero_le _)) t).trans (show _ ≤ p ^ m from hfix))
  have hA := himp e he b hb (make_window hB hS hs hU hβ hb2) (S.conj t)
    (bracket_symmetry hB (by omega) t) hφ hc A
    (fun g => bracket_symmetry hB (by omega) g) h2 (power_action hB)
  rintro _ ⟨g, hg, rfl⟩ i j hi hij hj x hx
  exact move_all (S := S) hs hU hβ heb (g := g) (hA g hg) hi hij hj hx

omit hp [Finite Γ] in
private lemma advance {k i j : ℕ} (hin : stage (P.F 0) k ≤ P.F i) (hj : j ≤ i + s) :
    stage (P.F 0) (k + 1) ≤ P.F j := by
  rw [stage_succ]
  refine Subgroup.commutator_le.mpr fun x hx y hy => ?_
  have hy' : y ∈ P.F 0 := P.antitone (Nat.zero_le _) (hin hy)
  exact P.antitone (by omega) (P.commutator_mem _ _ _ (hin hx) _ hy')

private def steps (m : ℕ) : ℕ := 8 * LieDepth.rate m + 2 * m + 10

private lemma exists_jump (p : ℕ) [Fact p.Prime] (n m : ℕ) : ∃ s₀ : ℕ, 4 ≤ s₀ ∧
    ∀ {Γ : Type} [Group Γ] [Finite Γ] {s α β : ℕ} {P : PowerFiltration p s Γ},
    s₀ ≤ s → P.Uniform α β → ∀ {t : Γ}, t ^ p ^ n = 1 → few P t m → ∀ k,
    stage (P.F 0) k ≤ P.F α → stage (P.F 0) (k + (steps m - 1)) ≤ P.F β := by
  obtain ⟨e₀, hm⟩ := exists_movement p n m
  let r := LieDepth.rate m
  have hr : 1 ≤ r := by unfold r; cases m <;> simp [LieDepth.rate]
  have hsteps : steps m = 8 * r + 2 * m + 10 := rfl
  refine ⟨4 * (r * (e₀ + 16) + 4), by omega, ?_⟩
  intro Γ _ _ s α β P hs hU t ht hf k hin
  by_cases hshort : β ≤ α + s
  · exact (stage_anti _ (show k + 1 ≤ k + (steps m - 1) by omega)).trans (advance hin hshort)
  let b := (β - α) / 4
  have hβ : α + 4 * b ≤ β := by omega
  let e := (b - 4) / r
  have h1 : e₀ + 16 ≤ e := (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm]; omega)
  have h2 : r * e ≤ b - 4 := Nat.mul_div_le _ _
  have h3 : b - 4 < (e + 1) * r := Nat.lt_div_mul_add (a := b - 4) (b := r) hr |>.trans_le
    (by rw [add_mul, one_mul])
  have h4 : 4 * b ≤ (8 * r + 4) * e := by
    have h3' : b < (e + 1) * r + 4 := by omega
    have he : 16 ≤ e := by omega
    nlinarith only [h3', he, Nat.le_mul_of_pos_left r (show 0 < e by omega)]
  have move := hm e (by omega) b (show r * e + 4 ≤ b by omega) (by omega) hU hβ ht hf
  have jump (a : ℕ) : stage (P.F 0) (k + 2 * m + a) ≤ P.F (α + min (a * e) (4 * b)) := by
    induction a with
    | zero => simpa using (stage_anti _ (Nat.le_add_right k (2 * m))).trans hin
    | succ a ih =>
      rw [← add_assoc, stage_succ, Nat.succ_mul a e]
      refine Subgroup.commutator_le.mpr fun x hx y hy => ?_
      have hx' := stage_anti _ (show 2 * m ≤ k + 2 * m + a by omega) hx
      exact move _ hx' _ _ (by omega) (by omega) (by omega) _ (ih hy)
  have hj := jump (8 * r + 4)
  rw [min_eq_right h4] at hj
  exact (stage_anti _ (show k + 2 * m + (8 * r + 4) + 1 ≤ k + (steps m - 1) by omega)).trans
    (advance hj (by omega))

section Compare

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module ℤ_[p] X] [Module ℤ_[p] Y]
  [Finite X] [Finite Y] {φ : Module.End ℤ_[p] X} {ψ : Module.End ℤ_[p] Y}
  {f : X →ₗ[ℤ_[p]] Y}

omit [Finite X] in
private lemma preimage_weight (hf : Function.Surjective f) (he : ∀ x, f (φ x) = ψ (f x)) :
    ((LinearMap.range (ψ - 1)).comap f).toAddSubgroup.index = Nat.card (LinearMap.ker (ψ - 1)) ∧
    LinearMap.range (φ - 1) ≤ (LinearMap.range (ψ - 1)).comap f := by
  constructor
  · rw [← LieDepth.index_range]
    exact AddSubgroup.index_comap_of_surjective (LinearMap.range (ψ - 1)).toAddSubgroup
      (f := f.toAddMonoidHom) hf
  · rintro _ ⟨x, rfl⟩
    exact ⟨f x, by rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, he]; rfl⟩

private lemma unit_inj (hf : Function.Surjective f) (he : ∀ x, f (φ x) = ψ (f x))
    (hφ : φ ^ p ^ n = 1) (hfix : ∀ y, ψ y = y → y ∈ LieDepth.depth p Y 1)
    (hle : Nat.card (LinearMap.ker (φ - 1)) ≤ Nat.card (LinearMap.ker (ψ - 1)))
    {x : X} (hx : f x ∈ LieDepth.depth p Y 1) : x ∈ LieDepth.depth p X 1 := by
  obtain ⟨hq, hm⟩ := preimage_weight hf he
  have heq : (LinearMap.range (ψ - 1)).comap f ≤ LinearMap.range (φ - 1) := by
    by_contra hh
    have hlt := AddSubgroup.index_strictAnti (show (LinearMap.range (φ - 1)).toAddSubgroup <
      ((LinearMap.range (ψ - 1)).comap f).toAddSubgroup from lt_of_le_not_ge hm hh)
    rw [hq, LieDepth.index_range] at hlt
    exact hlt.not_ge hle
  let K := (LieDepth.depth p Y 1).comap f
  have hstep (u : X) (hu : u ∈ K) : ∃ v ∈ K, u - (φ - 1) v ∈ LieDepth.depth p X 1 := by
    obtain ⟨a, ha⟩ := LieDepth.mem_depth.mp (show f u ∈ LieDepth.depth p Y 1 from hu)
    obtain ⟨z, rfl⟩ := hf a
    have h0 : f (u - (p : ℤ_[p]) ^ 1 • z) = 0 := by rw [map_sub, map_smul, ha, sub_self]
    obtain ⟨v, hv⟩ := heq (show u - (p : ℤ_[p]) ^ 1 • z ∈ (LinearMap.range (ψ - 1)).comap f by
      rw [Submodule.mem_comap, h0]; exact zero_mem _)
    refine ⟨v, hfix _ ?_, LieDepth.mem_depth.mpr ⟨z, by rw [hv, sub_sub_cancel]⟩⟩
    rw [← hv, LinearMap.sub_apply, map_sub, he, one_apply_eq_self, sub_eq_zero] at h0
    exact h0
  have step (k : ℕ) : ∀ u ∈ K, ∃ v, u - ((φ - 1) ^ k) v ∈ LieDepth.depth p X 1 := by
    induction k with
    | zero => exact fun u _ => ⟨u, by simp⟩
    | succ k ih =>
      intro u hu
      obtain ⟨z, hz, he⟩ := hstep u hu
      obtain ⟨v, hv⟩ := ih z hz
      have h := LieDepth.depth_map (φ - 1) _ hv
      rw [Submodule.mem_comap, map_sub, ← mul_apply_eq_comp _ ((φ - 1) ^ k), ← pow_succ'] at h
      exact ⟨v, by rw [← sub_add_sub_cancel _ ((φ - 1) z)]; exact add_mem he h⟩
  obtain ⟨v, hv⟩ := step (p ^ n) x hx
  exact (Submodule.sub_mem_iff_left _ (LieDepth.pow_sub_one_mem hφ v)).mp hv

end Compare

section Measurement

variable (P) (hs : m + 2 ≤ s) (t : Γ)

omit [Finite Γ] in
private noncomputable def block (i : ℕ) :
    AbelianSection p (P.F i) (P.F (i + (m + 1))) :=
  (exists_section (P := P) (j := i) (L := m + 1) rfl (by omega)).choose

private noncomputable def wt (i : ℕ) : ℕ :=
  Nat.card (LinearMap.ker ((block (m := m) P hs i).conj t - 1))

private lemma wt_le (hf : few P t m) (i : ℕ) : wt P hs t i ≤ p ^ m :=
  ((block P hs i).card_ker_conj_le (P.antitone (by omega)) t).trans
    ((card_fixed_mono (P.antitone (Nat.zero_le _)) t).trans hf)

private lemma wt_pow (i : ℕ) : ∃ k, wt P hs t i = p ^ k := by
  have := (block P hs i).finite
  exact LieDepth.card_pow_of_killed (X := LinearMap.ker ((block P hs i).conj t - 1))
    (b := (block P hs i).exponent) (fun x => Subtype.ext ((block P hs i).pow_smul _))

private lemma wt_anti : Antitone (wt P hs t) := by
  intro i j hij
  have := (block P hs i).finite
  have := (block P hs j).finite
  obtain ⟨f, -, hf, he⟩ := exists_powerMap (P := P) hij (by omega) (block P hs i) (block P hs j)
  obtain ⟨hq, hm⟩ := preimage_weight hf (he t)
  exact hq.ge.trans ((LieDepth.index_anti hm).trans (LieDepth.index_range _).le)

private lemma uniform_to {i j : ℕ} (ht : t ^ p ^ n = 1) (hfew : few P t m)
    (hj : P.Uniform j (j + (m + 1))) (hw : wt P hs t i ≤ wt P hs t j) : P.Uniform i j := by
  intro u hu hu' x hx hxp
  let S := block P hs u
  let T := block P hs j
  have := S.finite
  have := T.finite
  obtain ⟨f, hf, hfs, he⟩ := exists_powerMap (P := P) (i := u) (j := j) (by omega) (by omega) S T
  have hfix (v : T.carrier) (hv : T.conj t v = v) : v ∈ LieDepth.depth p T.carrier 1 := by
    have hz : v ∈ LinearMap.ker (T.conj t - 1) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, hv, one_apply_eq_self, sub_self]
    have h0 := LieDepth.killed_of_card (X := LinearMap.ker (T.conj t - 1)) (b := T.exponent)
      (fun z => Subtype.ext (T.pow_smul _)) (wt_le P hs t hfew j) ⟨v,hz⟩
    have h1 : (p : ℤ_[p]) ^ m • v = 0 := congrArg Subtype.val h0
    have h2 := exists_eq_smul_of_smul_eq_zero T rfl (by omega) hj le_rfl le_rfl (by omega) h1
    rw [Nat.add_sub_cancel_left] at h2
    exact LieDepth.mem_depth.mpr h2
  have hi : f (S.proj x) ∈ LieDepth.depth p T.carrier 1 := by
    rw [hf x hx]
    have h0 := P.pow_pow_mem hxp (j - u - 1)
    rw [show u + 2 + (j - u - 1) = j + 1 by omega, ← pow_mul, ← pow_succ',
      Nat.sub_add_cancel (show 1 ≤ j - u by omega)] at h0
    exact LieDepth.mem_depth.mpr (exists_proj_eq_smul T rfl (by omega) (by omega) h0)
  have hv := unit_inj hfs (he t) (n := n) (by rw [S.conj_pow, ht, S.conj_one]) hfix
    (((wt_anti P hs t) hu).trans hw) hi
  obtain ⟨w, h⟩ := LieDepth.mem_depth.mp hv
  exact mem_of_proj_eq_smul S rfl (by omega) hx h

end Measurement

open SectionBounds in
private lemma rank_size (hs : 1 ≤ s) {t : Γ} (ht : t ^ p ^ n = 1) (hf : few P t m) (i : ℕ) :
    P.size hs i ≤ p ^ (m * p ^ n) := by
  let S := P.unitSection hs i
  have := S.finite
  let F := Module.toAddMonoidEnd (Module.End ℤ_[p] S.carrier) S.carrier
  have hc : Nat.card (LinearMap.ker (S.conj t - 1)) ≤ p ^ m :=
    (S.card_ker_conj_le (P.antitone (by omega)) t).trans
      ((card_fixed_mono (P.antitone (Nat.zero_le _)) t).trans hf)
  have hz (x : S.carrier) : p ^ 1 • x = 0 := by
    have h := P.pow_one_smul hs i x
    rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at h
  have h := card_le_of_fixed hp.out n 1 m (F (S.conj t))
    (by rw [← map_pow, S.conj_pow, ht, S.conj_one, map_one]) hz hc
  rwa [mul_one] at h

private lemma has_interval (hs : m + 2 ≤ s) (hs' : (m * p ^ n + 1) * (m + 1) < s)
    {t : Γ} (ht : t ^ p ^ n = 1) (hf : few P t m) {a : ℕ} (ha : a + s ≤ β) :
    ∃ j, a ≤ j ∧ j < β ∧ P.Uniform j (j + (m + 1)) := by
  have hs1 : 1 ≤ s := by omega
  have hd := P.size_antitone hs1 (by omega)
  by_contra! h
  have hle := le_add_of_forall_lt (P.exists_size_eq hs1) (rank_size hs1 ht hf a)
    (L := m + 1) (e := β) (by
      intro u hu hu'
      refine lt_of_le_of_ne (hd (by omega)) ?_
      intro he
      apply h u hu (by omega)
      refine P.uniform_of_size_eq hs1 (by omega) (fun v hv hv' => ?_)
      exact le_antisymm (hd (by omega)) ((hd hv).trans (he.ge.trans (hd (by omega)))))
  omega

private lemma crossing (p : ℕ) [Fact p.Prime] (n m : ℕ) :
    ∃ s : ℕ, m + 2 ≤ s ∧ ∀ {Γ : Type} [Group Γ] [Finite Γ] (P : PowerFiltration p s Γ)
    (hs : m + 2 ≤ s) {t : Γ}, t ^ p ^ n = 1 → few P t m → ∀ {i β k},
    (∀ j, i ≤ j → j < β → wt P hs t i ≤ wt P hs t j) → stage (P.F 0) k ≤ P.F i →
    stage (P.F 0) (k + steps m) ≤ P.F β := by
  obtain ⟨s₀, hs₀, jump⟩ := exists_jump p n m
  let s := s₀ + (m * p ^ n + 1) * (m + 1) + m + 2
  have hs0 : s₀ ≤ s := by unfold s; omega
  have hs' : (m * p ^ n + 1) * (m + 1) < s := by unfold s; omega
  refine ⟨s, by unfold s; omega, ?_⟩
  intro Γ _ _ P hs t ht hf i β k hw hin
  have hpos : 1 ≤ steps m := by unfold steps; omega
  by_cases he : β ≤ i + s
  · exact (stage_anti _ (show k + 1 ≤ k + steps m by omega)).trans (advance hin he)
  obtain ⟨j, hj, hj', hu⟩ := has_interval hs hs' ht hf (β := β) (a := β - s) (by omega)
  have hU := uniform_to P hs t ht hf hu (hw j (by omega) hj')
  have h1 := jump hs0 hU ht hf k hin
  rw [show k + steps m = k + (steps m - 1) + 1 by omega]
  exact advance h1 (by omega)

private theorem filtration_bound (p : ℕ) [Fact p.Prime] (n m : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧ ∀ {Γ : Type} [Group Γ] [Finite Γ] (P : PowerFiltration p s Γ),
    (∃ i, P.F i = ⊥) → ∀ {t : Γ}, t ^ p ^ n = 1 → few P t m →
    stage (P.F 0) ((m + 1) * steps m) = ⊥ := by
  obtain ⟨s, hs, hj⟩ := crossing p n m
  refine ⟨s, by omega, ?_⟩
  intro Γ _ _ P hP t ht hf
  obtain ⟨N, hN⟩ := hP
  let w := wt P hs t
  have aux (l : ℕ) : ∀ i k, w i ≤ p ^ l → stage (P.F 0) k ≤ P.F i →
      stage (P.F 0) (k + (l + 1) * steps m) ≤ P.F N := by
    induction l with
    | zero =>
      intro i k hw hin
      rw [zero_add, one_mul]
      refine hj P hs ht hf (i := i) (fun j _ _ => hw.trans ?_) hin
      obtain ⟨r, hr⟩ := wt_pow P hs t j
      rw [hr]; exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.zero_le _)
    | succ l ih =>
      intro i k hw hin
      classical
      by_cases h : ∃ j, i ≤ j ∧ j < N ∧ w j ≤ p ^ l
      · let j := Nat.find h
        obtain ⟨hij, hjN, hjw⟩ := Nat.find_spec h
        have h1 : stage (P.F 0) (k + steps m) ≤ P.F j := by
          refine hj P hs ht hf (i := i) (fun u hu hu' => hw.trans ?_) hin
          have hlt : p ^ l < w u := lt_of_not_ge fun hle =>
            Nat.find_min h hu' ⟨hu, by change u < Nat.find h at hu'; omega, hle⟩
          obtain ⟨r, hr⟩ := wt_pow P hs t u
          change p ^ l < wt P hs t u at hlt
          rw [hr, Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt] at hlt
          rw [hr]; exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hlt
        rw [Nat.succ_mul (l + 1), ← add_assoc, add_right_comm]
        exact ih j _ hjw h1
      · refine (stage_anti _ (show k + steps m ≤ k + (l + 1 + 1) * steps m by
          rw [Nat.succ_mul]; omega)).trans ?_
        refine hj P hs ht hf (i := i) (fun u hu hu' => hw.trans ?_) hin
        obtain ⟨r, hr⟩ := wt_pow P hs t u
        have hlt : p ^ l < wt P hs t u := lt_of_not_ge fun hle => h ⟨u, hu, hu', hle⟩
        rw [hr, Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt] at hlt
        rw [hr]; exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hlt
  have h := aux m 0 0 (wt_le P hs t hf 0) (stage_zero _).le
  rwa [zero_add, hN, le_bot_iff] at h

section Construct

private lemma central_on_small (hΓ : IsPGroup p Γ) (G N K : Subgroup Γ) [hN : N.Normal]
    [K.Normal] {D : ℕ} (hd : K.relIndex N ≤ D) : ⁅N, powSubgroup G (p ^ (D ^ D))⁆ ≤ K := by
  let q := QuotientGroup.mk' K
  let Q := N.map q
  have hn : Q.Normal := hN.map q (QuotientGroup.mk'_surjective _)
  have hQ : Nat.card Q ≤ D := by
    rw [show Q = N.map q from rfl, ← Subgroup.relIndex_ker,
      show q.ker = K from QuotientGroup.ker_mk' K]
    exact hd
  let A : Γ →* MulAut Q := MulAut.conjNormal.comp q
  have hA : powSubgroup G (p ^ (D ^ D)) ≤ A.ker := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨x, _, rfl⟩
    change A (x ^ p ^ (D ^ D)) = 1
    rw [map_pow, ← orderOf_dvd_iff_pow_eq_one]
    obtain ⟨r, hr⟩ := isPGroup_iff_pow_pow_eq_one.mp hΓ x
    have h1 := orderOf_dvd_of_pow_eq_one (show A x ^ p ^ r = 1 by rw [← map_pow, hr, map_one])
    obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp.out).mp h1
    rw [ha]
    apply pow_dvd_pow
    have h2 : Nat.card (MulAut Q) ≤ Nat.card (Q → Q) :=
      Nat.card_le_card_of_injective (fun f : MulAut Q => (f : Q → Q)) DFunLike.coe_injective
    rw [Nat.card_fun] at h2
    have h3 : 0 < D := Nat.card_pos.trans_le hQ
    calc a ≤ p ^ a := (Nat.lt_pow_self hp.out.one_lt).le
      _ = orderOf (A x) := ha.symm
      _ ≤ _ := orderOf_le_card.trans (h2.trans
        ((Nat.pow_le_pow_left hQ _).trans (Nat.pow_le_pow_right h3 hQ)))
  refine Subgroup.commutator_le.mpr fun x hx y hy => commutator_mem_iff.mpr ?_
  let u : Q := ⟨q x, Subgroup.mem_map_of_mem _ hx⟩
  have h1 : A y = 1 := hA hy
  have h2 : q y * q x * (q y)⁻¹ = q x := congrArg (fun f : MulAut Q => (f u : Γ ⧸ K)) h1
  exact (show Commute (q y) (q x) from mul_inv_eq_iff_eq_mul.mp h2).symm

omit hp [Finite Γ] in
private lemma push_power {N H K : Subgroup Γ} [K.Normal] (p : ℕ)
    (h1 : ⁅⁅N, H⁆, H⁆ ≤ K) (h2 : powSubgroup ⁅N, H⁆ p ≤ K) :
    ⁅N, powSubgroup H p⁆ ≤ K := by
  let q := QuotientGroup.mk' K
  refine Subgroup.commutator_le.mpr fun x hx y hy => commutator_mem_iff.mpr ?_
  have hsub : powSubgroup H p ≤ (Subgroup.centralizer ({q x} : Set (Γ ⧸ K))).comap q := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨z, hz, rfl⟩
    change q (z ^ p) ∈ Subgroup.centralizer ({q x} : Set (Γ ⧸ K))
    rw [Subgroup.mem_centralizer_iff]
    rintro _ rfl
    have hc := Subgroup.commutator_mem_commutator hx hz
    have hcomm : Commute (q ⁅x,z⁆) (q z) :=
      commutator_mem_iff.mp (h1 (Subgroup.commutator_mem_commutator hc hz))
    have hz0 : q ⁅x,z⁆ ^ p = 1 := by
      rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (h2 (pow_mem_powSubgroup hc))
    have he : q x * q z * (q x)⁻¹ = q ⁅x,z⁆ * q z := by
      rw [map_commutatorElement, commutatorElement_def, inv_mul_cancel_right]
    change q x * q (z ^ p) = q (z ^ p) * q x
    rw [map_pow, ← mul_inv_eq_iff_eq_mul, ← conj_pow, he, hcomm.mul_pow, hz0, one_mul]
  exact (Subgroup.mem_centralizer_iff.mp (hsub hy)) (q x) rfl

private def powers (p : ℕ) (H : Subgroup Γ) : ℕ → Subgroup Γ
  | 0 => H
  | j + 1 => powSubgroup (powers p H j) p

omit hp [Finite Γ] in
private lemma powers_down (p : ℕ) (H : Subgroup Γ) : Antitone (powers p H) :=
  antitone_nat_of_succ_le fun i => by rw [powers]; exact powSubgroup_le

omit hp [Finite Γ] in
private lemma powers_normal (p : ℕ) (H : Subgroup Γ) [H.Normal] (i : ℕ) :
    (powers p H i).Normal := by
  induction i with
  | zero => rw [powers]; infer_instance
  | succ i ih => rw [powers]; exact powSubgroup_normal _

omit hp [Finite Γ] in
private lemma pow_mono {A B : Subgroup Γ} (hle : A ≤ B) (q : ℕ) :
    powSubgroup A q ≤ powSubgroup B q := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  exact pow_mem_powSubgroup (hle hx)

omit hp [Finite Γ] in
private lemma mult_comm (H : Subgroup Γ) [H.Normal] (hs : 1 ≤ s)
    (hc : ∀ i, ⁅powers p H i, H⁆ ≤ powers p H (i + s)) (j : ℕ) :
    ∀ i, ⁅powers p H i, powers p H j⁆ ≤ powers p H (i + j + s) := by
  induction j with
  | zero => simpa only [Nat.add_zero, powers] using hc
  | succ j ih =>
    intro i
    have := powers_normal p H (i + (j + 1) + s)
    rw [show powers p H (j + 1) = powSubgroup (powers p H j) p from rfl]
    refine push_power p ?_ ?_
    · exact (Subgroup.commutator_mono (ih i) le_rfl).trans
        ((ih _).trans (powers_down p H (by omega)))
    · rw [show i + (j + 1) + s = i + j + s + 1 by omega, powers]
      exact pow_mono (ih i) p

private lemma filtered (hΓ : IsPGroup p Γ) (G : Subgroup Γ) [G.Normal] {t : Γ}
    (ht : t ^ p ^ n = 1) (hf : Nat.card {x : Γ // x ∈ G ∧ t * x = x * t} ≤ p ^ m)
    (hs : 2 ≤ s) :
    let D := SectionBounds.orderBound p n m s
    ∃ P : PowerFiltration p s Γ, P.F 0 = powSubgroup G (p ^ (D ^ D)) ∧ ∃ i, P.F i = ⊥ := by
  intro D
  let H := powSubgroup G (p ^ (D ^ D))
  have hn : H.Normal := powSubgroup_normal _
  have hc (i : ℕ) : ⁅powers p H i, H⁆ ≤ powers p H (i + s) := by
    let N := powers p H i
    have hN : N.Normal := powers_normal p H i
    have hNG : N ≤ G := (powers_down p H (Nat.zero_le i)).trans powSubgroup_le
    have hK := powSubgroup_normal (N := N) (p ^ s)
    have hD : (powSubgroup N (p ^ s)).relIndex N ≤ D :=
      SectionBounds.relIndex_le_orderBound
        hp.out hΓ powSubgroup_le ht ((card_fixed_mono hNG t).trans hf)
        (fun x hx => pow_mem_powSubgroup hx)
    refine (central_on_small hΓ G _ _ hD).trans ((Subgroup.closure_le _).mpr ?_)
    rintro _ ⟨x, hx, rfl⟩
    have aux (j : ℕ) : x ^ p ^ j ∈ powers p H (i + j) := by
      induction j with
      | zero => simpa using hx
      | succ j ih => rw [pow_succ, pow_mul, ← add_assoc]; exact pow_mem_powSubgroup ih
    exact aux s
  let P : PowerFiltration p s Γ :=
    { F := powers p H
      normal := powers_normal p H
      succ_eq := fun _ => rfl
      commutator_mem := fun i j _ hx _ hy => mult_comm H (by omega) hc j i
        (Subgroup.commutator_mem_commutator hx hy) }
  refine ⟨P, rfl, ?_⟩
  by_contra! h
  have hlt : StrictAnti P.F := strictAnti_nat_of_succ_lt fun i => by
    refine lt_of_le_not_ge (P.antitone (Nat.le_succ i)) fun hi => h i ?_
    exact eq_bot_of_le_powSubgroup hΓ (by rw [← P.succ_eq]; exact hi)
  exact not_injective_infinite_finite P.F hlt.injective

private lemma internal_bound (p : ℕ) [Fact p.Prime] (n m : ℕ) : ∃ k, ∀ {Γ : Type}
    [Group Γ] [Finite Γ], IsPGroup p Γ → ∀ (G : Subgroup Γ) [G.Normal] (t : Γ),
    t ^ p ^ n = 1 → Nat.card {x : Γ // x ∈ G ∧ t * x = x * t} ≤ p ^ m →
    stage (powSubgroup G (p ^ k)) ((m + 1) * steps m) = ⊥ := by
  obtain ⟨s, hs, h⟩ := filtration_bound p n m
  let D := SectionBounds.orderBound p n m s
  refine ⟨D ^ D, ?_⟩
  intro Γ _ _ hΓ G _ t ht hf
  obtain ⟨P, hP, hN⟩ := filtered hΓ G ht hf hs
  have hPG : P.F 0 ≤ G := hP.le.trans powSubgroup_le
  rw [← hP]
  exact h P hN ht ((card_fixed_mono hPG t).trans hf)

end Construct

open SectionBounds

omit [Finite Γ] in
private lemma stage_map {P : Type} [Group P] (K : Subgroup P) (ι : P →* Γ) (j : ℕ) :
    (stage K j).map ι = stage (K.map ι) j := by
  induction j with
  | zero => rw [stage_zero, stage_zero]
  | succ j ih => rw [stage_succ, Subgroup.map_commutator, ih, stage_succ]

private lemma finite_bound (p n m : ℕ) : ∃ C : ℕ, p.Prime → ∀ (P : Type) [Group P] [Finite P],
    IsPGroup p P → ∀ φ : MulAut P, orderOf φ = p ^ n → Nat.card {x : P // φ x = x} = p ^ m →
      ∃ K : Subgroup P, K.index ≤ C ∧ Subgroup.derivedSeries K ((m + 1) * steps m) = ⊥ := by
  by_cases hp : p.Prime
  case neg => exact ⟨0, fun h => False.elim (hp h)⟩
  have := Fact.mk hp
  obtain ⟨k, hk⟩ := internal_bound p n m
  refine ⟨SectionBounds.orderBound p n m k, fun _ P _ _ hP φ hφ hfix => ?_⟩
  classical
  let Z := Subgroup.zpowers φ
  let Γ := P ⋊[Z.subtype] Z
  have hΓfin : Finite Γ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hΓ : IsPGroup p Γ := by
    have := Fact.mk hp
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hP
    refine IsPGroup.of_card (n := a + n) ?_
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, ha, Nat.card_zpowers, hφ,
      pow_add]
  let ι : P →* Γ := SemidirectProduct.inl
  have hι : Function.Injective ι := SemidirectProduct.inl_injective
  let g : Z := ⟨φ, Subgroup.mem_zpowers φ⟩
  let t : Γ := SemidirectProduct.inr g
  have ht : t ^ p ^ n = 1 := by
    have h1 : g ^ p ^ n = 1 := Subtype.ext (by simp [g, ← hφ])
    rw [← map_pow, h1, map_one]
  have hconj (z : Z) (a : P) : SemidirectProduct.inr z * ι a * (SemidirectProduct.inr z)⁻¹ =
      ι ((z : MulAut P) a) := by
    rw [← map_inv]; exact (SemidirectProduct.inl_aut z a).symm
  let N : Subgroup Γ := ι.range
  have hN : N.Normal := by
    rw [show N = _ from SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance
  have hfixN : Nat.card {x : Γ // x ∈ N ∧ t * x = x * t} ≤ p ^ m := by
    rw [← hfix]
    refine Nat.card_le_card_of_injective (fun x => ⟨x.1.left, ?_⟩) ?_
    · obtain ⟨_, ⟨a, rfl⟩, hx⟩ := x
      have h1 : t * ι a * t⁻¹ = ι a := by rw [hx]; group
      rw [hconj] at h1
      exact hι h1
    · rintro ⟨_, ⟨a, rfl⟩, _⟩ ⟨_, ⟨b, rfl⟩, _⟩ h
      have : a = b := congrArg Subtype.val h
      subst this; rfl
  let H := powSubgroup N (p ^ k)
  have hHN : H ≤ N := powSubgroup_le
  have hH : H.Normal := powSubgroup_normal _
  let K := H.comap ι
  have hK : K.map ι = H := Subgroup.map_comap_eq_self hHN
  refine ⟨K, ?_, ?_⟩
  · have hidx : H.relIndex N = K.index := by
      rw [← hK, show N = (⊤ : Subgroup P).map ι from MonoidHom.range_eq_map ι,
        Subgroup.relIndex_map_map_of_injective _ _ hι, Subgroup.relIndex_top_right]
    rw [← hidx]
    exact SectionBounds.relIndex_le_orderBound
      hp hΓ hHN ht hfixN (fun x hx => pow_mem_powSubgroup hx)
  · have h := hk hΓ N t ht hfixN
    have hs : (stage K ((m + 1) * steps m)).map ι = ⊥ := by
      rw [stage_map, hK]; exact h
    rw [Subgroup.map_eq_bot_iff_of_injective _ hι, stage,
      Subgroup.map_eq_bot_iff_of_injective _ K.subtype_injective] at hs
    exact hs

end MathlibExt.GroupTheory.FilteredDerived

namespace MathlibExt.GroupTheory.AlmostRegularAutomorphismDerivedLengthKourovka14Problem96Wanted

open MathlibExt.GroupTheory.FilteredDerived

/-- **Bounded-index subgroups of bounded derived length (Kourovka 14.96).** The proposition that
there are functions $f \colon \mathbb{N}^3 \to \mathbb{N}$ and $g \colon \mathbb{N} \to \mathbb{N}$
such that for every prime $p$, all natural numbers $n$ and $m$, every finite $p$-group $P$ and
every automorphism $\varphi$ of $P$ of order $p^n$ with exactly $p^m$ fixed points, $P$ has a
subgroup of index at most $f(p, n, m)$ that is soluble of derived length at most $g(m)$.

This is the question posed by E. I. Khukhro as Kourovka Problem 14.96. -/
@[expose] public def boundedIndexSubgroupOfBoundedDerivedLength : Prop :=
  ∃ (f : ℕ → ℕ → ℕ → ℕ) (g : ℕ → ℕ), ∀ p n m : ℕ, p.Prime →
    ∀ (P : Type) [Group P] [Finite P], IsPGroup p P →
      ∀ φ : MulAut P, orderOf φ = p ^ n → Nat.card {x : P // φ x = x} = p ^ m →
        ∃ H : Subgroup P, H.index ≤ f p n m ∧ Subgroup.derivedSeries H (g m) = ⊥

/--
**Almost regular automorphisms of finite $p$-groups and derived length (Kourovka 14.96).** There
are functions $f \colon \mathbb{N}^3 \to \mathbb{N}$ and $g \colon \mathbb{N} \to \mathbb{N}$ such
that for every prime $p$, all natural numbers $n$ and $m$, every finite $p$-group $P$ and every
automorphism $\varphi$ of $P$ of order $p^n$ with exactly $p^m$ fixed points, $P$ has a subgroup
of index at most $f(p, n, m)$ that is soluble of derived length at most $g(m)$. So Khukhro's
question of Kourovka Problem 14.96 has a positive answer.

This was proved by Jaikin-Zapirain.

Source: E. I. Khukhro and V. D.
Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 14.96 (E. I. Khukhro); resolution: A.
Jaikin-Zapirain, On almost regular automorphisms of finite p-groups, Adv. Math. 153 (2000), no. 2,
391-402, main theorem (a subgroup of (p, n, m)-bounded index and m-bounded derived length); Kourovka
Archive, Problem 14.96 (answer: Yes, it is true).
-/
public theorem boundedIndexSubgroupOfBoundedDerivedLength_holds :
    boundedIndexSubgroupOfBoundedDerivedLength := by
  choose C hC using finite_bound
  exact ⟨C, fun m => (m + 1) * steps m, hC⟩

end MathlibExt.GroupTheory.AlmostRegularAutomorphismDerivedLengthKourovka14Problem96Wanted
