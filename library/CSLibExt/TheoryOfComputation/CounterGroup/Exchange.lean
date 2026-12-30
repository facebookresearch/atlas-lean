/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.CounterGroup.Triangle
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# An abelian normal subgroup of translates

A second commuting translation direction can certify that all conjugates of a commuting
family by a group of translations commute with one another.
-/

@[expose] public section

namespace CounterGroup

open Subgroup MulAut
open scoped commutatorElement

variable {G : Type} [Group G]

def sweep (T : Subgroup G) (Q : Set G) : Set G :=
  {x | ∃ t ∈ T, ∃ q ∈ Q, conj t q = x}

def spanOrbit (T : Subgroup G) (Q : Set G) := closure (sweep T Q)

variable {T B : Subgroup G} {Q U : Set G} {x y b : G}

theorem sweep_base (T : Subgroup G) (hx : x ∈ Q) : x ∈ sweep T Q :=
  ⟨1, one_mem T, x, hx, by simp⟩

theorem sweep_norm (T : Subgroup G) (Q : Set G) : T ≤ normalizer (spanOrbit T Q : Set G) := by
  apply le_normalizer_iff.mpr
  intro g hg u hu
  change conj g u ∈ closure (sweep T Q)
  change u ∈ closure (sweep T Q) at hu
  induction hu using closure_induction with
  | one => simp
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | inv a _ ha => rw [map_inv]; exact inv_mem ha
  | mem a ha =>
    obtain ⟨t,ht,q,hq,rfl⟩ := ha
    exact subset_closure ⟨g*t,mul_mem hg ht,q,hq,by rw [map_mul, MulAut.mul_apply]⟩

theorem orbit_norm (hT : B ≤ normalizer T) (hQ : B ≤ normalizer (closure Q : Set G)) :
    B ≤ normalizer (spanOrbit T Q : Set G) := by
  apply le_normalizer_iff.mpr
  intro g hg u hu
  change conj g u ∈ closure (sweep T Q)
  change u ∈ closure (sweep T Q) at hu
  induction hu using closure_induction with
  | one => simp
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | inv a _ ha => rw [map_inv]; exact inv_mem ha
  | mem a ha =>
    obtain ⟨t,ht,q,hq,rfl⟩ := ha
    have ht' : conj g t ∈ T := (hT hg t).mp ht
    have hq' : conj g q ∈ spanOrbit T Q :=
      closure_mono (show Q ⊆ sweep T Q from fun _ h => sweep_base T h)
        ((hQ hg q).mp (subset_closure hq))
    have e : conj g (conj t q) = conj (conj g t) (conj g q) := by
      rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul, conj_apply g t,
        inv_mul_cancel_right]
    rw [e]
    exact (sweep_norm T Q ht' _).mp hq'

theorem sweep_commute (h : ∀ x ∈ Q, ∀ y ∈ U, ∀ t ∈ T, Commute x (conj t y)) :
    ∀ x ∈ sweep T Q, ∀ y ∈ sweep T U, Commute x y := by
  rintro _ ⟨g,hg,x,hx,rfl⟩ _ ⟨t,ht,y,hy,rfl⟩
  simpa only [← MulAut.mul_apply, ← map_mul, mul_inv_cancel_left] using
    (h x hx y hy _ (mul_mem (inv_mem hg) ht)).map (conj g)

def Exchange (Q U : Set G) := ∀ x ∈ Q, ∀ y ∈ Q, ∀ b ∈ U,
  Commute b x ∨ Commute b y ∨ ∃ z ∈ Q, ∃ c ∈ U,
    Commute c x ∧ Commute c y ∧ Commute b z ∧ Commute (b * c) (y * z)

private theorem exchange_eq {z c : G} (hbc : Commute b c) (hcy : Commute c y) (hbz : Commute b z)
    (e : Commute (b * c) (y * z)) : conj b y = y*z * (conj c z)⁻¹ := by
  have h := conj_fix e
  rw [map_mul conj, MulAut.mul_apply, map_mul, conj_fix hcy, map_mul, conj_move hbc,
    conj_fix hbz] at h
  exact eq_mul_inv_of_mul_eq h

theorem exchange_abelian (hu : Abelian (closure U)) (hq : ∀ x ∈ Q, ∀ y ∈ Q, Commute x y)
    (hi : ∀ b ∈ U, b⁻¹ = b) (he : Exchange Q U) : Abelian (spanOrbit (closure U) Q) := by
  suffices h : ∀ x ∈ Q, ∀ y ∈ Q, ∀ t ∈ closure U, Commute x (conj t y) by
    have := isMulCommutative_closure (k := sweep (closure U) Q)
      fun x hx y hy _ => sweep_commute h x hx y hy
    exact fun _ hx _ hy => setLike_mul_comm (s := closure (sweep (closure U) Q)) hx hy
  intro x hx y hy t ht
  revert y
  have advance (g : G) (hg : g ∈ closure U) (b : G) (hb : b ∈ U)
      (ih : ∀ y ∈ Q, Commute x (conj g y)) : ∀ y ∈ Q, Commute x (conj (g*b) y) := by
    intro y hy
    have aux (c : G) (hc : c ∈ U) (hcx : Commute c x) (z : G) (hz : z ∈ Q) :
        Commute x (conj g (conj c z)) := by
      rw [conj_move (hu _ hg _ (subset_closure hc))]
      simpa only [conj_fix hcx] using (ih z hz).map (conj c)
    rw [map_mul, MulAut.mul_apply]
    rcases he x hx y hy b hb with h | h | ⟨z,hz,c,hc,hcx,hcy,hbz,e⟩
    · exact aux b hb h y hy
    · rw [conj_fix h]; exact ih y hy
    · rw [exchange_eq (hu _ (subset_closure hb) _ (subset_closure hc)) hcy hbz e,
        map_mul, map_mul, map_inv]
      exact ((ih y hy).mul_right (ih z hz)).mul_right (aux c hc hcx z hz).inv_right
  induction ht using closure_induction_right with
  | one => simpa using hq x hx
  | mul_right g hg b hb ih => exact advance g hg b hb ih
  | mul_inv_cancel g hg b hb ih => rw [hi b hb]; exact advance g hg b hb ih

private theorem layer {L N A : Subgroup G} [N.Normal] (hL : L ≤ N ⊔ A) (ha : Abelian A) :
    ⁅L,L⁆ ≤ N := by
  rw [commutator_le]
  intro x hx y hy
  obtain ⟨a,ha',b,hb,rfl⟩ := mem_sup_of_normal_left.mp (hL hx)
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_sup_of_normal_left.mp (hL hy)
  let φ := QuotientGroup.mk' N
  have e : φ a = 1 := (QuotientGroup.eq_one_iff _).mpr ha'
  have f : φ c = 1 := (QuotientGroup.eq_one_iff _).mpr hc
  apply (QuotientGroup.eq_one_iff _).mp
  change φ ⁅a * b, c * d⁆ = 1
  simp only [commutatorElement_def, map_mul, map_inv, e, f, one_mul,
    ((ha b hb d hd).map φ).eq, mul_inv_cancel_right, mul_inv_cancel]

theorem layers {N B S T : Subgroup G} (hn : Abelian N) (hb : Abelian B) (hs : Abelian S)
    (ht : Abelian T) (bn : B ≤ normalizer N) (sn : S ≤ normalizer N) (tn : T ≤ normalizer N)
    (sb : S ≤ normalizer B) (tb : T ≤ normalizer B) (ts : T ≤ normalizer S)
    (gen : ⊤ ≤ N ⊔ B ⊔ S ⊔ T) : N.Normal ∧ Subgroup.derivedSeries G 4 = ⊥ := by
  have n : N.Normal := normalizer_eq_top_iff.mp (eq_top_iff.mpr (gen.trans
    (sup_le (sup_le (sup_le le_normalizer bn) sn) tn)))
  have ns := (le_inf sn sb).trans (inf_normalizer_le_normalizer_sup N B)
  have nt := (le_inf tn tb).trans (inf_normalizer_le_normalizer_sup N B)
  have nb : (N ⊔ B).Normal := normalizer_eq_top_iff.mp (eq_top_iff.mpr (gen.trans
    (sup_le (sup_le le_normalizer ns) nt)))
  have nbs : (N ⊔ B ⊔ S).Normal := normalizer_eq_top_iff.mp (eq_top_iff.mpr (gen.trans
    (sup_le le_normalizer ((le_inf nt ts).trans (inf_normalizer_le_normalizer_sup _ _)))))
  refine ⟨n, eq_bot_iff.mpr ?_⟩
  have l : Subgroup.derivedSeries G 3 ≤ N := layer (layer (layer gen ht) hs) hb
  exact layer (show Subgroup.derivedSeries G 3 ≤ ⊥ ⊔ N by simpa using l) hn

end CounterGroup
