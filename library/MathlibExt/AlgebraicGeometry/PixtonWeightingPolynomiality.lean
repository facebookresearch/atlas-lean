/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.PixtonWeightings

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence

/-!
# Polynomial regularization of Pixton graph sums

`WantedExt.AlgebraicGeometry.PixtonWeightingPolynomiality.pixton_polynomiality` proves that
the normalized weighting sum of a connected stable graph with balanced leg weights agrees with a
rational polynomial for all sufficiently large positive moduli.

Translation by a unit circulation permutes the modular weightings. At a wrap of an edge
representative, the finite difference fixes the weight on that edge and contributes a factor of
the modulus. Deleting that edge lowers the first Betti number by one, which cancels this factor
in the normalized sum. On a tree the unique weighting is the reduction of an integer flow.

Source: Janda--Pandharipande--Pixton--Zvonkine, Double ramification cycles on the moduli spaces of
curves, Appendix A. https://arxiv.org/abs/1602.04705
-/

@[expose] public section

namespace WantedExt.AlgebraicGeometry.PixtonWeightingPolynomiality

open _root_.MathlibExt.AlgebraicGeometry.UniversalCurveStability
open _root_.MathlibExt.AlgebraicGeometry.PixtonWeightings
open scoped BigOperators

open Finset Polynomial EndpointMapMultigraph
open Relation (ReflTransGen)

private def divergence {E V R : Type*} [DecidableEq V] [AddCommGroup R]
    (u v : E → V) (s : Finset E) (x : E → R) (a : V) : R :=
  ∑ e ∈ s, ((if u e = a then x e else 0) - if v e = a then x e else 0)

private lemma divergence_add {E V R : Type*} [DecidableEq V] [AddCommGroup R]
    (u v : E → V) (s : Finset E) (x y : E → R) :
    divergence u v s (x + y) = divergence u v s x + divergence u v s y := by
  funext a
  simp only [divergence, Pi.add_apply, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  split_ifs <;> simp
  abel

private lemma divergence_sub {E V R : Type*} [DecidableEq V] [AddCommGroup R]
    (u v : E → V) (s : Finset E) (x y : E → R) :
    divergence u v s (x - y) = divergence u v s x - divergence u v s y := by
  funext a
  simp only [divergence, Pi.sub_apply, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  split_ifs <;> simp
  abel

private lemma sum_divergence {E V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R]
    (u v : E → V) (s : Finset E) (x : E → R) : ∑ a, divergence u v s x a = 0 := by
  simp only [divergence]
  rw [sum_comm]
  simp [sum_sub_distrib]

private lemma divergence_cast {E V R : Type*} [DecidableEq V] [Ring R]
    (u v : E → V) (s : Finset E) (x : E → ℤ) :
    divergence u v s (fun e ↦ (x e : R)) = fun a ↦ ((divergence u v s x a : ℤ) : R) := by
  funext a
  simp only [divergence, Int.cast_sum, Int.cast_sub, Int.cast_ite, Int.cast_zero]

private lemma divergence_erase {E V R : Type*} [DecidableEq V] [DecidableEq E]
    [AddCommGroup R] (u v : E → V) (s : Finset E) (x : E → R) {e : E}
    (he : e ∈ s) :
    divergence u v s x = divergence u v (s.erase e) x +
      fun a ↦ ((if u e = a then x e else 0) - if v e = a then x e else 0) := by
  funext a
  exact (sum_erase_add _ _ he).symm

private lemma reverse_reachable {E V : Type*} (u v : E → V) (s : Finset E) {a b : V}
    (h : ReflTransGen (AdjacentUsing u v s) a b) :
    ReflTransGen (AdjacentUsing u v s) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
    exact (ReflTransGen.single ((adjacentUsing_symm _ _ _).mp hbc)).trans ih

private lemma reachable_erase {E V : Type*} [DecidableEq E] (u v : E → V) (s : Finset E)
    {e : E} (h : ReflTransGen (AdjacentUsing u v (s.erase e)) (u e) (v e))
    (hc : ∀ a b, ReflTransGen (AdjacentUsing u v s) a b) :
    ∀ a b, ReflTransGen (AdjacentUsing u v (s.erase e)) a b := by
  intro a b
  induction hc a b with
  | refl => exact .refl
  | tail _ hab ih =>
    obtain ⟨j, hj, hj'⟩ := hab
    by_cases hje : j = e
    · subst j
      rcases hj' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih.trans h
      · exact ih.trans (reverse_reachable _ _ _ h)
    · exact ih.tail ⟨j, mem_erase.mpr ⟨hje, hj⟩, hj'⟩

-- Summing on one side of a bridge isolates the flow on that edge.
open Classical in
private lemma divergence_cut {E V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    [AddCommGroup R] (u v : E → V) (s : Finset E) (x : E → R) {e : E} (he : e ∈ s)
    (h : ¬ ReflTransGen (AdjacentUsing u v (s.erase e)) (u e) (v e)) :
    x e = ∑ a with ReflTransGen (AdjacentUsing u v (s.erase e)) (u e) a,
      divergence u v s x a := by
  classical
  let Q := ReflTransGen (AdjacentUsing u v (s.erase e)) (u e)
  change x e = ∑ a ∈ univ.filter Q, divergence u v s x a
  simp only [divergence]
  rw [sum_comm]
  symm
  have h₁ : Q (u e) := .refl
  have h₂ : ¬ Q (v e) := h
  calc
    _ = ∑ a ∈ univ.filter Q, ((if u e = a then x e else 0) -
        if v e = a then x e else 0) := ?_
    _ = x e := by simp [sum_sub_distrib, sum_ite_eq, mem_filter, h₁, h₂]
  apply sum_eq_single e
  · intro j hj hje
    have hmem := mem_erase.mpr ⟨hje, hj⟩
    have hab : Q (u j) ↔ Q (v j) :=
      ⟨fun hh ↦ hh.tail ⟨j, hmem, Or.inl ⟨rfl, rfl⟩⟩,
        fun hh ↦ hh.tail ⟨j, hmem, Or.inr ⟨rfl, rfl⟩⟩⟩
    simp [sum_sub_distrib, sum_ite_eq, mem_filter, hab]
  · exact fun hn ↦ (hn he).elim

private lemma divergence_single {E V R : Type*} [DecidableEq V] [DecidableEq E]
    [AddCommGroup R] (u v : E → V) (s : Finset E) {e : E} (he : e ∈ s) (c : R) :
    divergence u v s (Pi.single e c) = fun a ↦
      (if u e = a then c else 0) - (if v e = a then c else 0) := by
  funext a
  unfold divergence
  calc
    _ = ((if u e = a then (Pi.single e c : E → R) e else 0) -
        if v e = a then (Pi.single e c : E → R) e else 0) := by
      apply sum_eq_single_of_mem e he
      intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    _ = _ := by simp

private lemma bounded_path_flow {E V : Type*} [DecidableEq V]
    (u v : E → V) (s : Finset E) {a b : V}
    (h : ReflTransGen (AdjacentUsing u v s) a b) :
    ∃ x : E → ℤ, (∀ e, -1 ≤ x e ∧ x e ≤ 1) ∧ (∀ e ∉ s, x e = 0) ∧
      divergence u v s x = fun w ↦ (if a = w then 1 else 0) - (if b = w then 1 else 0) := by
  classical
  let G := underlyingGraph (fun e : s ↦ u e) (fun e : s ↦ v e)
  have hr : G.Reachable a b := by
    induction h with
    | refl => exact .rfl
    | tail _ hd ih =>
      rename_i c d _
      by_cases hcd : c = d
      · exact hcd ▸ ih
      · obtain ⟨e, he, hh⟩ := hd
        exact ih.trans ((underlyingGraph_adj _ _).2 ⟨hcd, ⟨e, he⟩, hh⟩).reachable
  obtain ⟨w⟩ := hr
  let p := w.toPath
  suffices ∀ {a b : V} (q : G.Walk a b), q.IsPath →
      ∃ x : E → ℤ, (∀ e, -1 ≤ x e ∧ x e ≤ 1) ∧
        (∀ e, x e ≠ 0 → e ∈ s ∧ u e ∈ q.support ∧ v e ∈ q.support) ∧
        divergence u v s x = fun t ↦ (if a = t then 1 else 0) - (if b = t then 1 else 0) by
    obtain ⟨x, hx, hs, hb⟩ := this p.val p.property
    exact ⟨x, hx, fun e he ↦ by by_contra hn; exact he (hs e hn).1, hb⟩
  intro a b q
  induction q with
  | nil =>
    intro _
    refine ⟨0, by simp, by simp, ?_⟩
    funext t
    simp [divergence]
  | @cons a c b hadj q ih =>
    intro hq
    obtain ⟨x, hx, hxs, hdiv⟩ := ih (.mk' (List.nodup_cons.mp hq.support_nodup).2)
    obtain ⟨-, e, he⟩ := (underlyingGraph_adj _ _).mp hadj
    have ha : a ∉ q.support := by
      simpa using (List.nodup_cons.mp hq.support_nodup).1
    have build (d : ℤ) (hd : d = 1 ∨ d = -1)
        (h₁ : u e = a ∧ v e = c ∨ u e = c ∧ v e = a)
        (hdiv' : ∀ t, ((if u e = t then d else 0) - if v e = t then d else 0) =
          (if a = t then 1 else 0) - (if c = t then 1 else 0)) :
        ∃ x : E → ℤ, (∀ e, -1 ≤ x e ∧ x e ≤ 1) ∧
          (∀ e, x e ≠ 0 → e ∈ s ∧ u e ∈ (SimpleGraph.Walk.cons hadj q).support ∧
            v e ∈ (SimpleGraph.Walk.cons hadj q).support) ∧
          divergence u v s x = fun t ↦ (if a = t then 1 else 0) - (if b = t then 1 else 0) := by
      have hxe : x e = 0 := by
        by_contra hn
        rcases h₁ with h₁ | h₁
        · exact ha (h₁.1 ▸ (hxs e hn).2.1)
        · exact ha (h₁.2 ▸ (hxs e hn).2.2)
      refine ⟨x + Pi.single e.val d, ?_, ?_, ?_⟩
      · intro j
        by_cases hej : j = e.val
        · subst j
          rcases hd with hd | hd <;> simp [Pi.add_apply, hxe, hd]
        · simpa [Pi.add_apply, Pi.single_eq_of_ne hej] using hx j
      · intro j hj
        have hc : c ∈ q.support := q.start_mem_support
        by_cases hej : j = e.val
        · subst j
          rcases h₁ with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
            simp [e.property, hu, hv, hc, SimpleGraph.Walk.support_cons]
        · obtain ⟨hmem, hu, hv⟩ := hxs j (by simpa [Pi.add_apply, Pi.single_eq_of_ne hej] using hj)
          exact ⟨hmem, by simp [SimpleGraph.Walk.support_cons, hu],
            by simp [SimpleGraph.Walk.support_cons, hv]⟩
      · rw [divergence_add, hdiv, divergence_single _ _ _ e.property]
        funext t
        simp only [Pi.add_apply, hdiv']
        abel
    rcases he with he | he
    · exact build 1 (Or.inl rfl) (Or.inl he) (by simp [he.1, he.2])
    · refine build (-1) (Or.inr rfl) (Or.inr he) fun t ↦ ?_
      rw [he.1, he.2]
      split_ifs <;> norm_num

private lemma divergence_solve {E V R : Type*} [DecidableEq V] [Fintype V]
    [Ring R] (u v : E → V) (s : Finset E) (a : V)
    (hc : ∀ i j, ReflTransGen (AdjacentUsing u v s) i j)
    (b : V → R) (hb : ∑ j, b j = 0) :
    ∃ x : E → R, (∀ e ∉ s, x e = 0) ∧ divergence u v s x = b := by
  classical
  choose y _ hy₂ hy₃ using fun j ↦ bounded_path_flow u v s (hc j a)
  let x : E → R := fun e ↦ ∑ j, b j * (y j e : R)
  refine ⟨x, fun e he ↦ by simp [x, hy₂ _ e he], ?_⟩
  funext t
  have hdiv : divergence u v s x t =
      ∑ j, b j * ((divergence u v s (y j) t : ℤ) : R) := by
    simp only [x, divergence, Int.cast_sum, Int.cast_sub, Int.cast_ite, Int.cast_zero,
      mul_sum, mul_sub]
    rw [sum_comm]
    refine sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  rw [hdiv]
  simp only [hy₃, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub, sum_sub_distrib]
  have h₁ : ∀ j, b j * (if j = t then (1 : R) else 0) = if j = t then b j else 0 := by
    intro j
    split_ifs <;> simp
  simp only [h₁, sum_ite_eq', mem_univ, ite_true]
  split_ifs <;> simp [hb]

private lemma cycle_flow {E V : Type*} [DecidableEq V] [DecidableEq E]
    (u v : E → V) (s : Finset E) {e : E} (he : e ∈ s)
    (hp : ReflTransGen (AdjacentUsing u v (s.erase e)) (u e) (v e)) :
    ∃ d : E → ℤ, d e = 1 ∧ (∀ j, -1 ≤ d j ∧ d j ≤ 1) ∧
      (∀ j ∉ s, d j = 0) ∧ divergence u v s d = 0 := by
  have hp' := reverse_reachable _ _ _ hp
  obtain ⟨x, hx, hs, hb⟩ := bounded_path_flow u v (s.erase e) hp'
  have hxe : x e = 0 := hs e (notMem_erase _ _)
  let d := x + Pi.single e (1 : ℤ)
  have hde : d e = 1 := by simp [d, hxe]
  refine ⟨d, hde, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = e
    · simp [hj, hde]
    · simpa [d, Pi.single_eq_of_ne hj] using hx j
  · intro j hj
    have hje : j ≠ e := fun h ↦ hj (h.symm ▸ he)
    simp [d, hs j (fun hm ↦ hj (mem_of_mem_erase hm)), Pi.single_eq_of_ne hje]
  · rw [divergence_erase u v s d he, hde]
    have heq : divergence u v (s.erase e) d = divergence u v (s.erase e) x := by
      funext t
      exact sum_congr rfl fun j hj ↦ by simp [d, Pi.single_eq_of_ne (mem_erase.mp hj).1]
    rw [heq, hb]
    funext t
    simp

private abbrev Flow {E V R : Type*} [DecidableEq V] [AddCommGroup R]
    (u v : E → V) (s : Finset E) (b : V → R) :=
  {x : E → R // (∀ e ∉ s, x e = 0) ∧ divergence u v s x = b}

private lemma flow_unique {E V R : Type*} [Finite V] [DecidableEq V] [DecidableEq E]
    [AddCommGroup R] (u v : E → V) (s : Finset E) (b : V → R)
    (ht : ∀ e ∈ s, ¬ ReflTransGen (AdjacentUsing u v (s.erase e)) (u e) (v e)) :
    Subsingleton (Flow u v s b) := by
  let := Fintype.ofFinite V
  refine ⟨fun x y ↦ Subtype.ext (funext fun e ↦ ?_)⟩
  by_cases he : e ∈ s
  · rw [divergence_cut u v s x.val he (ht e he), divergence_cut u v s y.val he (ht e he),
      x.property.2, y.property.2]
  · rw [x.property.1 e he, y.property.1 e he]

-- Count flows over the two-element field after dropping the balance equation at the root.
private lemma graph_card {E V : Type*} [Fintype V] [DecidableEq E]
    (u v : E → V) (s : Finset E) (a : V)
    (hc : ∀ i j, ReflTransGen (AdjacentUsing u v s) i j) :
    Fintype.card V ≤ s.card + 1 ∧
      ((∀ e ∈ s, ¬ ReflTransGen (AdjacentUsing u v (s.erase e)) (u e) (v e)) →
        s.card + 1 = Fintype.card V) := by
  classical
  let T := {w : V // w ≠ a}
  let f (x : s → ZMod 2) (w : T) :=
    divergence u v s (fun e ↦ if he : e ∈ s then x ⟨e, he⟩ else 0) w
  have hcT : Fintype.card T + 1 = Fintype.card V := by
    have := Fintype.card_subtype_compl (fun w : V ↦ w = a)
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
    simp [T] at this ⊢
    omega
  have hsurj : Function.Surjective f := by
    intro y
    let b (w : V) := if h : w ≠ a then y ⟨w, h⟩ else -(∑ t : T, y t)
    have hb : ∑ w, b w = 0 := by
      have hsplit : (∑ w ∈ univ.erase a, b w) + b a = ∑ w, b w :=
        sum_erase_add _ _ (mem_univ a)
      rw [← hsplit]
      have heq : ∑ w ∈ univ.erase a, b w = ∑ t : T, y t := by
        rw [← sum_attach]
        apply Fintype.sum_equiv (Equiv.subtypeEquivRight fun w ↦ by simp)
        intro w
        simp [b, (mem_erase.mp w.property).1]
        congr
      rw [heq]
      simp only [b, ne_self_iff_false, dite_false, add_neg_cancel]
    obtain ⟨x, hx, hxb⟩ := divergence_solve u v s a hc b hb
    refine ⟨fun j ↦ x j, funext fun w ↦ ?_⟩
    have heq : (fun e ↦ if he : e ∈ s then x (⟨e, he⟩ : s) else 0) = x := by
      funext e
      by_cases he : e ∈ s <;> simp [he, hx]
    change divergence u v s _ w.val = y w
    rw [heq, hxb]
    simp [b, w.property]
  have hle := Fintype.card_le_of_surjective f hsurj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe] at hle
  have hs : Fintype.card T ≤ s.card := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  refine ⟨by omega, fun ht ↦ ?_⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    let lift (z : s → ZMod 2) (e : E) := if he : e ∈ s then z ⟨e, he⟩ else 0
    have hd : divergence u v s (lift x) = divergence u v s (lift y) := by
      have hsum (z : s → ZMod 2) :
          divergence u v s (lift z) a = -(∑ w ∈ univ.erase a, divergence u v s (lift z) w) := by
        have h := sum_divergence u v s (lift z)
        rw [← sum_erase_add _ _ (mem_univ a)] at h
        exact eq_neg_of_add_eq_zero_right h
      funext w
      by_cases hw : w = a
      · subst w
        rw [hsum, hsum]
        congr 1
        exact sum_congr rfl fun j hj ↦ congrFun hxy (⟨j, (mem_erase.mp hj).1⟩ : T)
      · exact congrFun hxy (⟨w, hw⟩ : T)
    let := flow_unique u v s (divergence u v s (lift y)) ht
    let X : Flow u v s (divergence u v s (lift y)) := ⟨lift x, fun j hj ↦ by simp [lift, hj], hd⟩
    let Y : Flow u v s (divergence u v s (lift y)) := ⟨lift y, fun j hj ↦ by simp [lift, hj], rfl⟩
    have hXY := congrArg Subtype.val (Subsingleton.elim X Y)
    funext e
    simpa [X, Y, lift, e.property] using congrFun hXY e.val
  have hge := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe] at hge
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hge
  omega

private noncomputable instance flowFintype {E V : Type*} [Fintype E] [DecidableEq V]
    {r : ℕ} [NeZero r] (u v : E → V) (s : Finset E) (b : V → ZMod r) :
    Fintype (Flow u v s b) := by
  classical
  unfold Flow
  infer_instance

private def changeDemand {E V R : Type*} [DecidableEq V] [AddCommGroup R]
    (u v : E → V) (s : Finset E) {b c : V → R} (h : b = c) :
    Flow u v s b ≃ Flow u v s c where
  toFun x := ⟨x.val, x.property.1, x.property.2.trans h⟩
  invFun x := ⟨x.val, x.property.1, x.property.2.trans h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def addFlow {E V R : Type*} [DecidableEq V] [AddCommGroup R]
    (u v : E → V) (s : Finset E) (b : V → R) (d : E → R) (hd : ∀ j ∉ s, d j = 0) :
    Flow u v s b ≃ Flow u v s (b + divergence u v s d) where
  toFun x := ⟨x.val + d, fun j hj ↦ by simp [x.property.1 j hj, hd j hj],
    by rw [divergence_add, x.property.2]⟩
  invFun x := ⟨x.val - d, fun j hj ↦ by simp [x.property.1 j hj, hd j hj],
    by rw [divergence_sub, x.property.2, add_sub_cancel_right]⟩
  left_inv x := Subtype.ext (add_sub_cancel_right _ _)
  right_inv x := Subtype.ext (sub_add_cancel _ _)

private def contribution {V R : Type*} [DecidableEq V] [AddCommGroup R]
    (a b : V) (c : R) (w : V) : R :=
  (if a = w then c else 0) - (if b = w then c else 0)

private noncomputable def eraseFlow {E V R : Type*} [DecidableEq E] [DecidableEq V]
    [AddCommGroup R] (u v : E → V) (s : Finset E) (b : V → R) {e : E} (he : e ∈ s) (c : R) :
    {x : Flow u v s b // x.val e = c} ≃
      Flow u v (s.erase e) (b - contribution (u e) (v e) c) where
  toFun x := ⟨Function.update x.val.val e 0, by
    constructor
    · intro j hj
      by_cases h : j = e
      · simp [h]
      · rw [Function.update_of_ne h]
        exact x.val.property.1 j (fun hjs ↦ hj (mem_erase.mpr ⟨h, hjs⟩))
    · have hh : divergence u v (s.erase e) (Function.update x.val.val e 0) =
          divergence u v (s.erase e) x.val.val := by
        funext a
        exact sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]
      rw [hh, eq_sub_iff_add_eq]
      have h := (divergence_erase u v s x.val.val he).symm.trans x.val.property.2
      funext w
      simpa only [Pi.add_apply, contribution, x.property] using congrFun h w⟩
  invFun x := ⟨⟨Function.update x.val e c, by
    constructor
    · intro j hj
      rw [Function.update_of_ne (fun h ↦ hj (by rwa [h]))]
      exact x.property.1 j (fun h ↦ hj (mem_of_mem_erase h))
    · rw [divergence_erase _ _ _ _ he, Function.update_self]
      have hh : divergence u v (s.erase e) (Function.update x.val e c) =
          divergence u v (s.erase e) x.val := by
        funext a
        exact sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]
      rw [hh, x.property.2]
      exact sub_add_cancel b (contribution (u e) (v e) c)⟩, Function.update_self _ _ _⟩
  left_inv x := by
    refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
    by_cases hj : j = e
    · simp [hj, x.property]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    refine Subtype.ext (funext fun j ↦ ?_)
    by_cases hj : j = e
    · simp [hj, x.property.1 e (notMem_erase _ _)]
    · simp [Function.update_of_ne hj]

-- The outer variable is the edge representative. The inner variable is the modulus.
private abbrev EdgePolynomial := Polynomial (Polynomial ℚ)

private noncomputable def edgeEval (r x : ℚ) (f : EdgePolynomial) : ℚ :=
  (f.map (evalRingHom r)).eval x

private noncomputable def moment {E V : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (s : Finset E) (b : V → ℤ) (B : ℕ) (f : E → EdgePolynomial)
    (t : E → ℤ) (r : ℕ) : ℚ := by
  classical
  exact (∑ x : Flow u v s (fun w ↦ (b w : ZMod (r + 1))),
    ∏ e ∈ s, edgeEval (r + 1) (x.val e + (t e : ZMod (r + 1))).val (f e)) /
      ((r + 1 : ℚ) ^ B)

private def EventuallyPolynomial (f : ℕ → ℚ) : Prop :=
  ∃ p : Polynomial ℚ, ∃ N : ℕ, ∀ r ≥ N, f r = p.eval ((r : ℚ) + 1)

private lemma ep_zero : EventuallyPolynomial 0 := ⟨0, 0, by simp⟩

private lemma ep_sub {f g : ℕ → ℚ} (hf : EventuallyPolynomial f)
    (hg : EventuallyPolynomial g) : EventuallyPolynomial (f - g) := by
  obtain ⟨p, m, hm⟩ := hf
  obtain ⟨q, n, hn⟩ := hg
  exact ⟨p - q, max m n, fun r hr ↦ by
    simp [hm r ((le_max_left _ _).trans hr), hn r ((le_max_right _ _).trans hr)]⟩

private lemma ep_mul_eval {f : ℕ → ℚ} (hf : EventuallyPolynomial f) (p : Polynomial ℚ) :
    EventuallyPolynomial (fun r ↦ p.eval ((r : ℚ) + 1) * f r) := by
  obtain ⟨q, N, h⟩ := hf
  exact ⟨p * q, N, fun r hr ↦ by simp only [h r hr, eval_mul]⟩

private lemma ep_chain {f g h : ℕ → ℚ}
    (hfg : EventuallyPolynomial (f - g)) (hgh : EventuallyPolynomial (g - h)) :
    EventuallyPolynomial (f - h) := by
  have hh := ep_sub hfg (ep_sub ep_zero hgh)
  convert hh using 1
  funext r
  simp

private lemma edgeEval_eval (r : ℚ) (A : Polynomial ℚ) (f : EdgePolynomial) :
    edgeEval r (A.eval r) f = (f.eval A).eval r := by
  rw [edgeEval, ← eval₂_eq_eval_map]
  exact eval₂_hom (evalRingHom r) A

private lemma edgeEval_sub (r x : ℚ) (f g : EdgePolynomial) :
    edgeEval r x (f - g) = edgeEval r x f - edgeEval r x g := by
  simp [edgeEval]

private lemma edgeEval_taylor (r x : ℚ) (d : ℤ) (f : EdgePolynomial) :
    edgeEval r x (taylor (C (d : ℚ)) f) = edgeEval r (x + d) f := by
  simp [edgeEval, taylor_apply, map_comp, eval_comp]

private lemma val_intCast_of_range {m : ℕ} [NeZero m] {z : ℤ} (h₀ : 0 ≤ z) (hm : z < m) :
    (((z : ZMod m).val : ℕ) : ℤ) = z := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h₀ hm]

private lemma val_eventual (z : ℤ) :
    ∃ p : Polynomial ℚ, ∃ N : ℕ, ∀ r ≥ N,
      (((z : ZMod (r + 1)).val : ℕ) : ℚ) = p.eval ((r : ℚ) + 1) := by
  by_cases hz : 0 ≤ z
  · refine ⟨C (z : ℚ), z.natAbs, fun r hr ↦ ?_⟩
    rw [eval_C]
    exact_mod_cast val_intCast_of_range (m := r + 1) hz (by omega)
  · refine ⟨X + C (z : ℚ), z.natAbs, fun r hr ↦ ?_⟩
    have hh : ((z + (r + 1 : ℕ) : ℤ) : ZMod (r + 1)) = (z : ZMod (r + 1)) := by simp
    have hval := val_intCast_of_range (m := r + 1) (z := z + (r + 1 : ℕ)) (by omega) (by omega)
    rw [hh] at hval
    simp only [eval_add, eval_X, eval_C]
    push_cast at hval ⊢
    have hq : (((z : ZMod (r + 1)).val : ℕ) : ℚ) = (z : ℚ) + ((r : ℚ) + 1) := by
      exact_mod_cast hval
    rw [hq]
    ring

private lemma moment_tree {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    [DecidableEq E] (u v : E → V) (s : Finset E) (a : V)
    (hc : ∀ i j, ReflTransGen (AdjacentUsing u v s) i j)
    (ht : ∀ e ∈ s, ¬ ReflTransGen (AdjacentUsing u v (s.erase e)) (u e) (v e))
    (b : V → ℤ) (hb : ∑ w, b w = 0) (f : E → EdgePolynomial) (t : E → ℤ) :
    EventuallyPolynomial (moment u v s b (s.card + 1 - Fintype.card V) f t) := by
  classical
  obtain ⟨x, hx, hxb⟩ := divergence_solve u v s a hc b hb
  choose p N hp using fun e ↦ val_eventual (x e + t e)
  refine ⟨∏ e ∈ s, (f e).eval (p e), ∑ e ∈ s, N e, fun r hr ↦ ?_⟩
  have hB : s.card + 1 - Fintype.card V = 0 := by rw [(graph_card u v s a hc).2 ht, Nat.sub_self]
  let y : Flow u v s (fun w ↦ (b w : ZMod (r + 1))) :=
    ⟨fun e ↦ (x e : ZMod (r + 1)), fun e he ↦ by simp [hx e he],
      by rw [divergence_cast, hxb]⟩
  let := flow_unique u v s (fun w ↦ (b w : ZMod (r + 1))) ht
  let : Unique (Flow u v s (fun w ↦ (b w : ZMod (r + 1)))) :=
    ⟨⟨y⟩, fun z ↦ Subsingleton.elim z y⟩
  rw [hB, moment, Fintype.sum_unique, pow_zero, div_one, eval_prod]
  apply prod_congr rfl
  intro e he
  change edgeEval ((r : ℚ) + 1) ((↑(x e : ℤ) + (t e : ℤ) : ZMod (r + 1)).val) (f e) = _
  rw [← Int.cast_add, hp e r ((single_le_sum (fun i _ ↦ Nat.zero_le (N i)) he).trans hr),
    edgeEval_eval]

private lemma moment_shift {E V : Type*} [Fintype E] [DecidableEq V] (u v : E → V)
    (s : Finset E) (b : V → ℤ) (B : ℕ) (f : E → EdgePolynomial) (d : E → ℤ)
    (hd : ∀ j ∉ s, d j = 0) :
    moment u v s b B f d = moment u v s (b + divergence u v s d) B f 0 := by
  classical
  funext r
  let d' : E → ZMod (r + 1) := fun j ↦ (d j : ZMod (r + 1))
  have hcast : (fun a ↦ ((b + divergence u v s d) a : ZMod (r + 1))) =
      (fun a ↦ (b a : ZMod (r + 1))) + divergence u v s d' := by
    rw [divergence_cast]
    funext a
    simp
  unfold moment
  congr 1
  let equiv := addFlow u v s (fun w ↦ (b w : ZMod (r + 1))) d'
    (fun j hj ↦ by simp [d', hd j hj])
  let equiv' := equiv.trans (changeDemand u v s hcast.symm)
  refine Fintype.sum_equiv equiv' _ _ fun x ↦ ?_
  have hval : (equiv' x).val = x.val + d' := rfl
  simp [hval, d']

private lemma balanced_shift {E V : Type*} [Fintype V] [DecidableEq V] (u v : E → V)
    (s : Finset E) (b : V → ℤ) (d : E → ℤ) (hb : ∑ w, b w = 0) :
    ∑ w, (b + divergence u v s d) w = 0 := by
  simp [sum_add_distrib, sum_divergence, hb]

private lemma sum_contribution {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup R] (a b : V) (c : R) : ∑ w, contribution a b c w = 0 := by
  simp [contribution, sum_sub_distrib]

private lemma sum_fixed {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (u v : E → V) (s : Finset E) (b : V → ℤ) (f : E → EdgePolynomial)
    (t : E → ℤ) {e : E} (he : e ∈ s) (c : ℤ) (r : ℕ) :
    ∑ x : Flow u v s (fun w ↦ (b w : ZMod (r + 1))),
      (if x.val e = (c : ZMod (r + 1)) then
        ∏ j ∈ s.erase e, edgeEval (r + 1) (x.val j + (t j : ZMod (r + 1))).val (f j) else 0) =
    ∑ x : Flow u v (s.erase e) (fun w ↦ ((b - contribution (u e) (v e) c) w : ZMod (r + 1))),
      ∏ j ∈ s.erase e, edgeEval (r + 1) (x.val j + (t j : ZMod (r + 1))).val (f j) := by
  classical
  rw [← sum_filter, sum_subtype (p := fun x : Flow u v s (fun w ↦ (b w : ZMod (r + 1))) ↦
    x.val e = (c : ZMod (r + 1))) (F := inferInstance) _ (fun _ ↦ by simp)]
  have hb : (fun w ↦ ((b - contribution (u e) (v e) c) w : ZMod (r + 1))) =
      (fun w ↦ (b w : ZMod (r + 1))) - contribution (u e) (v e) (c : ZMod (r + 1)) := by
    funext w
    simp [contribution, Int.cast_ite]
  let equiv := (eraseFlow u v s (fun w ↦ (b w : ZMod (r + 1))) he (c : ZMod (r + 1))).trans
    (changeDemand u v (s.erase e) hb.symm)
  refine Fintype.sum_equiv equiv _ _ fun x ↦ ?_
  apply prod_congr rfl
  intro j hj
  have hv : (equiv x).val = Function.update x.val.val e 0 := rfl
  rw [hv, Function.update_of_ne (mem_erase.mp hj).1]

private lemma residue_step (d : ℤ) (hd : d = 1 ∨ d = -1) :
    ∃ c : ℤ, ∃ A B : Polynomial ℚ, A.eval 0 = B.eval 0 ∧
      ∀ (r : ℕ) (z : ZMod (r + 1)),
        if z = (c : ZMod (r + 1)) then
          ((z + (d : ZMod (r + 1))).val : ℚ) = A.eval ((r : ℚ) + 1) ∧
            (z.val : ℚ) + d = B.eval ((r : ℚ) + 1)
        else ((z + (d : ZMod (r + 1))).val : ℚ) = (z.val : ℚ) + d := by
  rcases hd with rfl | rfl
  · refine ⟨-1, 0, X, by simp, fun r z ↦ ?_⟩
    have hrep : ((r : ℕ) : ZMod (r + 1)) = (-1 : ℤ) := by
      have h : (r : ZMod (r + 1)) + 1 = 0 := by
        simpa only [Nat.cast_add, Nat.cast_one] using ZMod.natCast_self (r + 1)
      simpa using eq_neg_of_add_eq_zero_left h
    split_ifs with hz
    · rw [hz, ← hrep, ZMod.val_natCast_of_lt (Nat.lt_succ_self r)]
      norm_cast
      simp only [eval_zero, eval_X, and_true]
      simp
    · have hn : z.val ≠ r := fun h ↦ hz (by
          rw [← ZMod.natCast_zmod_val z, h, hrep])
      have hb := ZMod.val_lt z
      have hh : ((z.val + 1 : ℕ) : ZMod (r + 1)) = z + (1 : ℤ) := by
        simp
      rw [← hh, ZMod.val_natCast_of_lt (by omega)]
      norm_cast
  · refine ⟨0, X - 1, -1, by simp, fun r z ↦ ?_⟩
    simp only [Int.cast_zero]
    split_ifs with hz
    · have hv : (((-1 : ℤ) : ZMod (r + 1)).val : ℤ) = r := by
        rw [ZMod.val_intCast]
        have he := Int.emod_eq_of_lt (a := (r : ℤ)) (b := ((r + 1 : ℕ) : ℤ))
          (by omega) (by omega)
        have h : (-1 : ℤ) = (r : ℤ) - (r + 1 : ℕ) := by omega
        rw [h, Int.sub_emod_right]
        exact he
      refine ⟨?_, by simp [hz]⟩
      simp only [hz, zero_add, eval_sub, eval_X, eval_one, add_sub_cancel_right]
      exact_mod_cast hv
    · have hpos : 0 < z.val := by
        by_contra! hn
        apply hz
        rw [← ZMod.natCast_zmod_val z, Nat.eq_zero_of_le_zero hn, Nat.cast_zero]
      have hlt := ZMod.val_lt z
      have he : (((z.val : ℤ) - 1 : ℤ) : ZMod (r + 1)) = z + (-1 : ℤ) := by
        simp [sub_eq_add_neg]
      have hv := val_intCast_of_range (m := r + 1) (z := (z.val : ℤ) - 1) (by omega) (by omega)
      rw [he] at hv
      exact_mod_cast (by simpa [sub_eq_add_neg] using hv :
        ((z + (-1 : ℤ)).val : ℤ) = (z.val : ℤ) + (-1 : ℤ))

-- The two boundary evaluations agree at modulus zero as polynomials in the modulus.
private lemma wrap_eval (d : ℤ) (hd : d = 1 ∨ d = -1) (f : EdgePolynomial) :
    ∃ c : ℤ, ∃ q : Polynomial ℚ, ∀ (r : ℕ) (z : ZMod (r + 1)),
      edgeEval (r + 1) (z + (d : ZMod (r + 1))).val f -
        edgeEval (r + 1) z.val (taylor (C (d : ℚ)) f) =
      if z = (c : ZMod (r + 1)) then ((r : ℚ) + 1) * q.eval ((r : ℚ) + 1) else 0 := by
  obtain ⟨c, A, B, hab, h⟩ := residue_step d hd
  have hdiv : X ∣ f.eval A - f.eval B := by
    apply X_dvd_iff.mpr
    simp [coeff_zero_eq_eval_zero, ← edgeEval_eval, hab]
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨c, q, fun r z ↦ ?_⟩
  rw [edgeEval_taylor]
  specialize h r z
  split_ifs at h ⊢ with hz
  · rw [h.1, h.2, edgeEval_eval, edgeEval_eval, ← eval_sub, hq, eval_mul, eval_X]
  · rw [h, sub_self]

private lemma moment_one_change {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (u v : E → V) (s : Finset E) (b : V → ℤ) (B : ℕ) (f g : E → EdgePolynomial)
    (t z : E → ℤ) {e : E} (he : e ∈ s) (hfg : ∀ j ≠ e, g j = f j)
    (htz : ∀ j ≠ e, z j = t j) (r : ℕ) :
    moment u v s b B g z r - moment u v s b B f t r =
      (∑ x : Flow u v s (fun w ↦ (b w : ZMod (r + 1))),
        (∏ j ∈ s.erase e, edgeEval (r + 1) (x.val j + (t j : ZMod (r + 1))).val (f j)) *
        (edgeEval (r + 1) (x.val e + (z e : ZMod (r + 1))).val (g e) -
          edgeEval (r + 1) (x.val e + (t e : ZMod (r + 1))).val (f e))) /
          ((r + 1 : ℚ) ^ B) := by
  classical
  unfold moment
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [← prod_erase_mul _ _ he, ← prod_erase_mul _ _ he]
  have hp :
      ∏ j ∈ s.erase e, edgeEval (r + 1) (x.val j + (z j : ZMod (r + 1))).val (g j) =
      ∏ j ∈ s.erase e, edgeEval (r + 1) (x.val j + (t j : ZMod (r + 1))).val (f j) := by
    exact prod_congr rfl fun j hj ↦ by rw [hfg j (mem_erase.mp hj).1, htz j (mem_erase.mp hj).1]
  rw [hp, mul_sub]

private lemma moment_congr {E V : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (s : Finset E) (b : V → ℤ) (B : ℕ)
    {f g : E → EdgePolynomial} {t z : E → ℤ} (hf : ∀ j ∈ s, f j = g j)
    (ht : ∀ j ∈ s, t j = z j) :
    moment u v s b B f t = moment u v s b B g z := by
  classical
  funext r
  unfold moment
  congr 1
  apply sum_congr rfl
  exact fun x _ ↦ prod_congr rfl fun j hj ↦ by rw [hf j hj, ht j hj]

private lemma wrap_one {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (u v : E → V) (s : Finset E) (b : V → ℤ) (B : ℕ) (f : E → EdgePolynomial)
    (t : E → ℤ) {e : E} (he : e ∈ s) (h : t e = 0) (d : ℤ) (hd : d = 1 ∨ d = -1)
    (IH : ∀ (c : ℤ), EventuallyPolynomial
      (moment u v (s.erase e) (b - contribution (u e) (v e) c) B f t)) :
    EventuallyPolynomial
      (moment u v s b (B + 1) f (Function.update t e d) -
        moment u v s b (B + 1) (Function.update f e (taylor (C (d : ℚ)) (f e))) t) := by
  classical
  obtain ⟨c, q, hq⟩ := wrap_eval d hd (f e)
  have hp := ep_mul_eval (IH c) q
  convert hp using 1
  funext r
  simp only [Pi.sub_apply]
  rw [moment_one_change u v s b (B + 1) _ _ _ _ he
    (fun j hj ↦ (Function.update_of_ne hj _ _).symm)
    (fun j hj ↦ Function.update_of_ne hj _ _)]
  simp only [Function.update_self, h, Int.cast_zero, add_zero]
  have heq (x : Flow u v s (fun w ↦ (b w : ZMod (r + 1)))) :
      ∏ j ∈ s.erase e, edgeEval (r + 1) (x.val j + (t j : ZMod (r + 1))).val
          (Function.update f e (taylor (C (d : ℚ)) (f e)) j) =
      ∏ j ∈ s.erase e, edgeEval (r + 1) (x.val j + (t j : ZMod (r + 1))).val (f j) :=
    prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp_rw [heq, hq]
  have hmul (P : ℚ) (x : Flow u v s (fun w ↦ (b w : ZMod (r + 1)))) :
      P * (if x.val e = (c : ZMod (r + 1)) then ((r : ℚ) + 1) * q.eval ((r : ℚ) + 1) else 0) =
        (((r : ℚ) + 1) * q.eval ((r : ℚ) + 1)) *
          (if x.val e = (c : ZMod (r + 1)) then P else 0) := by
    split_ifs <;> ring
  simp_rw [hmul, ← mul_sum]
  rw [sum_fixed u v s b f t he c r, moment, pow_succ]
  field_simp

private lemma ep_telescope {E : Type*} [DecidableEq E] (s : Finset E)
    (A : Finset E → ℕ → ℚ)
    (h : ∀ e ∈ s, ∀ T ⊆ s, e ∉ T → EventuallyPolynomial (A (insert e T) - A T)) :
    ∀ T ⊆ s, EventuallyPolynomial (A T - A ∅) := by
  intro T
  induction T using Finset.induction_on with
  | empty => simp [ep_zero]
  | insert e T he ih =>
    intro hT
    have hsub : T ⊆ s := (subset_insert e T).trans hT
    exact ep_chain (h e (hT (mem_insert_self e T)) T hsub he) (ih hsub)

private lemma ep_neg {f g : ℕ → ℚ} (h : EventuallyPolynomial (f - g)) :
    EventuallyPolynomial (g - f) := by
  have hh := ep_sub ep_zero h
  convert hh using 1
  funext r
  simp

-- Replace ordinary translation by modular translation one edge at a time.
private lemma cycle_difference {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (u v : E → V) (s : Finset E) (b : V → ℤ) (B : ℕ)
    (f : E → EdgePolynomial) (d : E → ℤ)
    (hd : ∀ j, d j = 0 ∨ d j = 1 ∨ d j = -1)
    (hs : ∀ j ∉ s, d j = 0) (hc : divergence u v s d = 0)
    (IH : ∀ e ∈ s, d e ≠ 0 → ∀ (c : ℤ) (g : E → EdgePolynomial) (t : E → ℤ),
      EventuallyPolynomial (moment u v (s.erase e) (b - contribution (u e) (v e) c) B g t)) :
    EventuallyPolynomial
      (moment u v s b (B + 1) (fun j ↦ taylor (C (d j : ℚ)) (f j)) 0 -
        moment u v s b (B + 1) f 0) := by
  let F (T : Finset E) (j : E) := if j ∈ T then f j else taylor (C (d j : ℚ)) (f j)
  let D (T : Finset E) (j : E) := if j ∈ T then d j else 0
  let A (T : Finset E) := moment u v s b (B + 1) (F T) (D T)
  have hsteps : EventuallyPolynomial (A s - A ∅) := by
    refine ep_telescope s A (fun e he T _ heT ↦ ?_) s (Subset.refl s)
    have ht : D T e = 0 := by simp [D, heT]
    have h₁ : D (insert e T) = Function.update (D T) e (d e) := by
      funext j
      by_cases hj : j = e
      · simp [hj, D]
      · simp [D, hj, Function.update_of_ne]
    have h₂ : F T = Function.update (F (insert e T)) e (taylor (C (d e : ℚ)) (f e)) := by
      funext j
      by_cases hj : j = e
      · simp [hj, F, heT]
      · simp [F, hj, Function.update_of_ne]
    have h₃ : F (insert e T) e = f e := by simp [F]
    change EventuallyPolynomial
      (moment u v s b (B + 1) (F (insert e T)) (D (insert e T)) -
        moment u v s b (B + 1) (F T) (D T))
    rw [h₁, h₂]
    rcases hd e with hz | hn
    · have hD : Function.update (D T) e (d e) = D T := by simp [hz, ← ht]
      have hF : Function.update (F (insert e T)) e (taylor (C (d e : ℚ)) (f e)) =
          F (insert e T) := by simp [hz, ← h₃]
      rw [hD, hF, sub_self]
      exact ep_zero
    · rw [← h₃]
      exact wrap_one u v s b B _ _ he ht _ hn
        (fun c ↦ IH e he (by rcases hn with h | h <;> simp [h]) c _ _)
  have hstart : A ∅ = moment u v s b (B + 1) (fun j ↦ taylor (C (d j : ℚ)) (f j)) 0 := by
    apply moment_congr <;> simp [F, D]
  have hend : A s = moment u v s b (B + 1) f 0 := by
    have heq : A s = moment u v s b (B + 1) f d := by
      apply moment_congr <;> simp +contextual [F, D]
    rw [heq, moment_shift u v s b (B + 1) f d hs, hc, add_zero]
  rw [hstart, hend] at hsteps
  exact ep_neg hsteps

private lemma moment_sub_update {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (u v : E → V) (s : Finset E) (b : V → ℤ) (B : ℕ)
    (f : E → EdgePolynomial) {e : E} (he : e ∈ s) (p : EdgePolynomial) :
    moment u v s b B (Function.update f e p) 0 - moment u v s b B f 0 =
      moment u v s b B (Function.update f e (p - f e)) 0 := by
  classical
  funext r
  simp only [Pi.sub_apply]
  rw [moment_one_change u v s b B _ _ _ _ he
    (fun j hj ↦ Function.update_of_ne hj _ _) (fun _ _ ↦ rfl)]
  unfold moment
  congr 1
  apply sum_congr rfl
  intro x _
  rw [← prod_erase_mul _ _ he]
  congr 1
  · exact prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]
  · rw [Function.update_self, Function.update_self, edgeEval_sub]

private lemma taylor_antidifference (f : EdgePolynomial) :
    ∃ p : EdgePolynomial, taylor 1 p - p = f := by
  have hpow (n : ℕ) : ∃ p : Polynomial ℚ, taylor 1 p - p = X ^ n := by
    refine ⟨C (((n : ℚ) + 1)⁻¹) * Polynomial.bernoulli (n + 1), ?_⟩
    apply Polynomial.funext
    intro x
    have hs := Polynomial.bernoulli_eval_one_add (n + 1) x
    simp only [eval_sub, taylor_eval, eval_mul, eval_C, eval_pow, eval_X,
      Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at hs ⊢
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    rw [add_comm (1 : ℚ) x] at hs
    field_simp
    linear_combination hs
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, by rw [map_add, ← hP, ← hQ]; abel⟩
  | monomial n c =>
    obtain ⟨P, hP⟩ := hpow n
    have hh := congrArg (Polynomial.map (C : ℚ →+* Polynomial ℚ)) hP
    simp only [taylor_apply, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_add,
      Polynomial.map_X, C_1, Polynomial.map_one, Polynomial.map_pow] at hh
    refine ⟨C c * P.map C, ?_⟩
    rw [taylor_mul, taylor_C, ← mul_sub, taylor_apply, C_1, hh, C_mul_X_pow_eq_monomial]

private lemma taylor_difference_degree (c : Polynomial ℚ) (p : EdgePolynomial)
    (hp : p.natDegree ≠ 0) : (taylor c p - p).natDegree < p.natDegree := by
  by_cases hz : taylor c p - p = 0
  · simpa [hz] using Nat.pos_of_ne_zero hp
  have hne : p ≠ 0 := fun h ↦ hp (by simp [h])
  apply (natDegree_lt_iff_degree_lt hz).mpr
  rw [← degree_eq_natDegree hne]
  have hh := degree_sub_lt_left (degree_taylor p c) (by simpa using hne)
    (leadingCoeff_taylor c p)
  rwa [degree_taylor] at hh

-- Take an antidifference on the chosen edge. Differences on any other edge lower the degree
-- outside the chosen edge, which is the measure for the inner induction.
private lemma moment_cycle_step {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (u v : E → V) (s : Finset E) (b : V → ℤ) (B : ℕ) {e : E} (he : e ∈ s) (d : E → ℤ)
    (hd : ∀ j, d j = 0 ∨ d j = 1 ∨ d j = -1) (hde : d e = 1)
    (hs : ∀ j ∉ s, d j = 0) (hc : divergence u v s d = 0)
    (IH : ∀ j ∈ s, d j ≠ 0 → ∀ (c : ℤ) (g : E → EdgePolynomial) (t : E → ℤ),
      EventuallyPolynomial (moment u v (s.erase j) (b - contribution (u j) (v j) c) B g t)) :
    ∀ f : E → EdgePolynomial, EventuallyPolynomial (moment u v s b (B + 1) f 0) := by
  classical
  let degreeOutside (f : E → EdgePolynomial) := ∑ j ∈ s.erase e, (f j).natDegree
  intro f
  induction hn : degreeOutside f using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    obtain ⟨F, hF⟩ := taylor_antidifference (f e)
    let g := Function.update f e F
    let K (T : Finset E) (j : E) := if j ∈ T ∨ j = e then taylor (C (d j : ℚ)) (g j) else g j
    let A (T : Finset E) := moment u v s b (B + 1) (K T) 0
    have hwhole : A (s.erase e) =
        moment u v s b (B + 1) (fun j ↦ taylor (C (d j : ℚ)) (g j)) 0 := by
      apply moment_congr
      · intro j hj
        by_cases hje : j = e <;> simp [K, hje, hj]
      · simp
    have hdiff : EventuallyPolynomial (A (s.erase e) - moment u v s b (B + 1) g 0) := by
      rw [hwhole]
      exact cycle_difference u v s b B g d hd hs hc IH
    have hsteps : EventuallyPolynomial (A (s.erase e) - A ∅) := by
      refine ep_telescope (s.erase e) A (fun j hj T _ hjT ↦ ?_) _ (Subset.refl _)
      have hje := (mem_erase.mp hj).1
      have heq : K (insert j T) = Function.update (K T) j (taylor (C (d j : ℚ)) (g j)) := by
        funext i
        by_cases hij : i = j <;> simp [K, hij, Function.update_of_ne]
      change EventuallyPolynomial
        (moment u v s b (B + 1) (K (insert j T)) 0 - moment u v s b (B + 1) (K T) 0)
      have hKj : K T j = f j := by simp [K, hjT, hje, g, Function.update_of_ne]
      rw [heq, moment_sub_update u v s b (B + 1) _ (mem_of_mem_erase hj), hKj]
      have hgj : g j = f j := Function.update_of_ne hje _ _
      rw [hgj]
      by_cases hdj : (f j).natDegree = 0
      · have hzero : taylor (C (d j : ℚ)) (f j) - f j = 0 := by
          rw [eq_C_of_natDegree_le_zero (p := f j) (by omega), taylor_C, sub_self]
        rw [hzero]
        refine ⟨0, 0, fun r _ ↦ ?_⟩
        have hp := fun x : Flow u v s (fun w ↦ (b w : ZMod (r + 1))) ↦
          prod_eq_zero (mem_of_mem_erase hj) (f := fun i ↦
            edgeEval (r + 1) (x.val i + ((0 : E → ℤ) i : ZMod (r + 1))).val
              (Function.update (K T) j 0 i)) (by simp [edgeEval])
        rw [moment, sum_eq_zero (fun x _ ↦ hp x), zero_div, eval_zero]
      · let P := Function.update (K T) j (taylor (C (d j : ℚ)) (f j) - f j)
        have hlt : degreeOutside P < degreeOutside f := by
          refine sum_lt_sum ?_ ⟨j, hj, ?_⟩
          · intro i hi
            by_cases hij : i = j
            · subst i
              simpa [P] using (taylor_difference_degree (C (d j : ℚ)) (f j) hdj).le
            · have hie := (mem_erase.mp hi).1
              by_cases hiT : i ∈ T <;>
                simp [P, Function.update_of_ne hij, K, hie, g, hiT, natDegree_taylor]
          · simpa [P] using taylor_difference_degree (C (d j : ℚ)) (f j) hdj
        exact ih _ (hn ▸ hlt) P rfl
    have hmain := ep_chain (ep_neg hsteps) hdiff
    have hinit : K ∅ = Function.update g e (taylor (C (d e : ℚ)) (g e)) := by
      funext i
      by_cases hie : i = e <;> simp [K, hie, Function.update_of_ne]
    change EventuallyPolynomial
      (moment u v s b (B + 1) (K ∅) 0 - moment u v s b (B + 1) g 0) at hmain
    rw [hinit, moment_sub_update u v s b (B + 1) g he, hde] at hmain
    have heq : Function.update g e (taylor (C ((1 : ℤ) : ℚ)) (g e) - g e) = f := by
      funext j
      by_cases hje : j = e
      · subst j
        simpa [g] using hF
      · simp [g, Function.update_of_ne hje]
    rwa [heq] at hmain

-- Deletion supplies the outer induction. Every edge in the circulation support can be deleted
-- while preserving connectivity, since a circulation has zero flow across a bridge.
private lemma moment_polynomial {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (u v : E → V) (a : V) (s : Finset E)
    (hc : ∀ i j, ReflTransGen (AdjacentUsing u v s) i j)
    (b : V → ℤ) (hb : ∑ w, b w = 0) (f : E → EdgePolynomial) (t : E → ℤ) :
    EventuallyPolynomial (moment u v s b (s.card + 1 - Fintype.card V) f t) := by
  classical
  induction s using Finset.strongInductionOn generalizing b f t with
  | _ s IH =>
    by_cases h : ∃ e ∈ s, ReflTransGen (AdjacentUsing u v (s.erase e)) (u e) (v e)
    · obtain ⟨e, he, hp⟩ := h
      obtain ⟨d, hde, hd, hs, hdiv⟩ := cycle_flow u v s he hp
      have hcases (i : E) : d i = 0 ∨ d i = 1 ∨ d i = -1 := by
        have := hd i
        omega
      have hconn (j : E) (hj : j ∈ s) (hdj : d j ≠ 0) :
          ∀ i k, ReflTransGen (AdjacentUsing u v (s.erase j)) i k := by
        by_contra! hn
        have hpj : ¬ ReflTransGen (AdjacentUsing u v (s.erase j)) (u j) (v j) :=
          fun hpj ↦ by obtain ⟨i, k, hik⟩ := hn; exact hik (reachable_erase u v s hpj hc i k)
        exact hdj (by rw [divergence_cut u v s d hj hpj, hdiv]; simp)
      let B := s.card - Fintype.card V
      have hB : s.card + 1 - Fintype.card V = B + 1 := by
        have hl := (graph_card u v (s.erase e) a (reachable_erase u v s hp hc)).1
        rw [card_erase_of_mem he] at hl
        dsimp [B]
        have hs : 0 < s.card := card_pos.mpr ⟨e, he⟩
        omega
      let t' : E → ℤ := fun j ↦ if j ∈ s then t j else 0
      have ht' : ∀ j ∉ s, t' j = 0 := fun j hj ↦ by simp [t', hj]
      rw [hB, moment_congr u v s b (B + 1) (fun _ _ ↦ rfl)
        (z := t') (fun j hj ↦ by simp [t', hj]), moment_shift u v s b (B + 1) f t' ht']
      let b' := b + divergence u v s t'
      change EventuallyPolynomial (moment u v s b' (B + 1) f 0)
      apply moment_cycle_step u v s b' B he d hcases hde hs hdiv _ f
      intro j hj hdj c g z
      have hBe : (s.erase j).card + 1 - Fintype.card V = B := by
        rw [card_erase_of_mem hj]
        have hs : 0 < s.card := card_pos.mpr ⟨j, hj⟩
        dsimp [B]
        omega
      rw [← hBe]
      apply IH (s.erase j) (erase_ssubset hj) (hconn j hj hdj)
      simp only [Pi.sub_apply, sum_sub_distrib, sum_contribution, sub_zero]
      exact balanced_shift u v s b t' hb
    · have ht (e : E) (he : e ∈ s) :
          ¬ ReflTransGen (AdjacentUsing u v (s.erase e)) (u e) (v e) := fun h' ↦ h ⟨e, he, h'⟩
      exact moment_tree u v s a hc ht b hb f t

private def legDemand {g n : ℕ} (G : StableGraph g n) (a : Fin n → ℤ) (v : Fin G.vertices) : ℤ :=
  -(∑ i, if G.marking i = v then a i else 0)

private lemma legDemand_balanced {g n : ℕ} (G : StableGraph g n) (a : Fin n → ℤ)
    (ha : ∑ i, a i = 0) : ∑ v, legDemand G a v = 0 := by
  simp only [legDemand, sum_neg_distrib]
  rw [sum_comm]
  simpa using ha

private lemma vertex_balance {g n r : ℕ} (G : StableGraph g n) (a : Fin n → ℤ)
    (w : Fin G.edges × Fin 2 → ZMod r) (hw : ∀ e, w (e, 1) = -w (e, 0)) :
    (∀ v, (∑ h : Fin G.edges × Fin 2, if G.endpoint h.1 h.2 = v then w h else 0) +
        (∑ i, if G.marking i = v then (a i : ZMod r) else 0) = 0) ↔
      divergence (G.endpoint · 0) (G.endpoint · 1) univ (fun e ↦ w (e, 0)) =
        fun v ↦ (legDemand G a v : ZMod r) := by
  rw [funext_iff]
  apply forall_congr'
  intro v
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, legDemand, Int.cast_neg, Int.cast_sum,
    Int.cast_ite, Int.cast_zero, eq_neg_iff_add_eq_zero, divergence]
  have hsum :
      (∑ e, ((if G.endpoint e 0 = v then w (e, 0) else 0) +
        if G.endpoint e 1 = v then w (e, 1) else 0)) =
      ∑ e, ((if G.endpoint e 0 = v then w (e, 0) else 0) -
        if G.endpoint e 1 = v then w (e, 0) else 0) := by
    apply sum_congr rfl
    intro e _
    rw [hw]
    by_cases h : G.endpoint e 1 = v <;> simp [h, sub_eq_add_neg]
  rw [hsum]

private noncomputable def flowEquiv {g n r : ℕ} [NeZero r]
    (G : StableGraph g n) (a : Fin n → ℤ) :
    Weighting G a r ≃ Flow (G.endpoint · 0) (G.endpoint · 1) univ
      (fun v ↦ (legDemand G a v : ZMod r)) where
  toFun w :=
    ⟨fun e ↦ w.val (e, 0), fun e he ↦ (he (mem_univ e)).elim,
      (vertex_balance G a w.val (fun e ↦ eq_neg_of_add_eq_zero_right (w.property.1 e))).mp
        w.property.2⟩
  invFun x := by
    let w (h : Fin G.edges × Fin 2) := if h.2 = 0 then x.val h.1 else -x.val h.1
    have h₀ (e : Fin G.edges) : w (e, 0) = x.val e := by simp [w]
    have h₁ (e : Fin G.edges) : w (e, 1) = -x.val e := by simp [w]
    refine ⟨w, fun e ↦ by rw [h₀, h₁, add_neg_cancel], ?_⟩
    exact (vertex_balance G a w (fun e ↦ by rw [h₀, h₁])).mpr
      (by simpa only [h₀] using x.property.2)
  left_inv w := by
    apply Subtype.ext
    funext h
    obtain ⟨e, i⟩ := h
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact (eq_neg_of_add_eq_zero_right (w.property.1 e)).symm
  right_inv x := rfl

private noncomputable def edgeMonomial (k : ℕ) : EdgePolynomial :=
  (X * (C (X : Polynomial ℚ) - X)) ^ k

private lemma edgeMonomial_eval {r : ℕ} [NeZero r] (z : ZMod r) (k : ℕ) :
    edgeEval (r : ℚ) z.val (edgeMonomial k) = ((z.val : ℚ) * (-z).val) ^ k := by
  simp only [edgeEval, edgeMonomial, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_C, Polynomial.map_X, coe_evalRingHom, eval_X, eval_pow, eval_mul, eval_sub,
    eval_C]
  by_cases hz : z = 0
  · simp [hz]
  · let : NeZero z := ⟨hz⟩
    rw [ZMod.val_neg_of_ne_zero z, Nat.cast_sub (ZMod.val_lt z).le]

/-- **Polynomiality of Pixton's weighting sums.** Janda–Pandharipande–Pixton–Zvonkine,
Appendix A: let $G$ be a connected stable $n$-marked graph of genus $g$, let
$a_1, \dots, a_n \in \mathbb{Z}$ with $\sum_i a_i = 0$, and let $k_e \in \mathbb{N}$ for every edge
$e$. For $r > 0$, let $S(r)$ be the sum, over the mod-$r$ weightings $w$ of $G$ (values in
$\mathbb{Z}/r$ on the half-edges, opposite on the two halves $h_e, h'_e$ of each edge, such that at
every vertex the weights of its half-edges and the $a_i$ of its markings sum to $0$), of
$\prod_e (w(h_e)\, w(h'_e))^{k_e}$ computed with representatives in $\{0, \dots, r - 1\}$, divided
by $r^{b_1(G)}$ and by the number of automorphisms of $G$. Then there are a polynomial
$p \in \mathbb{Q}[x]$ and $N > 0$ with $S(r) = p(r)$ for all $r \ge N$. -/
public theorem pixton_polynomiality
    (g n : ℕ) (G : StableGraph g n) (a : Fin n → ℤ) (ha : ∑ i, a i = 0)
    (k : Fin G.edges → ℕ) :
    ∃ p : Polynomial ℚ, ∃ N : ℕ, 0 < N ∧
      ∀ (r : ℕ) (hr : 0 < r), N ≤ r →
        normalizedSum G a k r hr = p.eval (r : ℚ)
    := by
  classical
  let u := (G.endpoint · 0)
  let v := (G.endpoint · 1)
  let f := fun e ↦ edgeMonomial (k e)
  obtain ⟨p, N, hp⟩ := moment_polynomial u v ⟨0, G.nonempty⟩ univ G.connected (legDemand G a)
    (legDemand_balanced G a ha) f 0
  refine ⟨C ((automorphismOrder G : ℚ)⁻¹) * p, N + 1, by omega, ?_⟩
  intro r hr hNr
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hB : (univ : Finset (Fin G.edges)).card + 1 - Fintype.card (Fin G.vertices) =
      firstBetti G := by simp [firstBetti]
  have hcast : ((r + 1 : ℕ) : ℚ) = (r : ℚ) + 1 := by push_cast; rfl
  rw [hB] at hp
  rw [hcast, eval_mul, eval_C, ← hp r (by omega)]
  unfold normalizedSum moment
  simp only [Pi.zero_apply, Int.cast_zero, add_zero]
  rw [hcast]
  have hsum :
      (∑ w : Weighting G a (r + 1),
        ∏ e, ((w.val (e, 0)).val * (w.val (e, 1)).val : ℚ) ^ k e) =
      ∑ x : Flow u v univ (fun w ↦ (legDemand G a w : ZMod (r + 1))),
        ∏ e, edgeEval ((r : ℚ) + 1) (x.val e).val (f e) := by
    refine Fintype.sum_equiv (flowEquiv G a) _ _ fun w ↦ ?_
    refine prod_congr rfl fun e _ ↦ ?_
    have h : w.val (e, 1) = -w.val (e, 0) :=
      eq_neg_of_add_eq_zero_right (w.property.1 e)
    change ((w.val (e, 0)).val * (w.val (e, 1)).val : ℚ) ^ k e =
      edgeEval ((r : ℚ) + 1) (w.val (e, 0)).val (edgeMonomial (k e))
    rw [← hcast, edgeMonomial_eval, h]
  rw [hsum]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end WantedExt.AlgebraicGeometry.PixtonWeightingPolynomiality
