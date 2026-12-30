/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.LegalLength
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.LeastStretch

/-!
# Representatives that are train tracks

Every automorphism of a free group of positive finite rank has a representative on a tree, with
finitely many orbits of edges and at least one, which maps edges to legal paths and either maps
edges to edges or stretches all edges.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

open FreeGroup

namespace Rep

section General

variable {G : Type} [Group G] {α : G ≃* G} {J : Type}

private theorem wt_cast (r : Rep α J) (l : J → ℕ) {e : G × J} {x y : r.V} (h : r.T.Joins e x y) :
    (wt l (r.im e) : ℝ) = r.T.len (fun j => (l j : ℝ)) (r.f x) (r.f y) := by
  unfold wt Tree.len
  rw [im_eq h, finsum_mem_eq_finite_toFinset_sum _ (r.T.sep_finite (r.f x) (r.f y))]
  push_cast
  rfl

-- Let there be finitely many orbits of edges, and at least one. If all edges are stretched exactly
-- by the factor `c > 1` for positive real lengths, then some natural lengths satisfy `Grows`.
private theorem exists_grows [Finite J] [Nonempty J] (r : Rep α J) {l : J → ℝ} (hl : ∀ j, 0 < l j)
    {c : ℝ}
    (hc : 1 < c) (h : ∀ j, r.stretch l j = c * l j) : ∃ S l', r.Grows S l' := by
  have := Fintype.ofFinite J
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min l
  have hc' : 0 < c - 1 := by linarith
  set t₀ : ℝ := 4 / (c - 1) + 4 with ht₀
  have ht₀' : 0 < 4 / (c - 1) := by positivity
  set T : ℝ := t₀ / l j₀ with hT
  have hTpos : 0 < T := by have := hl j₀; positivity
  have hTl : ∀ j, t₀ ≤ T * l j := by
    intro j
    have h1 : T * l j₀ = t₀ := by rw [hT]; field_simp [(hl j₀).ne']
    have h2 := mul_le_mul_of_nonneg_left (hj₀ j) hTpos.le
    linarith
  set l' : J → ℕ := fun j => ⌈T * l j⌉₊ with hl'
  set S : ℕ := ∑ j, l' j + ⌈2 / (c - 1)⌉₊ + 1 with hS
  have hSc : 2 ≤ (S : ℝ) * (c - 1) := by
    have h1 : 2 / (c - 1) ≤ (S : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (by omega : ⌈2 / (c - 1)⌉₊ ≤ S)
    exact (div_le_iff₀ hc').1 h1
  refine ⟨S, l', ⟨fun j => ?_, fun j => ?_, fun e => ?_⟩⟩
  · exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (mul_pos hTpos (hl j))).ne'
  · have := Finset.single_le_sum (f := l') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  · obtain ⟨g, j⟩ := e
    have hj : r.T.Joins (g, j) (r.T.src (g, j)) (r.T.tgt (g, j)) := Or.inl ⟨rfl, rfl⟩
    have h1 : T * (c * l j) ≤ (wt l' (r.im (g, j)) : ℝ) := by
      rw [r.wt_cast l' hj, ← h j, ← r.len_joins l hj]
      unfold Tree.len
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun d _ => Nat.le_ceil _
    have h2 : (l' j : ℝ) ≤ T * l j + 1 :=
      (Nat.ceil_lt_add_one (mul_pos hTpos (hl j)).le).le
    set t := T * l j with ht
    have h3 : t₀ ≤ t := hTl j
    have h4 : 4 ≤ (c - 1) * t := by
      have : (c - 1) * (4 / (c - 1)) = 4 := by field_simp
      nlinarith
    have h5 : ((S : ℝ) + 1) * (t + 1) ≤ S * (T * (c * l j)) := by
      have h6 : T * (c * l j) = c * t := by rw [ht]; ring
      rw [h6]
      have h7 : (S : ℝ) * ((c - 1) * t) = (S * (c - 1)) * t := by ring
      have hS0 : (1 : ℝ) ≤ S := by exact_mod_cast (by omega : 1 ≤ S)
      have h8 : 2 * t ≤ (S * (c - 1)) * t := mul_le_mul_of_nonneg_right hSc (by linarith)
      have h9 : (S : ℝ) * 4 ≤ S * ((c - 1) * t) := mul_le_mul_of_nonneg_left h4 (by linarith)
      have h10 : 4 ≤ t := by linarith
      nlinarith
    have h11 : ((S : ℝ) + 1) * l' j ≤ S * wt l' (r.im (g, j)) := by
      calc ((S : ℝ) + 1) * l' j ≤ (S + 1) * (t + 1) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ S * (T * (c * l j)) := h5
        _ ≤ S * wt l' (r.im (g, j)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    exact_mod_cast h11

private theorem im_smul (r : Rep α J) (g : G) (j : J) : r.im (g, j) = (fun d => (α g * d.1, d.2)) ''
    r.im (1, j) := by
  have h1 : r.T.Joins (1, j) (r.T.o j) (r.T.t j) := Or.inl ⟨one_smul _ _, one_smul _ _⟩
  have h2 : r.T.Joins (g, j) (g • r.T.o j) (g • r.T.t j) := Or.inl ⟨rfl, rfl⟩
  rw [im_eq h1, im_eq h2, r.f_smul, r.f_smul]
  ext d
  rw [Tree.mem_sep_smul]
  constructor
  · intro h
    exact ⟨_, h, by simp⟩
  · rintro ⟨d', h, rfl⟩
    simpa using h

-- A tree with renamed orbits of edges.
private def _root_.MetaMathlibExt.FreeSplitting.Internal.Tree.reindex {V J' : Type} [MulAction G V]
    (T : Tree G V J)
    (e : J' ≃ J) : Tree G V J' where
  o j := T.o (e j)
  t j := T.t (e j)
  side j := T.side (e j)
  side_o j := T.side_o (e j)
  side_t j := T.side_t (e j)
  side_eq j i g h := T.side_eq (e j) (e i) g fun h' => h (by
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h' ⊢; exact h')
  conn h hh := T.conn h fun g j => by
    have := hh g (e.symm j)
    simpa only [Equiv.apply_symm_apply] using this

-- A representative with renamed orbits of edges.
private def reindex {J' : Type} (r : Rep α J) (e : J' ≃ J) : Rep α J' where
  V := r.V
  T := r.T.reindex e
  f := r.f
  f_smul := r.f_smul
  thick := fun v a s => r.thick v (a.1, e a.2) s

private theorem stretch_reindex {J' : Type} (r : Rep α J) (e : J' ≃ J) (l : J → ℝ) (j : J') :
    (r.reindex e).stretch (fun j => l (e j)) j = r.stretch l (e j) := by
  unfold stretch Tree.len
  refine Finset.sum_equiv (Equiv.prodCongr (Equiv.refl G) e) (fun d => ?_) fun _ _ => rfl
  rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  exact Iff.rfl

end General

-- Every automorphism of a free group of positive finite rank has a train track representative, with
-- finitely many orbits of edges and at least one, which maps edges to edges or stretches all edges.
public theorem exists_trainTrack {n : ℕ} (hn : 1 ≤ n) (φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) :
    ∃ (m : ℕ) (_ : 0 < m) (r : Rep φ (Fin m)), r.IsTrainTrack ∧
      ((∀ e, (r.im e).Subsingleton) ∨ ∃ S l, r.Grows S l) := by
  classical
  obtain ⟨c, J₀, _, _, r₀, l₀, hl₀, hr₀, hmin⟩ := exists_minimal hn φ
  let Q : ℕ → Prop := fun k => ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (r : Rep φ J)
    (l : J → ℝ), Fintype.card J = k ∧ (∀ j, 0 < l j) ∧ r.Lip l c
  have hQ : ∃ k, Q k := ⟨_, J₀, inferInstance, inferInstance, r₀, l₀, rfl, hl₀, hr₀⟩
  obtain ⟨J₁, _, _, r₁, l₁, hcard, hl₁, hr₁⟩ := Nat.find_spec hQ
  have hmin' : ∀ m < Nat.find hQ, ¬ Q m := fun m => Nat.find_min hQ
  set e₁ := (Fintype.equivFin J₁).symm
  set J := Fin (Fintype.card J₁) with hJ
  have hcard' : Fintype.card J = Nat.find hQ := by rw [Fintype.card_fin, hcard]
  rw [← hcard'] at hmin'
  have hpos : 0 < Fintype.card J₁ := Fintype.card_pos
  have : Nonempty J := ⟨⟨0, hpos⟩⟩
  refine ⟨Fintype.card J₁, hpos, r₁.reindex e₁, ?_⟩
  set r : Rep φ J := r₁.reindex e₁
  set l : J → ℝ := fun j => l₁ (e₁ j)
  have hl : ∀ j, 0 < l j := fun j => hl₁ _
  have hr : r.Lip l c := fun j => (r₁.stretch_reindex e₁ l₁ j).trans_le (hr₁ _)
  have hst : ∀ j, r.stretch l j = c * l j := stretch_eq hmin r (fun j => (hl j).le) hr
  by_cases hc : 1 < c
  · refine ⟨⟨fun h => legalPath_image hmin hc hl hr h, fun h => f_ne hmin r hl (by linarith) hr h⟩,
      Or.inr (r.exists_grows hl hc hst)⟩
  rw [not_lt] at hc
  -- the factor is positive
  have hc0 : 0 < c := by
    by_contra hc0
    obtain ⟨j⟩ := ‹Nonempty J›
    have h1 : ∀ i, r.f (r.T.o i) = r.f (r.T.t i) := by
      intro i
      by_contra h2
      have h3 := Tree.len_pos r.T hl h2
      have h4 : r.T.len l (r.f (r.T.o i)) (r.f (r.T.t i)) = c * l i := hst i
      rw [h4] at h3
      have := hl i
      nlinarith
    have h2 : ∀ x y, r.f x = r.f y := fun x y =>
      (r.T.conn' (fun z => r.f x = r.f z) (fun e => by
        rw [Tree.src, Tree.tgt, r.f_smul, r.f_smul, h1]) (x := x) rfl)
    set p := r.f (r.T.o j) with hp
    have h3 : ∀ g : FreeGroup (Fin n), g • p = p := by
      intro g
      have h4 := r.f_smul (φ.symm g) (r.T.o j)
      rw [MulEquiv.apply_symm_apply] at h4
      rw [hp, ← h4]; exact h2 _ _
    obtain ⟨g, hg⟩ := r.thick p (1, j) (!(r.T.sd (1, j) p))
    rw [h3 g] at hg
    cases h5 : r.T.sd (1, j) p <;> simp [h5] at hg
  have hne : ∀ {e : FreeGroup (Fin n) × J} {x y : r.V}, r.T.Joins e x y → r.f x ≠ r.f y :=
    fun h => f_ne hmin r hl hc0 hr h
  -- the shortest edges are mapped to edges
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min l
  have hle : ∀ {j : J} {g : FreeGroup (Fin n)} {i : J},
      (g, i) ∈ r.T.sep (r.f (r.T.o j)) (r.f (r.T.t j)) → l i ≤ c * l j := by
    intro j g i hgi
    rw [← hst j]
    unfold stretch Tree.len
    exact Finset.single_le_sum (f := fun e : FreeGroup (Fin n) × J => l e.2)
      (fun e _ => (hl e.2).le) ((Set.Finite.mem_toFinset _).2 hgi)
  have hj1 : ∀ j, r.T.Joins (1, j) (r.T.o j) (r.T.t j) := fun j =>
    Or.inl ⟨one_smul _ _, one_smul _ _⟩
  have hc1 : c = 1 := by
    refine le_antisymm hc ?_
    obtain ⟨⟨g, i⟩, hd⟩ := Tree.exists_dir (T := r.T) (hne (hj1 j₀))
    have h1 := hle hd.2
    have h2 := hj₀ i
    have h3 := hl j₀
    by_contra h4
    nlinarith
  rw [hc1] at hst hle hr
  simp only [one_mul] at hst hle
  have hall : ∀ j, l j = l j₀ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j₁, hj₁⟩ := hcon
    let S : J → Prop := fun j => l j = l j₀
    have hS : ∀ j i, S j → r.Crosses j i → S i := by
      rintro j i hj ⟨g, hg⟩
      exact le_antisymm ((hle hg).trans (le_of_eq hj)) (hj₀ i)
    refine hmin' (Fintype.card {j : J // ¬ S j}) ?_ ⟨{j : J // ¬ S j}, inferInstance, ⟨⟨j₁, hj₁⟩⟩,
      r.col S hS, fun j => l j.1, rfl, fun j => hl _, fun j => ?_⟩
    · exact Fintype.card_subtype_lt (x := j₀) (fun h => h rfl)
    · refine (r.stretch_col_le S hS (fun j => (hl j).le) j).trans ?_
      rw [hst, hc1, one_mul]
  have hsub : ∀ j, (r.im (1, j)).Subsingleton := by
    intro j d hd d' hd'
    by_contra hdd
    rw [im_eq (hj1 j)] at hd hd'
    have h1 := hst j
    unfold stretch Tree.len at h1
    have h2 : ({d, d'} : Finset (FreeGroup (Fin n) × J)) ⊆
        (r.T.sep_finite (r.f (r.T.o j)) (r.f (r.T.t j))).toFinset := by
      intro e he
      rw [Set.Finite.mem_toFinset]
      rcases Finset.mem_insert.1 he with rfl | he
      · exact hd
      · rw [Finset.mem_singleton.1 he]; exact hd'
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun e : FreeGroup (Fin n) × J => l e.2)
      h2 fun e _ _ => (hl e.2).le
    rw [Finset.sum_pair hdd, hall d.2, hall d'.2, h1, hall j] at h3
    have := hl j₀
    linarith
  have hsub' : ∀ e, (r.im e).Subsingleton := by
    rintro ⟨g, j⟩
    rw [r.im_smul g j]
    exact (hsub j).image _
  refine ⟨⟨fun {e x y} h => ?_, hne⟩, Or.inl hsub'⟩
  rw [legalPath_iff, Set.eq_empty_iff_forall_notMem]
  rintro z ⟨⟨h1, h2, h3⟩, -⟩
  have h4 := hsub' e
  rw [im_eq h] at h4
  obtain ⟨a, ha⟩ := Tree.exists_dir (T := r.T) (Ne.symm h2)
  obtain ⟨b, hb⟩ := Tree.exists_dir (T := r.T) h3
  have h5 := h4 (h1 ha.2) (by rw [h1.sep_eq]; exact Or.inr hb.2)
  rw [h5] at ha
  exact Set.disjoint_left.1 h1.disjoint ha.2 hb.2

end Rep

end MetaMathlibExt.FreeSplitting.Internal
