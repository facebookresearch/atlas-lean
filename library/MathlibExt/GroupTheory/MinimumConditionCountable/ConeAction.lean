/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Sum
public import MathlibExt.GroupTheory.MinimumConditionCountable.ConeMetric

/-!
# Fine actions on cone extensions and the geometry of periodic strips

Finiteness of detours and control of projections in equivariant cone extensions.
-/

/-! ## Finiteness of bounded sets of directions around a vertex -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

open Rotations.System

variable {I G : Type} [Group G] [MulAction G I] {X : Net I} {p a b x : I}

private theorem Dir.ne (h : X.Dir p x a) : a ≠ p := by
  intro he
  have h1 := h.1
  rw [he, X.self] at h1
  contradiction

/-- Two neighbours of `p` admit a detour of length at most `n` around `p`. -/
@[expose] public def Turn (X : Net I) (p : I) (n : ℕ) (a b : I) : Prop :=
  X.D p a = 1 ∧ X.D p b = 1 ∧ ∃ i ≤ n, Detour X.D p a i b

private theorem small_turn {y : I} (hx : x ≠ p) (hy : y ≠ p) (ha : X.Dir p x a) (hb : X.Dir p y b)
    (he : X.D x y < X.D x p + X.D p y) : X.Turn p X.angleBound a b :=
  ⟨ha.1, hb.1, X.avoid hx hy he ha hb⟩

private theorem same_turn (hx : x ≠ p) (ha : X.Dir p x a) (hb : X.Dir p x b) :
    X.Turn p X.angleBound a b :=
  small_turn hx hx ha hb (by rw [X.self]; exact Nat.add_pos_left (X.pos hx) _)

private theorem shifted_finite (hf : FineAt G X.D p) (a b : I) (n : ℕ) :
    {g : G | g • p = p ∧ Detour X.D p a n (g • b)}.Finite := by
  let S := {g : G | g • p = p ∧ Detour X.D p a n (g • b)}
  by_cases h : S.Nonempty
  case neg =>
    change S.Finite
    rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact Set.finite_empty
  obtain ⟨u, hu, hd⟩ := h
  have he := (X.detour_end hd).2
  apply ((hf (u • b) he (n+n)).image (fun g => g * u)).subset
  rintro g ⟨hg, h'⟩
  refine ⟨g * u⁻¹, ⟨?_, ?_⟩, inv_mul_cancel_right _ _⟩
  · rw [mul_smul, inv_smul_eq_iff.mpr hu.symm, hg]
  · rw [mul_smul, inv_smul_smul]
    exact X.detour_join (X.detour_rev hd) h'

private theorem finite_translate (hf : FineAt G X.D p) (a : I) (e : I × I)
    (n : ℕ) : {g : G | g • e.1 = p ∧ Detour X.D p a n (g • e.2)}.Finite := by
  by_cases h : ∃ u : G, u • e.1 = p
  · obtain ⟨u, hu⟩ := h
    apply ((shifted_finite hf a (u • e.2) n).image (fun g => g * u)).subset
    rintro g ⟨hg, hd⟩
    refine ⟨g * u⁻¹, ⟨?_, ?_⟩, inv_mul_cancel_right _ _⟩
    · rw [mul_smul, ← hu, inv_smul_smul, hg, hu]
    · rwa [mul_smul, inv_smul_smul]
  · apply Set.finite_empty.subset
    rintro g ⟨hg, -⟩
    exact (h ⟨g,hg⟩).elim

/-- At a fine vertex with finite edge orbits, bounded turns have finitely many destinations. -/
public theorem turn_finite (he : EdgeFinite G X.D) (hf : FineAt G X.D p)
    (n : ℕ) (a : I) : {b | X.Turn p n a b}.Finite := by
  obtain ⟨E, hE, he⟩ := he
  apply (hE.biUnion fun e _ => (Set.finite_Iic n).biUnion fun i _ =>
    (finite_translate hf a e i).image (fun g : G => g • e.2)).subset
  rintro b ⟨_, hb, i, hi, hd⟩
  obtain ⟨e, he', g, h1, h2⟩ := he p b hb
  exact Set.mem_iUnion₂.mpr ⟨e, he', Set.mem_iUnion₂.mpr
    ⟨i, hi, g, ⟨h1, by rwa [h2]⟩, h2⟩⟩

private theorem finite_ends (hfree : FreePairs G I) (hne : a ≠ p) {S : Set I} (hs : S.Finite) :
    {g : G | g • p = p ∧ g • a ∈ S}.Finite := by
  let T := {g : G | g • p = p ∧ g • a ∈ S}
  have hi : Set.InjOn (fun g : G => g • a) T := by
    rintro g ⟨hg, -⟩ k ⟨hk, -⟩ he
    apply inv_mul_eq_one.mp
    apply hfree _ a p hne
    · rw [mul_smul, inv_smul_eq_iff]; exact he.symm
    · rw [mul_smul, hk, inv_smul_eq_iff, hg]
  by_contra hn
  exact Set.infinite_of_injOn_mapsTo hi (fun _ h => h.2) hn hs

private theorem reach_finite {E : I → I → Prop} (h : ∀ a, {b | E a b}.Finite) (a : I) (n : ℕ) :
    {b | Steps E a n b}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton a).subset
    intro b hb
    cases hb
    exact rfl
  | succ n ih =>
    apply (ih.biUnion fun b _ => h b).subset
    intro b hb
    cases hb with
    | step h1 h2 => exact Set.mem_iUnion₂.mpr ⟨_, h1, h2⟩

/-- Bounded-length paths from a fixed point of a finitely branching relation have finite range. -/
public theorem reach_le_finite {E : I → I → Prop} (h : ∀ a, {b | E a b}.Finite) (a : I) (n : ℕ) :
    {b | ∃ i ≤ n, Steps E a i b}.Finite := by
  apply ((Set.finite_Iic n).biUnion (fun i _ => reach_finite h a i)).subset
  rintro b ⟨i, hi, hb⟩
  exact Set.mem_iUnion₂.mpr ⟨i, hi, hb⟩

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

/-! ## Directions across coned-off paths -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Cone

open Rotations.System Sum Net

variable {I J : Type} {X : Net I} (C : Cone X J) (p : I)

/- The directions at `p` consist of ordinary incident edges together with each new
vertex which is adjacent to `p`. -/
private def Link : I ⊕ J → I ⊕ J → Prop
  | inl a, inl b => X.Turn p X.angleBound a b
  | inl a, inr j => X.D p a = 1 ∧ p ∈ C.F j ∧ a ∈ C.F j
  | inr j, inl a => X.D p a = 1 ∧ p ∈ C.F j ∧ a ∈ C.F j
  | inr _, inr _ => False

/-- At `p`, incidence of adjacent old pairs with fibres is finite in both directions. -/
public structure SparseAt : Prop where
  /-- Only finitely many fibres contain both ends of a fixed edge at `p`. -/
  edge : ∀ a, X.D p a = 1 → {j | p ∈ C.F j ∧ a ∈ C.F j}.Finite
  /-- Each fibre through `p` contains only finitely many neighbours of `p`. -/
  star : ∀ j, p ∈ C.F j → {a | X.D p a = 1 ∧ a ∈ C.F j}.Finite

/- An ordinary vertex is represented by a first step towards it, except when the vertex
is `p`, in which case the new direction is used. -/
private def Role (j : J) (x : I) : I ⊕ J → Prop
  | inl a => X.Dir p x a
  | inr i => x = p ∧ i = j

variable {C p} {x y a b : I} {i j : J} {u v : I ⊕ J} {m n : ℕ}

private theorem Link.reverse (h : C.Link p u v) : C.Link p v u := by
  cases u <;> cases v <;> try exact h
  obtain ⟨ha, hb, k, hk, ht⟩ := h
  exact ⟨hb, ha, k, hk, X.detour_rev ht⟩

private theorem SparseAt.finite (h : C.SparseAt p)
    (hf : ∀ a, {b | X.Turn p X.angleBound a b}.Finite) (u : I ⊕ J) : {v | C.Link p u v}.Finite := by
  cases u with
  | inl a =>
    by_cases ha : X.D p a = 1
    · apply (((hf a).image (inl : I → I ⊕ J)).union ((h.edge a ha).image inr)).subset
      rintro (b | j) ht
      · exact Or.inl ⟨_, ht, rfl⟩
      · exact Or.inr ⟨_, ht.2, rfl⟩
    · apply Set.finite_empty.subset
      rintro (b | j) ht <;> exact (ha ht.1).elim
  | inr j =>
    by_cases hj : p ∈ C.F j
    · apply ((h.star j hj).image (inl : I → I ⊕ J)).subset
      rintro (a | i) ht
      · exact ⟨_, ⟨ht.1, ht.2.2⟩, rfl⟩
      · exact False.elim ht
    · apply Set.finite_empty.subset
      rintro (a | i) ht
      · exact (hj ht.2.1).elim
      · exact False.elim ht

/-- A direction from `p` towards `x` requires `x ≠ p`. -/
public theorem dir_ne (ha : X.Dir p x a) : x ≠ p := by
  rintro rfl
  have ht := ha.2
  unfold Net.Between at ht
  rw [X.self, ha.1] at ht
  omega

private theorem role_exists (j : J) (x : I) : ∃ v, @Role I J X p j x v := by
  by_cases h : x = p
  · exact ⟨inr j, h, rfl⟩
  obtain ⟨a, ha⟩ := X.direction h
  exact ⟨inl a, ha⟩

private def Close (C : Cone X J) (p : I) (n : ℕ) (u v : I ⊕ J) := ∃ i ≤ n, Steps (C.Link p) u i v

private theorem Close.trans {w : I ⊕ J} (h : C.Close p m u v) (h' : C.Close p n v w) :
    C.Close p (m+n) u w := by
  obtain ⟨i, hi, hi'⟩ := h
  obtain ⟨j, hj, hj'⟩ := h'
  exact ⟨i+j, Nat.add_le_add hi hj, hi'.trans hj'⟩

private theorem Close.rev (h : C.Close p m u v) : C.Close p m v u := by
  obtain ⟨i, hi, hi'⟩ := h
  exact ⟨i, hi, hi'.reverse (fun _ _ => Link.reverse)⟩

private theorem Close.mono (h : C.Close p m u v) (hm : m ≤ n) : C.Close p n u v := by
  obtain ⟨i, hi, hi'⟩ := h
  exact ⟨i, hi.trans hm, hi'⟩

private theorem Close.self (u : I ⊕ J) : C.Close p n u u := ⟨0, Nat.zero_le _, .start⟩

private theorem Close.link (h : C.Link p u v) : C.Close p 1 u v := ⟨1, le_rfl, .edge h⟩

private theorem role_same (h : Role (X := X) p j x u) (k : Role (X := X) p j x v) :
    C.Close p 1 u v := by
  cases u with
  | inl a =>
    cases v with
    | inl b => exact Close.link (same_turn (dir_ne h) h k)
    | inr i => exact False.elim (dir_ne h k.1)
  | inr a =>
    cases v with
    | inl b => exact False.elim (dir_ne k h.1)
    | inr i => rw [h.2, k.2]; exact Close.self _

private theorem role_step (hx : x ∈ C.F j) (hy : y ∈ C.F j) (hd : X.D x y ≤ 1)
    (h : Role (X := X) p j x u) (k : Role (X := X) p j y v) : C.Close p 1 u v := by
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      have h1 := X.pos (dir_ne h)
      have h2 := X.pos (dir_ne k).symm
      exact Close.link (small_turn (dir_ne h) (dir_ne k) h k (by omega))
    | inr i =>
      obtain ⟨rfl, rfl⟩ := k
      have hh := h.2
      unfold Net.Between at hh
      rw [h.1, X.symm y x] at hh
      have ha := (X.zero _ _).mp (show X.D a x = 0 by omega)
      exact Close.link ⟨h.1, hy, ha.symm ▸ hx⟩
  | inr a =>
    cases v with
    | inr i => rw [h.2, k.2]; exact Close.self _
    | inl b =>
      obtain ⟨rfl, rfl⟩ := h
      have hh := k.2
      unfold Net.Between at hh
      rw [k.1] at hh
      have hb := (X.zero _ _).mp (show X.D b y = 0 by omega)
      exact Close.link ⟨k.1, hx, hb.symm ▸ hy⟩

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Cone

/-! ## Bounded turns of projected segments -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Cone

open Net Sum

variable {I J : Type} {X : Net I} {C : Cone X J} {p x y : I} {j : J}
  {u v : I ⊕ J} {n c : ℕ} {w : ℕ → I}

/-- A walk inside one fibre with bounds on excess and on time spent between nearby points. -/
public structure Join (C : Cone X J) (j : J) (x y : I) (w : ℕ → I) (n c : ℕ) : Prop where
  /-- The walk starts at `x`. -/
  first : w 0 = x
  /-- The walk reaches `y` at time `n`. -/
  last : w n = y
  /-- The whole walk lies in the specified fibre. -/
  inside : ∀ i ≤ n, w i ∈ C.F j
  /-- Each step has length at most one. -/
  step : ∀ i < n, X.D (w i) (w (i+1)) ≤ 1
  /-- The sum of distances to the endpoints exceeds their distance by at most `c`. -/
  excess : ∀ i ≤ n, X.D x (w i) + X.D (w i) y ≤ X.D x y + c
  /-- Points within `2c + 2` are separated by at most `c² + 3c + 3` steps. -/
  travel : ∀ i k, i ≤ k → k ≤ n → X.D (w i) (w k) ≤ 2 * c + 2 → k - i ≤ c * c + 3 * c + 3

/-- Any two points of the same fibre admit a join with the indicated uniform bound. -/
@[expose] public def Joined (C : Cone X J) (c : ℕ) := ∀ j, ∀ x ∈ C.F j, ∀ y ∈ C.F j,
  ∃ w n, C.Join j x y w n c

private theorem Join.follow (h : C.Join j x y w n c) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n)
    (hu : Role (X := X) p j (w i) u) (hv : Role (X := X) p j (w k) v) :
    C.Close p (k - i + 1) u v := by
  induction k, hik using Nat.le_induction generalizing v with
  | base => rw [Nat.sub_self]; exact role_same hu hv
  | succ k hik ih =>
    obtain ⟨b, hb⟩ := role_exists (X := X) (p := p) j (w k)
    have h1 := ih (by omega) hb
    have h2 := role_step (h.inside k (by omega)) (h.inside (k+1) hk) (h.step k hk) hb hv
    exact (h1.trans h2).mono (by omega)

private def Sees (X : Net I) (p a b : I) := a = b ∨ X.D a b < X.D a p + X.D p b

private theorem sees_close {z : I} (h : Sees X p x z) (hu : Role (X := X) p j x u)
    (hv : Role (X := X) p j z v) : C.Close p 1 u v := by
  rcases h with rfl | h
  · exact role_same hu hv
  have h1 : x ≠ p := by rintro rfl; simp [X.self] at h
  have h2 : z ≠ p := by rintro rfl; simp [X.self] at h
  cases u with
  | inr _ => exact (h1 hu.1).elim
  | inl a =>
    cases v with
    | inr _ => exact (h2 hv.1).elim
    | inl b => exact Close.link (small_turn h1 h2 hu hv h)

private theorem Join.unseen (h : C.Join j x y w n c) {i : ℕ} (hi : i ≤ n)
    (h1 : ¬Sees X p x (w i)) (h2 : ¬Sees X p y (w i)) : X.D (w i) p ≤ c := by
  unfold Sees at h1 h2
  push Not at h1 h2
  have ht := h.excess i hi
  have hu := X.tri x p y
  rw [X.symm y (w i), X.symm y p, X.symm p (w i)] at h2
  rw [X.symm p (w i)] at h1
  omega

private def span (c : ℕ) := c * c + 3 * c + 6

private theorem Join.shorten (h : C.Join j x y w n c) (hu : Role (X := X) p j x u)
    (hv : Role (X := X) p j y v) : C.Close p (span c) u v := by
  classical
  let R := {i : ℕ | Sees X p y (w i)}
  have rn : n ∈ R := Or.inl h.last.symm
  obtain ⟨k, hk, hmin⟩ := (wellFounded_lt (α := ℕ)).has_min R ⟨n, rn⟩
  have hkn := le_of_not_gt (hmin n rn)
  let S := {i : ℕ | i ≤ k ∧ Sees X p x (w i)}
  have h0 : 0 ∈ S := ⟨Nat.zero_le _, Or.inl h.first.symm⟩
  have hf : S.Finite := (Set.finite_Iic k).subset (fun _ ht => ht.1)
  obtain ⟨i, hi, hmax⟩ := hf.exists_maximal ⟨0, h0⟩
  have hik : i ≤ k := hi.1
  have hnear : k - i ≤ c * c + 3 * c + 3 := by
    by_cases hshort : k ≤ i + 1
    · omega
    have middle (m : ℕ) (hm : i < m) (hm' : m < k) : X.D (w m) p ≤ c := by
      apply h.unseen (by omega)
      · exact fun he => hm.not_ge (hmax ⟨hm'.le, he⟩ hm.le)
      · exact fun he => hmin m he hm'
    have h1 := middle (i+1) (by omega) (by omega)
    have h2 := middle (k-1) (by omega) (by omega)
    have hi' := h.step i (by omega)
    have hk' := h.step (k-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hk'
    apply h.travel i k hik hkn
    have h3 := X.tri (w i) (w (i+1)) p
    have h4 := X.tri p (w (k-1)) (w k)
    have h5 := X.tri (w i) p (w k)
    rw [X.symm p (w (k-1))] at h4
    omega
  obtain ⟨a, ha⟩ := role_exists (X := X) (p := p) j (w i)
  obtain ⟨b, hb⟩ := role_exists (X := X) (p := p) j (w k)
  exact (((sees_close hi.2 hu ha).trans (h.follow hik hkn ha hb)).trans
    (sees_close hk hv hb).rev).mono (by unfold span; omega)

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Cone

/-! ## Fineness of a cone extension at the original vertices -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Rotations.System Sum Net

variable {I J G : Type} [Group G] {X : Net I}

private theorem Net.fine_of_adjacent [MulAction G I] (hm : X.Isometric G) (hp : FreePairs G I)
    (p : I) (h : ∀ a, X.D p a = 1 → ∀ n, {b | X.D p b = 1 ∧ Detour X.D p a n b}.Finite) :
    FineAt G X.D p := by
  intro x hx n
  obtain ⟨a, ha⟩ := X.direction hx
  obtain ⟨z, hz, _, hd⟩ := X.from_direction ha hx (X.pos hx.symm) le_rfl
  have he : z = x := (X.zero _ _).mp (by simpa using ‹X.D z x = X.D p x - X.D p x›)
  subst z
  apply (finite_ends hp ha.ne (h a ha.1 (X.D p x - 1 + n + (X.D p x - 1)))).subset
  rintro g ⟨hg, hn⟩
  have ht := Net.move_detour hm g (X.detour_rev hd)
  rw [hg] at ht
  have he' := (hm g p a).trans ha.1
  rw [hg] at he'
  exact ⟨hg, he', X.detour_join (X.detour_join hd hn) ht⟩

namespace Cone

variable {C : Cone X J} {p : I} {j : J} {x y u v : I ⊕ J} {n c : ℕ}

private def Aim (C : Cone X J) (p : I) : I ⊕ J → I ⊕ J → Prop
  | inl x, inl a => X.Dir p x a
  | inl _, inr _ => False
  | inr j, inr k => p ∈ C.F j ∧ k = j
  | inr j, inl a => p ∉ C.F j ∧ X.Dir p (C.root (inr j)) a

private theorem aim (C : Cone X J) (p : I) (x : I ⊕ J) (hx : x ≠ inl p) : ∃ a, C.Aim p x a := by
  cases x with
  | inl x =>
    obtain ⟨a, ha⟩ := X.direction (fun e => hx (congrArg inl e))
    exact ⟨inl a, ha⟩
  | inr j =>
    by_cases h : p ∈ C.F j
    · exact ⟨inr j, h, rfl⟩
    have hn : C.root (inr j) ≠ p := fun he => h (he ▸ (show C.root (inr j) ∈ C.F j from
      (C.ne j).choose_spec))
    obtain ⟨a, ha⟩ := X.direction hn
    exact ⟨inl a, h, ha⟩

private theorem aim_unique (h : C.Y.D (inl p) x = 1) (ha : C.Aim p x u) : u = x := by
  have he := C.edge h
  cases x with
  | inl x =>
    cases u with
    | inr _ => exact False.elim ha
    | inl a =>
      have hh := ha.2
      change X.D p x ≤ 1 at he
      unfold Net.Between at hh
      rw [ha.1] at hh
      exact congrArg inl ((X.zero _ _).mp (by omega))
  | inr j =>
    cases u with
    | inr k => exact congrArg inr ha.2
    | inl a => exact False.elim (ha.1 he)

private theorem side_new (hc : C.Joined c) {a : I} (ha : a ∈ C.F j) (hu : C.Aim p (inr j) u)
    (hv : C.Aim p (inl a) v) : C.Close p (span c) u v := by
  cases v with
  | inr _ => exact False.elim hv
  | inl b =>
    have h1 : Role (X := X) p j a (inl b) := hv
    cases u with
    | inl d =>
      obtain ⟨w,n,hw⟩ := hc j (C.root (inr j)) (C.ne j).choose_spec a ha
      exact hw.shorten (show Role (X := X) p j (C.root (inr j)) (inl d) from hu.2) h1
    | inr k =>
      obtain ⟨w,n,hw⟩ := hc j p hu.1 a ha
      exact hw.shorten (show Role (X := X) p j p (inr k) from ⟨rfl, hu.2⟩) h1

private theorem side (hc : C.Joined c) (he : C.E x y) (hu : C.Aim p x u) (hv : C.Aim p y v) :
    C.Close p (span c) u v := by
  cases x with
  | inl x =>
    cases y with
    | inr j => exact (side_new hc he hv hu).rev
    | inl y =>
      cases u with
      | inr _ => exact False.elim hu
      | inl a =>
        cases v with
        | inr _ => exact False.elim hv
        | inl b =>
          have h1 := X.pos (dir_ne hu)
          have h2 := X.pos (dir_ne hv).symm
          change X.D x y ≤ 1 at he
          apply Close.mono (m := 1) _ (by unfold span; omega)
          exact Close.link (small_turn (dir_ne hu) (dir_ne hv) hu hv (by omega))
  | inr j =>
    cases y with
    | inr _ => exact False.elim he
    | inl _ => exact side_new hc he hu hv

private theorem side_walk (hc : C.Joined c) (hd : Detour C.Y.D (inl p) x n y) (hu : C.Aim p x u) :
    ∃ v, C.Aim p y v ∧ C.Close p (n * span c) u v := by
  induction hd with
  | start _ => exact ⟨u, hu, Close.self _⟩
  | step _ hn he ih =>
    obtain ⟨v, hv, h⟩ := ih
    obtain ⟨w, hw⟩ := C.aim p _ hn
    rw [Nat.succ_mul]
    exact ⟨w, hw, h.trans (side hc (C.edge he) hv hw)⟩

private theorem finite_adjacent (hc : C.Joined c) (hs : C.SparseAt p)
    (hf : ∀ a, {b | X.Turn p X.angleBound a b}.Finite) (x : I ⊕ J) (hx : C.Y.D (inl p) x = 1)
    (n : ℕ) : {y | C.Y.D (inl p) y = 1 ∧ Detour C.Y.D (inl p) x n y}.Finite := by
  have hn : x ≠ inl p := by rintro rfl; rw [C.Y.self] at hx; contradiction
  obtain ⟨a, ha⟩ := C.aim p x hn
  apply (Net.reach_le_finite (hs.finite hf) a (n * span c)).subset
  rintro y ⟨hy, hd⟩
  obtain ⟨v, hv, h⟩ := side_walk hc hd ha
  rw [aim_unique hy hv] at h
  exact h

/-- Sparse joined cones preserve fineness for free-pair isometries with finite old edge orbits. -/
public theorem old_fine [MulAction G I] [MulAction G (I ⊕ J)] (hc : C.Joined c) (hs : C.SparseAt p)
    (he : EdgeFinite G X.D) (hf : FineAt G X.D p)
    {k : ℕ} (hk : C.Convex k) (hi : (C.net hk).Isometric G) (hp : FreePairs G (I ⊕ J)) :
    FineAt G (C.net hk).D (inl p) :=
  Net.fine_of_adjacent hi hp _ (finite_adjacent hc hs (Net.turn_finite he hf _))

end Cone
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Coning off the translates of an invariant subset -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Sum Rotations.System

variable {G H I J : Type} [Group G] [Group H] [MulAction G I] [MulAction G J]
  {X : Net I} {C : Cone X J} {k : ℕ}

/-- The group action preserves incidence between vertices and fibres. -/
@[expose]
public def Cone.Equivariant (G : Type) [Group G] [MulAction G I] [MulAction G J] (C : Cone X J) :=
  ∀ (g : G) (i : J) (a : I), a ∈ C.F i → g • a ∈ C.F (g • i)

/-- An equivariant cone extension with quasiconvex fibres preserves isometric actions. -/
public theorem Cone.action (h : C.Equivariant G) (hm : X.Isometric G) (hc : C.Convex k) :
    (C.net hc).Isometric G := by
  apply C.links.move
  intro g x y he
  change C.E (g • x) (g • y)
  cases x with
  | inl a =>
    cases y with
    | inl b => exact (hm _ _ _).le.trans he
    | inr j => exact h g j a he
  | inr j =>
    cases y with
    | inl a => exact h g j a he
    | inr i => exact False.elim he

/-- Free-pair actions with trivial mixed point stabilizers give a free-pair action on the sum. -/
public theorem sum_free (hi : FreePairs G I) (hj : FreePairs G J)
    (h : ∀ g : G, ∀ x : I, ∀ y : J, g • x = x → g • y = y → g = 1) :
    FreePairs G (I ⊕ J) := by
  intro g x y hn hx hy
  cases x with
  | inl a =>
    cases y with
    | inl b => exact hi g a b (fun e => hn (congrArg inl e)) (inl.inj hx) (inl.inj hy)
    | inr b => exact h g a b (inl.inj hx) (inr.inj hy)
  | inr a =>
    cases y with
    | inl b => exact h g b a (inl.inj hy) (inr.inj hx)
    | inr b => exact hj g a b (fun e => hn (congrArg inr e)) (inr.inj hx) (inr.inj hy)

/-- A finite set of incident pairs meets every orbit of incidences. -/
@[expose]
public def Cone.Incidence (G : Type) [Group G] [MulAction G I] [MulAction G J]
    (C : Cone X J) : Prop :=
  ∃ E : Set (J × I), E.Finite ∧ ∀ j, ∀ a ∈ C.F j, ∃ e ∈ E, ∃ g : G, g • e.1 = j ∧ g • e.2 = a

/-- Finite edge orbits and finite incidence orbits give finite edge orbits after coning. -/
public theorem Cone.new_edges (h : C.Incidence G) (he : EdgeFinite G X.D) : EdgeFinite G C.Y.D := by
  obtain ⟨E, hf, ho⟩ := he
  obtain ⟨S, hs, hi⟩ := h
  let left (e : I × I) : (I ⊕ J) × (I ⊕ J) := (inl e.1, inl e.2)
  let up (e : J × I) : (I ⊕ J) × (I ⊕ J) := (inl e.2, inr e.1)
  let down (e : J × I) : (I ⊕ J) × (I ⊕ J) := (inr e.1, inl e.2)
  refine ⟨_, (hf.image left).union ((hs.image up).union (hs.image down)), ?_⟩
  intro x y hd
  have ht := C.edge hd
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have hn : a ≠ b := by rintro rfl; rw [C.Y.self] at hd; contradiction
      obtain ⟨e, he, g, rfl, rfl⟩ := ho a b (le_antisymm ht (X.pos hn))
      exact ⟨_, Or.inl (Set.mem_image_of_mem _ he), g, rfl, rfl⟩
    | inr j =>
      obtain ⟨e, he, g, rfl, rfl⟩ := hi j a ht
      exact ⟨_, Or.inr (Or.inl (Set.mem_image_of_mem _ he)), g, rfl, rfl⟩
  | inr j =>
    cases y with
    | inl a =>
      obtain ⟨e, he, g, rfl, rfl⟩ := hi j a ht
      exact ⟨_, Or.inr (Or.inr (Set.mem_image_of_mem _ he)), g, rfl, rfl⟩
    | inr i => exact False.elim ht

variable {f : H →* G} {t a : G}

/-- The integer geodesic metric and a four-point bound from a picture. -/
@[expose] public noncomputable def Picture.net (d : Picture f t) : Net d.I :=
  ⟨d.D, d.zero, d.symm, d.tri, d.walk, d.hyp.choose, d.hyp.choose_spec⟩

/-- A transitive family of cone vertices with cyclic stabilizers and controlled fibres. -/
public structure OrbitData (d : Picture f t) (a : G) where
  /-- The index set of new vertices. -/
  J : Type
  /-- The group action on the new vertices. -/
  action : MulAction G J
  /-- A distinguished new vertex. -/
  c : J
  /-- Every new vertex is a translate of `c`. -/
  visit : ∀ j : J, ∃ g : G, g • c = j
  /-- The stabilizer of `c` is generated by `a`. -/
  axis : MulAction.stabilizer G c = Subgroup.zpowers a
  /-- Distinct new vertices have trivial common stabilizer. -/
  free : FreePairs G J
  /-- A new vertex and an old vertex have trivial common stabilizer. -/
  separate : ∀ g : G, ∀ x : d.I, ∀ y : J, g • x = x → g • y = y → g = 1
  /-- The family of subsets adjacent to the new vertices. -/
  C : Cone d.net J
  /-- The action transports each fibre to the translated fibre. -/
  equiv : C.Equivariant G
  /-- The incidences of new and old vertices have finitely many orbits. -/
  incidence : C.Incidence G
  /-- The family has sparse incidence at the base vertex. -/
  sparse : C.SparseAt d.p
  /-- One join bound works in all fibres. -/
  joined : ∃ n, C.Joined n
  /-- A uniform quasiconvexity bound for the fibres. -/
  k : ℕ
  /-- Each fibre is `k`-quasiconvex. -/
  convex : C.Convex k

attribute [instance] OrbitData.action

namespace OrbitData

variable {d : Picture f t} (o : OrbitData d a)

/-- The cone action associated to orbit data preserves distance. -/
public theorem isometric : (o.C.net o.convex).Isometric G := o.C.action o.equiv d.move o.convex

/-- The cone action associated to orbit data has trivial pointwise pair stabilizers. -/
public theorem pair : FreePairs G (d.I ⊕ o.J) := sum_free d.free o.free o.separate

/-- The original base vertex remains fine in the cone action given by orbit data. -/
public theorem base_fine : FineAt G (o.C.net o.convex).D (inl d.p) := by
  obtain ⟨n, hn⟩ := o.joined
  exact Cone.old_fine hn o.sparse d.edges d.fine o.convex o.isometric o.pair

/-- The action with a distinguished cyclic cusp given by orbit data. -/
@[expose] public noncomputable def cusp : Cusp f t a where
  I := d.I ⊕ o.J
  action := inferInstance
  X := o.C.net o.convex
  p := inl d.p
  c := inr o.c
  iso := o.isometric
  edges := o.C.new_edges o.incidence d.edges
  fine := o.base_fine
  free := o.pair
  torsion := by
    intro u hu
    obtain ⟨x, hx⟩ := d.torsion u hu
    exact ⟨inl x, congrArg inl hx⟩
  inj := d.inj
  base := by
    rw [← d.base]
    ext g
    simp only [MulAction.mem_stabilizer_iff, Sum.smul_inl, Sum.inl.injEq]
  mark := o.C.old_edge d.mark
  different := by rintro ⟨g,hg⟩; cases hg
  axis := by
    rw [← o.axis]
    ext g
    simp only [MulAction.mem_stabilizer_iff, Sum.smul_inr, Sum.inr.injEq]
  small := by
    intro y hy hn
    cases y with
    | inl x =>
      have hx : ¬∃ g : G, g • d.p = x := by rintro ⟨g,h⟩; exact hy ⟨g,congrArg inl h⟩
      intro u hu he
      obtain ⟨h, hh⟩ := d.small x hx u (inl.inj hu) he
      exact ⟨h, fun v hv => hh v (inl.inj hv)⟩
    | inr j =>
      obtain ⟨g,hg⟩ := o.visit j
      exact False.elim (hn ⟨g, congrArg inr hg⟩)

end OrbitData
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Nearest points and overlap in a family of quasiconvex sets -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Cone

open Net

variable {I J : Type} {X : Net I} (C : Cone X J) {i j : J} {x y a b z : I} {k m : ℕ}

/- Nearest-point projections need not be unique. -/
private def Gate (j : J) (x a : I) := a ∈ C.F j ∧ ∀ b ∈ C.F j, X.D x a ≤ X.D x b

private theorem nearest (j : J) (x : I) : ∃ a, C.Gate j x a := by
  obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := (wellFounded_lt (α := ℕ)).has_min
    (X.D x '' C.F j) ((C.ne j).image _)
  exact ⟨a, ha, fun b hb => le_of_not_gt (hm _ ⟨b, hb, rfl⟩)⟩

private noncomputable def gate (j : J) (x : I) := (C.nearest j x).choose

private theorem gate_spec (j : J) (x : I) : C.Gate j x (C.gate j x) := (C.nearest j x).choose_spec

variable {C}

private theorem Gate.eq (h : C.Gate j x a) (hx : x ∈ C.F j) : a = x :=
  ((X.zero _ _).mp (Nat.eq_zero_of_le_zero ((h.2 x hx).trans_eq (X.self _)))).symm

private theorem Gate.stays (h : C.Gate j x a) (hz : X.Between x z a) : C.Gate j z a := by
  refine ⟨h.1, fun b hb => ?_⟩
  have := (h.2 b hb).trans (X.tri x z b)
  unfold Net.Between at hz
  omega

private theorem Gate.near (h : C.Gate j x a) (hz : X.Between x z a) (hc : C.Convex k)
    (hb : b ∈ C.F j) {v : I} (hv : X.Between a v b) {r : ℕ} (hr : X.D v z ≤ r) :
    X.D a v ≤ k + 2 * r := by
  obtain ⟨u, hu, hd⟩ := hc j a h.1 b hb v hv
  have h1 := (h.stays hz).2 _ hu
  have h2 := X.tri z v u
  have h3 := X.tri a z v
  rw [X.symm z v] at h2 h3
  rw [X.symm a z] at h3
  omega

private theorem Gate.additive (h : C.Gate j x a) (hc : C.Convex k) (hb : b ∈ C.F j) :
    X.D x a + X.D a b ≤ X.D x b + 2 * k + 3 * X.δ + 2 := by
  let n := k + X.δ + 1
  have h1 := h.2 b hb
  by_cases hn : n ≤ X.D a b
  case neg => unfold n at hn; omega
  obtain ⟨z, hz, hbz⟩ := X.part a b hn
  have hb' : X.Between a z b := by unfold Net.Between; omega
  obtain ⟨u, hu, hzu⟩ := hc j a h.1 b hb z hb'
  have h2 := (h.2 u hu).trans (X.tri x z u)
  have h3 := X.quad a b x z
  rw [X.symm a x, X.symm b z, X.symm b x] at h3
  unfold n at *
  omega

private theorem Gate.lipschitz (h : C.Gate i x a) (h' : C.Gate i y b) (hc : C.Convex k) :
    X.D a b ≤ 2 * X.D x y + 2 * k + 3 * X.δ + 2 := by
  have h1 := h.additive hc h'.1
  have h2 := X.tri x y b
  have h3 := (h'.2 a h.1).trans (X.tri y x a)
  rw [X.symm y x] at h3
  omega

/- Every point well inside the segment between nearest points is close to the other segment. -/
private theorem Gate.middle (h : C.Gate i x a) (h' : C.Gate i y b) (hc : C.Convex k)
    (hz : X.Between a z b) (ha : k + 8 * X.δ < X.D a z) (hb : k + 8 * X.δ < X.D b z) :
    ∃ v, X.Between x v y ∧ X.D z v ≤ 4 * X.δ := by
  rcases X.slim hz x with ⟨w, hw, hd⟩ | ⟨w, hw, hd⟩
  · have ht := h.near (X.reverse hw) hc h'.1 hz hd
    omega
  rcases X.slim hw y with ⟨v, hv, he⟩ | ⟨v, hv, he⟩
  · exact ⟨v, hv, (X.tri _ w _).trans (by omega)⟩
  · have h4 : X.D z v ≤ 4 * X.δ := (X.tri _ w _).trans (by omega)
    have ht := h'.near hv hc h.1 (X.reverse hz) h4
    omega

/-- The `r`-neighbourhood of fibre `i` meets each other such neighbourhood in diameter ≤ `m`. -/
@[expose] public def Overlap (C : Cone X J) (i : J) (r m : ℕ) := ∀ j, j ≠ i → ∀ x y : I,
  (∃ a ∈ C.F i, X.D x a ≤ r) → (∃ b ∈ C.F j, X.D x b ≤ r) →
  (∃ a ∈ C.F i, X.D y a ≤ r) → (∃ b ∈ C.F j, X.D y b ≤ r) → X.D x y ≤ m

private theorem Gate.cross (h : C.Gate i x a) (h' : C.Gate i y b) (hc : C.Convex k)
    (ho : C.Overlap i (k + 4 * X.δ) m) (hj : j ≠ i) (hx : x ∈ C.F j) (hy : y ∈ C.F j) :
    X.D a b ≤ m + 2 * (k + 8 * X.δ + 1) := by
  by_contra! hn
  let t := k + 8 * X.δ + 1
  have mid (u : I) (h1 : X.Between a u b) (h2 : t ≤ X.D a u) (h3 : t ≤ X.D u b) :
      (∃ v ∈ C.F i, X.D u v ≤ k + 4 * X.δ) ∧ (∃ v ∈ C.F j, X.D u v ≤ k + 4 * X.δ) := by
    obtain ⟨v, hv, hd⟩ := hc i a h.1 b h'.1 u h1
    obtain ⟨w, hw, hu⟩ := h.middle h' hc h1 h2 (by rw [X.symm]; exact h3)
    obtain ⟨v', hv', hd'⟩ := hc j x hx y hy w hw
    exact ⟨⟨v, hv, by omega⟩, ⟨v', hv', (X.tri u w v').trans (by omega)⟩⟩
  change m + 2 * t < X.D a b at hn
  obtain ⟨u, hu, hu'⟩ := X.part a b (n := t) (by omega)
  obtain ⟨v, hv, hv'⟩ := X.part a b (n := X.D a b - t) (by omega)
  obtain ⟨u1, u2⟩ := mid u (by unfold Net.Between; omega) hu.ge (by omega)
  obtain ⟨v1, v2⟩ := mid v (by unfold Net.Between; omega) (by omega) (by omega)
  have he := ho _ hj u v u1 u2 v1 v2
  have ht := X.tri a u v
  omega

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Cone

/-! ## Lifting a bypass to the old metric by nearest-point projection -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Rotations.System Sum

namespace Cone

variable {I J : Type} {X : Net I} {C : Cone X J} {i : J} {k m n : ℕ} {x y : I ⊕ J}

/-- The projection bound `m + 2k + 16δ + 4` for a single edge. -/
@[expose] public def jump (X : Net I) (k m : ℕ) := m + 2 * k + 16 * X.δ + 4

private theorem edge_gate (hc : C.Convex k) (ho : C.Overlap i (k + 4 * X.δ) m)
    (hx : x ≠ inr i) (hy : y ≠ inr i) (he : C.E x y) :
    X.D (C.gate i (C.root x)) (C.gate i (C.root y)) ≤ jump X k m := by
  unfold jump
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      change X.D x y ≤ 1 at he
      exact ((C.gate_spec i x).lipschitz (C.gate_spec i y) hc).trans (by omega)
    | inr j =>
      have hn : j ≠ i := fun e => hy (congrArg inr e)
      exact ((C.gate_spec i x).cross (C.gate_spec i (C.root (inr j))) hc ho hn he
        (C.ne j).choose_spec).trans (by omega)
  | inr j =>
    cases y with
    | inl y =>
      have hn : j ≠ i := fun e => hx (congrArg inr e)
      exact ((C.gate_spec i (C.root (inr j))).cross (C.gate_spec i y) hc ho hn
        (C.ne j).choose_spec he).trans (by omega)
    | inr _ => exact False.elim he

private theorem detour_gate (hc : C.Convex k) (ho : C.Overlap i (k + 4 * X.δ) m)
    (h : Detour C.Y.D (inr i) x n y) : y ≠ inr i ∧
    X.D (C.gate i (C.root x)) (C.gate i (C.root y)) ≤ n * jump X k m := by
  induction h with
  | start hx => exact ⟨hx, by rw [X.self, zero_mul]⟩
  | @step n u v _ hn he ih =>
    rw [Nat.succ_mul]
    exact ⟨hn, (X.tri _ (C.gate i (C.root u)) _).trans
      (Nat.add_le_add ih.2 (edge_gate hc ho ih.1 hn (C.edge he)))⟩

/-- With quasiconvex fibres and bounded overlap, an `n`-step bypass spans at most `n * jump`. -/
public theorem span_detour (hc : C.Convex k) (ho : C.Overlap i (k + 4 * X.δ) m)
    {a b : I} (ha : a ∈ C.F i) (hb : b ∈ C.F i)
    (h : Detour C.Y.D (inr i) (inl a) n (inl b)) : X.D a b ≤ n * jump X k m := by
  have ht := (detour_gate hc ho h).2
  change X.D (C.gate i a) (C.gate i b) ≤ _ at ht
  rwa [(C.gate_spec _ _).eq ha, (C.gate_spec _ _).eq hb] at ht

/-- The displacement threshold for a cone extension of specified convexity and overlap. -/
@[expose] public def need (X : Net I) (k m : ℕ) :=
  let B := bound X k
  let δ := 2 * (6 * Road.width B + 2 * B) + 1
  (3000 * ((20 * δ + 8) + (20 * δ + 8))) * jump X k m

end Cone

namespace OrbitData

variable {G H : Type} [Group G] [Group H] {f : H →* G} {t a : G} {d : Picture f t}
  (o : OrbitData d a)

private def Overlap (m : ℕ) := o.C.Overlap o.c (o.k + 4 * d.net.δ) m

private def Proper : Prop := ∀ x ∈ o.C.F o.c, ∀ n, {y | y ∈ o.C.F o.c ∧ d.D x y ≤ n}.Finite

variable {o} {m : ℕ}

private theorem fine_of_proper (ho : o.Overlap m) (hp : o.Proper) :
    FineAt G o.cusp.X.D o.cusp.c := by
  apply Net.fine_of_adjacent o.isometric o.pair (inr o.c)
  intro x hx n
  have h1 := o.C.edge hx
  cases x with
  | inr _ => exact False.elim h1
  | inl x =>
    apply ((hp x h1 (n * Cone.jump d.net o.k m)).image (inl : d.I → d.I ⊕ o.J)).subset
    rintro (y | j) ⟨hy, he⟩
    · have h2 := o.C.edge hy
      exact ⟨y, ⟨h2, Cone.span_detour o.convex ho h1 h2 he⟩, rfl⟩
    · exact False.elim (o.C.edge hy)

end OrbitData
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Translates of an invariant subset as a cone family -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Rotations.System

variable {I G : Type} [Group G] [MulAction G I] {X : Net I} {a : G}

/-- A nonempty periodic set with finite balls and a finite transversal in a free-pair action. -/
public structure Strip (X : Net I) (a : G) where
  /-- The set of vertices of the strip. -/
  S : Set I
  /-- The strip contains a vertex. -/
  ne : S.Nonempty
  /-- The group action preserves the integer metric. -/
  iso : X.Isometric G
  /-- The original action has trivial pointwise stabilizers of pairs of distinct vertices. -/
  free : FreePairs G I
  /-- Each power of the generator preserves the strip. -/
  stable : ∀ g ∈ Subgroup.zpowers a, ∀ x ∈ S, g • x ∈ S
  /-- Every ball in the strip is finite. -/
  proper : ∀ x ∈ S, ∀ n, {y | y ∈ S ∧ X.D x y ≤ n}.Finite
  /-- Finitely many vertices meet all cyclic orbits in the strip. -/
  cover : ∃ E : Set I, E.Finite ∧ E ⊆ S ∧ ∀ x ∈ S, ∃ b ∈ E, ∃ g ∈ Subgroup.zpowers a, g • b = x

namespace Strip

/-- The coset space of the cyclic subgroup generated by `a`. -/
public abbrev Index (a : G) := G ⧸ Subgroup.zpowers a
/-- The identity coset of the subgroup generated by `a`. -/
public abbrev origin (a : G) : Index a := (1 : G)

private theorem translate (g : G) : g • origin a = (g : Index a) := by
  change (QuotientGroup.mk (g * 1) : Index a) = _
  rw [mul_one]

/-- Every coset is a translate of the identity coset. -/
public theorem visit (j : Index a) : ∃ g : G, g • origin a = j := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective j
  exact ⟨g, translate g⟩

variable (T : Strip X a)

/-- The family of translates of a periodic strip indexed by cosets. -/
@[expose] public def cones : Cone X (Index a) where
  F j := {x | ∃ g : G, g • origin a = j ∧ ∃ y ∈ T.S, g • y = x}
  ne j := by
    obtain ⟨g, he⟩ := visit j
    obtain ⟨x, hx⟩ := T.ne
    exact ⟨_, g, he, x, hx, rfl⟩

/-- Incidence with the translates of a strip is equivariant. -/
public theorem equiv : T.cones.Equivariant G := by
  rintro g j _ ⟨u, hu, y, hy, rfl⟩
  exact ⟨g * u, by rw [mul_smul, hu], y, hy, mul_smul _ _ _⟩

/-- The fibre at the identity coset is the original strip. -/
public theorem at_origin : T.cones.F (origin a) = T.S := by
  ext x
  constructor
  · rintro ⟨g, hg, y, hy, rfl⟩
    have he : g ∈ MulAction.stabilizer G (origin a) := hg
    rw [MulAction.stabilizer_quotient] at he
    exact T.stable _ he _ hy
  · exact fun h => ⟨1, one_smul _ _, x, h, one_smul _ _⟩

private theorem at_translate (g : G) (x : I) : x ∈ T.cones.F (g • origin a) ↔ g⁻¹ • x ∈ T.S := by
  constructor
  · intro h
    have he := T.equiv g⁻¹ _ _ h
    rwa [inv_smul_smul, T.at_origin] at he
  · intro h
    exact ⟨g, rfl, _, h, smul_inv_smul _ _⟩

/-- The incidences of a strip with its translates have finitely many orbits. -/
public theorem incidence : T.cones.Incidence G := by
  obtain ⟨E, he, -, hc⟩ := T.cover
  refine ⟨_, he.image (fun x => (origin a, x)), ?_⟩
  rintro j _ ⟨g, hg, y, hy, rfl⟩
  obtain ⟨b, hb, h, hh, rfl⟩ := hc y hy
  have hs : h ∈ MulAction.stabilizer G (origin a) := by rwa [MulAction.stabilizer_quotient]
  exact ⟨(origin a, b), ⟨b,hb,rfl⟩, g*h, by rw [mul_smul, MulAction.mem_stabilizer_iff.mp hs, hg],
    mul_smul _ _ _⟩

private theorem cover_translate (j : Index a) (x : I) (hx : x ∈ T.cones.F j) {E : Set I}
    (hc : ∀ x ∈ T.S, ∃ b ∈ E, ∃ u ∈ Subgroup.zpowers a, u • b = x) :
    ∃ b ∈ E, ∃ g : G, g • origin a = j ∧ g • b = x := by
  obtain ⟨g, hg, y, hy, rfl⟩ := hx
  obtain ⟨b, hb, u, hu, rfl⟩ := hc y hy
  have hs : u ∈ MulAction.stabilizer G (origin a) := by rwa [MulAction.stabilizer_quotient]
  exact ⟨b, hb, g * u, by rw [mul_smul, MulAction.mem_stabilizer_iff.mp hs, hg], mul_smul _ _ _⟩

include T in
private theorem finite_pair (p q x y : I) (hn : p ≠ q) :
    {g : G | g • x = p ∧ g • y = q}.Finite := by
  apply Set.Subsingleton.finite
  rintro g ⟨h1,h2⟩ k ⟨h3,h4⟩
  apply mul_inv_eq_one.mp
  apply T.free _ p q hn
  · rw [mul_smul, ← h3, inv_smul_smul, h1, h3]
  · rw [mul_smul, ← h4, inv_smul_smul, h2, h4]

/-- The translates of a strip have sparse incidence at every old vertex. -/
public theorem sparse (p : I) : T.cones.SparseAt p := by
  constructor
  · intro q hp
    have hn : p ≠ q := fun h => by rw [h, X.self] at hp; contradiction
    obtain ⟨E, he, hE, hc⟩ := T.cover
    apply (he.biUnion fun x hx => (T.proper x (hE hx) 1).biUnion fun y _ =>
      (T.finite_pair p q x y hn).image (fun g : G => g • origin a)).subset
    rintro j ⟨h1,h2⟩
    obtain ⟨x, hx, g, hg, hpx⟩ := T.cover_translate j p h1 hc
    rw [← hg, T.at_translate] at h2
    have hd : X.D x (g⁻¹ • q) ≤ 1 := by rw [← T.iso g, hpx, smul_inv_smul, hp]
    exact Set.mem_iUnion₂.mpr ⟨x,hx,Set.mem_iUnion₂.mpr
      ⟨_, ⟨h2,hd⟩, g, ⟨hpx,smul_inv_smul _ _⟩,hg⟩⟩
  · intro j hp
    obtain ⟨g,rfl⟩ := visit j
    rw [T.at_translate] at hp
    apply ((T.proper _ hp 1).image (fun x => g • x)).subset
    rintro x ⟨hx,hh⟩
    rw [T.at_translate] at hh
    exact ⟨_, ⟨hh, by rw [T.iso, hx]⟩, smul_inv_smul _ _⟩

end Strip
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Periodic strips with bounded overlap -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Strip

open Rotations.System

variable {I G H : Type} [Group G] [Group H] [MulAction G I] {X : Net I} {a : G}
  (T : Strip X a)

/-- Every nonidentity element of `⟨a⟩` has unbounded forward orbits on the strip. -/
@[expose] public def Runs : Prop := ∀ g ∈ Subgroup.zpowers a, g ≠ 1 → ∀ x ∈ T.S,
  ∀ n : ℕ, ∃ i : ℕ, n < X.D x (g ^ i • x)

/-- Strip points within `r` of any one translate by an element outside `⟨a⟩` span at most `m`. -/
@[expose] public def Bounded (r m : ℕ) : Prop := ∀ g : G, g ∉ Subgroup.zpowers a →
  ∀ x ∈ T.S, ∀ y ∈ T.S, ∀ u ∈ T.S, ∀ v ∈ T.S,
    X.D x (g • u) ≤ r → X.D y (g • v) ≤ r → X.D x y ≤ m

/-- Segments joining points of the strip stay within `k` of it. -/
@[expose] public def Convex (k : ℕ) := ∀ x ∈ T.S, ∀ y ∈ T.S, ∀ z, X.Between x z y →
  ∃ b ∈ T.S, X.D z b ≤ k

/-- Any two points of the strip admit a join with the stated bound. -/
@[expose]
public def Joined (n : ℕ) := ∀ x ∈ T.S, ∀ y ∈ T.S, ∃ w k, T.cones.Join (origin a) x y w k n

variable {T} {r m k n : ℕ}

private theorem Runs.no_fixed (h : T.Runs) {g : G} (hg : g ∈ Subgroup.zpowers a) {y : I}
    (hy : g • y = y) : g = 1 := by
  by_contra hn
  obtain ⟨x, hx⟩ := T.ne
  obtain ⟨i, hi⟩ := h g hg hn x hx (X.D x y + X.D y x)
  have he : g ^ i • y = y := by
    clear hi
    induction i with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_smul, hy, ih]
  have ht := T.iso (g ^ i) y x
  rw [he] at ht
  exact hi.not_ge ((X.tri x y _).trans_eq (by rw [ht]))

private theorem Runs.trivial_common (h : T.Runs) (hb : ∀ r, ∃ m, T.Bounded r m)
    {g u : G} (hu : u ∉ Subgroup.zpowers a) (hg : g ∈ Subgroup.zpowers a)
    (hc : u⁻¹ * g * u ∈ Subgroup.zpowers a) : g = 1 := by
  by_contra hn
  obtain ⟨x, hx⟩ := T.ne
  obtain ⟨m, hm⟩ := hb (X.D x (u • x))
  obtain ⟨i, hi⟩ := h _ hg hn _ hx m
  have h1 := T.stable _ (Subgroup.pow_mem _ hg i) _ hx
  have h2 := T.stable _ (Subgroup.pow_mem _ hc i) _ hx
  apply hi.not_ge
  apply hm u hu x hx _ h1 x hx _ h2 le_rfl
  rw [show (u⁻¹ * g * u) ^ i = u⁻¹ * g ^ i * u by
        simpa using (show (u⁻¹ * g * (u⁻¹)⁻¹) ^ i = u⁻¹ * g ^ i * (u⁻¹)⁻¹ from conj_pow),
    mul_smul (u⁻¹ * g ^ i), mul_smul u⁻¹, smul_inv_smul, T.iso]

/-- Unbounded cyclic orbits and bounded overlaps imply free pairs on the coset space. -/
public theorem Runs.free (h : T.Runs) (hb : ∀ r, ∃ m, T.Bounded r m) : FreePairs G (Index a) := by
  intro g i j hn h1 h2
  obtain ⟨u, rfl⟩ := visit i
  obtain ⟨v, rfl⟩ := visit j
  have hne : u⁻¹ * v ∉ Subgroup.zpowers a := by
    intro hu
    have he : (u⁻¹ * v) • origin a = origin a := by
      apply MulAction.mem_stabilizer_iff.mp
      rwa [MulAction.stabilizer_quotient]
    rw [mul_smul, inv_smul_eq_iff] at he
    exact hn he.symm
  have hg (w : G) (hw : g • w • origin a = w • origin a) :
      w⁻¹ * g * w ∈ Subgroup.zpowers a := by
    have hstab : MulAction.stabilizer G (origin a) = Subgroup.zpowers a :=
      MulAction.stabilizer_quotient _
    rw [← hstab, MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hw, inv_smul_smul]
  have he := h.trivial_common hb hne (hg _ h1) (by
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using hg _ h2)
  simpa [mul_assoc] using congrArg (fun z => u * z * u⁻¹) he

/-- Under `Runs`, only the identity fixes both an old vertex and a coset. -/
public theorem Runs.separate (h : T.Runs) (g : G) (x : I) (j : Index a) (hx : g • x = x)
    (hj : g • j = j) : g = 1 := by
  obtain ⟨u, rfl⟩ := visit j
  have he : u⁻¹ * g * u ∈ MulAction.stabilizer G (origin a) := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hj, inv_smul_smul]
  rw [MulAction.stabilizer_quotient] at he
  have hm := h.no_fixed he (y := u⁻¹ • x) (by rw [mul_smul, smul_inv_smul, mul_smul, hx])
  simpa [mul_assoc] using congrArg (fun z => u * z * u⁻¹) hm

/-- A strip bound `m` at radius `2r` gives a cone overlap bound `m + 2r` at radius `r`. -/
public theorem Bounded.overlap (h : T.Bounded (2 * r) m) :
    T.cones.Overlap (origin a) r (m + 2*r) := by
  intro j hj x y hx hy hx' hy'
  obtain ⟨g, rfl⟩ := visit j
  have hn : g ∉ Subgroup.zpowers a := by
    intro hg
    exact hj (MulAction.mem_stabilizer_iff.mp (by rwa [MulAction.stabilizer_quotient]))
  rw [T.at_origin] at hx hx'
  obtain ⟨b, hb, hxb⟩ := hx
  obtain ⟨c, hc, hyc⟩ := hx'
  obtain ⟨u, hu, hxu⟩ := hy
  obtain ⟨v, hv, hyv⟩ := hy'
  rw [T.at_translate] at hu hv
  have h1 := X.tri b x u
  have h2 := X.tri c y v
  rw [X.symm b x] at h1
  rw [X.symm c y] at h2
  have h3 := h g hn b hb c hc _ hu _ hv (by rw [smul_inv_smul]; omega)
    (by rw [smul_inv_smul]; omega)
  have h4 := X.tri x b y
  have h5 := X.tri b c y
  rw [X.symm c y] at h5
  omega

/-- All translates of a quasiconvex strip have the same quasiconvexity bound. -/
public theorem Convex.all (h : T.Convex k) : T.cones.Convex k := by
  intro j x hx y hy z hz
  obtain ⟨g, rfl⟩ := visit j
  rw [T.at_translate] at hx hy
  obtain ⟨b, hb, hd⟩ := h _ hx _ hy (g⁻¹ • z) (by
    unfold Net.Between
    rw [T.iso, T.iso, T.iso]
    exact hz)
  refine ⟨g • b, (T.at_translate g _).mpr (by rwa [inv_smul_smul]), ?_⟩
  simpa only [smul_inv_smul] using (T.iso g _ _).le.trans hd

/-- The join bound for a strip also holds on every translate. -/
public theorem Joined.all (h : T.Joined n) : T.cones.Joined n := by
  intro j x hx y hy
  obtain ⟨g, rfl⟩ := visit j
  rw [T.at_translate] at hx hy
  obtain ⟨w, k, hw⟩ := h _ hx _ hy
  refine ⟨fun i => g • w i, k, by rw [hw.first, smul_inv_smul], by rw [hw.last, smul_inv_smul],
    fun i hi => T.equiv _ _ _ (hw.inside i hi), ?_, ?_, ?_⟩
  · intro i hi
    rw [T.iso]
    exact hw.step _ hi
  · intro i hi
    simpa only [T.iso, smul_inv_smul] using (show X.D (g • g⁻¹ • x) (g • w i) +
        X.D (g • w i) (g • g⁻¹ • y) ≤ X.D x y + n by
      rw [T.iso, T.iso, ← T.iso g⁻¹ x y]
      exact hw.excess i hi)
  · intro i l hil hl hd
    rw [T.iso] at hd
    exact hw.travel i l hil hl hd

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Strip

/-! ## Sufficient overlap and length bounds entirely in the original action -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Rotations.System FreeExtension

variable {H G : Type} [Group G] [Group H] {f : H →* G} {t a : G} {d : Picture f t}

/-- A quasiconvex joined strip with unbounded cyclic orbits and bounded overlaps. -/
public structure Axis (d : Picture f t) (a : G) where
  /-- The periodic strip. -/
  T : Strip d.net a
  /-- Each nonidentity element of the period group acts with unbounded orbits. -/
  run : T.Runs
  /-- At any fixed radius the strip has bounded overlap with distinct translates. -/
  bound : ∀ r, ∃ m, T.Bounded r m
  /-- A uniform join bound holds for the strip. -/
  join : ∃ n, T.Joined n
  /-- A quasiconvexity bound for the strip. -/
  k : ℕ
  /-- Every segment joining points of the strip stays within `k` of the strip. -/
  convex : T.Convex k

namespace Axis

variable (b : Axis d a)

/-- The orbit data of the translates of an axis. -/
@[expose] public noncomputable def orbit : OrbitData d a where
  J := Strip.Index a
  action := inferInstance
  c := Strip.origin a
  visit := Strip.visit
  axis := MulAction.stabilizer_quotient _
  free := b.run.free b.bound
  separate := b.run.separate
  C := b.T.cones
  equiv := b.T.equiv
  incidence := b.T.incidence
  sparse := b.T.sparse d.p
  joined := by obtain ⟨n, hn⟩ := b.join; exact ⟨n, hn.all⟩
  k := b.k
  convex := b.convex.all

private noncomputable def radius := b.k + 4 * d.net.δ

private theorem overlap {m : ℕ} (h : b.T.Bounded (2 * b.radius) m) :
    b.orbit.Overlap (m + 2 * b.radius) := h.overlap

/-- Coning off the translates of an axis gives a fine cyclic vertex. -/
public theorem fine : FineAt G b.orbit.cusp.X.D b.orbit.cusp.c := by
  obtain ⟨m, hm⟩ := b.bound (2 * b.radius)
  apply OrbitData.fine_of_proper (b.overlap hm)
  change ∀ x ∈ b.T.cones.F (Strip.origin a), ∀ n,
    {y | y ∈ b.T.cones.F (Strip.origin a) ∧ d.D x y ≤ n}.Finite
  rw [b.T.at_origin]
  exact b.T.proper

end Axis

/-- Every infinite-order motion in a geometric stage is a power of a motion with an axis. -/
@[expose]
public def RootAxes (H : Type) [Group H] : Prop := ∀ (s : Marked H) (d : View s), ∀ x : s.G,
  ¬ IsOfFinOrder x → ∃ a : s.G, x ∈ Subgroup.zpowers a ∧ Nonempty (Axis d a)

/-- The root-axis condition implies the fine cyclic cusp condition. -/
public theorem RootAxes.axial (h : RootAxes H) : Axial H := by
  intro s d x hx
  obtain ⟨a, ha, ⟨b⟩⟩ := h s d x hx
  exact ⟨a, b.orbit.cusp, ha, b.fine⟩

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations
