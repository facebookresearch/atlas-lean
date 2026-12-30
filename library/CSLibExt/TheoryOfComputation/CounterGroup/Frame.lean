/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.CounterGroup.Exchange
public import CSLibExt.TheoryOfComputation.CounterGroup.Approx

/-!
# The two-slot frame

In each register there are two possible directions for a translation. Each state uses one
of the directions. The shear relates the two directions.
-/

@[expose] public section

namespace CounterGroup

open Subgroup MulAut Function

variable {G H I J : Type} [Group G] [Group H]

structure Frame (I J G : Type) where
  t : I → Bool → Bool → Bool → G
  s : I → G
  b : I → Bool → G
  q : J → (I → Bool) → G

namespace Frame

variable (A : Frame I J G)

def map (φ : G →* H) : Frame I J H where
  t i a d e := φ (A.t i a d e)
  s i := φ (A.s i)
  b i a := φ (A.b i a)
  q j v := φ (A.q j v)

def tor := Set.range (fun z : I × Bool × Bool × Bool => A.t z.1 z.2.1 z.2.2.1 z.2.2.2)
def tr := Set.range (fun z : I × Bool => A.b z.1 z.2)
def st := Set.range (fun z : J × (I → Bool) => A.q z.1 z.2)

def T := closure A.tor
def S := spanOrbit A.T (Set.range A.s)
def B := spanOrbit A.T A.tr
def Q := spanOrbit A.T A.st
def N := spanOrbit A.B (sweep A.T A.st)

theorem t_mem (i : I) (a d e : Bool) : A.t i a d e ∈ A.T :=
  subset_closure ⟨(i,a,d,e),rfl⟩

theorem b_mem (i : I) (a : Bool) : A.b i a ∈ A.B :=
  subset_closure (sweep_base _ ⟨(i,a),rfl⟩)

theorem q_mem (j : J) (v : I → Bool) : A.q j v ∈ A.N :=
  subset_closure (sweep_base _ (sweep_base _ ⟨(j,v),rfl⟩))

def Align (s x : G) := ∀ t ∈ A.T, ∃ u ∈ A.T, Commute u s ∧ conj t x = conj u x

def LocalAlign (s x : G) := ∀ t ∈ A.tor, ∃ u ∈ A.T, Commute u s ∧ conj t x = conj u x

theorem align {s x : G} (ht : Abelian A.T) (h : A.LocalAlign s x) : A.Align s x := by
  intro t hmem
  change t ∈ closure A.tor at hmem
  induction hmem using closure_induction with
  | mem _ ha => exact h _ ha
  | one => exact ⟨1,one_mem _,Commute.one_left _,rfl⟩
  | mul a b ha hb ih jh =>
    obtain ⟨u,hu,hs,he⟩ := ih
    obtain ⟨v,hv,hs',he'⟩ := jh
    refine ⟨v*u,mul_mem hv hu,hs'.mul_left hs,?_⟩
    rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, he', conj_move (ht a ha v hv), he]
  | inv a ha ih =>
    obtain ⟨u,hu,hs,he⟩ := ih
    refine ⟨u⁻¹,inv_mem hu,hs.inv_left,?_⟩
    apply (conj a).injective
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply,
      conj_move (ht a ha _ (inv_mem hu)), he, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, MulAut.one_apply]

variable [DecidableEq I]

structure Laws : Prop where
  torus : Abelian A.T
  shifts : Abelian A.B
  shears : Abelian A.S
  states : Abelian A.Q
  squareB : ∀ i a, (A.b i a)⁻¹ = A.b i a
  squareS : ∀ i, (A.s i)⁻¹ = A.s i
  alignB : ∀ i k a, A.Align (A.s i) (A.b k a)
  alignQ : ∀ i j v, A.Align (A.s i) (A.q j v)
  trans : ∀ i k a, conj (A.s i) (A.b k a) =
    if i = k ∧ a = true then A.b i false * A.b i true else A.b k a
  changeQ : ∀ i j v, conj (A.s i) (A.q j v) =
    if v i = false then A.q j v * A.q j (update v i true) else A.q j v
  separate : ∀ i a j v, a ≠ v i → ∀ g ∈ A.T, ∀ h ∈ A.T,
    Commute (conj g (A.b i a)) (conj h (A.q j v))

variable {A}

private theorem closure_norm {U : Set G} {s : G} (hi : s⁻¹ = s)
    (h : ∀ x ∈ U, conj s x ∈ closure U) : s ∈ normalizer (closure U : Set G) := by
  have e (x : G) (hx : x ∈ closure U) : conj s x ∈ closure U := by
    induction hx using closure_induction with
    | mem x hx => exact h _ hx
    | one => simp
    | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
    | inv _ _ a => rw [map_inv]; exact inv_mem a
  intro x
  refine ⟨e x, fun hx => ?_⟩
  have hh := e _ hx
  change conj s (conj s x) ∈ closure U at hh
  have hss : s * s = 1 := by simpa only [hi] using inv_mul_cancel s
  rw [← MulAut.mul_apply, ← map_mul, hss, map_one, MulAut.one_apply] at hh
  exact hh

private theorem norm_orbits {U : Set G} {V W : Subgroup G} (h : V ≤ normalizer W)
    (b : ∀ u ∈ U, u ∈ normalizer W) : spanOrbit V U ≤ normalizer W := by
  unfold spanOrbit
  rw [closure_le]
  rintro _ ⟨t,ht,u,hu,rfl⟩
  exact mul_mem (mul_mem (h ht) (b _ hu)) (inv_mem (h ht))

namespace Laws

variable (h : A.Laws)
include h

theorem sb : A.S ≤ normalizer A.B := by
  apply norm_orbits (sweep_norm _ _)
  rintro _ ⟨i,rfl⟩
  apply closure_norm (h.squareS i)
  rintro _ ⟨t,ht,_,⟨⟨k,a⟩,rfl⟩,rfl⟩
  obtain ⟨u,hu,hs,he⟩ := h.alignB i k a t ht
  change conj _ (conj t (A.b k a)) ∈ _
  rw [he, conj_move hs.symm, h.trans]
  apply (sweep_norm A.T A.tr hu _).mp
  split
  · exact mul_mem (A.b_mem _ _) (A.b_mem _ _)
  · exact A.b_mem _ _

theorem sq : A.S ≤ normalizer A.Q := by
  apply norm_orbits (sweep_norm _ _)
  rintro _ ⟨i,rfl⟩
  apply closure_norm (h.squareS i)
  rintro _ ⟨t,ht,_,⟨⟨j,v⟩,rfl⟩,rfl⟩
  obtain ⟨u,hu,hs,he⟩ := h.alignQ i j v t ht
  change conj _ (conj t (A.q j v)) ∈ _
  rw [he, conj_move hs.symm, h.changeQ]
  apply (sweep_norm A.T A.st hu _).mp
  have e (w : I → Bool) : A.q j w ∈ A.Q := subset_closure (sweep_base _ ⟨(j,w),rfl⟩)
  split
  · exact mul_mem (e _) (e _)
  · exact e _

theorem exchange : Exchange (sweep A.T A.st) (sweep A.T A.tr) := by
  rintro _ ⟨f,hf,_,⟨⟨l,r⟩,rfl⟩,rfl⟩ _ ⟨k,hk,_,⟨⟨j,v⟩,rfl⟩,rfl⟩ _ ⟨g,hg,_,⟨⟨i,a⟩,rfl⟩,rfl⟩
  by_cases er : a = r i
  · by_cases ev : a = v i
    · subst a
      obtain ⟨u,hu,hs,he⟩ := h.alignB i i (r i) g hg
      obtain ⟨w,hw,hs',he'⟩ := h.alignQ i j v k hk
      have e := (h.separate i true j (update v i false) (by simp) u hu w hw).map (conj (A.s i))
      rw [conj_move hs.symm, conj_move hs'.symm, h.trans, h.changeQ] at e
      simp only [update_self, update_idem, and_self, ↓reduceIte, map_mul] at e
      right; right
      let a := !(r i)
      refine ⟨_, ⟨w,hw,_,⟨(j,update v i a),rfl⟩,rfl⟩, _, ⟨u,hu,_,⟨(i,a),rfl⟩,rfl⟩,
        h.separate i a l r (by simp [a]) u hu f hf,
        h.separate i a j v (by simp [a, ev]) u hu k hk,
        h.separate i (r i) j (update v i a) (by simp [a]) g hg w hw, ?_⟩
      change Commute (conj g (A.b i (r i)) * conj u (A.b i a))
        (conj k (A.q j v) * conj w (A.q j (update v i a)))
      rw [he, he']
      have bm (d) : conj u (A.b i d) ∈ A.B :=
        subset_closure ⟨u,hu,_,⟨(i,d),rfl⟩,rfl⟩
      have qm (d) : conj w (A.q j d) ∈ A.Q :=
        subset_closure ⟨w,hw,_,⟨(j,d),rfl⟩,rfl⟩
      cases ha : r i with
      | false =>
        rw [← ev.symm.trans ha, update_eq_self] at e
        simpa only [a, ha, Bool.not_false, ← ev] using e
      | true =>
        have cb := h.shifts _ (bm true) _ (bm false)
        have cq := h.states _ (qm v) _ (qm (update v i false))
        simp only [a, ha, Bool.not_true, cb.eq, cq.eq]
        have e' : update v i true = v := by rw [← ev.symm.trans ha, update_eq_self]
        rw [e'] at e
        exact e
    · exact Or.inr (Or.inl (h.separate _ _ _ _ ev g hg k hk))
  · exact Or.inl (h.separate _ _ _ _ er g hg f hf)

theorem normal (gen : ⊤ ≤ A.N ⊔ A.B ⊔ A.S ⊔ A.T) :
    Abelian A.N ∧ A.N.Normal ∧ Subgroup.derivedSeries G 4 = ⊥ := by
  have hn : Abelian A.N := by
    apply exchange_abelian h.shifts (fun x hx y hy =>
      h.states x (subset_closure hx) y (subset_closure hy)) _ h.exchange
    rintro _ ⟨g,hg,_,⟨⟨i,a⟩,rfl⟩,rfl⟩
    change (conj g (A.b i a))⁻¹ = _
    rw [← map_inv, h.squareB]
  exact ⟨hn, layers hn h.shifts h.shears h.torus (sweep_norm _ _) (orbit_norm h.sb h.sq)
    (orbit_norm (sweep_norm _ _) (sweep_norm _ _)) h.sb (sweep_norm _ _) (sweep_norm _ _) gen⟩

end Laws

end Frame

end CounterGroup
