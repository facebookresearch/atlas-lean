/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.CounterGroup.Frame

/-!
# Transfer of the frame relations to finite presentations

For a frame with finitely many indices the compatible pairs and alignments suffice to
obtain the frame laws in finite approximations of its image.
-/

@[expose] public noncomputable section

namespace CounterGroup.Frame

open Subgroup Filter MulAut

variable {G H I J : Type} [Group G] [Group H] {n : ℕ}

def sign (b : Bool) (x : G) := if b then x⁻¹ else x

def Pair (A : Frame I J G) (x y : G) : Prop :=
  (∀ g ∈ A.T, Commute x (conj g y)) ∧
  ∀ i a d, ∃ b, Compatible (sign b (A.t i a d false)) (sign b (A.t i a d true)) x y

theorem map_tor (A : Frame I J G) (φ : G →* H) : (A.map φ).tor = φ '' A.tor := by
  exact (Set.range_comp φ (fun z : I × Bool × Bool × Bool => A.t z.1 z.2.1 z.2.2.1 z.2.2.2))

theorem map_T (A : Frame I J G) (φ : G →* H) : (A.map φ).T = A.T.map φ := by
  rw [T, map_tor, ← MonoidHom.map_closure]; rfl

theorem mem_lines (l : List (G × G)) (x : G) :
    x ∈ lines l ↔ ∃ a ∈ l, a.1 = x ∨ a.2 = x := by
  induction l with
  | nil => simp [lines]
  | cons a l ih => simp only [lines, Set.mem_insert_iff, ih, List.mem_cons]; aesop

variable [Finite I] (A : Frame I J (F n)) (ρ : F n →* H)

private theorem signed_list (f : I → Bool → Bool → Bool) :
    ∃ l : List (F n × F n), closure (lines l) = A.T ∧ ∀ z ∈ l,
      ∃ i a d, z = (sign (f i a d) (A.t i a d false), sign (f i a d) (A.t i a d true)) := by
  classical
  let _ := Fintype.ofFinite I
  let p (z : I × Bool × Bool) := (sign (f z.1 z.2.1 z.2.2) (A.t z.1 z.2.1 z.2.2 false),
    sign (f z.1 z.2.1 z.2.2) (A.t z.1 z.2.1 z.2.2 true))
  let l := Finset.univ.toList.map p
  have e (z) : z ∈ l ↔ ∃ i a d, z =
      (sign (f i a d) (A.t i a d false), sign (f i a d) (A.t i a d true)) := by
    simp [l, p, eq_comm]
  refine ⟨l, le_antisymm ?_ ?_, fun z hz => (e z).mp hz⟩
  · rw [closure_le]
    intro x hx
    obtain ⟨z,hz,h⟩ := (mem_lines l x).mp hx
    obtain ⟨i,a,d,rfl⟩ := (e z).mp hz
    have mem (b) : sign (f i a d) (A.t i a d b) ∈ A.T := by
      unfold sign; split
      · exact inv_mem (A.t_mem _ _ _ _)
      · exact A.t_mem _ _ _ _
    rcases h with rfl | rfl <;> exact mem _
  · unfold T
    rw [closure_le]
    rintro _ ⟨⟨i,a,d,b⟩,rfl⟩
    have h : sign (f i a d) (A.t i a d b) ∈ closure (lines l) := by
      apply subset_closure
      rw [mem_lines]
      refine ⟨p (i,a,d), (e _).mpr ⟨i,a,d,rfl⟩, ?_⟩
      cases b <;> simp [p]
    unfold sign at h; split at h
    · exact inv_mem_iff.mp h
    · exact h

private theorem force_pair {x y : F n} (ha : Abelian (A.map ρ).T)
    (hp : (A.map ρ).Pair (ρ x) (ρ y)) :
    ∀ᶠ r in atTop, ∀ g ∈ (A.map (project ρ r)).T, ∀ h ∈ (A.map (project ρ r)).T,
      Commute (conj g (project ρ r x)) (conj h (project ρ r y)) := by
  choose f hf using hp.2
  obtain ⟨l,hl,he⟩ := A.signed_list f
  have hm {K : Type} [Group K] (φ : F n →* K) : closure (lines (mapped φ l)) = (A.map φ).T := by
    rw [mapped_lines, ← MonoidHom.map_closure, hl, map_T]
  have hc : ∀ z ∈ l, Compatible (ρ z.1) (ρ z.2) (ρ x) (ρ y) := by
    intro z hz
    obtain ⟨i,a,d,rfl⟩ := he z hz
    simpa only [sign, map, apply_ite ρ, map_inv] using hf i a d
  have hg : Grid (mapped ρ l) (ρ x) (ρ y) := by unfold Grid; rw [hm]; exact hp.1
  filter_upwards [force_grid ρ l x y (by rw [hm]; exact ha) hc hg] with r h
  unfold Grid at h; rw [hm] at h
  intro g hg k hk
  simpa only [← MulAut.mul_apply, ← map_mul, mul_inv_cancel_left] using
    (h _ (mul_mem (inv_mem hg) hk)).map (conj g)

private theorem force_family {U : Type} [Finite U] (u : U → F n) (ha : Abelian (A.map ρ).T)
    (hp : ∀ i j, (A.map ρ).Pair (ρ (u i)) (ρ (u j))) :
    ∀ᶠ r in atTop, Abelian (spanOrbit (A.map (project ρ r)).T (Set.range (project ρ r ∘ u))) := by
  have e := eventually_all.mpr fun i => eventually_all.mpr fun j => A.force_pair ρ ha (hp i j)
  filter_upwards [e] with r h
  have := isMulCommutative_closure
    (k := sweep (A.map (project ρ r)).T (Set.range (project ρ r ∘ u))) (by
      rintro _ ⟨a, ha, _, ⟨i, rfl⟩, rfl⟩ _ ⟨b, hb, _, ⟨j, rfl⟩, rfl⟩ _
      exact h i j _ ha _ hb)
  exact fun _ hx _ hy => setLike_mul_comm (s := closure (sweep _ _)) hx hy

private theorem force_align {s x : F n} (h : (A.map ρ).Align (ρ s) (ρ x)) :
    ∀ᶠ r in atTop, (A.map (project ρ r)).LocalAlign (project ρ r s) (project ρ r x) := by
  have e : ∀ᶠ r in atTop, ∀ t ∈ A.tor, ∃ u ∈ (A.map (project ρ r)).T,
      Commute u (project ρ r s) ∧
      conj (project ρ r t) (project ρ r x) = conj u (project ρ r x) := by
    apply (eventually_all_finite (show A.tor.Finite from Set.finite_range _)).mpr
    intro t ht
    rw [Align, map_T] at h
    obtain ⟨_,⟨u,hu,rfl⟩,hs,he⟩ := h (ρ t) ⟨t,subset_closure ht,rfl⟩
    have hh := force ρ (x := conj t x) (y := conj u x) (by rw [map_conjugate, map_conjugate, he])
    filter_upwards [force_commute ρ hs, hh] with r hr hr'
    rw [map_T]
    rw [map_conjugate, map_conjugate] at hr'
    exact ⟨_,⟨u,hu,rfl⟩,hr,hr'⟩
  filter_upwards [e] with r hr
  unfold LocalAlign; rw [map_tor]
  rintro _ ⟨t,ht,rfl⟩; exact hr t ht

variable [DecidableEq I]

structure Certified (D : Frame I J G) : Prop where
  torus : Abelian D.T
  bb : ∀ i a k b, D.Pair (D.b i a) (D.b k b)
  ss : ∀ i k, D.Pair (D.s i) (D.s k)
  qq : ∀ i a k b, D.Pair (D.q i a) (D.q k b)
  squareB : ∀ i a, (D.b i a)⁻¹ = D.b i a
  squareS : ∀ i, (D.s i)⁻¹ = D.s i
  alignB : ∀ i k a, D.Align (D.s i) (D.b k a)
  alignQ : ∀ i j v, D.Align (D.s i) (D.q j v)
  trans : ∀ i k a, conj (D.s i) (D.b k a) =
    if i = k ∧ a = true then D.b i false * D.b i true else D.b k a
  changeQ : ∀ i j v, conj (D.s i) (D.q j v) =
    if v i = false then D.q j v * D.q j (Function.update v i true) else D.q j v
  separate : ∀ i a j v, a ≠ v i → D.Pair (D.b i a) (D.q j v)

theorem force_laws [Finite J] (h : (A.map ρ).Certified) :
    ∀ᶠ r in atTop, (A.map (project ρ r)).Laws := by
  have hT : ∀ᶠ r in atTop, Abelian (A.map (project ρ r)).T := by
    simp only [T, map_tor]
    have e := h.torus
    rw [T, map_tor] at e
    exact force_abelian ρ (Set.finite_range _) fun a ha b hb =>
      e _ (subset_closure ⟨a,ha,rfl⟩) _ (subset_closure ⟨b,hb,rfl⟩)
  have hB := A.force_family ρ (fun z : I × Bool => A.b z.1 z.2) h.torus
    (fun _ _ => h.bb _ _ _ _)
  have hS := A.force_family ρ A.s h.torus h.ss
  have hQ := A.force_family ρ (fun z : J × (I → Bool) => A.q z.1 z.2) h.torus
    (fun _ _ => h.qq _ _ _ _)
  have bs : ∀ᶠ r in atTop, ∀ i a, (project ρ r (A.b i a))⁻¹ = project ρ r (A.b i a) := by
    simp only [eventually_all]; intro i a
    simpa only [map_inv] using force ρ (x := (A.b i a)⁻¹) (y := A.b i a)
      (by rw [map_inv]; exact h.squareB _ _)
  have ss : ∀ᶠ r in atTop, ∀ i, (project ρ r (A.s i))⁻¹ = project ρ r (A.s i) := by
    simp only [eventually_all]; intro i
    simpa only [map_inv] using force ρ (x := (A.s i)⁻¹) (y := A.s i)
      (by rw [map_inv]; exact h.squareS _)
  have ba := eventually_all.mpr fun i => eventually_all.mpr fun k => eventually_all.mpr fun a =>
    A.force_align ρ (s := A.s i) (x := A.b k a) (h.alignB i k a)
  have qa := eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun v =>
    A.force_align ρ (s := A.s i) (x := A.q j v) (h.alignQ i j v)
  have bt : ∀ᶠ r in atTop, ∀ i k a,
      conj (project ρ r (A.s i)) (project ρ r (A.b k a)) = if i = k ∧ a = true then
        project ρ r (A.b i false) * project ρ r (A.b i true) else project ρ r (A.b k a) := by
    simp only [eventually_all]; intro i k a
    simpa only [map_conjugate, map_mul, apply_ite (project ρ _)] using force ρ
      (x := conj (A.s i) (A.b k a))
      (y := if i = k ∧ a = true then A.b i false * A.b i true else A.b k a)
      (by rw [map_conjugate, apply_ite ρ, map_mul]; exact h.trans _ _ _)
  have qt : ∀ᶠ r in atTop, ∀ i j v,
      conj (project ρ r (A.s i)) (project ρ r (A.q j v)) = if v i = false then
        project ρ r (A.q j v) * project ρ r (A.q j (Function.update v i true))
      else project ρ r (A.q j v) := by
    simp only [eventually_all]; intro i j v
    simpa only [map_conjugate, map_mul, apply_ite (project ρ _)] using force ρ
      (x := conj (A.s i) (A.q j v))
      (y := if v i = false then A.q j v * A.q j (Function.update v i true) else A.q j v)
      (by rw [map_conjugate, apply_ite ρ, map_mul]; exact h.changeQ _ _ _)
  have sp : ∀ᶠ r in atTop, ∀ i a j v, a ≠ v i → ∀ g ∈ (A.map (project ρ r)).T,
      ∀ k ∈ (A.map (project ρ r)).T, Commute (conj g (project ρ r (A.b i a)))
        (conj k (project ρ r (A.q j v))) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr fun j =>
      eventually_all.mpr fun v => eventually_all.mpr fun hne => ?_
    exact A.force_pair ρ h.torus (h.separate _ _ _ _ hne)
  filter_upwards [hT,hB,hS,hQ,bs,ss,ba,qa,bt,qt,sp] with r ht hb hs hq b s e f c d sep
  exact ⟨ht, hb, hs, hq, b, s, fun i k a => align _ ht (e i k a),
    fun i j v => align _ ht (f i j v), c, d, sep⟩

end CounterGroup.Frame
