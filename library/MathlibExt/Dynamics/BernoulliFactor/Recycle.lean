/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.BernoulliFactor.Matching

/-!
# Recycling bits along bridges

Read one parity for each request. At each step save one of the two results and use the other
as vertex labels for the next step. For any finite collection of requested outputs, only finitely
many marked coordinates have to be changed to produce any prescribed change of those outputs.
-/

namespace MathlibExt.Dynamics.BernoulliFactor

open MathlibExt.Dynamics.BernoulliShiftFactorNonamenableAMR11Problem0034Wanted
open MeasureTheory Finset

/-- Select one of countably many measurable functions with a measurable partition. -/
public lemma measurable_select {Ω I α : Type} [MeasurableSpace Ω] [MeasurableSpace α] [Countable I]
    {i : Ω → I} (hi : ∀ a, MeasurableSet {x | i x = a}) {f : I → Ω → α}
    (hf : ∀ a, Measurable (f a)) : Measurable fun x => f (i x) x := by
  intro B hB
  rw [show (fun x => f (i x) x) ⁻¹' B = ⋃ a, {x | i x = a} ∩ (f a ⁻¹' B) by ext; simp]
  exact MeasurableSet.iUnion fun a => (hi a).inter (hf _ hB)

variable {G : Type} [Group G] {l k : ℕ}
  {R : Reserve G (Block l k)} {w : (Fin l → Fin 2) → G}
  (A : Allocation R.event (supply R w))

/-- The parity operation for a single branch of the allocation. -/
@[expose] public def parity (x z : Config G) (a : Bool) (g : G) : Fin 2 :=
  let e := A.edge x g a
  z e.1 + z (e.1 * w e.2)

/-- Iterate the first branch `n` times and take the second branch. -/
@[expose] public def saved (x : Config G) : ℕ → Config G → Config G
  | 0, z => parity A x z true
  | n + 1, z => saved x n (parity A x z false)

public lemma saved_add (x z t : Config G) (n : ℕ) :
    saved A x n (z + t) = saved A x n z + saved A x n t := by
  have hp (a) : parity A x (z + t) a = parity A x z a + parity A x t a := by
    funext g; simp [parity, add_add_add_comm]
  induction n generalizing z t with
  | zero => exact hp _
  | succ n ih =>
    simp only [saved, hp]
    exact ih _ _ (fun _ => by funext; simp [parity, add_add_add_comm])

public lemma saved_fixed {x y : Config G} (h : A.edge x = A.edge y) (z : Config G) (n : ℕ) :
    saved A x n z = saved A y n z := by
  have hp (v a) : parity A x v a = parity A y v a := by funext; simp [parity, h]
  induction n generalizing z with
  | zero => exact hp _ _
  | succ n ih => rw [saved, saved, hp, ih]

public lemma saved_view (x z : Config G) (h : G) (n : ℕ) :
    saved A (view h x) n (view h z) = view h (saved A x n z) := by
  have hp (v a) : parity A (view h x) (view h v) a = view h (parity A x v a) := by
    funext g
    change parity A (view h x) (view h v) a g = parity A x v a (h * g)
    simp only [parity, A.moves]
    simp [view, ← mul_assoc]
  induction n generalizing z with
  | zero => exact hp _ _
  | succ n ih => rw [saved, hp, ih, saved]

public lemma measurable_saved [Countable G] (n : ℕ) {z : Config G → Config G} (hz : Measurable z) :
    Measurable (fun x => saved A x n (z x)) := by
  have hp (u : Config G → Config G) (hu : Measurable u) (a) :
      Measurable (fun x => parity A x (u x) a) := by
    apply Measurable.of_eval
    intro g
    exact measurable_select (A.measurable g a)
      (f := fun e x => u x e.1 + u x (e.1 * w e.2)) fun _ => hu.eval.add hu.eval
  induction n generalizing z with
  | zero => exact hp z hz _
  | succ n ih => exact ih (hp z hz _)

/-- The deterministic properties needed for lifting finite patterns. -/
@[expose] public def Sound (x : Config G) : Prop :=
  (∀ g, view g x ∈ R.event → ∀ a, bridge w (available R w x) (A.edge x g a)) ∧
  ∀ g, view g x ∈ R.event → ∀ h, view h x ∈ R.event → ∀ a b,
    A.edge x g a = A.edge x h b → g = h ∧ a = b

public lemma sound_ae : ∀ᵐ x ∂twoShiftMeasure G, Sound A x := by
  filter_upwards [A.valid] with x hx
  exact ⟨fun g hg a => (supply_view R w _ _ _).mp (hx.1 g hg a), hx.2⟩

private lemma lift_once {x : Config G} (hx : Sound A x) (F : Finset G)
    (hF : ∀ g ∈ F, view g x ∈ R.event) (q : G → Bool → Fin 2) :
    ∃ (U : Finset G) (v : Config G), (∀ g ∈ U, view g x ∈ R.event) ∧
      ∀ z : Config G, (∀ g ∈ U, z g = v g) → ∀ g ∈ F, ∀ a, parity A x z a g = q g a := by
  classical
  let I := ↥F × Bool
  let e (i : I) := A.edge x i.1 i.2
  let t (i : I) := (e i).1 * w (e i).2
  let r (i : I) := q i.1 i.2
  have he (i : I) : bridge w (available R w x) (e i) := hx.1 _ (hF _ i.1.property) _
  have hinj : Function.Injective e := by
    intro i j hh
    obtain ⟨h, h'⟩ := hx.2 _ (hF _ i.1.property) _ (hF _ j.1.property) i.2 j.2 hh
    exact Prod.ext (Subtype.ext h) h'
  choose cut hcut using fun i => bridge_cut w (he i)
  let v (g : G) := ∑ i : I, if r i = 0 then 0 else cut i g
  let U := (univ.image fun i : I => (e i).1) ∪ univ.image t
  have hv (i : I) : v (e i).1 + v (t i) = r i := by
    unfold v
    rw [← sum_add_distrib, sum_eq_single_of_mem i (mem_univ _)]
    · have h : cut i (e i).1 + cut i (t i) = 1 := by simpa [t] using hcut i (e i) (he i).1
      rcases (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) (r i) with h' | h' <;> simp [h', h]
    · intro j _ hne
      have h : cut j (e i).1 + cut j (t i) = 0 := by
        simpa [t, hinj.ne (Ne.symm hne)] using hcut j (e i) (he i).1
      by_cases hh : r j = 0 <;> simp [hh, h]
  refine ⟨U, v, ?_, fun z hz g hg a => ?_⟩
  · intro g hg
    rcases mem_union.mp hg with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact (he i).1.1
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact (he i).1.2.1
  · let i : I := (⟨g, hg⟩, a)
    change z (e i).1 + z (t i) = r i
    rw [hz _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))),
      hz _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))), hv]

private lemma lift_many {x : Config G} (hx : Sound A x) (F : Finset G)
    (hF : ∀ g ∈ F, view g x ∈ R.event) (n : ℕ) (q : G → ℕ → Fin 2) :
    ∃ (U : Finset G) (v : Config G), (∀ g ∈ U, view g x ∈ R.event) ∧
      ∀ z : Config G, (∀ g ∈ U, z g = v g) → ∀ g ∈ F, ∀ i < n, saved A x i z g = q g i := by
  classical
  induction n generalizing q with
  | zero => exact ⟨∅, 0, by simp⟩
  | succ n ih =>
    obtain ⟨T, u, ht, hu⟩ := ih (fun g i => q g (i + 1))
    have hU (g) (hg : g ∈ F ∪ T) : view g x ∈ R.event :=
      (mem_union.mp hg).elim (hF g) (ht g)
    obtain ⟨U, v, h, hv⟩ := lift_once A hx _ hU (fun g b => if b then q g 0 else u g)
    refine ⟨U, v, h, fun z hz g hg i hi => ?_⟩
    cases i with
    | zero => exact hv z hz g (mem_union_left _ hg) true
    | succ i =>
      exact hu (parity A x z false) (fun a ha => hv z hz a (mem_union_right _ ha) false)
        g hg i (Nat.lt_of_succ_lt_succ hi)

open Classical in
/-- Change the last reserved bit on a finite set of sites. -/
@[expose] public noncomputable def changeBits (M : Finset G) : Config G :=
  fun g => if g ∈ M then 1 else 0

public lemma lift_pattern {x : Config G} (hx : Sound A x) (F : Finset G)
    (hF : ∀ g ∈ F, view g x ∈ R.event) (n : ℕ) (q : G → ℕ → Fin 2) :
    ∃ M : Finset G, (∀ g ∈ M, view g x ∈ R.event) ∧
      ∀ g ∈ F, ∀ i < n, saved A x i (changeBits M) g = q g i := by
  classical
  obtain ⟨U, v, hU, hv⟩ := lift_many A hx F hF n q
  refine ⟨U.filter (fun g => v g = 1), fun g h => hU _ (mem_filter.mp h).1,
    hv _ (fun g hg => ?_)⟩
  rcases (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) (v g) with h | h <;> simp [changeBits, hg, h]

end MathlibExt.Dynamics.BernoulliFactor
