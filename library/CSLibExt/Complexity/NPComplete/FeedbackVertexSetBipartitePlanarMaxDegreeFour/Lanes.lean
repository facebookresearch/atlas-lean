/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Fan
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Drawing
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Subdivision of the links, including parallel copies

Move each midpoint a small distance in its normal direction. At displacement zero, two
half-links with distinct starts can meet only at the midpoint of a common underlying link.
In that case projection along the link still forces an intersection to be at both displaced
midpoints, which have distinct signed displacements.
-/

open Set Sum Filter Topology

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Fan

variable {V E : Type} {w : Wiring V E} {p : Site V → ℂ}

/-- The ordered links of the fans before subdivision, ignoring multiplicity. -/
@[expose] public def Link (w : Wiring V E) (a b : Site V) : Prop := ∃ m, ends w m = (a, b)

private noncomputable def lane (x y : ℂ) (r : ℝ) :=
  x + ((1 / 2 : ℂ) + r * Complex.I) * (y - x)

private theorem lane_symm (x y : ℂ) (r : ℝ) : lane y x r = lane x y (-r) := by
  unfold lane
  rw [Complex.ofReal_neg]
  ring

private theorem opposite {x y : ℂ} {r s : ℝ} (hne : x ≠ y) (hrs : r ≠ s) :
    Disjoint (segment ℝ x (lane x y r)) (segment ℝ y (lane x y s)) := by
  rw [segment_eq_image', segment_eq_image']
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
  simp only [lane, Complex.real_smul] at he
  have eq : (a : ℂ) * (1 / 2 + r * Complex.I) =
      1 + b * ((1 / 2 : ℂ) + s * Complex.I - 1) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne.symm)
    linear_combination -he
  have hr := congrArg Complex.re eq
  have hi := congrArg Complex.im eq
  norm_num [Complex.mul_re, Complex.mul_im] at hr hi
  have ha' : a = 1 := by linarith [ha.2, hb.2]
  have hb' : b = 1 := by linarith [ha.2, hb.2]
  exact hrs (by simpa [ha', hb'] using hi)

private theorem half {x y z : ℂ} (hne : x ≠ y) (hz : z ∈ segment ℝ x (lane x y 0)) :
    z ∈ segment ℝ x y ∧ z ≠ y := by
  rw [segment_eq_image'] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  have he : x + a • (lane x y 0 - x) = x + (a / 2) • (y - x) := by
    simp only [lane, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_zero,
      Complex.ofReal_ofNat]
    ring
  dsimp only
  rw [he, segment_eq_image']
  refine ⟨⟨a / 2, ⟨by linarith [ha.1], by linarith [ha.2]⟩, rfl⟩, ?_⟩
  intro eq
  have hh : (a / 2) • (y - x) = (1 : ℝ) • (y - x) := by
    rw [one_smul]
    exact add_left_cancel (eq.trans (add_sub_cancel x y).symm)
  have := smul_left_injective ℝ (sub_ne_zero.mpr hne.symm) hh
  linarith [ha.2]

private theorem distinct (hp : Clear (Link w) p) {a b c d : Site V}
    (hab : Stroke (Link w) a b) (hcd : Stroke (Link w) c d)
    (ha : a ≠ b) (hc : c ≠ d) (hac : a ≠ c) (hd : ¬(a = d ∧ b = c)) :
    Disjoint (segment ℝ (p a) (lane (p a) (p b) 0))
      (segment ℝ (p c) (lane (p c) (p d) 0)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨h1, h2⟩ := half (hp.inj.ne ha) hx
  obtain ⟨h3, h4⟩ := half (hp.inj.ne hc) hy
  by_cases had : a = d
  · subst d
    rw [segment_symm] at h3
    exact h4 (hp.common hab hcd.symm (fun e => hd ⟨rfl, e⟩) h1 h3)
  by_cases hbc : b = c
  · subst c
    rw [segment_symm] at h1
    exact h2 (hp.common hab.symm hcd had h1 h3)
  by_cases hbd : b = d
  · subst d
    rw [segment_symm] at h1 h3
    exact h2 (hp.common hab.symm hcd.symm hac h1 h3)
  exact Set.disjoint_left.mp (hp hab hcd hac had hbc hbd) h1 h3

private def touches (w : Wiring V E) (s : Site V) (m : Middle V E) :=
  s = (ends w m).1 ∨ s = (ends w m).2

private theorem orient (hne : ∀ e, (w e).1.1 ≠ (w e).2.1) {a : Site V} {m : Middle V E}
    (h : touches w a m) :
    ∃ b, a ≠ b ∧ (ends w m = (a, b) ∨ ends w m = (b, a)) := by
  have hd : (ends w m).1 ≠ (ends w m).2 := by
    rcases m with ⟨v, k⟩ | ⟨e, b⟩
    · have hi : ∀ i, (internal i).1 ≠ (internal i).2 := by decide +kernel
      exact fun h' => hi k (congrArg Prod.snd h')
    · exact fun h' => hne e (Prod.mk.inj h').1
  rcases h with rfl | rfl
  · exact ⟨_, hd, .inl rfl⟩
  · exact ⟨_, hd.symm, .inr rfl⟩

private theorem extend (hne : ∀ e, (w e).1.1 ≠ (w e).2.1)
    (f : Vertex V E → ℂ) {a b c d : Vertex V E}
    (h : Stroke (graph w).Adj a b) (k : Stroke (graph w).Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ∃ s m, touches w s m ∧ inl s ≠ c ∧ inl s ≠ d ∧ inr m ≠ c ∧ inr m ≠ d ∧
      segment ℝ (f a) (f b) ⊆ segment ℝ (f (inl s)) (f (inr m)) := by
  have neither (x y : Vertex V E) (hxy : x ≠ y) (h₁ : ¬(graph w).Adj x y) :
      (x ≠ c ∧ x ≠ d) ∨ (y ≠ c ∧ y ≠ d) := by
    have hk : c = d ∨ (graph w).Adj c d :=
      k.imp_right fun e => e.elim id SimpleGraph.Adj.symm
    by_cases he : x = c
    · subst x
      refine .inr ⟨hxy.symm, ?_⟩
      rintro rfl
      exact hk.elim hxy h₁
    by_cases hf : x = d
    · subst x
      refine .inr ⟨?_, hxy.symm⟩
      rintro rfl
      exact hk.elim (Ne.symm hxy) (fun e => h₁ e.symm)
    exact .inl ⟨he, hf⟩
  rcases h with rfl | h | h
  · simp only [segment_same, singleton_subset_iff]
    rcases a with ⟨v, i⟩ | m
    · have hh : ∀ i, ∃ j k, j ≠ k ∧ (i = (internal j).1 ∨ i = (internal j).2) ∧
          (i = (internal k).1 ∨ i = (internal k).2) := by decide +kernel
      obtain ⟨j, k, hjk, hj, hk⟩ := hh i
      let m : Middle V E := inl (v, j)
      let n : Middle V E := inl (v, k)
      rcases neither (inr m) (inr n) (by simp [m, n, hjk]) (fun e => e) with h | h
      · exact ⟨_, m, hj.imp (congrArg (Prod.mk v)) (congrArg (Prod.mk v)), hac, had,
          h.1, h.2, left_mem_segment ℝ _ _⟩
      · exact ⟨_, n, hk.imp (congrArg (Prod.mk v)) (congrArg (Prod.mk v)), hac, had,
          h.1, h.2, left_mem_segment ℝ _ _⟩
    · obtain ⟨s, hs, he⟩ := orient (m := m) (a := (ends w m).1) hne (.inl rfl)
      have hx : touches w s m := he.elim (fun e => .inr (congrArg Prod.snd e).symm)
        (fun e => .inl (congrArg Prod.fst e).symm)
      rcases neither (inl (ends w m).1) (inl s) (by simpa) (fun e => e) with h | h
      · exact ⟨_, m, .inl rfl, h.1, h.2, hac, had, right_mem_segment ℝ _ _⟩
      · exact ⟨s, m, hx, h.1, h.2, hac, had, right_mem_segment ℝ _ _⟩
  all_goals
    rcases a with a | m <;> rcases b with b | n
    · exact False.elim h
    · exact ⟨a, n, h, hac, had, hbc, hbd, Set.Subset.rfl⟩
    · exact ⟨b, m, h, hbc, hbd, hac, had, (segment_symm ℝ _ _).subset⟩
    · exact False.elim h

private theorem displaced (hp : Clear (Link w) p) (hne : ∀ e, (w e).1.1 ≠ (w e).2.1)
    {a c : Site V} {m n : Middle V E} (ha : touches w a m) (hc : touches w c n)
    (hac : a ≠ c) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hne' : u ≠ v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Disjoint
      (segment ℝ (p a) (lane (p (ends w m).1) (p (ends w m).2) (t * u)))
      (segment ℝ (p c) (lane (p (ends w n).1) (p (ends w n).2) (t * v))) := by
  obtain ⟨b, hb, hm⟩ := orient hne ha
  obtain ⟨d, hd, hn⟩ := orient hne hc
  have hab : Stroke (Link w) a b := .inr (hm.imp (fun h => ⟨m, h⟩) (fun h => ⟨m, h⟩))
  have hcd : Stroke (Link w) c d := .inr (hn.imp (fun h => ⟨n, h⟩) (fun h => ⟨n, h⟩))
  by_cases hr : a = d ∧ b = c
  · obtain ⟨rfl, rfl⟩ := hr
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    have hne'' : t * u ≠ t * v := fun he => hne' (mul_left_cancel₀ ht.ne' he)
    rcases hm with hm | hm <;> rcases hn with hn | hn <;> rw [hm, hn] <;> dsimp only
    all_goals try rw [lane_symm (p a) (p b)]
    all_goals try rw [lane_symm (p a) (p b)]
    all_goals apply opposite (hp.inj.ne hb)
    all_goals
      first | exact hne'' | exact mt neg_inj.mp hne'' | linarith [mul_pos ht hu, mul_pos ht hv]
  refine small_disjoint continuous_const (by unfold lane; fun_prop) continuous_const
    (by unfold lane; fun_prop) ?_
  rcases hm with hm | hm <;> rcases hn with hn | hn <;>
    simpa only [hm, hn, zero_mul, lane_symm (p a) (p b), lane_symm (p c) (p d), neg_zero]
      using distinct hp hab hcd hb hd hac hr

/-- A clear drawing of the links with distinct end disks for every external edge gives a
straight-line planar drawing of the entire finite subdivided graph. -/
public theorem planar_of_links [Finite V] [Finite E] (hp : Clear (Link w) p)
    (hne : ∀ e, (w e).1.1 ≠ (w e).2.1) : (graph w).IsPlanar := by
  classical
  let _ := Fintype.ofFinite (Middle V E)
  let r (m : Middle V E) : ℝ := (Fintype.equivFin _ m).val + 1
  have hr (m : Middle V E) : 0 < r m := by unfold r; positivity
  have inj : Function.Injective r := by
    intro i j h
    exact (Fintype.equivFin _).injective (Fin.ext (Nat.cast_injective (add_right_cancel h)))
  let f (t : ℝ) : Vertex V E → ℂ := Sum.elim p fun m =>
    lane (p (ends w m).1) (p (ends w m).2) (t * r m)
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (a c : Site V) (m n : Middle V E),
      touches w a m → touches w c n → a ≠ c → m ≠ n →
      Disjoint (segment ℝ (f t (inl a)) (f t (inr m)))
        (segment ℝ (f t (inl c)) (f t (inr n))) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun c =>
      eventually_all.mpr fun m => eventually_all.mpr fun n => ?_
    by_cases he : touches w a m ∧ touches w c n ∧ a ≠ c ∧ m ≠ n
    · exact (displaced hp hne he.1 he.2.1 he.2.2.1 (hr m) (hr n) (inj.ne he.2.2.2)).mono
        fun _ ht _ _ _ _ => ht
    exact Eventually.of_forall fun _ hs ht hu hv => (he ⟨hs, ht, hu, hv⟩).elim
  obtain ⟨t, ht⟩ := h.exists
  suffices Clear (graph w).Adj (f t) from this.planar (fun _ _ e => .inr (.inl e))
  intro a b c d hab hcd hac had hbc hbd
  obtain ⟨s, m, hm, hsc, hsd, hmc, hmd, hsub⟩ := extend hne (f t) hab hcd hac had hbc hbd
  have he : Stroke (graph w).Adj (inl s) (inr m) := .inr (.inl hm)
  obtain ⟨u, n, hn, hus, _, _, hnm, hsub'⟩ :=
    extend hne (f t) hcd he hsc.symm hmc.symm hsd.symm hmd.symm
  exact (ht s u m n hm hn (fun h => hus (by rw [h])) (fun h => hnm (by rw [h]))).mono hsub hsub'

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Fan
