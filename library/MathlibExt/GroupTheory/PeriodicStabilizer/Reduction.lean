/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Marks

/-!
# Removing an edge between two faces

In a finite bipartite sphere, interchanging the roles of faces and vertices turns
the merger of two distinct faces along a paired edge into a vertex join. A second
swap separates the removed edge as a two-dart component. At either endpoint the
two consecutive labels combine in vertex order, preserving marks on the remaining
darts.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open Equiv Equiv.Perm MetaMathlibExt

variable {D G L : Type*} {s : Finset D} {F J V : Perm D} {a b : D}

/-- A pair of darts that both permutations exchange exhausts a connected
sphere containing the first dart. -/
theorem Sphere.pair [DecidableEq D] (h : Sphere s F J) (ha : a ∈ s) (hf : F a = b) (hg : F b = a)
    (hj : J a = b) (hk : J b = a) : s = {a, b} := by
  classical
  let f (d) := d = a ∨ d = b
  have step (P : Perm D) (u : P a = b) (v : P b = a) :
      SameCycle.setoid P ≤ Setoid.ker f := by
    apply sameCycle_setoid_le_iff.mpr
    intro d
    rw [Setoid.ker_def]
    apply propext
    unfold f
    rw [show P d = a ↔ d = b by rw [← v, P.injective.eq_iff],
      show P d = b ↔ d = a by rw [← u, P.injective.eq_iff], or_comm]
  have le : components F J ≤ Setoid.ker f := sup_le (step F hf hg) (step J hj hk)
  ext d
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hd
    have eq : f a = f d := le (h.connected a ha d hd)
    exact Eq.mp eq (Or.inl rfl)
  rintro (h₁ | h₁)
  · exact h₁.symm ▸ ha
  rw [h₁, ← hf]
  exact (h.face _).mpr ha

variable [DecidableEq D] [Finite D]

/-- Swap the two incoming face arrows at each endpoint of a paired edge. -/
def bypass (F : Perm D) (a b : D) := swap b (F a) * (swap a (F b) * F)

variable {c : D → Bool}

/-- In a finite bipartite sphere, removing the selected partner darts of an edge
shared by distinct faces joins the faces and preserves the bipartite sphere on the
remaining selected darts. -/
theorem BipartiteSphere.remove (h : BipartiteSphere s F J c) (ha : a ∈ s) (hj : J a = b)
    (hc : ¬ F.SameCycle a b) :
    BipartiteSphere ((s.erase a).erase b) (bypass F a b) J c := by
  have hb : b ∈ s := hj ▸ (h.partner _).mpr ha
  have hk : J b = a := hj ▸ h.paired _ ha
  have hab : a ≠ b := fun e => hc (e.sameCycle _)
  have hfa := (h.face _).mpr ha
  have hfb := (h.face _).mpr hb
  have na : F a ≠ a := fun e => h.faceType a ha (congrArg c e)
  have nab : F a ≠ b := fun e => hc (e ▸ (SameCycle.refl F a).apply_right)
  let P := swap a (F b) * F
  have ne : ¬F.SameCycle a (F b) := fun e => hc e.of_apply_right
  have ve : (F * J).SameCycle a (F b) := by
    simpa only [Perm.mul_apply, hj] using (SameCycle.refl (F * J) a).apply_right
  have sp : Sphere s P J := by
    have hd := h.toSphere.dual
    have he : ¬ (F * J * J⁻¹).SameCycle a (F b) := by simpa
    have hs := (hd.join_vertices ha hfb ve he).dual
    simpa [P, mul_assoc] using hs
  have pa : P a = F a := swap_apply_of_ne_of_ne na (F.injective.ne hab)
  have pb : P b = a := swap_apply_right _ _
  have hv : (P * J).SameCycle b (F a) := by
    simpa only [Perm.mul_apply, hk, pa] using (SameCycle.refl (P * J) b).apply_right
  have hf : P.SameCycle b (F a) := by
    rw [← pa, sameCycle_apply_right, ← pb]
    exact (SameCycle.refl _ _).apply_right
  obtain ⟨l, r, hu, hd, hl, _, sl, sr⟩ := sp.split_vertex hb hfa nab.symm hf hv
  have ra : (swap b (F a) * P) a = b := by rw [Perm.mul_apply, pa, swap_apply_right]
  have rb : (swap b (F a) * P) b = a := by
    rw [Perm.mul_apply, pb, swap_apply_of_ne_of_ne hab na.symm]
  have el := sl.pair hl rb ra hk hj
  have sub : r ⊆ s := hu ▸ Finset.subset_union_right
  have er : (s.erase a).erase b = r := by
    rw [el] at hd hu
    ext d
    rw [Finset.mem_erase, Finset.mem_erase, ← hu, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    have t : d ∈ r → ¬ (d = b ∨ d = a) := fun hr h' =>
      Finset.disjoint_left.mp hd (by simpa using h') hr
    tauto
  rw [er]
  refine ⟨sr, fun d hd => h.paired d (sub hd), ?_, fun d hd => h.partnerType d (sub hd)⟩
  intro d hd
  have uniq : ∀ x y z : Bool, x ≠ z → y ≠ z → x = y := by decide
  have ca : c a = c (F b) := by
    have h₁ := h.faceType b hb
    have h₂ := h.partnerType b hb
    rw [hk] at h₂
    exact uniq _ _ _ h₂ h₁
  have cb : c b = c (F a) := by
    have h₁ := h.faceType a ha
    have h₂ := h.partnerType a ha
    rw [hj] at h₂
    exact uniq _ _ _ h₂ h₁
  rw [bypass, Perm.mul_apply, apply_swap_eq_self cb, Perm.mul_apply, apply_swap_eq_self ca]
  exact h.faceType d (sub hd)

/-- Give `a` the identity and, when `b ≠ a`, put the product of the two labels at
`b`. All other labels are unchanged. -/
def combine [Group G] (a b : D) (w : D → G) (x : D) : G :=
  if x = a then 1 else if x = b then w a * w b else w x

variable [Group G] {w : D → G} {v : D → L}

omit [Finite D] in
/-- Bypassing one dart on a permutation cycle does not change the cycle
relation on the other darts, by `sameCycle_setoid_eq_swap_mul_sup`. -/
theorem skip (h : V a = b) {x y : D} (hx : x ≠ a) (hy : y ≠ a) :
    V.SameCycle x y ↔ (swap a b * V).SameCycle x y := by
  have e : V.SameCycle a b := h ▸ (SameCycle.refl V a).apply_right
  have f : (swap a b * V) a = a := by rw [Perm.mul_apply, h, swap_apply_right]
  change SameCycle.setoid V x y ↔ _
  rw [sameCycle_setoid_eq_swap_mul_sup e, sup_sameCycle_setoid_swap_iff]
  refine ⟨?_, .inl⟩
  rintro (k | ⟨k, _⟩ | ⟨_, k⟩)
  · exact k
  · exact (hx (SameCycle.eq_of_right k f)).elim
  exact (hy (SameCycle.eq_of_left k f).symm).elim

/-- When one dart of a nonsingleton vertex of a finite permutation is erased, its
label can be prepended to the successor label without changing any surviving mark.
-/
theorem marked_combine (h : V a = b) (hne : a ≠ b) {x : D} (hx : x ≠ a) :
    marked (swap a b * V) (combine a b w) x ↔ marked V w x := by
  let l (d) := if d = a then w a else 1
  let r (d) := if d = a then 1 else w d
  have k := marked_splice (V := V) (v := fun _ => ()) l r hne rfl (fun _ => rfl)
    (fun _ _ => h ▸ (SameCycle.refl V a).apply_right)
  have e : (fun d => l d * r d) = w := by
    ext d
    by_cases hd : d = a <;> simp [l, r, hd]
  have e' : (fun d => l (swap a b d) * r d) = combine a b w := by
    ext d
    by_cases hd : d = a
    · simp [l, r, hd, hne.symm, combine]
    by_cases hd' : d = b
    · simp [l, r, hd', hne.symm, combine]
    simp [l, r, hd, hd', combine, swap_apply_of_ne_of_ne]
  rw [e, e'] at k
  have u : V.SameCycle a b := h ▸ (SameCycle.refl V a).apply_right
  by_cases hc : V.SameCycle b x
  · have hf : (swap a b * V) a = a := by rw [Perm.mul_apply, h, swap_apply_right]
    have hm : ¬marked (swap a b * V) (combine a b w) a :=
      not_not.mpr ((balanced_fixed hf).mpr (by simp [combine]))
    rw [← marked_iff ((skip h hne.symm hx).mp hc), ← marked_iff hc]
    exact k.left u hm
  exact k.away x (fun hu => hc (u.symm.trans hu)) hc

/-- For a finite permutation, erasing a turn at a nonsingleton vertex and
combining it with its selected successor preserves the offending property for
unchanged dart values. -/
theorem Offending.erase_turn (bad : Offending s (SameCycle.setoid V) (marked V w) v)
    (hb : b ∈ s) (h : V a = b) (hne : a ≠ b) :
    Offending (s.erase a) (SameCycle.setoid (swap a b * V))
      (marked (swap a b * V) (combine a b w)) v := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx, hm⟩ := bad.present
    by_cases e : x = a
    · subst x
      exact ⟨b, Finset.mem_erase.mpr ⟨hne.symm, hb⟩,
        (marked_combine h hne hne.symm).mpr ((marked_iff
          (show V.SameCycle a b from h ▸ (SameCycle.refl V a).apply_right)).mp hm)⟩
    exact ⟨x, Finset.mem_erase.mpr ⟨e, hx⟩, (marked_combine h hne e).mpr hm⟩
  · intro x hx mx y hy my eq
    obtain ⟨nx, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨ny, hy⟩ := Finset.mem_erase.mp hy
    exact (skip h nx ny).mp (bad.apart x hx ((marked_combine h hne nx).mp mx)
      y hy ((marked_combine h hne ny).mp my) eq)
  intro x hx mx y hy my z hz mz
  obtain ⟨nx, hx⟩ := Finset.mem_erase.mp hx
  obtain ⟨ny, hy⟩ := Finset.mem_erase.mp hy
  obtain ⟨nz, hz⟩ := Finset.mem_erase.mp hz
  exact (bad.few x hx ((marked_combine h hne nx).mp mx) y hy ((marked_combine h hne ny).mp my)
    z hz ((marked_combine h hne nz).mp mz)).imp (skip h nx ny).mp
      (Or.imp (skip h nx nz).mp (skip h ny nz).mp)

/-- In a finite bipartite sphere, removing selected partner darts lying on
different faces preserves the offending property, with each erased turn prepended
to the surviving turn at the same endpoint. -/
theorem Offending.remove (bad : Offending s (SameCycle.setoid (F * J)) (marked (F * J) w) v)
    (h : BipartiteSphere s F J c) (ha : a ∈ s) (hj : J a = b) (hc : ¬F.SameCycle a b) :
    Offending ((s.erase a).erase b) (SameCycle.setoid (bypass F a b * J))
      (marked (bypass F a b * J) (combine b (F a) (combine a (F b) w))) v := by
  have hb : b ∈ s := hj ▸ (h.partner _).mpr ha
  have hk : J b = a := hj ▸ h.paired _ ha
  have hab : a ≠ b := fun e => hc (e.sameCycle _)
  have na : F a ≠ a := fun e => h.faceType a ha (congrArg c e)
  have nab : F a ≠ b := fun e => hc (e ▸ (SameCycle.refl F a).apply_right)
  have nba : a ≠ F b := fun e => hc (e.symm ▸ (SameCycle.refl F b).apply_left)
  have b₁ :=
    bad.erase_turn ((h.face _).mpr hb) (show (F * J) a = F b by rw [Perm.mul_apply, hj]) nba
  rw [bypass, mul_assoc, mul_assoc]
  apply b₁.erase_turn (Finset.mem_erase.mpr ⟨na, (h.face _).mpr ha⟩) _ nab.symm
  rw [Perm.mul_apply, Perm.mul_apply, hk, swap_apply_of_ne_of_ne na (F.injective.ne hab)]

end MathlibExt.GroupTheory.PeriodicStabilizer
