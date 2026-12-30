/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.SwapConnector
public import MathlibExt.GroupTheory.BinaryBranchShift.DirectedLoops

/-!
# Connecting two directed loops to a swap

Three words from one position lead to two different directed loops and a swap. When the
second loop supplies a swap on its other sheet, the lift can omit one section of the
first arm. In a counterexample to tameness minimizing the total number of directed
letters over all such configurations, the omitted section must therefore have count
zero.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Letter

/-- The sheet from which the word ends on sheet one. -/
noncomputable def start (w : List Letter) := root (eval w) true

private theorem finish_start (w : List Letter) : root (eval w) (start w) = true := by
  simpa only [start, root_inv] using root_cancel (eval w) true

private theorem finish_other (w : List Letter) : root (eval w) (!(start w)) = false := by
  rw [root_not, finish_start]
  rfl

/-- Three arms from a common position, with end labels `x`, `y`, and `a`, using at most `n`
directed letters in their three words combined. -/
def Joined (H : Subgroup Γ) (x y : Letter) (n : ℕ) : Prop :=
  ∃ p u v w, Arm H p (eval u) x ∧ Arm H p (eval v) y ∧ Arm H p (eval w) a ∧
    count u + count v + count w ≤ n

variable {H : Subgroup Γ} {p : Γ} {u v w : List Letter} {x y : Letter} {n : ℕ}

/-- Interchanging the first two arms preserves the budget. -/
theorem Joined.symm (h : Joined H x y n) : Joined H y x n := by
  obtain ⟨p, u, v, w, hu, hv, hw, hn⟩ := h
  exact ⟨p, v, u, w, hv, hu, hw, by omega⟩

private theorem bridge_word (h : Arm H p (eval w) a) {j i : Bool} {r s : Γ}
    (hr : Position H j p i r) (hs : Position H j p (!i) s) :
    ∃ z, Edge (child H j) r (eval z) s ∧ count z = count w := by
  refine ⟨parts w i ++ (parts w (!i)).reverse, ?_, ?_⟩
  · rw [eval_append, eval_reverse, ← sec_eval, ← sec_eval]
    exact h.bridge hr hs
  · rw [count_append, count_reverse, count_parts]

private theorem lifted_arms (hu : Arm H p (eval u) x) (hv : Arm H p (eval v) y)
    (hw : Arm H p (eval w) a) (hx : x.live = true) (hy : y.live = true)
    (ha : y.part false = a) (j : Bool) :
    Joined (child H j) (x.part true) (y.part true)
      (count (parts u (start u)) + count v + count w) := by
  choose q hq using fun i => hw.flips.position j p i
  have hu' := hu.restrict hx (hq (start u))
  have hv' := hv.restrict hy (hq (start v))
  have ha' := hv.restrict hy (hq (!(start v)))
  rw [finish_start, sec_eval] at hu' hv'
  rw [finish_other, ha, sec_eval] at ha'
  have hc := count_parts v (start v)
  by_cases he : start u = start v
  · rw [he] at hu'
    obtain ⟨z, hz, hz'⟩ := bridge_word hw (hq (start v)) (hq _)
    have hh := ha'.prepend hz
    rw [← eval_append] at hh
    exact ⟨_, _, _, _, hu', hv', hh, by rw [count_append, he]; omega⟩
  · have h' : start u = !(start v) := by
      cases hi : start u <;> cases hk : start v <;> simp_all
    rw [h'] at hu'
    obtain ⟨z, hz, hz'⟩ := bridge_word hw (hq (start v)) (hq _)
    have hh := hv'.prepend hz.inv
    rw [← eval_reverse, ← eval_append] at hh
    exact ⟨_, _, _, _, hu', hh, ha', by rw [count_append, count_reverse, h']; omega⟩

private lemma rotate (h : Joined H x y n) (hx : x.live = true) (hy : y.live = true)
    (hne : x ≠ y) (j : Bool) : Joined (child H j) (x.part true) (y.part true) n := by
  have move {x y : Letter} (hh : Joined H x y n) (hx : x.live = true)
      (hy : y.live = true) (ha : y.part false = a) :
      Joined (child H j) (x.part true) (y.part true) n := by
    obtain ⟨_, u, _, _, hu, hv, hw, hn⟩ := hh
    obtain ⟨_, _, _, _, hu', hv', hw', hl⟩ := lifted_arms hu hv hw hx hy ha j
    have := count_parts u (start u)
    exact ⟨_, _, _, _, hu', hv', hw', by omega⟩
  by_cases ha : y.part false = a
  · exact move h hx hy ha
  have hb : x.part false = a := by
    cases x <;> cases y <;> simp_all [Letter.live, part]
  exact (move h.symm hy hx hb).symm

private def Minimal (n : ℕ) : Prop :=
  ∀ K x y m, x.live = true → y.live = true → x ≠ y → Joined K x y m → ¬ Tame K → n ≤ m

private lemma free_arm (hm : Minimal n) (hn : ¬ Tame H)
    (hu : Arm H p (eval u) x) (hv : Arm H p (eval v) y) (hw : Arm H p (eval w) a)
    (hc : count u + count v + count w ≤ n)
    (hx : x.live = true) (hy : y.live = true) (hne : x ≠ y) (ha : y.part false = a) :
    count (parts u (!(start u))) = 0 := by
  obtain ⟨j, hj⟩ := not_forall.mp (show ¬ ∀ i, Tame (child H i) from fun h => hn (.join h))
  have ne : x.part true ≠ y.part true := by
    cases x <;> cases y <;> simp_all [Letter.live, part]
  have ht := hm _ _ _ _ ((part_live _ _).mpr ⟨hx, rfl⟩) ((part_live _ _).mpr ⟨hy, rfl⟩)
    ne (lifted_arms hu hv hw hx hy ha j) hj
  have := count_parts u (start u)
  omega

private def bitSwap (i : Bool) : Γ := if i then gen a else 1

private lemma trim (x : Letter) (hx : x.live = true) (i : Bool)
    (hl : count (parts u i) = 0) (hf : finish u i = false) :
    eval u * gen x * (eval u)⁻¹ = bitSwap i * gen x * (bitSwap i)⁻¹ := by
  induction u generalizing i with
  | nil =>
    change i = false at hf
    subst i
    rfl
  | cons y w ih =>
    rw [parts, count_cons] at hl
    have h₁ : count (parts w (y.pass i)) = 0 := by omega
    have h₂ : (y.part i).live = false := by split at hl <;> simp_all
    rw [eval_cons, mul_inv_rev, mul_assoc (gen y), ← mul_assoc, mul_assoc (gen y), ih _ h₁ hf]
    have commute (z : Letter) (hz : z ≠ a) : gen z * gen x * gen z = gen x := by
      have hc : gen z * gen x = gen x * gen z := by
        cases z <;> cases x <;> simp_all [Letter.live, klein_table]
      rw [hc, mul_assoc, gen_sq, mul_one]
    cases i <;> cases y <;>
      simp_all [part, pass, Letter.live, bitSwap, mul_assoc, show gen a * (gen a * gen x) = gen x by
        rw [← mul_assoc, gen_sq, one_mul]]

private lemma trim_arm (h : Arm H p (eval u) x) (hx : x.live = true)
    (hc : count (parts u (!(start u))) = 0) : Arm H p (bitSwap (!(start u))) x := by
  unfold Arm at *
  rw [trim _ hx _ hc (by rw [← root_eval, finish_other])] at h
  exact h

private lemma both_at_base (hn : ¬ Tame H) (he : Edge H p (gen a) p)
    (hx : Edge H p (gen c) p) (hy : Arm H p (eval v) d)
    (hm : Minimal n) (hc : count v ≤ n) : False := by
  have hz := free_arm (u := v) (v := []) (w := []) (x := d) (y := c) hm hn
    hy (arm_one.mpr hx) (arm_one.mpr he) (by simpa using hc) rfl rfl (by decide) rfl
  have hd := trim_arm hy rfl hz
  have ht : Edge H p (bitSwap (!(start v))) p := by
    unfold bitSwap
    split
    · exact he
    · exact edge_refl _ _
  have hl : Edge H p (gen d) p := by
    simpa [mul_assoc] using ht.inv.transport hd
  exact hn (tame_common (all_directed rfl rfl (by decide) hx hl) (arm_one.mpr he))

private lemma adjacent (hn : ¬ Tame H) (hb : Edge H p (gen b) p)
    (hc : Edge H (p * gen a) (gen c) (p * gen a)) (ha : Arm H p (eval w) a)
    (hm : Minimal n) (hl : count w ≤ n) : False := by
  obtain ⟨j, hj⟩ := not_forall.mp (show ¬ ∀ i, Tame (child H i) from fun h => hn (.join h))
  obtain ⟨s, hs⟩ := ha.flips.position j p true
  obtain ⟨t, ht⟩ := ha.flips.position j p false
  have h₁ : Edge (child H j) s (gen c) s := hs.loop (t := b) rfl hb
  have h₂ : Edge (child H j) t (gen d) t := ht.swap.loop (t := c) rfl hc
  have h₃ : Edge (child H j) s (gen a) s := by
    have h := (show Arm H (p * gen a) 1 c from arm_one.mpr hc).restrict rfl hs.swap
    simpa [part] using h
  obtain ⟨z, hz, he⟩ := bridge_word ha hs ht
  exact both_at_base hj h₃ h₁ (hz.transport h₂) hm (he.trans_le hl)

private lemma coincide_or_adjacent {i j : Bool} (hn : ¬ Tame H) (hm : Minimal n)
    (hb : Arm H p (bitSwap i) b) (hc : Arm H p (bitSwap j) c)
    (ha : Arm H p (eval w) a) (hl : count w ≤ n) : False := by
  let q := p * bitSwap i
  have hs : Edge H q (gen b) q := arm_iff.mp hb
  obtain ⟨z, hz, he⟩ : ∃ z, Arm H q (eval z) a ∧ count z ≤ n := by
    have h := ha.prepend (edge_right H p (bitSwap i)).inv
    cases i
    · exact ⟨w, by simpa [q, bitSwap] using h, hl⟩
    · exact ⟨a :: w, by simpa [q, bitSwap] using h, by simpa [Letter.live] using hl⟩
  by_cases hij : j = i
  · subst j
    exact hn (tame_common (all_directed (x := b) (y := c) rfl rfl (by decide) hs
      (arm_iff.mp hc)) hz)
  have hq : p * bitSwap j = q * gen a := by
    unfold q
    cases i <;> cases j <;> simp_all [bitSwap, mul_assoc]
  exact adjacent hn hs (hq ▸ arm_iff.mp hc) hz hm he

private lemma minimal_bc (hn : ¬ Tame H) (hm : Minimal n) (h : Joined H b c n) : False := by
  obtain ⟨p, u, v, w, hb, hc, ha, ht⟩ := h
  have hu := free_arm hm hn hb hc ha ht rfl rfl (by decide) rfl
  have hv := free_arm hm hn hc hb ha (by omega) rfl rfl (by decide) rfl
  exact coincide_or_adjacent (i := !(start u)) (j := !(start v))
    hn hm (trim_arm hb rfl hu) (trim_arm hc rfl hv) ha (by omega)

private lemma bad_next (hn : ¬ Tame H) (h : Joined H x y n)
    (hx : x.live = true) (hy : y.live = true) (hne : x ≠ y) :
    ∃ K, ¬ Tame K ∧ Joined K (x.part true) (y.part true) n := by
  obtain ⟨j, hj⟩ := not_forall.mp (show ¬ ∀ i, Tame (child H i) from fun he => hn (.join he))
  exact ⟨_, hj, rotate h hx hy hne j⟩

private lemma minimal_impossible (hm : Minimal n) (hn : ¬ Tame H) (h : Joined H x y n)
    (hx : x.live = true) (hy : y.live = true) (hne : x ≠ y) : False := by
  have db {K : Subgroup Γ} (hk : ¬ Tame K) (ht : Joined K d b n) : False := by
    obtain ⟨_, hh, hb⟩ := bad_next hk ht rfl rfl (by decide)
    exact minimal_bc hh hm hb
  have cd {K : Subgroup Γ} (hk : ¬ Tame K) (ht : Joined K c d n) : False := by
    obtain ⟨_, hh, hb⟩ := bad_next hk ht rfl rfl (by decide)
    exact db hh hb
  cases x <;> simp [Letter.live] at hx <;> cases y <;> simp [Letter.live] at hy <;>
    first | contradiction | exact minimal_bc hn hm h | exact minimal_bc hn hm h.symm |
      exact db hn h | exact db hn h.symm | exact cd hn h | exact cd hn h.symm

/-- Two distinct directed loops and a swap connected by three words,
with any finite budget, imply membership in the inductive class. -/
theorem Joined.tame (h : Joined H x y n) (hx : x.live = true) (hy : y.live = true)
    (hne : x ≠ y) : Tame H := by
  classical
  by_contra hn
  let Bad (k : ℕ) := ∃ (K : Subgroup Γ) (t z : Letter), t.live = true ∧ z.live = true ∧
    t ≠ z ∧ Joined K t z k ∧ ¬ Tame K
  have hex : ∃ k, Bad k := ⟨n, H, x, y, hx, hy, hne, h, hn⟩
  have hm : Minimal (Nat.find hex) :=
    fun K t z k ht hz he hj hk => Nat.find_min' hex ⟨K, t, z, ht, hz, he, hj, hk⟩
  obtain ⟨_, _, _, ht, hz, he, hj, hk⟩ := Nat.find_spec hex
  exact minimal_impossible hm hk hj ht hz he

/-- Three cosets, fixed respectively by two different directed letters
and the root swap, suffice for membership in the inductive class. -/
theorem tame_three {p q r : Γ} (hp : Edge H p (gen x) p) (hq : Edge H q (gen y) q)
    (hr : Edge H r (gen a) r) (hx : x.live = true) (hy : y.live = true)
    (hne : x ≠ y) : Tame H := by
  obtain ⟨v, hv⟩ := spelling (p⁻¹ * q)
  obtain ⟨w, hw⟩ := spelling (p⁻¹ * r)
  have ht : Joined H x y (count v + count w) := by
    refine ⟨p, [], v, w, arm_one.mpr hp, ?_, ?_, by simp⟩
    · simpa [arm_iff, hv] using hq
    · simpa [arm_iff, hw] using hr
  exact ht.tame hx hy hne

/-- With a flip and loops as in `TwoLoops`, each child has two different
directed loops and a swap. Thus the subgroup is in the inductive class. -/
theorem tame_two (hf : Flips H) (h : TwoLoops H) : Tame H := by
  obtain ⟨p, q, hp, hq⟩ := h
  apply Tame.join
  intro j
  obtain ⟨u, hu⟩ := hf.position j p true
  obtain ⟨v, hv⟩ := hf.position j q true
  obtain ⟨r, hr⟩ := hf.position j q false
  have hb : Edge (child H j) u (gen b) u := hu.loop (t := d) rfl hp
  rcases hq with hq | hq
  · have hc : Edge (child H j) v (gen c) v := hv.loop (t := b) rfl hq
    have ha : Edge (child H j) r (gen a) r := by
      simpa [part] using (show Arm H q 1 b from arm_one.mpr hq).restrict rfl hr
    exact tame_three hb hc ha rfl rfl (by decide)
  · have hd : Edge (child H j) v (gen d) v := hv.loop (t := c) rfl hq
    have ha : Edge (child H j) r (gen a) r := by
      simpa [part] using (show Arm H q 1 c from arm_one.mpr hq).restrict rfl hr
    exact tame_three hb hd ha rfl rfl (by decide)

/-- A full diagram with finitely many edges realized in `H` forces `H`
into the inductive class. -/
theorem Diagram.Realized.tame {V E : Type} [Finite E] {G : Diagram V E} {f : V → Γ}
    (hr : G.Realized H f) (hf : G.Full) : Tame H :=
  of_full Tame (fun _ _ => Tame.join) (fun _ => tame_two) hf hr

end MathlibExt.GroupTheory.BinaryBranchShift
