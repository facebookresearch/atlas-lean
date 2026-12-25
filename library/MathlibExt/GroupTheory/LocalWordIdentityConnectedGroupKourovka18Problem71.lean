/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Connected.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A local fourth-power identity

The generators translate a Boolean function or perform a triangular involution. A flip records
its location and reads the previous records. A pair of locations can interact only when they
are far apart in measure. The group carries the final topology of its compact word charts.
-/

noncomputable section

open Set Filter Topology MeasureTheory

namespace MathlibExt.GroupTheory.LocalWordIdentityConnectedGroupKourovka18Problem71Wanted

private abbrev Bit := ZMod 2
private abbrev H := ℝ → Bit
private abbrev A := Icc (-1 : ℝ) 1
private abbrev Cube (n : ℕ) := Fin n → A
private abbrev Raw := H × (ℝ → H → Bit) × (ℝ → Bit)

private def weight (a : H) : ℝ := volume.real {r ∈ Ico (0 : ℝ) 1 | a r ≠ 0}

private def step (t : ℝ) : H := fun r ↦ if 0 ≤ r ∧ r < t then 1 else 0

private def gate (r : ℝ) (a : H) : Bit := if 1 / 2 ≤ r ∧ r < weight a then 1 else 0

private def row (r : ℝ) (a b : H) : Bit := a r * gate r (a + b)

-- At a positive parameter only the first coordinate moves. At a negative parameter each
-- nonnegative cutoff below its magnitude records the current location in the second
-- coordinate and adds the old record there to the last bit. The paths meet at the identity.
private def act (t : A) (p : Raw) : Raw :=
  (p.1 + step t,
    fun r b ↦ p.2.1 r b + step (-t.val) r * row r p.1 b,
    fun r ↦ p.2.2 r + step (-t.val) r * p.2.1 r p.1)

private theorem twice (a : H) : a + a = 0 := by
  funext r
  exact CharTwo.add_self_eq_zero (a r)

private theorem weight_zero : weight 0 = 0 := by simp [weight]

private theorem weight_one : weight (step 1) = 1 := by
  have h : {r ∈ Ico (0 : ℝ) 1 | step 1 r ≠ 0} = Ico 0 1 := by
    exact Set.ext fun r ↦ ⟨And.left, fun hr ↦ ⟨hr, by simp [step, hr.1, hr.2]⟩⟩
  rw [weight, h, Real.volume_real_Ico_of_le zero_le_one, sub_zero]

private theorem weight_add (a b : H) : weight (a + b) ≤ weight a + weight b := by
  unfold weight
  refine le_trans (measureReal_mono ?_ ?_) (measureReal_union_le _ _)
  · rintro r ⟨hr, hn⟩
    by_cases ha : a r = 0
    · exact Or.inr ⟨hr, by simpa [ha] using hn⟩
    · exact Or.inl ⟨hr, ha⟩
  · exact ne_of_lt (lt_of_le_of_lt (measure_mono (union_subset
      (sep_subset _ _) (sep_subset _ _) : _ ⊆ Ico (0 : ℝ) 1))
        (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top))

private theorem weight_step (s t : ℝ) : weight (step s + step t) ≤ |s - t| := by
  wlog h : s ≤ t generalizing s t
  · rw [add_comm, abs_sub_comm]
    exact this t s (le_of_not_ge h)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), ← Real.volume_real_Ico_of_le h]
  refine measureReal_mono ?_ (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  rintro r ⟨hr, hn⟩
  constructor
  · by_contra! e
    simp [step, hr.1, e, e.trans_le h, CharTwo.add_self_eq_zero] at hn
  · by_contra! e
    simp [step, not_lt.mpr e, not_lt.mpr (h.trans e)] at hn

private theorem step_nonpos {t : ℝ} (ht : t ≤ 0) : step t = 0 := by
  funext r
  exact ite_eq_right fun h ↦ (h.1.trans_lt h.2).not_ge ht

private theorem gate_zero (r : ℝ) : gate r 0 = 0 := by
  rw [gate, weight_zero, ite_eq_right]
  rintro ⟨h, h'⟩
  linarith

private theorem act_involutive (t : A) : Function.Involutive (act t) := by
  intro p
  rcases le_total t.val 0 with ht | ht
  · ext r b <;> simp [act, step_nonpos ht, row, twice, gate_zero, add_assoc,
      CharTwo.add_self_eq_zero]
  · simp [act, step_nonpos (neg_nonpos.mpr ht), add_assoc, twice]

section Families

variable {X : Type} [TopologicalSpace X]

private def Varies (a : X → H) : Prop :=
  ∀ x, Tendsto (fun y ↦ weight (a y + a x)) (𝓝 x) (𝓝 0)

private def Stable {β : Type} (f : X → ℝ → β) : Prop :=
  ∀ x r, ∀ᶠ s in 𝓝[>] r, ∀ᶠ y in 𝓝 x, f y s = f x r

private structure Controlled (p : X → Raw) : Prop where
  shifts : Varies fun x ↦ (p x).1
  sample : Stable fun x ↦ (p x).1
  records : ∀ b : X → H, Varies b → Stable fun x r ↦ (p x).2.1 r (b x)
  last : Stable fun x ↦ (p x).2.2

private theorem varies_const (a : H) : Varies (fun _ : X ↦ a) := by
  intro x
  simp only [twice, weight_zero]
  exact tendsto_const_nhds

private theorem Varies.add {a b : X → H} (ha : Varies a) (hb : Varies b) :
    Varies fun x ↦ a x + b x := by
  intro x
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using (ha x).add (hb x))
  exact Eventually.of_forall fun y ↦ by
    rw [add_add_add_comm]
    exact weight_add _ _

private theorem Varies.continuous {a : X → H} (ha : Varies a) :
    Continuous fun x ↦ weight (a x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_order.mpr
  constructor
  · intro u hu
    filter_upwards [(ha x).eventually (gt_mem_nhds (sub_pos.mpr hu))] with y hy
    have h := weight_add (a y) (a y + a x)
    rw [← add_assoc, twice, zero_add] at h
    change weight (a y + a x) < weight (a x) - u at hy
    linarith
  · intro u hu
    filter_upwards [(ha x).eventually (gt_mem_nhds (sub_pos.mpr hu))] with y hy
    have h := weight_add (a y + a x) (a x)
    rw [add_assoc, twice, add_zero] at h
    change weight (a y + a x) < u - weight (a x) at hy
    linarith

private theorem varies_step {t : X → ℝ} (ht : Continuous t) : Varies fun x ↦ step (t x) := by
  intro x
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun _ ↦ weight_step _ _)
    (by simpa using (ht.continuousAt (x := x) |>.tendsto.sub_const (t x)).abs)

-- First move the cutoff right, then vary the parameters. Strict upper endpoints and
-- non-strict lower endpoints make this work even at a tie.
private theorem stable_test {t : X → ℝ} (ht : Continuous t) (c : ℝ) :
    Stable fun x r ↦ if c ≤ r ∧ r < t x then (1 : Bit) else 0 := by
  intro x r
  by_cases hc : c ≤ r
  · by_cases h : r < t x
    · filter_upwards [Ioo_mem_nhdsGT h] with s hs
      filter_upwards [ht.continuousAt (x := x) (Ioi_mem_nhds hs.2)] with y hy
      rw [ite_eq_left ⟨hc.trans hs.1.le, hy⟩, ite_eq_left ⟨hc, h⟩]
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [ht.continuousAt (x := x) (Iio_mem_nhds ((not_lt.mp h).trans_lt hs))] with y hy
      rw [ite_eq_right (fun e ↦ (show t y < s from hy).not_ge e.2.le), ite_eq_right (fun e ↦ h e.2)]
  · filter_upwards [Ioo_mem_nhdsGT (not_le.mp hc)] with s hs
    exact Eventually.of_forall fun _ ↦ by
      rw [ite_eq_right (fun e ↦ hs.2.not_ge e.1), ite_eq_right (fun e ↦ hc e.1)]

private theorem stable_zero {β : Type} [Zero β] : Stable (fun _ : X ↦ (0 : ℝ → β)) := by
  intro x r
  exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl

private theorem Stable.add {a b : X → ℝ → Bit} (ha : Stable a) (hb : Stable b) :
    Stable fun x r ↦ a x r + b x r := by
  intro x r
  filter_upwards [ha x r, hb x r] with s hs ht
  filter_upwards [hs, ht] with y hy hz using congrArg₂ (· + ·) hy hz

private theorem Stable.mul {a b : X → ℝ → Bit} (ha : Stable a) (hb : Stable b) :
    Stable fun x r ↦ a x r * b x r := by
  intro x r
  filter_upwards [ha x r, hb x r] with s hs ht
  filter_upwards [hs, ht] with y hy hz using congrArg₂ (· * ·) hy hz

private theorem Controlled.act {p : X → Raw} (hp : Controlled p) {t : X → A} (ht : Continuous t) :
    Controlled fun x ↦ act (t x) (p x) := by
  have ht' := continuous_subtype_val.comp ht
  exact ⟨hp.shifts.add (varies_step ht'), hp.sample.add (stable_test ht' 0),
    fun b hb ↦ (hp.records b hb).add ((stable_test ht'.neg 0).mul
      (hp.sample.mul (stable_test (hp.shifts.add hb).continuous (1 / 2)))),
    hp.last.add ((stable_test ht'.neg 0).mul (hp.records _ hp.shifts))⟩

private theorem Controlled.closed {p q : X → Raw} (hp : Controlled p) (hq : Controlled q) :
    IsClosed {x | p x = q x} := by
  apply isClosed_iff_frequently.mpr
  intro x hx
  have eq (f : Raw → ℝ → Bit) (h : Stable (fun y ↦ f (p y))) (k : Stable (fun y ↦ f (q y))) :
      f (p x) = f (q x) := by
    funext r
    obtain ⟨s, hs, ks⟩ := ((h x r).and (k x r)).exists
    obtain ⟨y, hy, hy₁, hy₂⟩ := (hx.and_eventually (hs.and ks)).exists
    exact hy₁.symm.trans ((congrArg (fun u ↦ f u s) (show p y = q y from hy)).trans hy₂)
  refine Prod.ext (eq Prod.fst hp.sample hq.sample) (Prod.ext ?_ (eq (·.2.2) hp.last hq.last))
  funext r b
  exact congrFun (eq (fun u s ↦ u.2.1 s b) (hp.records _ (varies_const b))
    (hq.records _ (varies_const b))) r

end Families

-- Restrict the action to states that can start a controlled family. This includes the
-- zero state and suffices to separate words, without a topology on arbitrary records.
private def State := {p : Raw // ∀ (X : Type) [TopologicalSpace X], Controlled (fun _ : X ↦ p)}

private def origin : State :=
  ⟨0, fun _ _ ↦ ⟨varies_const 0, stable_zero, fun _ _ ↦ stable_zero, stable_zero⟩⟩

private def move (t : A) (p : State) : State :=
  ⟨act t p.val, fun X _ ↦ (p.property X).act (t := fun _ ↦ t) continuous_const⟩

private def gen (t : A) : Equiv.Perm State :=
  Function.Involutive.toPerm (move t) (fun p ↦ Subtype.ext (act_involutive t p.val))

private def word (l : List A) : Equiv.Perm State := (l.map gen).prod

private def shift (l : List A) : H := ((word l origin).val).1

private theorem word_cons (t : A) (l : List A) (p : State) :
    (word (t :: l) p).val = act t (word l p).val := rfl

private theorem word_shift (l : List A) (p : State) :
    (word l p).val.1 = p.val.1 + shift l := by
  induction l with
  | nil => exact (add_zero _).symm
  | cons t l ih =>
    change (word l p).val.1 + step t = p.val.1 + (shift l + step t)
    rw [ih, add_assoc]

/- For a fixed cutoff the active flips give a sum of evaluation functionals. Its double
application to a symmetric kernel with zero diagonal vanishes in characteristic two. -/
private abbrev Form := (H → Bit) →+ Bit

private def Cancels (f : Form) : Prop :=
  ∀ k : H → Bit, k 0 = 0 → f (fun a ↦ f (fun b ↦ k (a + b))) = 0

private def inc (f : Form) (r : ℝ) (h b : H) := f (fun a ↦ row r (h + a) b)

private theorem cancels_add {f : Form} (hf : Cancels f) (d : H) :
    Cancels (f + Pi.evalAddMonoidHom (fun _ : H ↦ Bit) d) := by
  intro k hk
  change f (fun a ↦ f (fun b ↦ k (a + b)) + k (a + d)) +
    (f (fun b ↦ k (d + b)) + k (d + d)) = 0
  rw [show (fun a ↦ f (fun b ↦ k (a + b)) + k (a + d)) =
      (fun a ↦ f (fun b ↦ k (a + b))) + (fun a ↦ k (a + d)) from rfl,
    map_add, hf k hk, twice, hk, zero_add, add_zero, show (fun b ↦ k (d + b)) =
      (fun b ↦ k (b + d)) from funext fun b ↦ congrArg k (add_comm d b), CharTwo.add_self_eq_zero]

private theorem word_action (l : List A) (r : ℝ) :
    ∃ (f : Form) (k : H → Bit), Cancels f ∧ ∀ p : State,
      (word l p).val.2.1 r = p.val.2.1 r + inc f r p.val.1 ∧
      (word l p).val.2.2 r = p.val.2.2 r + f (fun a ↦ p.val.2.1 r (p.val.1 + a)) + k p.val.1 := by
  induction l with
  | nil =>
    refine ⟨0, 0, fun _ _ ↦ rfl, fun p ↦ ?_⟩
    simp [word, show inc 0 r p.val.1 = 0 from rfl]
  | cons t l ih =>
    obtain ⟨f, k, hf, e⟩ := ih
    by_cases h : 0 ≤ r ∧ r < -t.val
    · have ht : step (-t.val) r = 1 := ite_eq_left h
      refine ⟨f + Pi.evalAddMonoidHom (fun _ : H ↦ Bit) (shift l),
        fun a ↦ k a + inc f r a (a + shift l), cancels_add hf _, fun p ↦ ?_⟩
      rw [word_cons]
      simp only [act, ht, one_mul, word_shift, (e p).1, (e p).2, Pi.add_apply]
      constructor
      · funext b
        exact add_assoc _ _ _
      · change _ = p.val.2.2 r + (f (fun a ↦ p.val.2.1 r (p.val.1 + a)) +
          p.val.2.1 r (p.val.1 + shift l)) + _
        ac_rfl
    · have ht : step (-t.val) r = 0 := ite_eq_right h
      refine ⟨f, k, hf, fun p ↦ ?_⟩
      rw [word_cons]
      simp only [act, ht, zero_mul, add_zero, (e p).1, (e p).2, and_self]

-- Two passes leave the location fixed. The change in the last bit on repeating those
-- passes depends only on the new records, via a kernel vanishing on the diagonal.
private theorem cross_cancel {f : Form} (hf : Cancels f) (r : ℝ) (h d : H)
    (hd : weight d < 1 / 2) :
    let v := inc f r h + inc f r (h + d)
    f (fun a ↦ v (h + a)) + f (fun a ↦ v (h + d + a)) = 0 := by
  let k (b : H) := d r * (gate r b + gate r (b + d))
  have hk : k 0 = 0 := by
    have he : gate r d = 0 := ite_eq_right fun e ↦ (e.1.trans_lt e.2).not_ge hd.le
    simp [k, gate_zero, he]
  dsimp only
  rw [← map_add, ← hf k hk]
  apply congrArg f
  funext a
  simp only [Pi.add_apply, inc, ← map_add]
  apply congrArg f
  funext b
  have e₁ (u : H) : u + b + (u + a) = a + b := by
    rw [add_add_add_comm, twice, zero_add, add_comm]
  have e₂ : h + d + b + (h + a) = a + b + d := by
    rw [show h + d + b + (h + a) = h + b + (h + a) + d from by ac_rfl, e₁]
  have e₃ : h + b + (h + d + a) = a + b + d := by
    rw [show h + b + (h + d + a) = h + b + (h + a) + d from by ac_rfl, e₁]
  have e₄ : (h + b) r + (h + d + b) r = d r := by
    change (h + b + (h + d + b)) r = _
    rw [add_add_add_comm, twice, add_zero, ← add_assoc, twice, zero_add]
  simp only [Pi.add_apply, row, e₁, e₂, e₃] at e₄ ⊢
  rw [add_comm ((h r + b r) * gate r (a + b + d)), add_add_add_comm, ← add_mul,
    ← add_mul, add_comm (h r + d r + b r) (h r + b r), e₄, ← mul_add]

private theorem word_fourth (l : List A) (hl : weight (shift l) < 1 / 2) : word l ^ 4 = 1 := by
  let d := shift l
  let w := word l
  have sq (p : State) : (w (w p)).val.1 = p.val.1 := by
    rw [word_shift, word_shift, add_assoc, twice, add_zero]
  have out (r : ℝ) (p : State) :
      (w (w (w (w p)))).val.2.1 r = p.val.2.1 r ∧
      (w (w (w (w p)))).val.2.2 r = p.val.2.2 r := by
    obtain ⟨f, k, hf, e⟩ := word_action l r
    let read (h : H) (v : H → Bit) := f (fun a ↦ v (h + a))
    have plus (h : H) (v u : H → Bit) : read h (v + u) = read h v + read h u :=
      map_add f (fun a ↦ v (h + a)) (fun a ↦ u (h + a))
    let delta (h : H) := inc f r h + inc f r (h + d)
    let z (h : H) (v : H → Bit) := read h v + read (h + d) v +
      (k h + read (h + d) (inc f r h) + k (h + d))
    have same (h : H) (v : H → Bit) : z h (v + delta h) = z h v := by
      have hc : read h (delta h) + read (h + d) (delta h) = 0 := cross_cancel hf r h d hl
      dsimp only [z]
      rw [plus h v, plus (h + d) v, add_add_add_comm (read h v) (read h (delta h)), hc, add_zero]
    have sv (u : State) : (w (w u)).val.2.1 r = u.val.2.1 r + delta u.val.1 := by
      rw [(e (w u)).1, (e u).1, word_shift, add_assoc]
    have sz (u : State) : (w (w u)).val.2.2 r = u.val.2.2 r + z u.val.1 (u.val.2.1 r) := by
      rw [(e (w u)).2, (e u).2, (e u).1, word_shift]
      change u.val.2.2 r + read u.val.1 (u.val.2.1 r) + k u.val.1 +
        read (u.val.1 + d) (u.val.2.1 r + inc f r u.val.1) + k (u.val.1 + d) = _
      rw [plus]
      dsimp only [z]
      ac_rfl
    constructor
    · rw [sv, sv, sq, add_assoc, show delta p.val.1 + delta p.val.1 = 0 from
        funext fun b ↦ CharTwo.add_self_eq_zero (delta p.val.1 b), add_zero]
    · rw [sz, sz, sq, sv, same, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  apply Equiv.Perm.ext
  intro p
  rw [show 4 = 2 + 2 from rfl, pow_add, pow_two]
  exact Subtype.ext (Prod.ext ((sq (w (w p))).trans (sq p)) (Prod.ext
    (funext fun r ↦ (out r p).1) (funext fun r ↦ (out r p).2)))

private def lo : A := ⟨-1, le_rfl, by norm_num⟩
private def hi : A := ⟨1, by norm_num, le_rfl⟩
private def idle : A := ⟨0, by norm_num, by norm_num⟩

private theorem bad_fourth : word [lo, hi] ^ 4 ≠ 1 := by
  let w := word [lo, hi]
  let r : ℝ := 1 / 2
  have he : step 1 r = 1 := ite_eq_left (by dsimp [r]; norm_num)
  have hg : gate r (step 1) = 1 := ite_eq_left (by rw [weight_one]; dsimp [r]; norm_num)
  have e (p : State) : (w p).val.1 = p.val.1 + step 1 ∧
      (w p).val.2.1 r = (fun b ↦ p.val.2.1 r b + row r (p.val.1 + step 1) b) ∧
      (w p).val.2.2 r = p.val.2.2 r + p.val.2.1 r (p.val.1 + step 1) := by
    change (act lo (act hi p.val)).1 = _ ∧ (act lo (act hi p.val)).2.1 r = _ ∧
      (act lo (act hi p.val)).2.2 r = _
    simp [act, lo, hi, step_nonpos (show (-1 : ℝ) ≤ 0 by norm_num), he]
  intro h
  have hz : (w (w (w (w origin)))).val.2.2 r = 0 := by
    rw [show w (w (w (w origin))) = (word [lo, hi] ^ 4) origin from by
      rw [show 4 = 2 + 2 from rfl, pow_add, pow_two]; rfl, h]
    rfl
  simp only [fun p ↦ (e p).2.2, fun p ↦ (e p).2.1, fun p ↦ (e p).1] at hz
  simp [origin, twice, row, gate_zero, he, hg, CharTwo.add_self_eq_zero] at hz

private theorem idle_gen : gen idle = 1 := by
  apply Equiv.Perm.ext
  intro p
  apply Subtype.ext
  change act idle p.val = p.val
  simp [act, idle, step_nonpos (le_refl (0 : ℝ))]

private theorem word_append (l m : List A) : word (l ++ m) = word l * word m := by
  simp [word]

private theorem word_reverse (l : List A) : word l.reverse = (word l)⁻¹ := by
  have inv (t : A) : (gen t)⁻¹ = gen t := rfl
  induction l with
  | nil => simp [word]
  | cons t l ih =>
    rw [List.reverse_cons, word_append, ih]
    change (word l)⁻¹ * (gen t * 1) = (gen t * word l)⁻¹
    rw [mul_one, mul_inv_rev, inv]

private def generated : Subgroup (Equiv.Perm State) where
  carrier := range word
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨l, rfl⟩ ⟨m, rfl⟩
    exact ⟨_, word_append l m⟩
  inv_mem' := by
    rintro _ ⟨l, rfl⟩
    exact ⟨_, word_reverse l⟩

private abbrev G := ↥generated
private def chart (n : ℕ) (p : Cube n) : G := ⟨word (List.ofFn p), _, rfl⟩
private def stage (n : ℕ) := range (chart n)

@[instance_reducible] private def wordTopology : TopologicalSpace G :=
  ⨆ n, TopologicalSpace.coinduced (chart n) inferInstance

attribute [local instance] wordTopology

private theorem chart_open {s : Set G} : IsOpen s ↔ ∀ n, IsOpen (chart n ⁻¹' s) := by
  exact isOpen_iSup_iff.trans (forall_congr' fun _ ↦ isOpen_coinduced)

private theorem chart_cont (n : ℕ) : Continuous (chart n) :=
  continuous_def.mpr fun _ hs ↦ chart_open.mp hs n

private theorem stage_mono : Monotone stage := by
  apply monotone_nat_of_le_succ
  rintro n _ ⟨p, rfl⟩
  refine ⟨Fin.cons idle p, Subtype.ext ?_⟩
  simp [chart, List.ofFn_succ, word, idle_gen]

private theorem stage_cover : ⋃ n, stage n = univ := by
  apply eq_univ_of_forall
  rintro ⟨_, l, rfl⟩
  exact mem_iUnion.mpr ⟨l.length, l.get, Subtype.ext (congrArg word (List.ofFn_get l))⟩

private theorem chart_controlled {X : Type} [TopologicalSpace X] {n : ℕ} {f : X → Cube n}
    (hf : Continuous f) (p : State) : Controlled fun x ↦ ((chart n (f x)).val p).val := by
  induction n with
  | zero =>
    simp only [chart, List.ofFn_zero]
    exact p.property X
  | succ n ih =>
    simp only [chart, List.ofFn_succ, word_cons]
    exact (ih (f := fun x i ↦ f x i.succ) (continuous_pi fun i ↦
      (continuous_apply i.succ).comp hf)).act ((continuous_apply 0).comp hf)

private theorem chart_eq_closed (m n : ℕ) :
    IsClosed {p : Cube m × Cube n | chart m p.1 = chart n p.2} := by
  have e : {p : Cube m × Cube n | chart m p.1 = chart n p.2} =
      ⋂ s : State, {p | ((chart m p.1).val s).val = ((chart n p.2).val s).val} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h s ↦ by rw [h], fun h ↦ Subtype.ext (Equiv.Perm.ext fun s ↦ Subtype.ext (h s))⟩
  rw [e]
  exact isClosed_iInter fun s ↦ (chart_controlled continuous_fst s).closed
    (chart_controlled continuous_snd s)

private theorem chart_closed (n : ℕ) : IsClosedMap (chart n) := by
  intro C hC
  apply isOpen_compl_iff.mp
  apply chart_open.mpr
  intro m
  rw [preimage_compl, isOpen_compl_iff]
  have h : chart m ⁻¹' (chart n '' C) = Prod.fst ''
      ({p : Cube m × Cube n | chart m p.1 = chart n p.2} ∩ (univ ×ˢ C)) := by
    ext x
    constructor
    · rintro ⟨y, hy, e⟩
      exact ⟨(x, y), ⟨e.symm, trivial, hy⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨e, _, hy⟩, rfl⟩
      exact ⟨y, hy, e.symm⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace _ ((chart_eq_closed m n).inter (isClosed_univ.prod hC))

private structure Box (W : Set (G × G)) (n : ℕ) where
  left : Set G
  right : Set G
  cl : IsClosed left
  cr : IsClosed right
  sl : left ⊆ stage n
  sr : right ⊆ stage n
  rect : left ×ˢ right ⊆ W

private def Thickens (n : ℕ) (s t : Set G) : Prop :=
  s ⊆ t ∧ ∃ U : Set G, IsOpen U ∧ s ⊆ U ∧ U ∩ stage n ⊆ t

private theorem thicken {n : ℕ} {s : Set G} (hs : s ⊆ stage n) {U : Set (Cube n)}
    (ho : IsOpen U) (hu : chart n ⁻¹' s ⊆ U) : Thickens n s (chart n '' closure U) := by
  refine ⟨?_, (chart n '' Uᶜ)ᶜ, (chart_closed n _ ho.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · intro g hg
    obtain ⟨x, rfl⟩ := hs hg
    exact ⟨x, subset_closure (hu hg), rfl⟩
  · rintro g hg ⟨x, hx, rfl⟩
    exact hx (hu hg)
  · rintro _ ⟨hg, x, rfl⟩
    exact ⟨x, subset_closure (by by_contra h; exact hg ⟨x, h, rfl⟩), rfl⟩

private theorem next_box {W : Set (G × G)} {n : ℕ} (b : Box W n)
    (hw : IsOpen (Prod.map (chart (n + 1)) (chart (n + 1)) ⁻¹' W)) :
    ∃ c : Box W (n + 1), Thickens (n + 1) b.left c.left ∧ Thickens (n + 1) b.right c.right := by
  have hl := (b.cl.preimage (chart_cont (n + 1))).isCompact
  have hr := (b.cr.preimage (chart_cont (n + 1))).isCompact
  obtain ⟨U, V, hu, hv, hlU, hrV, hUV⟩ := generalized_tube_lemma hl hr hw
    (fun _ h ↦ b.rect ⟨h.1, h.2⟩)
  obtain ⟨P, hp, hlP, hPU, _⟩ := exists_open_between_and_isCompact_closure hl hu hlU
  obtain ⟨Q, hq, hrQ, hQV, _⟩ := exists_open_between_and_isCompact_closure hr hv hrV
  have hs := stage_mono (Nat.le_succ n)
  refine ⟨⟨_, _, chart_closed _ _ isClosed_closure, chart_closed _ _ isClosed_closure,
    image_subset_range _ _, image_subset_range _ _, ?_⟩,
    thicken (b.sl.trans hs) hp hlP, thicken (b.sr.trans hs) hq hrQ⟩
  rintro ⟨_, _⟩ ⟨⟨p, h₁, rfl⟩, ⟨q, h₂, rfl⟩⟩
  exact hUV (show (p, q) ∈ U ×ˢ V from ⟨hPU h₁, hQV h₂⟩)

private theorem open_union {s : ℕ → Set G} (q : ℕ)
    (h : ∀ n, Thickens (q + (n + 1)) (s n) (s (n + 1))) : IsOpen (⋃ n, s n) := by
  have hm : Monotone s := monotone_nat_of_le_succ fun n ↦ (h n).1
  apply chart_open.mpr
  intro m
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp (show chart m x ∈ ⋃ i, s i from hx)
  obtain ⟨U, ho, hs, ht⟩ := (h (max m n)).2
  apply mem_of_superset ((ho.preimage (chart_cont m)).mem_nhds
    (show x ∈ chart m ⁻¹' U from hs (hm (le_max_right _ _) hn)))
  intro y hy
  exact mem_iUnion.mpr ⟨_, ht ⟨hy, stage_mono (by omega : m ≤ q + (max m n + 1)) ⟨y, rfl⟩⟩⟩

-- This gives both separation (apply it to the complement of the diagonal) and the
-- continuity of multiplication, without assuming the quotient Hausdorff in advance.
private theorem product_open {W : Set (G × G)}
    (hw : ∀ n, IsOpen (Prod.map (chart n) (chart n) ⁻¹' W)) : IsOpen W := by
  have sing (g : G) : IsClosed ({g} : Set G) := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (stage_cover.ge (mem_univ g))
    obtain ⟨x, rfl⟩ := hn
    simpa only [image_singleton] using chart_closed n _ (isClosed_singleton (x := x))
  apply isOpen_prod_iff.mpr
  intro x y hxy
  obtain ⟨i, hi⟩ := mem_iUnion.mp (stage_cover.ge (mem_univ x))
  obtain ⟨j, hj⟩ := mem_iUnion.mp (stage_cover.ge (mem_univ y))
  let q := max i j
  let init : Box W (q + 0) := ⟨{x}, {y}, sing x, sing y,
    singleton_subset_iff.mpr (stage_mono (le_max_left i j) hi),
    singleton_subset_iff.mpr (stage_mono (le_max_right i j) hj),
    by simpa only [singleton_prod_singleton, singleton_subset_iff] using hxy⟩
  let B : (n : ℕ) → Box W (q + n) := Nat.rec init (fun _ b ↦ (next_box b (hw _)).choose)
  have grow (n : ℕ) := (next_box (B n) (hw _)).choose_spec
  refine ⟨⋃ n, (B n).left, ⋃ n, (B n).right, open_union q (fun n ↦ (grow n).1),
    open_union q (fun n ↦ (grow n).2), mem_iUnion.mpr ⟨0, mem_singleton x⟩,
    mem_iUnion.mpr ⟨0, mem_singleton y⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  obtain ⟨u, hu⟩ := mem_iUnion.mp ha
  obtain ⟨v, hv⟩ := mem_iUnion.mp hb
  have ml : Monotone fun n ↦ (B n).left := monotone_nat_of_le_succ fun n ↦ (grow n).1.1
  have mr : Monotone fun n ↦ (B n).right := monotone_nat_of_le_succ fun n ↦ (grow n).2.1
  exact (B (max u v)).rect ⟨ml (le_max_left u v) hu, mr (le_max_right u v) hv⟩

private theorem separated : T2Space G := by
  have h : IsOpen {p : G × G | p.1 ≠ p.2} := product_open fun n ↦
    (chart_eq_closed n n).isOpen_compl
  constructor
  intro x y hxy
  obtain ⟨U, V, hu, hv, hx, hy, hd⟩ := isOpen_prod_iff.mp h x y hxy
  exact ⟨U, V, hu, hv, hx, hy, disjoint_left.mpr fun z hz hz' ↦
    hd (show (z, z) ∈ U ×ˢ V from ⟨hz, hz'⟩) rfl⟩

private theorem connected : ConnectedSpace G := by
  have : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  rw [connectedSpace_iff_univ]
  refine ⟨⟨1, trivial⟩, ?_⟩
  rw [← stage_cover]
  apply isPreconnected_iUnion
  · exact ⟨chart 0 (fun _ ↦ idle), mem_iInter.mpr fun n ↦
      stage_mono (Nat.zero_le n) ⟨_, rfl⟩⟩
  · exact fun n ↦ isPreconnected_range (chart_cont n)

private theorem chart_mul (n : ℕ) :
    Continuous fun p : Cube n × Cube n ↦ chart n p.1 * chart n p.2 := by
  apply ((chart_cont (n + n)).comp (Fin.continuous_append n n)).congr
  intro p
  apply Subtype.ext
  change word (List.ofFn (Fin.append p.1 p.2)) = word (List.ofFn p.1) * word (List.ofFn p.2)
  rw [List.ofFn_fin_append, word_append]

private theorem topological : IsTopologicalGroup G := by
  have : ContinuousMul G := by
    constructor
    apply continuous_def.mpr
    intro U ho
    exact product_open fun n ↦ ho.preimage (chart_mul n)
  have hgen : Continuous fun t : A ↦ chart 1 (fun _ ↦ t) :=
    (chart_cont 1).comp (continuous_pi fun _ ↦ continuous_id)
  refine { continuous_inv := continuous_iSup_dom.mpr fun n ↦ continuous_coinduced_dom.mpr ?_ }
  change Continuous fun x : Cube n ↦ (chart n x)⁻¹
  induction n with
  | zero =>
    exact continuous_of_discreteTopology
  | succ n ih =>
    have ht : Continuous fun p : Cube (n + 1) ↦ fun i : Fin n ↦ p i.succ :=
      continuous_pi fun i ↦ continuous_apply _
    apply ((ih.comp ht).mul (hgen.comp (continuous_apply 0))).congr
    intro p
    apply Subtype.ext
    simp [chart, Function.comp_def, word, List.ofFn_succ,
      show ∀ t, (gen t)⁻¹ = gen t from fun _ ↦ rfl]

private def small : Set G := {g | weight (g.val origin).val.1 < 1 / 2}

private theorem small_open : IsOpen small := by
  apply chart_open.mpr
  intro n
  exact isOpen_lt (chart_controlled (n := n) continuous_id origin).shifts.continuous
    continuous_const

private theorem small_one : (1 : G) ∈ small := by
  change weight 0 < 1 / 2
  rw [weight_zero]
  norm_num

private theorem small_fourth (g : G) (hg : g ∈ small) : g ^ 4 = 1 := by
  obtain ⟨_, l, rfl⟩ := g
  exact Subtype.ext (word_fourth l hg)

@[expose] public section

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 18.71 (J. Mycielski). UnsolvedMath record
UM-00701500 (`KOU-18.71`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`W` is an element of the free group on `x, y`, evaluated by `FreeGroup.lift`; the open subset is
nonempty (an empty one makes the hypothesis vacuous). Topological groups are taken Hausdorff: this
only weakens the claim, so its refutation is the stronger statement, and the resolving group is
Hausdorff.
-/

/-- **Local word identities in connected groups (Kourovka 18.71).** The statement that for every
connected Hausdorff topological group $G$ and every word $W(x, y)$ in the free group on two
generators $x$, $y$, if $W(a, b) = 1$ for all $(a, b)$ in some nonempty open subset of $G \times G$,
then $W(a, b) = 1$ for all $a, b \in G$.

The problem is posed for connected topological groups; here they are also taken to be Hausdorff,
which weakens the statement. -/
def localWordIdentityHoldsGlobally : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    ConnectedSpace G → ∀ (W : FreeGroup (Fin 2)) (U : Set (G × G)), IsOpen U → U.Nonempty →
      (∀ p ∈ U, FreeGroup.lift ![p.1, p.2] W = 1) → ∀ x y : G, FreeGroup.lift ![x, y] W = 1

/--
**Local word identities need not hold globally in connected groups.** There are a connected
Hausdorff topological group $G$, a word $W(x, y)$ in the free group on two generators $x$, $y$ and
a nonempty open subset $U$ of $G \times G$ such that $W(a, b) = 1$ for all $(a, b) \in U$ but
$W(a, b) \ne 1$ for some $a, b \in G$. This answers Kourovka Notebook Problem 18.71 in the
negative.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved
Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem
18.71 (J. Mycielski); resolution: I. N. Zyabrev and E. A. Reznichenko, On identities in connected
topological groups, preprint, arXiv:2406.05203 (2024), abstract: a connected (indeed path-connected)
Hausdorff topological group in which, for an odd n, the identity x^n = e holds in some neighbourhood
of the identity but not in the whole group; the Kourovka Notebook (21st issue) marks 18.71 solved
(odd n > 10^10), https://arxiv.org/abs/2406.05203.
-/
theorem localWordIdentityHoldsGlobally_refuted : ¬ localWordIdentityHoldsGlobally := by
  intro h
  have := separated
  have := topological
  let g : G := ⟨word [lo, hi], _, rfl⟩
  have e := h G connected (FreeGroup.of 0 ^ 4) (small ×ˢ univ) (small_open.prod isOpen_univ)
    ⟨(1, 1), small_one, mem_univ _⟩ (fun p hp ↦ by
      rw [map_pow, FreeGroup.lift_apply_of]
      exact small_fourth p.1 hp.1) g 1
  rw [map_pow, FreeGroup.lift_apply_of] at e
  exact bad_fourth (congrArg Subtype.val (show g ^ 4 = 1 from e))

end

end MathlibExt.GroupTheory.LocalWordIdentityConnectedGroupKourovka18Problem71Wanted
