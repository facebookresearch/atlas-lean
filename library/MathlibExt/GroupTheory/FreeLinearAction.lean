/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FinitePartialAction
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Module

/-!
# Solving an equation along a primitive cyclic word

Adjoin one polygon of fresh coordinates. The last edge returns with a prescribed multiplier
and translation. A trajectory using a new coordinate must run around the polygon in one direction.
Primitivity rules out parallel tracks, and cyclic reduction rules out opposite tracks. Subtracting
a scaled trajectory from its shift by a lap would therefore give an old trajectory, forcing an
old solution of the requested equation.
-/

@[expose] public section

noncomputable section

namespace FreeLinearAction

variable {d : ℕ}

/-- A labeling of `ZMod d` with no adjacent inverse letters and no nonzero translation symmetry.
For `d ≠ 0`, this is a cyclically reduced word with no nonidentity rotational symmetry. -/
structure Cycle (d : ℕ) where
  w : ZMod d → Letter
  red (i) : w (i + 1) ≠ rev (w i)
  primitive (j) : (∀ i, w (j + i) = w i) → j = 0

/-- For `d ≠ 0`, read one lap in time order starting at zero. For `d = 0`, return `[]`. -/
def Cycle.word (C : Cycle d) := List.ofFn fun i : Fin d => C.w (i.val : ZMod d)

namespace Cycle

variable (C : Cycle d) (N : ℕ) (z : K) (v : V)

private def pt (i : ZMod d) : V := Finsupp.single (N + i.val) 1

private def coeff (x : V) (i : ZMod d) : K := x (N + i.val)

private def wt (i : ZMod d) : K := if i + 1 = 0 then z else 1

private def dst (i : ZMod d) : V :=
  if i + 1 = 0 then z • pt N (0 : ZMod d) + v else pt N (i + 1)

-- On an inverse traversal of the closing edge, subtract the contribution of the translation
-- before reading the old coordinates.
private def oldPart (a : Letter) (x : V) : V :=
  x.filter (· < N) - if a = rev (C.w (-1)) then (x N / z) • v else 0

private structure Side (a : Letter) (x y : V) : Prop where
  bound : Below (N + d) x
  allowed (i : ZMod d) : coeff N x i ≠ 0 → a = C.w i ∨ a = rev (C.w (i - 1))
  step (i : ZMod d) : a = C.w i → coeff N y (i + 1) = wt z i * coeff N x i

private def turn (E : Graph) : Graph := fun a x y =>
  Side C N z a x y ∧ Side C N z (rev a) y x ∧ E a (oldPart C N z v a x) (oldPart C N z v (rev a) y)

variable {C N z v} {E : Graph} {a : Letter} {x y u q : V}

private theorem wt_ne (hz : z ≠ 0) (i : ZMod d) : wt z i ≠ 0 := by
  unfold wt
  split <;> simp [hz]

private theorem coeff_pt [NeZero d] (N : ℕ) (i j : ZMod d) :
    coeff N (pt N i) j = if i = j then 1 else 0 := by
  simp [coeff, pt, Finsupp.single_apply, (ZMod.val_injective d).eq_iff]

private theorem coeff_dst [NeZero d] (hv : Below N v) (z : K) (i j : ZMod d) :
    coeff N (dst N z v i) j = if i + 1 = j then wt z i else 0 := by
  by_cases h : i + 1 = 0
  · rw [dst, ite_eq_left h]
    change z * coeff N (pt N (0 : ZMod d)) j + coeff N v j = _
    rw [coeff_pt, show coeff N v j = 0 from hv _ (Nat.le_add_right ..)]
    simp [wt, h, mul_ite]
  · rw [dst, ite_eq_right h, coeff_pt, wt, ite_eq_right h]

private theorem coeff_zero (hx : Below N x) (i : ZMod d) : coeff N x i = 0 :=
  hx _ (Nat.le_add_right ..)

private theorem below_of_coeff (h : Below (N + d) x)
    (hc : ∀ i : ZMod d, coeff N x i = 0) : Below N x := by
  intro j hj
  by_cases h' : N + d ≤ j
  · exact h j h'
  have e := hc ((j - N : ℕ) : ZMod d)
  rwa [coeff, ZMod.val_natCast_of_lt (by omega), Nat.add_sub_of_le hj] at e

private theorem oldPart_eq (hx : Below N x) (C : Cycle d) (z : K) (v : V) (a : Letter) :
    oldPart C N z v a x = x := by
  have hf : x.filter (· < N) = x := (Finsupp.filter_eq_self_iff _ _).mpr fun i hi =>
    lt_of_not_ge fun hn => hi (hx i hn)
  simp [oldPart, hf, hx N le_rfl]

private theorem Side.old (hx : Below N x) (hy : Below N y) : Side C N z a x y :=
  ⟨hx.mono (Nat.le_add_right ..), fun i hi => (hi (coeff_zero hx i)).elim,
    fun i _ => by rw [coeff_zero hx, coeff_zero hy, mul_zero]⟩

private theorem le_turn (h : Linear E) (hb : Bounded E N) : E ≤ turn C N z v E := by
  intro a x y e
  have hx := hb e
  have hy := hb (h.flip e)
  exact ⟨.old hx hy, .old hy hx, by rwa [oldPart_eq hx, oldPart_eq hy]⟩

private theorem Side.add (h : Side C N z a x y) (g : Side C N z a u q) :
    Side C N z a (x + u) (y + q) := by
  refine ⟨h.bound.add g.bound, fun i hi => ?_, fun i hi => ?_⟩
  · by_cases he : coeff N x i = 0
    · apply g.allowed i
      exact fun hu => hi (by change coeff N x i + coeff N u i = 0; rw [he, hu, add_zero])
    · exact h.allowed i he
  · change coeff N y _ + coeff N q _ = _ * (coeff N x _ + coeff N u _)
    rw [h.step i hi, g.step i hi, mul_add]

private theorem Side.smul (h : Side C N z a x y) (c : K) : Side C N z a (c • x) (c • y) := by
  refine ⟨h.bound.smul c, fun i hi => h.allowed i ?_, fun i hi => ?_⟩
  · exact right_ne_zero_of_mul (show c * coeff N x i ≠ 0 from hi)
  · change c * coeff N y _ = _ * (c * coeff N x _)
    rw [h.step i hi, mul_left_comm]

private theorem oldPart_add (C : Cycle d) (N : ℕ) (z : K) (v : V) (a : Letter) (x y : V) :
    oldPart C N z v a (x + y) = oldPart C N z v a x + oldPart C N z v a y := by
  simp only [oldPart, Finsupp.filter_add, Finsupp.add_apply, add_div, add_smul]
  split <;> abel

private theorem oldPart_smul (C : Cycle d) (N : ℕ) (z : K) (v : V) (a : Letter) (x : V) (c : K) :
    oldPart C N z v a (c • x) = c • oldPart C N z v a x := by
  simp only [oldPart, Finsupp.filter_smul, Finsupp.smul_apply, smul_eq_mul, smul_sub]
  split <;> simp [smul_smul, mul_div_assoc]

private theorem turn_flip (h : Linear E) (e : turn C N z v E a x y) : turn C N z v E (rev a) y x :=
  ⟨e.2.1, by simpa using e.1, by simpa using h.flip e.2.2⟩

private theorem old_target (hz : z ≠ 0) (e : turn C N z v E a x y) (hx : Below N x) :
    Below N y := by
  apply below_of_coeff e.2.1.bound
  intro i
  by_contra hn
  rcases e.2.1.allowed i hn with ha | ha
  · have he := e.2.1.step i ha
    rw [coeff_zero hx] at he
    exact (mul_ne_zero (wt_ne hz i) hn) he.symm
  · have he := e.1.step (i - 1) (by simpa using congrArg rev ha)
    rw [sub_add_cancel, coeff_zero hx, mul_zero] at he
    exact hn he

private theorem old_edge (hz : z ≠ 0) (e : turn C N z v E a x y) (hx : Below N x) : E a x y := by
  simpa only [oldPart_eq hx, oldPart_eq (old_target hz e hx)] using e.2.2

private theorem turn_linear (h : Linear E) (hb : Bounded E N) (hz : z ≠ 0) :
    Linear (turn C N z v E) := by
  refine ⟨fun a => le_turn h hb a _ _ (h.zero a), fun e => turn_flip h e, ?_, ?_,
    fun e => h.ker (old_edge hz e fun _ _ => rfl)⟩
  · intro a x y u q e g
    refine ⟨e.1.add g.1, e.2.1.add g.2.1, ?_⟩
    rw [oldPart_add, oldPart_add]
    exact h.add e.2.2 g.2.2
  · intro a x y c e
    exact ⟨e.1.smul c, e.2.1.smul c, by rw [oldPart_smul, oldPart_smul]; exact h.smul c e.2.2⟩

variable [NeZero d]

private theorem pt_bound (N : ℕ) (i : ZMod d) : Below (N + d) (pt N i) := by
  intro t ht
  have := i.val_lt
  exact Finsupp.single_eq_of_ne (by omega)

private theorem dst_bound (hv : Below N v) (z : K) (i : ZMod d) : Below (N + d) (dst N z v i) := by
  unfold dst
  split
  · exact ((pt_bound N (0 : ZMod d)).smul z).add (hv.mono (Nat.le_add_right ..))
  · exact pt_bound N (i + 1)

private theorem old_pt (C : Cycle d) (N : ℕ) (z : K) (v : V) (i : ZMod d) :
    oldPart C N z v (C.w i) (pt N i) = 0 := by
  have hf : (pt N i).filter (· < N) = 0 := Finsupp.filter_single_of_neg _ (by omega)
  by_cases hi : i = 0
  · subst i
    have hr := C.red (-1)
    rw [neg_add_cancel] at hr
    simp [oldPart, hf, hr]
  · have hn : i.val ≠ 0 := fun he => hi (by simpa [he] using (ZMod.natCast_zmod_val i).symm)
    simp [oldPart, hf, show pt N i N = 0 from Finsupp.single_eq_of_ne (by omega)]

private theorem old_dst (C : Cycle d) (hv : Below N v) (hz : z ≠ 0) (i : ZMod d) :
    oldPart C N z v (rev (C.w i)) (dst N z v i) = 0 := by
  unfold dst
  split
  next hi =>
    have hf : (pt N (0 : ZMod d)).filter (· < N) = 0 :=
      Finsupp.filter_single_of_neg _ (by omega)
    have hfv : v.filter (· < N) = v := (Finsupp.filter_eq_self_iff _ _).mpr fun j hj =>
      lt_of_not_ge fun hn => hj (hv j hn)
    have hneg : i = -1 := eq_neg_of_add_eq_zero_left hi
    simp [oldPart, Finsupp.filter_add, Finsupp.filter_smul, hf, hfv, hneg, hv N le_rfl,
      show pt N (0 : ZMod d) N = 1 by simp [pt], hz]
  next hi =>
    have hf : (pt N (i + 1)).filter (· < N) = 0 := Finsupp.filter_single_of_neg _ (by omega)
    have hn : (i + 1).val ≠ 0 := fun he => hi ((ZMod.natCast_zmod_val (i + 1)).symm.trans
      (by rw [he, Nat.cast_zero]))
    simp [oldPart, hf, show pt N (i + 1) N = 0 from Finsupp.single_eq_of_ne (by omega)]

private theorem polygon_edge (C : Cycle d) (h : Linear E) (hv : Below N v) (hz : z ≠ 0)
    (i : ZMod d) : turn C N z v E (C.w i) (pt N i) (dst N z v i) := by
  refine ⟨⟨pt_bound N i, ?_, ?_⟩, ⟨dst_bound hv z i, ?_, ?_⟩, ?_⟩
  · intro j hj
    rw [coeff_pt] at hj
    split at hj
    · exact .inl (by congr)
    · contradiction
  · intro j _
    by_cases he : i = j <;> simp [coeff_dst hv, coeff_pt, he]
  · intro j hj
    rw [coeff_dst hv] at hj
    split at hj
    next he => exact .inr (by rw [← he, add_sub_cancel_right])
    · contradiction
  · intro j hj
    have h₁ : i ≠ j + 1 := fun e => C.red j (by rw [← e, ← hj, rev_rev])
    have h₂ : i + 1 ≠ j := fun e => C.red i (by rw [e, hj])
    rw [coeff_pt, coeff_dst hv, ite_eq_right h₁, ite_eq_right h₂, mul_zero]
  · rw [old_pt, old_dst C hv hz]
    exact h.zero _

end Cycle

/-- Read a finite segment of a trajectory as a path. -/
private theorem path_of_steps {E : Graph} (n : ℕ) (a : ℕ → Letter) (u : ℕ → V)
    (h : ∀ i < n, E (a i) (u i) (u (i + 1))) :
    Path E (List.ofFn fun i : Fin n => a i.val) (u 0) (u n) := by
  induction n generalizing a u with
  | zero => simp [Path]
  | succ n ih =>
    rw [List.ofFn_succ, Path]
    exact ⟨u 1, h 0 (by omega), ih (fun i => a (i + 1)) (fun i => u (i + 1))
      fun i hi => h (i + 1) (by omega)⟩

namespace Cycle

variable [NeZero d] {C : Cycle d} {N : ℕ} {z : K} {v : V} {E : Graph}

private theorem lap (C : Cycle d) (h : Linear E) (hv : Below N v) (hz : z ≠ 0) :
    Path (turn C N z v E) C.word (pt N (0 : ZMod d)) (z • pt N (0 : ZMod d) + v) := by
  let u (i : ℕ) := if i = d then z • pt N (0 : ZMod d) + v else pt N (i : ZMod d)
  have he (i : ℕ) (hi : i < d) : turn C N z v E (C.w i) (u i) (u (i + 1)) := by
    have hiff : (i : ZMod d) + 1 = 0 ↔ i + 1 = d := by
      rw [← Nat.cast_add_one, ZMod.natCast_eq_zero_iff]
      exact ⟨fun hd => le_antisymm hi (Nat.le_of_dvd (by omega) hd), fun he => he ▸ dvd_refl _⟩
    simpa [dst, u, hi.ne, hiff] using C.polygon_edge h hv hz (i : ZMod d)
  simpa [u, word, (NeZero.ne d).symm] using path_of_steps d (fun i => C.w i) u he

section Tracks

variable {b : ℤ → Letter} {u : ℤ → V}

omit [NeZero d] in
private theorem before (hb : Reduced b) (he : ∀ t, turn C N z v E (b t) (u t) (u (t + 1)))
    (t : ℤ) (i : ZMod d) (hi : coeff N (u t) i ≠ 0) (ha : b t = C.w i) :
    b (t - 1) = C.w (i - 1) ∧ coeff N (u (t - 1)) (i - 1) ≠ 0 := by
  have e := he (t - 1)
  rw [sub_add_cancel] at e
  have hn := hb (t - 1)
  rw [sub_add_cancel] at hn
  have hp : b (t - 1) = C.w (i - 1) := by
    rcases e.2.1.allowed i hi with h | h
    · exact (hn (ha.trans h.symm)).elim
    · simpa using congrArg rev h
  have hs := e.1.step (i - 1) hp
  rw [sub_add_cancel] at hs
  exact ⟨hp, right_ne_zero_of_mul (hs ▸ hi : wt z (i - 1) * coeff N (u (t - 1)) (i - 1) ≠ 0)⟩

omit [NeZero d] in
private theorem follow (hz : z ≠ 0) (hb : Reduced b)
    (he : ∀ t, turn C N z v E (b t) (u t) (u (t + 1))) (i : ZMod d)
    (hi : coeff N (u 0) i ≠ 0) (ha : b 0 = C.w i) (t : ℤ) :
    b t = C.w (i + (t : ZMod d)) ∧ coeff N (u t) (i + (t : ZMod d)) ≠ 0 := by
  induction t using Int.induction_on with
  | zero => simpa using And.intro ha hi
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc]
    have hn : coeff N (u (n + 1)) (i + ((↑n : ℤ) : ZMod d) + 1) ≠ 0 := by
      rw [(he n).1.step _ ih.1]
      exact mul_ne_zero (wt_ne hz _) ih.2
    refine ⟨?_, hn⟩
    rcases (he (n + 1)).1.allowed _ hn with h | h
    · exact h
    · rw [add_sub_cancel_right, ← ih.1] at h
      exact (hb _ h).elim
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc]
    exact before hb he _ _ ih.2 ih.1

private theorem no_reflection (C : Cycle d) (j : ZMod d)
    (he : ∀ i : ZMod d, C.w i = rev (C.w (j - i))) : False := by
  rcases Nat.even_or_odd j.val with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hj : j = (m : ZMod d) + m := by
      simpa only [hm, Nat.cast_add] using (ZMod.natCast_zmod_val j).symm
    have h := he m
    rw [hj, add_sub_cancel_right] at h
    exact rev_ne _ h.symm
  · have hj : j = (m : ZMod d) + (m + 1) := by
      simpa only [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, two_mul,
        add_assoc] using (ZMod.natCast_zmod_val j).symm
    have h := he ((m : ZMod d) + 1)
    rw [hj, add_sub_cancel_right] at h
    exact C.red _ h

private def backwards (b : ℤ → Letter) (t : ℤ) := rev (b (-t - 1))

private theorem back_reduced (hb : Reduced b) : Reduced (backwards b) := by
  intro t he
  simp only [backwards, rev_rev] at he
  apply hb (-(t + 1) - 1)
  rw [show -(t + 1) - 1 + 1 = -t - 1 by omega, he]

omit [NeZero d] in
private theorem back_edges (h : Linear E)
    (he : ∀ t, turn C N z v E (b t) (u t) (u (t + 1))) (t : ℤ) :
    turn C N z v E (backwards b t) (u (-t)) (u (-(t + 1))) := by
  have e := turn_flip h (he (-t - 1))
  rw [sub_add_cancel] at e
  rwa [show -(t + 1) = -t - 1 by omega]

omit [NeZero d] in
private theorem back_start (hb : Reduced b)
    (he : ∀ t, turn C N z v E (b t) (u t) (u (t + 1))) (i : ZMod d)
    (hi : coeff N (u 0) i ≠ 0) (ha : b 0 = rev (C.w (i - 1))) : backwards b 0 = C.w i := by
  have e := he (0 - 1)
  rw [sub_add_cancel] at e
  rw [backwards, neg_zero]
  rcases e.2.1.allowed i hi with h | h
  · exact h
  · have hn := hb (0 - 1)
    rw [sub_add_cancel, ha, h] at hn
    contradiction

-- Test *every* nonzero coordinate of the projected vector against the same label sequence.
private theorem only_zero (h : Linear E) (hz : z ≠ 0) (hb : Reduced b)
    (he : ∀ t, turn C N z v E (b t) (u t) (u (t + 1)))
    (hw : ∀ t, b t = C.w t) (j : ZMod d) (hj : coeff N (u 0) j ≠ 0) : j = 0 := by
  rcases (he 0).1.allowed j hj with ha | ha
  · apply C.primitive j
    intro i
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective i
    exact (follow hz hb he j hj ha t).1.symm.trans (hw t)
  · have hf := follow hz (back_reduced hb) (u := fun t => u (-t)) (back_edges h he) j
      (by simpa using hj) (back_start hb he j hj ha)
    exfalso
    apply no_reflection C (j - 1)
    intro i
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective i
    have hh := (hf (-t - 1)).1
    rw [backwards, show -(-t - 1) - 1 = t by omega, hw, Int.cast_sub, Int.cast_neg,
      Int.cast_one, show j + (-(t : ZMod d) - 1) = j - 1 - t by abel] at hh
    simpa using congrArg rev hh

omit [NeZero d] in
private theorem diff_path (h : Linear E) (hb : Bounded E N) (hz : z ≠ 0)
    (l : List Letter) (x y p q : V) (c : K) (h₁ : Path (turn C N z v E) l x y)
    (h₂ : Path (turn C N z v E) l p q) (hx : Below N (c • x - p)) :
    Path E l (c • x - p) (c • y - q) ∧ Below N (c • y - q) := by
  induction l generalizing x p with
  | nil =>
    rw [Path] at h₁ h₂ ⊢
    subst x p
    exact ⟨rfl, hx⟩
  | cons a l ih =>
    obtain ⟨s, hs, hs'⟩ := h₁
    obtain ⟨t, ht, ht'⟩ := h₂
    have lin := turn_linear (C := C) (v := v) h hb hz
    have e := lin.sub (lin.smul c hs) ht
    obtain ⟨hp, hq⟩ := ih s t hs' ht' (old_target hz e hx)
    exact ⟨⟨_, old_edge hz e hx, hp⟩, hq⟩

private theorem path_smul {E : Graph} (h : Linear E) (c : K) {l : List Letter} {p q : V}
    (hp : Path E l p q) : Path E l (c • p) (c • q) := by
  induction l generalizing p with
  | nil => rw [Path] at hp ⊢; rw [hp]
  | cons a l ih =>
    obtain ⟨r, hr, ht⟩ := hp
    exact ⟨_, h.smul c hr, ih ht⟩

omit [NeZero d] in
private theorem old_run (h : Stage E) (hz : z ≠ 0) (hb : Reduced b)
    (he : ∀ t, turn C N z v E (b t) (u t) (u (t + 1)))
    (hx : Below N (u 0)) : u 0 = 0 := by
  have hu (t : ℤ) : Below N (u t) := by
    induction t using Int.induction_on with
    | zero => exact hx
    | succ n ih => exact old_target hz (he n) ih
    | pred n ih =>
      have e := turn_flip h.toLinear (he (-(n : ℤ) - 1))
      rw [sub_add_cancel] at e
      exact old_target hz e ih
  exact h.free b u hb (fun t => old_edge hz (he t) (hu t)) 0

private theorem solve_from_run (h : Stage E) (hn : Bounded E N) (hv : Below N v) (hz : z ≠ 0)
    (hb : Reduced b) (he : ∀ t, turn C N z v E (b t) (u t) (u (t + 1)))
    (hw : ∀ t, b t = C.w t) (hc : coeff N (u 0) (0 : ZMod d) ≠ 0) :
    ∃ x, Path E C.word x (z • x + v) := by
  let p := pt N (0 : ZMod d)
  let c := coeff N (u 0) (0 : ZMod d)
  have hp : Below N (c • p - u 0) := by
    apply below_of_coeff (((pt_bound N (0 : ZMod d)).smul c).sub (he 0).1.bound)
    intro i
    change c * coeff N p i - coeff N (u 0) i = 0
    by_cases hi : i = 0
    · simp [p, c, hi, coeff_pt]
    · have hz' := not_ne_iff.mp (mt (only_zero h.toLinear hz hb he hw i) hi)
      simp [p, coeff_pt, Ne.symm hi, hz']
  have hu : Path (turn C N z v E) C.word (u 0) (u d) := by
    have hs (i : ℕ) (_ : i < d) : turn C N z v E (C.w i) (u i) (u ((i + 1 : ℕ) : ℤ)) := by
      simpa [hw] using he i
    simpa [word] using path_of_steps d (fun i => C.w i) (fun i => u i) hs
  obtain ⟨hr, hq⟩ := diff_path h.toLinear hn hz C.word _ _ _ _ c (C.lap h.toLinear hv hz) hu hp
  have hd : Below N (u d - z • u 0) := by
    convert ((hp.smul z).add (hv.smul c)).sub hq using 1
    dsimp [p]
    module
  let y := fun t : ℤ => u (t + d) - z • u t
  have ey (t : ℤ) : turn C N z v E (b t) (y t) (y (t + 1)) := by
    have et := he (t + d)
    rw [show t + (d : ℤ) + 1 = t + 1 + d by omega, hw, Int.cast_add, Int.cast_natCast,
      ZMod.natCast_self, add_zero, ← hw] at et
    have lin := turn_linear (C := C) (v := v) h.toLinear hn hz
    exact lin.sub et (lin.smul z (he t))
  have hy := old_run h hz hb ey (by simpa [y] using hd)
  have eq : u d = z • u 0 := sub_eq_zero.mp (by simpa [y] using hy)
  rw [eq] at hr
  refine ⟨c⁻¹ • (c • p - u 0), ?_⟩
  have hh := path_smul h.toLinear c⁻¹ hr
  rw [show c⁻¹ • (c • (z • p + v) - z • u 0) = z • (c⁻¹ • (c • p - u 0)) + v by
    rw [smul_sub, inv_smul_smul₀ hc, smul_sub, inv_smul_smul₀ hc]
    module] at hh
  exact hh

private theorem align (h : Stage E) (hn : Bounded E N) (hv : Below N v) (hz : z ≠ 0)
    (hb : Reduced b) (he : ∀ t, turn C N z v E (b t) (u t) (u (t + 1)))
    (j : ZMod d) (hj : coeff N (u 0) j ≠ 0) (ha : b 0 = C.w j) :
    ∃ x, Path E C.word x (z • x + v) := by
  obtain ⟨s, hs⟩ := ZMod.intCast_surjective (-j)
  have tr := follow hz hb he j hj ha
  have hs' : j + (s : ZMod d) = 0 := by rw [hs, add_neg_cancel]
  apply solve_from_run (C := C) (b := fun t => b (s + t)) (u := fun t => u (s + t)) h hn hv hz
  · intro t
    simpa only [add_assoc] using hb (s + t)
  · intro t
    simpa only [add_assoc] using he (s + t)
  · intro t
    rw [(tr (s + t)).1, Int.cast_add, ← add_assoc, hs', zero_add]
  · simpa only [add_zero, hs'] using (tr s).2

private theorem turn_free (h : Stage E) (hn : Bounded E N) (hv : Below N v) (hz : z ≠ 0)
    (miss : ¬∃ x, Path E C.word x (z • x + v)) : Free (turn C N z v E) := by
  have small (b : ℤ → Letter) (u : ℤ → V) (hb : Reduced b)
      (he : ∀ t, turn C N z v E (b t) (u t) (u (t + 1))) : Below N (u 0) := by
    apply below_of_coeff (he 0).1.bound
    intro i
    by_contra hi
    apply miss
    rcases (he 0).1.allowed i hi with ha | ha
    · exact align h hn hv hz hb he i hi ha
    · exact align h hn hv hz (back_reduced hb) (u := fun t => u (-t)) (back_edges h.toLinear he)
        i (by simpa using hi) (back_start hb he i hi ha)
  intro b u hb he
  apply h.free b u hb
  intro t
  apply old_edge hz (he t)
  have ht := small (fun s => b (t + s)) (fun s => u (t + s))
    (fun s => by simpa only [add_assoc] using hb (t + s))
    (fun s => by simpa only [add_assoc] using he (t + s))
  simpa only [add_zero] using ht

end Tracks

/-- Solve the affine equation for one primitive cycle without introducing a reduced trajectory.
The multiplier may be any nonzero scalar, not just a root of unity. -/
theorem solve (C : Cycle d) (h : Stage E) (hs : Reserve E) (hz : z ≠ 0) (v : V) :
    ∃ D, E ≤ D ∧ Stage D ∧ Reserve D ∧ ∃ x, Path D C.word x (z • x + v) := by
  by_cases miss : ∃ x, Path E C.word x (z • x + v)
  · exact ⟨E, le_rfl, h, hs, miss⟩
  obtain ⟨r, hr, i, j, k, hij, hik, hjk, hm⟩ := hs
  obtain ⟨m, hb, hv⟩ := h.enlarge v
  obtain ⟨n, hn⟩ := exists_below r
  let N := max m n
  have hN : Bounded E N := fun _ _ _ e => (hb e).mono (le_max_left ..)
  have hv' := hv.mono (le_max_left m n)
  have le : E ≤ turn C N z v E := le_turn h.toLinear hN
  refine ⟨_, le, ⟨turn_linear h.toLinear hN hz, ⟨N + d, fun _ _ _ e => e.1.bound⟩,
    turn_free h hN hv' hz miss⟩, ⟨r, hr.mono le, i, j, k, hij, hik, hjk, ?_⟩,
    _, C.lap h.toLinear hv' hz⟩
  exact fun l hl y e => hm l hl y (old_edge hz e (hn.mono (le_max_right ..)))

end Cycle

end FreeLinearAction
