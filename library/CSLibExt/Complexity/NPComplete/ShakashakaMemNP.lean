/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ShakashakaDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Membership of Shakashaka in NP

The verifier uses a table of cell options and a list of indices. Its geometric tests
allow real quantifiers over affine inequalities and bounded searches over those indices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Shakashaka

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

private abbrev Bits := List Bool

/-! ### Computations on arbitrary successful decodings -/

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def Reads (f : A → B) : Prop :=
  ∃ u : Bits → Bits, IsPolyTime u ∧ ∀ {s a}, bitDecode s = some a → bitDecode (u s) = some (f a)

private def Tests (P : A → Prop) : Prop :=
  ∃ u : Bits → Bool, IsPolyTime u ∧ ∀ {s a}, bitDecode s = some a → (u s = true ↔ P a)

private theorem input : Reads (fun a : A => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun h => h⟩

private theorem literal (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ => bitDecode_bitEncode b⟩

private theorem Reads.comp {g : B → C} {f : A → B} (hg : Reads g) (hf : Reads f) :
    Reads (fun a => g (f a)) := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  exact ⟨_, h.comp k, fun ha => d (e ha)⟩

private theorem Tests.comp {P : B → Prop} {f : A → B} (hP : Tests P) (hf : Reads f) :
    Tests (fun a => P (f a)) := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hP
  exact ⟨_, h.comp k, fun ha => d (e ha)⟩

private theorem left : Reads (fun z : A × B => z.1) :=
  ⟨_, polyFirstFrame, fun h => (decode_pair_fields h).1⟩

private theorem right : Reads (fun z : A × B => z.2) :=
  ⟨_, polyAfterFrame, fun h => (decode_pair_fields h).2⟩

private theorem pack {s t : Bits} {a : A} {b : B} (h : bitDecode s = some a)
    (k : bitDecode t = some b) : bitDecode (delimit s ++ t) = some (a, b) := by
  simp [bitDecode_prod_eq, undelimit_delimit, h, k]

private theorem Reads.pair {f : A → B} {g : A → C} (hf : Reads f) (hg : Reads g) :
    Reads (fun a => (f a, g a)) := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  exact ⟨_, polyPack h k, fun ha => pack (e ha) (d ha)⟩

variable {P Q : A → Prop} {j k : A → ℕ} {l : A → List B}

private theorem Tests.change (h : Tests P) (e : ∀ a, P a ↔ Q a) : Tests Q :=
  (show P = Q from funext fun a => propext (e a)) ▸ h

private theorem Tests.both (h : Tests P) (k : Tests Q) : Tests (fun a => P a ∧ Q a) := by
  obtain ⟨_, hp, ep⟩ := h
  obtain ⟨_, hq, eq⟩ := k
  exact ⟨_, IsPolyTime.combine Bool.and hp hq, fun ha =>
    Bool.and_eq_true_iff.trans (and_congr (ep ha) (eq ha))⟩

private theorem Tests.neg (h : Tests P) : Tests (fun a => ¬P a) := by
  obtain ⟨_, hp, ep⟩ := h
  exact ⟨_, polyNotB hp, fun ha => by simp [← ep ha]⟩

private theorem Tests.either (h : Tests P) (k : Tests Q) : Tests (fun a => P a ∨ Q a) :=
  (h.neg.both k.neg).neg.change fun _ => by tauto

private theorem Tests.imp (h : Tests P) (k : Tests Q) : Tests (fun a => P a → Q a) :=
  (h.neg.either k).change fun _ => imp_iff_not_or.symm

private theorem Reads.search {R : A → B → Prop} (hl : Reads l)
    (h : Tests (fun z : A × B => R z.1 z.2)) : Tests (fun a => ∃ b ∈ l a, R a b) := by
  classical
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨_, hv, ev⟩ := hl
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  refine ⟨_, polyAnyF (P := fun s t => u (delimit s ++ t))
    ((polyPack polyFirstFrame polyAfterFrame).comp hu) hi hv, ?_⟩
  intro s a ha
  rw [anyF_decode (ev ha) (Q := fun b => decide (R a b))]
  · simp
  · intro t b hb
    exact Bool.eq_iff_iff.mpr ((eu (pack ha hb)).trans decide_eq_true_iff.symm)

private theorem Reads.every {R : A → B → Prop} (hl : Reads l)
    (h : Tests (fun z : A × B => R z.1 z.2)) : Tests (fun a => ∀ b ∈ l a, R a b) :=
  (hl.search (R := fun a b => ¬R a b) h.neg).neg.change fun _ => by simp

private theorem natValue {s : Bits} {n : ℕ} (h : bitDecode s = some n) : decodeNat s = n :=
  Option.some.inj h

private theorem Reads.lt (hj : Reads j) (hk : Reads k) : Tests (fun a => j a < k a) := by
  obtain ⟨_, h, e⟩ := hj
  obtain ⟨_, h', e'⟩ := hk
  exact ⟨_, polyNatLt h h', fun ha => by simp [natValue (e ha), natValue (e' ha)]⟩

private theorem Reads.le (hj : Reads j) (hk : Reads k) : Tests (fun a => j a ≤ k a) :=
  (hk.lt hj).neg.change fun _ => not_lt

private theorem Reads.eq (hj : Reads j) (hk : Reads k) : Tests (fun a => j a = k a) :=
  ((hj.le hk).both (hk.le hj)).change fun _ => le_antisymm_iff.symm

private theorem Reads.add (hj : Reads j) (hk : Reads k) : Reads (fun a => j a + k a) := by
  obtain ⟨_, h, e⟩ := hj
  obtain ⟨_, h', e'⟩ := hk
  refine ⟨_, polyEncodeAdd h h', ?_⟩
  intro s a ha
  rw [natValue (e ha), natValue (e' ha)]
  exact bitDecode_bitEncode _

private theorem Reads.times (hj : Reads j) (m : ℕ) : Reads (fun a => j a * m) := by
  induction m with
  | zero => simpa using (literal (A := A) (0 : ℕ))
  | succ m ih => simp only [Nat.mul_succ]; exact ih.add hj

private theorem Reads.inBounds (hj : Reads j) (hl : Reads l) :
    Tests (fun a => j a < (l a).length) := by
  obtain ⟨_, h, e⟩ := hj
  obtain ⟨_, h', e'⟩ := hl
  exact ⟨_, polyFrameLt h h', fun ha => by simp [frameLt_decode (e' ha), natValue (e ha)]⟩

private theorem Reads.get (hl : Reads l) (hj : Reads j) (b : B) :
    Reads (fun a => (l a).getD (j a) b) := by
  obtain ⟨_, h, e⟩ := hj
  obtain ⟨_, h', e'⟩ := hl
  refine ⟨_, polyIte (polyFrameLt h h') (polyFrameAt h h') (polyConst (bitEncode b)), ?_⟩
  intro s a ha
  dsimp only
  rw [frameLt_decode (e' ha), ← natValue (e ha), List.getD_eq_getElem?_getD]
  split_ifs with hlt
  · have hb := of_decide_eq_true hlt
    simpa only [List.getElem?_eq_getElem hb, Option.getD_some] using frameAt_decode (e' ha) hb
  · have hb := not_lt.mp (mt decide_eq_true hlt)
    rw [List.getElem?_eq_none hb, Option.getD_none]
    exact bitDecode_bitEncode _

private theorem Reads.sameLength {m : A → List C} (hl : Reads l) (hm : Reads m) :
    Tests (fun a => (l a).length = (m a).length) := by
  obtain ⟨_, h, e⟩ := hl
  obtain ⟨_, k, d⟩ := hm
  refine ⟨_, polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true]))
    (polyConst []) h k, ?_⟩
  intro s a ha
  rw [all2_decode (e ha) (d ha) (Q := fun _ _ => true) (by intros; rfl)]
  simp

/-! ### Affine expressions in a fixed number of real variables -/

private def Env : ℕ → Type
  | 0 => Unit
  | n + 1 => Env n × ℝ

-- A difference of two computed naturals in units of `1/d`.
private def Offset (f : A → ℝ) : Prop :=
  ∃ (p m : A → ℕ) (d : ℕ), Reads p ∧ Reads m ∧ 0 < d ∧
    ∀ a, f a = ((p a : ℝ) - m a) / d

private def Lin : (n : ℕ) → (A → Env n → ℝ) → Prop
  | 0, f => Offset fun a => f a ()
  | n + 1, f => ∃ (g : A → Env n → ℝ) (k : ℚ), Lin n g ∧
      ∀ a v x, f a (v, x) = g a v + (k : ℝ) * x

variable {n : ℕ} {u v : A → Env n → ℝ}

private theorem Offset.add {f g : A → ℝ} (hf : Offset f) (hg : Offset g) :
    Offset (fun a => f a + g a) := by
  obtain ⟨p, m, d, hp, hm, hd, e⟩ := hf
  obtain ⟨q, r, b, hq, hr, hb, h⟩ := hg
  refine ⟨_, _, d * b, (hp.times b).add (hq.times d), (hm.times b).add (hr.times d),
    Nat.mul_pos hd hb, ?_⟩
  intro a
  dsimp only
  rw [e, h]
  push_cast
  field_simp
  ring

private theorem Offset.scale {f : A → ℝ} (hf : Offset f) (q : ℚ) :
    Offset (fun a => (q : ℝ) * f a) := by
  obtain ⟨p, m, d, hp, hm, hd, e⟩ := hf
  let b := q.num.toNat
  let c := (-q.num).toNat
  have hq : (q : ℝ) = ((b : ℝ) - c) / q.den := by
    have h : q.num = (b : ℤ) - c := by unfold b c; omega
    rw [Rat.cast_def, h]
    push_cast
    rfl
  have hden := q.den_pos
  refine ⟨_, _, d * q.den, (hp.times b).add (hm.times c), (hm.times b).add (hp.times c),
    Nat.mul_pos hd hden, ?_⟩
  intro a
  dsimp only
  rw [hq, e]
  push_cast
  field_simp
  ring

private theorem Lin.base (hj : Reads j) : Lin n (fun a _ => (j a : ℝ)) := by
  induction n with
  | zero => exact ⟨j, fun _ => 0, 1, hj, literal _, by decide, by simp⟩
  | succ n ih => exact ⟨_, 0, ih, by simp⟩

private theorem zeroLin : Lin n (fun _ : A => fun _ => (0 : ℝ)) := by
  simpa using Lin.base (n := n) (literal (A := A) (0 : ℕ))

private theorem oneLin : Lin n (fun _ : A => fun _ => (1 : ℝ)) := by
  simpa using Lin.base (n := n) (literal (A := A) (1 : ℕ))

private theorem Lin.up (hu : Lin n u) : Lin (n + 1) (fun a z => u a z.1) :=
  ⟨_, 0, hu, by simp⟩

private theorem lastLin : Lin (n + 1) (fun _ : A => fun z => z.2) :=
  ⟨_, 1, zeroLin, by simp⟩

private theorem Lin.comp {f : B → A} (hu : Lin n u) (hf : Reads f) :
    Lin n (fun b => u (f b)) := by
  induction n with
  | zero =>
    obtain ⟨_, _, d, hp, hm, hd, e⟩ := hu
    exact ⟨_, _, d, hp.comp hf, hm.comp hf, hd, fun b => e (f b)⟩
  | succ n ih =>
    obtain ⟨g, r, h, e⟩ := hu
    exact ⟨_, r, ih h, fun b => e (f b)⟩

private theorem Lin.add (hu : Lin n u) (hv : Lin n v) : Lin n (fun a z => u a z + v a z) := by
  induction n with
  | zero => exact Offset.add hu hv
  | succ n ih =>
    obtain ⟨_, r, h, e⟩ := hu
    obtain ⟨_, s, k, b⟩ := hv
    refine ⟨_, r + s, ih h k, ?_⟩
    intro a z t
    dsimp only
    rw [e, b, Rat.cast_add]
    ring

private theorem Lin.scale (hu : Lin n u) (q : ℚ) : Lin n (fun a z => (q : ℝ) * u a z) := by
  induction n with
  | zero => exact Offset.scale hu q
  | succ n ih =>
    obtain ⟨_, r, h, e⟩ := hu
    refine ⟨_, q * r, ih h, ?_⟩
    intro a z t
    dsimp only
    rw [e, Rat.cast_mul]
    ring

private theorem Lin.sub (hu : Lin n u) (hv : Lin n v) : Lin n (fun a z => u a z - v a z) := by
  simpa only [Rat.cast_neg, Rat.cast_one, neg_one_mul, sub_eq_add_neg] using hu.add (hv.scale (-1))

/-! ### Boolean combinations and bounded index searches -/

private inductive Formula (n : ℕ) : {A : Type} → [BitstringEncoding A] →
    (A → Env n → Prop) → Prop where
  | bit {A : Type} [BitstringEncoding A] {P : A → Prop} (h : Tests P) :
      Formula n (fun a _ => P a)
  | sign {A : Type} [BitstringEncoding A] {u : A → Env n → ℝ} (h : Lin n u) :
      Formula n (fun a z => u a z < 0)
  | neg {A : Type} [BitstringEncoding A] {P : A → Env n → Prop} (h : Formula n P) :
      Formula n (fun a z => ¬ P a z)
  | either {A : Type} [BitstringEncoding A] {P Q : A → Env n → Prop}
      (h : Formula n P) (k : Formula n Q) : Formula n (fun a z => P a z ∨ Q a z)
  | search {A : Type} [BitstringEncoding A] {l : A → List ℕ} {P : A → ℕ → Env n → Prop}
      (hl : Reads l) (h : Formula n (fun a : A × ℕ => P a.1 a.2)) :
      Formula n (fun a z => ∃ j ∈ l a, P a j z)

section

variable {F G : A → Env n → Prop}

private theorem Formula.change (h : Formula n F) (e : ∀ a z, F a z ↔ G a z) : Formula n G :=
  (show F = G from funext fun a => funext fun z => propext (e a z)) ▸ h

private theorem Formula.both (h : Formula n F) (k : Formula n G) :
    Formula n (fun a z => F a z ∧ G a z) :=
  (h.neg.either k.neg).neg.change fun _ _ => by tauto

private theorem Formula.imp (h : Formula n F) (k : Formula n G) :
    Formula n (fun a z => F a z → G a z) :=
  (h.neg.either k).change fun _ _ => imp_iff_not_or.symm

private theorem Lin.lt (hu : Lin n u) (hv : Lin n v) : Formula n (fun a z => u a z < v a z) :=
  (Formula.sign (hu.sub hv)).change fun _ _ => sub_neg

private theorem Lin.le (hu : Lin n u) (hv : Lin n v) : Formula n (fun a z => u a z ≤ v a z) :=
  (hv.lt hu).neg.change fun _ _ => not_lt

private theorem Formula.decide {F : A → Env 0 → Prop} (h : Formula 0 F) :
    Tests (fun a => F a ()) := by
  induction h with
  | bit h => exact h
  | sign hu =>
    obtain ⟨_, _, d, hp, hm, hd, e⟩ := hu
    apply (hp.lt hm).change
    intro a
    dsimp only at e ⊢
    rw [e, div_lt_iff₀ (by positivity : (0 : ℝ) < d), zero_mul, sub_neg, Nat.cast_lt]
  | neg _ ih => exact ih.neg
  | either _ _ ih ik => exact ih.either ik
  | search hl _ ih => exact hl.search ih

private theorem Formula.subst {F : A → Env (n + 1) → Prop} (h : Formula (n + 1) F)
    {f : B → A} (hf : Reads f) {t : B → Env n → ℝ} (ht : Lin n t) :
    Formula n (fun b z => F (f b) (z, t b z)) := by
  induction h generalizing B with
  | bit h => exact .bit (h.comp hf)
  | sign hu =>
    obtain ⟨_, r, h, e⟩ := hu
    simp only [e]
    exact .sign ((h.comp hf).add (ht.scale r))
  | neg _ ih => exact (ih hf ht).neg
  | either _ _ ih ik => exact (ih hf ht).either (ik hf ht)
  | search hl _ ih =>
    apply Formula.search (hl.comp hf)
    exact ih ((hf.comp left).pair right) (ht.comp left)

end

/-! ### Eliminating a real quantifier by sampling cells on the line -/

-- Searchable cuts support a uniform bounded search after any change of discrete parameters.
private def Sweep (n : ℕ) (S : A → Env n → Finset ℝ) : Prop :=
  ∀ ⦃B : Type⦄ [BitstringEncoding B] ⦃f : B → A⦄, Reads f →
    ∀ {R : B → Env n → ℝ → Prop},
      (∀ {C : Type} [BitstringEncoding C] {g : C → B}, Reads g →
        ∀ {t : C → Env n → ℝ}, Lin n t → Formula n (fun c z => R (g c) z (t c z))) →
      Formula n (fun b z => ∃ x ∈ S (f b) z, R b z x)

variable {S T : A → Env n → Finset ℝ}

private theorem Lin.sweep (hu : Lin n u) : Sweep n (fun a z => {u a z}) := by
  intro B _ f hf R hr
  exact (hr input (hu.comp hf)).change fun _ _ => by simp

private theorem Sweep.merge (h : Sweep n S) (k : Sweep n T) :
    Sweep n (fun a z => S a z ∪ T a z) := by
  intro B _ f hf R hr
  apply ((h hf hr).either (k hf hr)).change
  intro a z
  simp only [Finset.mem_union, or_and_right, exists_or]

private theorem Sweep.collect {l : A → List ℕ} {S : A × ℕ → Env n → Finset ℝ}
    (hl : Reads l) (h : Sweep n S) :
    Sweep n (fun a z => (l a).toFinset.biUnion fun j => S (a, j) z) := by
  intro B _ f hf R hr
  apply Formula.change (F := fun b z => ∃ j ∈ l (f b), ∃ x ∈ S (f b, j) z, R b z x)
  · apply Formula.search (hl.comp hf)
    apply h ((hf.comp left).pair right) (R := fun b => R b.1)
    intro C _ g hg t ht
    exact hr (left.comp hg) ht
  · intro b z
    simp only [Finset.mem_biUnion, List.mem_toFinset]
    exact ⟨fun ⟨j, hj, x, hx, hr⟩ => ⟨x, ⟨j, hj, hx⟩, hr⟩,
      fun ⟨x, ⟨j, hj, hx⟩, hr⟩ => ⟨j, hj, x, hx, hr⟩⟩

private def SameCell (s : Finset ℝ) (x y : ℝ) : Prop :=
  ∀ r ∈ s, (x < r ↔ y < r) ∧ (r < x ↔ r < y)

private theorem linear_sign (a k x y : ℝ)
    (h : (x < -a / k ↔ y < -a / k) ∧ (-a / k < x ↔ -a / k < y)) :
    a + k * x < 0 ↔ a + k * y < 0 := by
  have e (w : ℝ) : a + w < 0 ↔ w < -a := by constructor <;> intro <;> linarith
  rw [e, e]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simpa only [div_lt_iff_of_neg' hk] using h.2
  · simp
  · simpa only [lt_div_iff₀' hk] using h.1

private theorem Formula.cuts {F : A → Env (n + 1) → Prop} (h : Formula (n + 1) F) :
    ∃ S : A → Env n → Finset ℝ, Sweep n S ∧ ∀ a z x y, SameCell (S a z) x y →
      (F a (z, x) ↔ F a (z, y)) := by
  induction h with
  | bit _ => exact ⟨_, zeroLin.sweep, fun _ _ _ _ _ => Iff.rfl⟩
  | sign hu =>
    obtain ⟨u, k, h, e⟩ := hu
    refine ⟨_, (h.scale (-(k⁻¹))).sweep, ?_⟩
    intro a z x y he
    dsimp only
    rw [e, e]
    apply linear_sign
    apply he
    rw [Finset.mem_singleton, Rat.cast_neg, Rat.cast_inv, div_eq_mul_inv]
    ring
  | neg _ ih =>
    obtain ⟨S, hS, e⟩ := ih
    exact ⟨S, hS, fun a z x y he => not_congr (e a z x y he)⟩
  | either _ _ ih ik =>
    obtain ⟨S, hS, e⟩ := ih
    obtain ⟨T, hT, d⟩ := ik
    refine ⟨_, hS.merge hT, fun a z x y he => or_congr (e a z x y ?_) (d a z x y ?_)⟩
    · exact fun r hr => he r (Finset.mem_union_left _ hr)
    · exact fun r hr => he r (Finset.mem_union_right _ hr)
  | search hl _ ih =>
    obtain ⟨S, hS, e⟩ := ih
    refine ⟨_, Sweep.collect hl hS, ?_⟩
    intro a z x y he
    refine exists_congr fun j => and_congr_right fun hj => e (a, j) z x y ?_
    exact fun r hr => he r (Finset.mem_biUnion.mpr ⟨j, List.mem_toFinset.mpr hj, hr⟩)

private theorem sample_line (s : Finset ℝ) (P : ℝ → Prop)
    (h : ∀ x y, SameCell s x y → (P x ↔ P y)) :
    (∃ x, P x) ↔ P 0 ∨ ∃ a ∈ s, P (a-1) ∨ P (a+1) ∨ ∃ b ∈ s, P ((a+b)/2) := by
  constructor
  · rintro ⟨x, hx⟩
    by_cases he : x ∈ s
    · right
      exact ⟨x, he, .inr (.inr ⟨x, he, by rwa [show (x+x)/2 = x by ring]⟩)⟩
    let l := s.filter (· < x)
    let u := s.filter (x < ·)
    have split (r) (hr : r ∈ s) : r ∈ l ∨ r ∈ u := by
      simpa [l, u, hr, or_comm] using lt_or_gt_of_ne (show r ≠ x by rintro rfl; contradiction)
    by_cases hl : l.Nonempty
    · obtain ⟨a, ha, hmax⟩ := l.exists_max_image id hl
      obtain ⟨ha', hax⟩ := Finset.mem_filter.mp ha
      right
      refine ⟨a, ha', .inr ?_⟩
      by_cases hu : u.Nonempty
      · obtain ⟨b, hb, hmin⟩ := u.exists_min_image id hu
        obtain ⟨hb', hxb⟩ := Finset.mem_filter.mp hb
        right
        refine ⟨b, hb', (h _ _ ?_).mp hx⟩
        intro r hr
        rcases split r hr with hr' | hr'
        · have : r ≤ a := hmax _ hr'
          constructor <;> constructor <;> intro <;> linarith
        · have : b ≤ r := hmin _ hr'
          constructor <;> constructor <;> intro <;> linarith
      · left
        refine (h _ _ ?_).mp hx
        intro r hr
        have : r ≤ a := hmax _ ((split r hr).resolve_right fun h => hu ⟨_, h⟩)
        constructor <;> constructor <;> intro <;> linarith
    · by_cases hu : u.Nonempty
      · obtain ⟨b, hb, hmin⟩ := u.exists_min_image id hu
        obtain ⟨hb', hxb⟩ := Finset.mem_filter.mp hb
        right
        refine ⟨b, hb', .inl ((h _ _ ?_).mp hx)⟩
        intro r hr
        have : b ≤ r := hmin _ ((split r hr).resolve_left fun h => hl ⟨_, h⟩)
        constructor <;> constructor <;> intro <;> linarith
      · left
        refine (h _ _ ?_).mp hx
        intro r hr
        exact ((split r hr).elim (fun h => hl ⟨_, h⟩) (fun h => hu ⟨_, h⟩)).elim
  · rintro (h | ⟨_, _, h | h | ⟨_, _, h⟩⟩) <;> exact ⟨_, h⟩

private theorem existsReal {P : A → Env n → ℝ → Prop}
    (h : Formula (n + 1) (fun a v => P a v.1 v.2)) : Formula n (fun a z => ∃ x, P a z x) := by
  obtain ⟨S, hs, e⟩ := h.cuts
  apply Formula.change (F := fun a z => P a z 0 ∨ ∃ x ∈ S a z,
    P a z (x-1) ∨ P a z (x+1) ∨ ∃ y ∈ S a z, P a z ((x+y)/2))
  · refine (h.subst input zeroLin).either ?_
    apply hs input (R := fun a z x => P a z (x-1) ∨ P a z (x+1) ∨ ∃ y ∈ S a z, P a z ((x+y)/2))
    intro B _ f hf u hu
    refine (h.subst hf (hu.sub oneLin)).either ((h.subst hf (hu.add oneLin)).either ?_)
    apply hs hf (R := fun b z y => P (f b) z ((u b z + y)/2))
    intro C _ g hg v hv
    apply h.subst (hf.comp hg)
    simpa only [Rat.cast_inv, Rat.cast_ofNat, div_eq_inv_mul] using
      ((hu.comp hg).add hv).scale (2⁻¹)
  · exact fun a z => (sample_line _ _ (e a z)).symm

private theorem forallReal {P : A → Env n → ℝ → Prop}
    (h : Formula (n + 1) (fun a v => P a v.1 v.2)) : Formula n (fun a z => ∀ x, P a z x) :=
  (existsReal (P := fun a z x => ¬ P a z x) h.neg).neg.change fun _ _ => by simp

/-! ### Connected components of the white interior -/

private abbrev Plane := ℝ × ℝ

private theorem allPoints {P : A → Env n → Plane → Prop}
    (h : Formula (n + 2) (fun a z => P a z.1.1 (z.1.2, z.2))) :
    Formula n (fun a z => ∀ p, P a z p) := by
  simp only [Prod.forall]
  apply forallReal
  apply forallReal
  exact h

private theorem somePoint {P : A → Env n → Plane → Prop}
    (h : Formula (n + 2) (fun a z => P a z.1.1 (z.1.2, z.2))) :
    Formula n (fun a z => ∃ p, P a z p) := by
  simp only [Prod.exists]
  apply existsReal
  apply existsReal
  exact h

private theorem closeTest {x y r s d : A → Env n → ℝ} (hx : Lin n x) (hy : Lin n y)
    (hr : Lin n r) (hs : Lin n s) (hd : Lin n d) :
    Formula n (fun a z => dist (x a z, y a z) (r a z, s a z) < d a z) := by
  have lower (a b c : ℝ) : -c < a - b ↔ b - a < c := by constructor <;> intro <;> linarith
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, lower]
  exact (((hr.sub hx).lt hd).both ((hx.sub hr).lt hd)).both
    (((hs.sub hy).lt hd).both ((hy.sub hs).lt hd))

private theorem closureTest {x y : A → Env n → ℝ} {U : A → Env n → Set Plane}
    (hx : Lin n x) (hy : Lin n y)
    (h : Formula (n + 3) (fun a z => (z.1.2, z.2) ∈ U a z.1.1.1)) :
    Formula n (fun a z => (x a z, y a z) ∈ closure (U a z)) := by
  simp only [Metric.mem_closure_iff]
  apply forallReal
  refine (zeroLin.lt lastLin).imp ?_
  apply somePoint
  exact h.both (closeTest hx.up.up.up hy.up.up.up lastLin.up lastLin lastLin.up.up)

private def CheckSet (U : A → Set Plane) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃x y : A → Env n → ℝ⦄, Lin n x → Lin n y →
    Formula n (fun a z => (x a z, y a z) ∈ U a)

private theorem CheckSet.inside {U : A → Set Plane} (hu : CheckSet U) :
    CheckSet (fun a => interior (U a)) := by
  intro n x y hx hy
  apply Formula.change (closureTest (U := fun a _ => (U a)ᶜ) hx hy (hu lastLin.up lastLin).neg).neg
  intro a z
  rw [closure_compl, Set.mem_compl_iff, not_not]

private def Component (U : Set Plane) (p : Plane) (R : Set Plane) : Prop :=
  p ∈ R ∧ (∀ q, q ∈ R → q ∈ U) ∧ ∀ q, q ∈ U → q ∈ closure R → q ∈ R

private theorem component_iff {U R : Set Plane} {p : Plane} (hp : p ∈ U)
    (ho : IsOpen R) (hc : IsPreconnected R) : connectedComponentIn U p = R ↔ Component U p R := by
  constructor
  · intro he
    have h : p ∈ R := he ▸ mem_connectedComponentIn hp
    have k : R ⊆ U := he ▸ connectedComponentIn_subset U p
    refine ⟨h, fun _ => @k _, ?_⟩
    have ht : IsPreconnected (closure R ∩ U) :=
      hc.subset_closure (Set.subset_inter subset_closure k) Set.inter_subset_left
    have hs := ht.subset_connectedComponentIn ⟨subset_closure h, hp⟩ Set.inter_subset_right
    rw [he] at hs
    exact fun _ a b => hs ⟨b, a⟩
  · rintro ⟨h, k, e⟩
    refine Set.Subset.antisymm ?_ (hc.subset_connectedComponentIn h fun _ => k _)
    exact isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho
      ⟨p, mem_connectedComponentIn hp, h⟩ fun _ hq =>
        e _ (connectedComponentIn_subset U p hq.2) hq.1

private def box (f g : Plane → ℝ) (l r b t : ℝ) : Set Plane :=
  {q | l < f q ∧ f q < r ∧ b < g q ∧ g q < t}

private def Rectangles (U : Set Plane) : Prop :=
  ∀ p ∈ U, ∃ l r b t : ℝ,
    connectedComponentIn U p = box Prod.fst Prod.snd l r b t ∨
    connectedComponentIn U p = box (fun q => q.1 + q.2) (fun q => q.1 - q.2) l r b t

private theorem box_iff {p : Plane} {U : Set Plane} (hp : p ∈ U)
    (f g : Plane →L[ℝ] ℝ) (l r b t : ℝ) :
    connectedComponentIn U p = box f g l r b t ↔ Component U p (box f g l r b t) := by
  apply component_iff hp
  · exact (isOpen_lt continuous_const f.continuous).inter
      ((isOpen_lt f.continuous continuous_const).inter
        ((isOpen_lt continuous_const g.continuous).inter (isOpen_lt g.continuous continuous_const)))
  · exact ((convex_halfSpace_gt f.isLinear l).inter ((convex_halfSpace_lt f.isLinear r).inter
      ((convex_halfSpace_gt g.isLinear b).inter (convex_halfSpace_lt g.isLinear t)))).isPreconnected

private def CheckAxis (f : Plane → ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃x y : A → Env n → ℝ⦄, Lin n x → Lin n y → Lin n (fun a z => f (x a z, y a z))

private theorem boxTest {x y l r b t : A → Env n → ℝ} {f g : Plane → ℝ}
    (hf : CheckAxis (A := A) f) (hg : CheckAxis (A := A) g)
    (hx : Lin n x) (hy : Lin n y) (hl : Lin n l) (hr : Lin n r) (hb : Lin n b) (ht : Lin n t) :
    Formula n (fun a z => (x a z, y a z) ∈ box f g (l a z) (r a z) (b a z) (t a z)) :=
  (hl.lt (hf hx hy)).both (((hf hx hy).lt hr).both ((hb.lt (hg hx hy)).both ((hg hx hy).lt ht)))

private theorem componentTest {U : A → Set Plane} (hu : CheckSet U)
    {x y l r b t : A → Env n → ℝ} {f g : Plane → ℝ}
    (hf : CheckAxis (A := A) f) (hg : CheckAxis (A := A) g)
    (hx : Lin n x) (hy : Lin n y) (hl : Lin n l) (hr : Lin n r) (hb : Lin n b) (ht : Lin n t) :
    Formula n (fun a z => Component (U a) (x a z, y a z)
      (box f g (l a z) (r a z) (b a z) (t a z))) := by
  unfold Component
  have h := boxTest hf hg lastLin.up lastLin hl.up.up hr.up.up hb.up.up ht.up.up
  refine (boxTest hf hg hx hy hl hr hb ht).both (.both ?_ ?_)
  · apply allPoints
    exact h.imp (hu lastLin.up lastLin)
  · apply allPoints
    refine (hu lastLin.up lastLin).imp (.imp ?_ h)
    apply closureTest lastLin.up lastLin
    exact boxTest hf hg lastLin.up lastLin hl.up.up.up.up.up hr.up.up.up.up.up
      hb.up.up.up.up.up ht.up.up.up.up.up

private theorem rectanglesTest {U : A → Set Plane} (hu : CheckSet U) :
    Tests (fun a => Rectangles (U a)) := by
  let f := ContinuousLinearMap.fst ℝ ℝ ℝ
  let g := ContinuousLinearMap.snd ℝ ℝ ℝ
  let P (a : A) (p : Plane) := ∃ l r b t : ℝ,
    Component (U a) p (box f g l r b t) ∨ Component (U a) p (box (f + g) (f - g) l r b t)
  have h : Formula 0 (fun a _ => ∀ p ∈ U a, P a p) := by
    apply allPoints
    refine (hu lastLin.up lastLin).imp ?_
    unfold P
    apply existsReal
    apply existsReal
    apply existsReal
    apply existsReal
    have test (F G : Plane → ℝ) (hF : CheckAxis (A := A) F) (hG : CheckAxis (A := A) G) :=
      componentTest (n := 6) hu hF hG lastLin.up.up.up.up.up lastLin.up.up.up.up
        lastLin.up.up.up lastLin.up.up lastLin.up lastLin
    exact (test f g (fun _ _ _ hx _ => hx) (fun _ _ _ _ hy => hy)).either
      (test (f + g) (f - g) (fun _ _ _ hx hy => hx.add hy) (fun _ _ _ hx hy => hx.sub hy))
  apply h.decide.change
  intro a
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  refine exists_congr fun l => exists_congr fun r => exists_congr fun b => exists_congr fun t => ?_
  exact or_congr (box_iff hp f g l r b t).symm (box_iff hp (f + g) (f - g) l r b t).symm

/-! ### The table of options and the white set -/

private abbrev Board := ShakashakaInstance
private abbrev Cert := List ℕ × Board
private abbrev Data := Board × Cert
private abbrev Pos := ℕ × ℕ

private def optionOf (k : ℕ) : Fin 5 := ⟨min k 4, by omega⟩

private def options (w : Board) (r c : ℕ) : Fin 5 := optionOf (cell w r c)

private def white (a : Data) : Set Plane :=
  {p | ∃ r ∈ a.2.1, ∃ c ∈ a.2.1, r < a.1.length ∧ c < (a.1.getD 0 []).length ∧
    cell a.1 r c = 0 ∧ p ∈ whitePart r c (options a.2.2 r c)}

private theorem Reads.cellAt {i : A → Board} (hi : Reads i) (hj : Reads j) (hk : Reads k) :
    Reads (fun a => cell (i a) (j a) (k a)) := (hi.get hj []).get hk 1

private theorem partTest {d : A → ℕ} (hj : Reads j) (hk : Reads k) (hd : Reads d)
    (hu : Lin n u) (hv : Lin n v) :
    Formula n (fun a z => (u a z, v a z) ∈ whitePart (j a) (k a) (optionOf (d a))) := by
  have r := Lin.base (n := n) hj
  have c := Lin.base (n := n) hk
  have x := hu.sub r
  have y := hv.sub c
  have eq (m : ℕ) := Formula.bit (n := n) (hd.eq (literal m))
  have guard := (eq 0).either (((eq 1).both (oneLin.le (x.add y))).either
    (((eq 2).both (y.le x)).either (((eq 3).both (x.le y)).either
      ((Formula.bit ((literal 4).le hd)).both ((x.add y).le oneLin)))))
  apply ((r.le hu).both ((hu.le (r.add oneLin)).both
    ((c.le hv).both ((hv.le (c.add oneLin)).both guard)))).change
  intro a z
  dsimp only [whitePart, Set.mem_ofPred_eq, optionOf]
  generalize d a = m
  rcases m with _ | _ | _ | _ | m <;> simp [Nat.succ_le_succ_iff]

private theorem whiteTest : CheckSet white := by
  intro n x y hx hy
  have i := left (A := Board) (B := Cert)
  have w := right (A := Board) (B := Cert)
  have js := left.comp w
  have table := right.comp w
  unfold white
  simp only [Set.mem_ofPred_eq]
  apply Formula.search js
  apply Formula.search (js.comp left)
  have z := input (A := (Data × ℕ) × ℕ)
  have r := right.comp (left.comp z)
  have c := right.comp z
  have a := left.comp (left.comp z)
  have b := i.comp a
  exact (Formula.bit (r.inBounds b)).both
    ((Formula.bit (c.inBounds (b.get (literal 0) []))).both
      ((Formula.bit ((b.cellAt r c).eq (literal 0))).both
        (partTest r c ((table.comp a).cellAt r c) (hx.comp a) (hy.comp a))))

private def Indices (i : Board) (js : List ℕ) : Prop :=
  0 ∈ js ∧ ∀ j ∈ js, j < i.length ∨ j < (i.getD 0 []).length → j+1 ∈ js

private theorem Indices.contains {i : Board} {js : List ℕ} (h : Indices i js) {r : ℕ}
    (hr : r < i.length ∨ r < (i.getD 0 []).length) : r ∈ js := by
  induction r with
  | zero => exact h.1
  | succ r ih => exact h.2 r (ih (by omega)) (by omega)

private theorem white_eq (a : Data) (h : Indices a.1 a.2.1) :
    white a = whiteSet a.1 (options a.2.2) := by
  ext p
  constructor
  · rintro ⟨r, _, c, _, hr, hc, e⟩
    exact ⟨r, hr, c, hc, e⟩
  · rintro ⟨r, hr, c, hc, e⟩
    exact ⟨r, h.contains (.inl hr), c, h.contains (.inr hc), hr, hc, e⟩

private theorem Reads.member {js : A → List ℕ} (hj : Reads j) (hl : Reads js) :
    Tests (fun a => j a ∈ js a) :=
  (hl.search (R := fun a b => b = j a) (right.eq (hj.comp left))).change fun _ => by simp

private theorem indexTest : Tests (fun a : Data => Indices a.1 a.2.1) := by
  have i := left (A := Board) (B := Cert)
  have js := left.comp (right (A := Board) (B := Cert))
  have j := right (A := Data) (B := ℕ)
  refine ((literal 0).member js).both ?_
  apply js.every
  exact ((j.inBounds (i.comp left)).either
    (j.inBounds ((i.comp left).get (literal 0) []))).imp
      ((j.add (literal 1)).member (js.comp left))

private theorem formTest : Tests WellFormed := by
  have board := input (A := Board)
  unfold WellFormed
  refine Tests.both ?_ ?_
  · apply board.every
    exact right.sameLength (left.get (literal 0) [])
  · apply board.every
    apply right.every
    exact right.le (literal 6)

/-! ### Clues and fixed cardinality tests -/

private theorem testCount (d : ℕ) {l : A → List ℕ} {F : A → Finset Pos} (hl : Reads l)
    (hs : ∀ a q, q ∈ F a → q.1 ∈ l a ∧ q.2 ∈ l a)
    (ht : ∀ {B : Type} [BitstringEncoding B] {f : B → A} {x y : B → ℕ},
      Reads f → Reads x → Reads y → Tests (fun b => (x b, y b) ∈ F (f b))) :
    Tests (fun a => d ≤ (F a).card) := by
  induction d generalizing A with
  | zero => exact ((literal 0).eq (literal 0)).change fun _ => by simp
  | succ d ih =>
    apply Tests.change (P := fun a => ∃ r ∈ l a, ∃ c ∈ l a,
      (r, c) ∈ F a ∧ d ≤ ((F a).erase (r, c)).card)
    · apply hl.search
      apply (hl.comp left).search
      have z := input (A := (A × ℕ) × ℕ)
      have a := left.comp (left.comp z)
      have x := right.comp (left.comp z)
      have y := right.comp z
      refine (ht a x y).both ?_
      apply ih (hl.comp a) (F := fun b => (F b.1.1).erase (b.1.2, b.2))
      · exact fun b q hq => hs _ _ (Finset.mem_of_mem_erase hq)
      · intro B _ f i j hf hi hj
        have h := (hi.eq (x.comp hf)).both (hj.eq (y.comp hf))
        apply (h.neg.both (ht (a.comp hf) hi hj)).change
        intro b
        simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq]
    · intro a
      constructor
      · rintro ⟨r, _, c, _, hc, h⟩
        have := Finset.card_erase_add_one hc
        omega
      · intro h
        obtain ⟨⟨r, c⟩, hc⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt h)
        refine ⟨r, (hs a _ hc).1, c, (hs a _ hc).2, hc, ?_⟩
        rw [Finset.card_erase_of_mem hc]
        omega

private def marks (i : Board) (s : ℕ → ℕ → Fin 5) (r c : ℕ) : Finset Pos :=
  (Finset.range i.length ×ˢ Finset.range (i.getD 0 []).length).filter fun q =>
    (q.1 + 1 = r ∧ q.2 = c ∨ q.1 = r + 1 ∧ q.2 = c ∨
      q.1 = r ∧ q.2 + 1 = c ∨ q.1 = r ∧ q.2 = c + 1) ∧
    cell i q.1 q.2 = 0 ∧ s q.1 q.2 ≠ 0

private def visible (a : Data) (r c : ℕ) :=
  (marks a.1 (options a.2.2) r c).filter fun q => q.1 ∈ a.2.1 ∧ q.2 ∈ a.2.1

private theorem visible_eq (a : Data) (h : Indices a.1 a.2.1) (r c : ℕ) :
    visible a r c = marks a.1 (options a.2.2) r c := by
  apply Finset.filter_true_of_mem
  intro q hq
  have e := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
  exact ⟨h.contains (.inl (Finset.mem_range.mp e.1)), h.contains (.inr (Finset.mem_range.mp e.2))⟩

private theorem visibleTest {a : A → Data} {r c : A → ℕ} (ha : Reads a) (hr : Reads r)
    (hc : Reads c) (d : ℕ) : Tests (fun b => d ≤ (visible (a b) (r b) (c b)).card) := by
  apply testCount d (left.comp (right.comp ha))
  · exact fun _ _ h => (Finset.mem_filter.mp h).2
  · intro B _ f x y hf hx hy
    have board := left.comp (ha.comp hf)
    have indices := left.comp (right.comp (ha.comp hf))
    have table := right.comp (right.comp (ha.comp hf))
    have i := hr.comp hf
    have j := hc.comp hf
    have vertical := (((hx.add (literal 1)).eq i).both (hy.eq j)).either
      ((hx.eq (i.add (literal 1))).both (hy.eq j))
    have horizontal := ((hx.eq i).both ((hy.add (literal 1)).eq j)).either
      ((hx.eq i).both (hy.eq (j.add (literal 1))))
    have bounds := (hx.inBounds board).both (hy.inBounds (board.get (literal 0) []))
    have mark := ((board.cellAt hx hy).eq (literal 0)).both
      ((table.cellAt hx hy).eq (literal 0)).neg
    apply ((bounds.both ((vertical.either horizontal).both mark)).both
      ((hx.member indices).both (hy.member indices))).change
    intro b
    have hn (t : ℕ) : optionOf t = 0 ↔ t = 0 := by
      rw [Fin.ext_iff]
      change min t 4 = 0 ↔ t = 0
      omega
    simp only [visible, marks, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      options, ne_eq, hn, or_assoc]

private def Matches (s : Finset Pos) (m : ℕ) : Prop :=
  ∃ d : ℕ, d < 5 ∧ m = d + 2 ∧ d ≤ s.card ∧ ¬ d + 1 ≤ s.card

private theorem matchesTest {a : A → Data} {r c : A → ℕ} (ha : Reads a) (hr : Reads r)
    (hc : Reads c) :
    Tests (fun b => Matches (visible (a b) (r b) (c b)) (cell (a b).1 (r b) (c b))) := by
  have m := (left.comp ha).cellAt hr hc
  suffices h : ∀ n : ℕ, Tests (fun b => ∃ d : ℕ, d < n ∧ cell (a b).1 (r b) (c b) = d + 2 ∧
      d ≤ (visible (a b) (r b) (c b)).card ∧ ¬ d + 1 ≤ (visible (a b) (r b) (c b)).card) from h 5
  intro n
  induction n with
  | zero => exact (m.eq m).neg.change fun b => by simp
  | succ n ih =>
    apply (ih.either ((m.eq (literal (n + 2))).both
      ((visibleTest ha hr hc n).both (visibleTest ha hr hc (n + 1)).neg))).change
    intro b
    simp only [Nat.lt_succ_iff, Nat.le_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]

private def CheckedClues (a : Data) : Prop :=
  ∀ r ∈ a.2.1, ∀ c ∈ a.2.1, r < a.1.length → c < (a.1.getD 0 []).length →
    2 ≤ cell a.1 r c → Matches (visible a r c) (cell a.1 r c)

private theorem cluesTest : Tests CheckedClues := by
  have js := left.comp (right (A := Board) (B := Cert))
  unfold CheckedClues
  apply js.every
  apply (js.comp left).every
  have z := input (A := (Data × ℕ) × ℕ)
  have r := right.comp (left.comp z)
  have c := right.comp z
  have a := left.comp (left.comp z)
  have i := left.comp a
  exact (r.inBounds i).imp ((c.inBounds (i.get (literal 0) [])).imp
    (((literal 2).le (i.cellAt r c)).imp (matchesTest a r c)))

private def Clues (i : Board) (s : ℕ → ℕ → Fin 5) : Prop :=
  ∀ r < i.length, ∀ c < (i.getD 0 []).length, 2 ≤ cell i r c →
    (marks i s r c).card = cell i r c - 2

private theorem clues_iff (a : Data) (hw : WellFormed a.1) (h : Indices a.1 a.2.1) :
    CheckedClues a ↔ Clues a.1 (options a.2.2) := by
  constructor
  · intro he r hr c hc h₂
    obtain ⟨d, _, e, f, g⟩ := he r (h.contains (.inl hr)) c (h.contains (.inr hc)) hr hc h₂
    rw [visible_eq a h] at f g
    omega
  · intro he r _ c _ hr hc h₂
    have h₆ : cell a.1 r c ≤ 6 := by
      simp only [cell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
      have hmem := List.getElem_mem hr
      have hcol : c < (a.1[r]).length := by rwa [hw.1 _ hmem]
      rw [List.getElem?_eq_getElem hcol, Option.getD_some]
      exact hw.2 _ hmem _ (List.getElem_mem _)
    rw [visible_eq a h]
    have hd := he r hr c hc h₂
    exact ⟨cell a.1 r c - 2, by omega, by omega, by omega, by omega⟩

private def Accept (a : Data) : Prop :=
  WellFormed a.1 ∧ Indices a.1 a.2.1 ∧ CheckedClues a ∧ Rectangles (interior (white a))

private theorem acceptTest : Tests Accept :=
  (formTest.comp left).both (indexTest.both (cluesTest.both (rectanglesTest whiteTest.inside)))

/-! ### Soundness and short certificates -/

private theorem sound {i : Board} {w : Cert} (h : Accept (i, w)) :
    WellFormed i ∧ ShakashakaFeasible i := by
  obtain ⟨hw, hj, hc, hg⟩ := h
  rw [white_eq _ hj] at hg
  exact ⟨hw, options w.2, (clues_iff _ hw hj).mp hc, hg⟩

private def witness (n : ℕ) (s : ℕ → ℕ → Fin 5) : Cert :=
  (List.range n, (List.range n).map fun r => (List.range n).map fun c => (s r c).val)

private theorem table_eq {r c n : ℕ} (s : ℕ → ℕ → Fin 5) (hr : r < n) (hc : c < n) :
    options (witness n s).2 r c = s r c := by
  apply Fin.ext
  simp [options, witness, cell, List.getD_eq_getElem?_getD, hr, hc, optionOf,
    min_eq_left (show (s r c).val ≤ 4 by omega)]

private theorem complete {i : Board} {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    {s : ℕ → ℕ → Fin 5} (hc : Clues i s) (hg : Rectangles (interior (whiteSet i s))) :
    Accept (i, witness (x.length + 1) s) := by
  have rows := decoded_list_length_le hx
  have cols : (i.getD 0 []).length ≤ x.length := by
    have h := sum_le_of_decode List.length (fun _ _ ha => decoded_list_length_le ha) hx
    cases i with
    | nil => exact Nat.zero_le _
    | cons a l =>
      change a.length ≤ _
      simp only [List.map_cons, List.sum_cons] at h
      omega
  let w := witness (x.length + 1) s
  have hj : Indices i w.1 := by
    simp only [Indices, w, witness, List.mem_range]
    constructor
    · omega
    · intro j _ hj
      omega
  have e (r c) (hr : r < i.length) (hc : c < (i.getD 0 []).length) : options w.2 r c = s r c :=
    table_eq s (by omega) (by omega)
  refine ⟨hw, hj, (clues_iff (i, w) hw hj).mpr ?_, ?_⟩
  · intro r hr c hc' h₂
    have hm : marks i (options w.2) r c = marks i s r c := by
      apply Finset.filter_congr
      intro q hq
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hq
      rw [e _ _ (Finset.mem_range.mp h₁) (Finset.mem_range.mp h₂)]
    rw [hm]
    exact hc r hr c hc' h₂
  · have he : whiteSet i (options w.2) = whiteSet i s := by
      ext p
      exact exists_congr fun r => and_congr_right fun hr => exists_congr fun c =>
        and_congr_right fun hc => by rw [e r c hr hc]
    rw [white_eq (i, w) hj]
    change Rectangles (interior (whiteSet i (options w.2)))
    rwa [he]

private theorem short (n : ℕ) (s : ℕ → ℕ → Fin 5) :
    (bitEncode (witness n s)).length ≤ 32 * n ^ 2 + 4 * n + 1 := by
  have h := bounded_nat_list_encode_length_le (List.range n) n (by simp) (by simp)
  have t : (bitEncode (witness n s).2).length ≤ n * (2 * (n * (2 * 3 + 1)) + 1) := by
    have hl : (witness n s).2.length = n := by simp [witness]
    apply le_trans (MinimumEquivalentDigraph.length_encode_list_le _ (n * (2 * 3 + 1)) ?_)
    · rw [hl]
    intro row hrow
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
    apply le_trans (list_nat_encode_length_le _ 3 ?_)
    · simp
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.size_le.mpr (by omega)
  change (delimit (bitEncode (List.range n)) ++ bitEncode (witness n s).2).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-! ### Verifying the raw input and certificate -/

private theorem rawTest : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ (i : Board) (c : Cert), bitDecode x = some i ∧ bitDecode w = some c ∧
      Accept (i, c) := by
  obtain ⟨u, hu, e⟩ := acceptTest
  have rows := polyDecodable_list polyDecodable_nat
  have board := polyDecodable_list rows
  have cert := polyDecodable_prod rows board
  let valid (x w : Bits) := (bitDecode (α := Board) x).isSome &&
    (bitDecode (α := Cert) w).isSome && u (delimit x ++ w)
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have i := polyFirstFrame.comp unpack
  have j := polyAfterFrame.comp unpack
  have check := IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (board _ i) (cert _ j)) ((polyPack i j).comp hu)
  refine ⟨fun q => valid q.1 q.2, polyFromRaw check ?_, ?_⟩
  · rintro ⟨x, w⟩
    change valid (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
      (unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = valid x w
    rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]
  · intro x w
    cases hx : bitDecode (α := Board) x with
    | none => simp [valid, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [valid, hw]
      | some c => simp [valid, hx, hw, e (pack hx hw)]

/-- **SHAKASHAKA belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem shakashaka_mem_NP : shakashakaDec ∈ Cslib.Complexity.NP := by
  obtain ⟨v, hv, spec⟩ := rawTest
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2 + Polynomial.C 4 * (Polynomial.X + 1) + 1,
    v, hv, fun x => ?_⟩
  constructor
  · intro h
    cases hx : bitDecode (α := Board) x with
    | none => simp [shakashakaDec, hx] at h
    | some i =>
      simp only [shakashakaDec, hx, decide_eq_true_eq] at h
      obtain ⟨hw, s, hc, hg⟩ := h
      refine ⟨bitEncode (witness (x.length + 1) s), ?_, (spec _ _).mpr
        ⟨i, _, hx, bitDecode_bitEncode _, complete hx hw (s := s) hc hg⟩⟩
      simpa using short (x.length + 1) s
  · rintro ⟨w, _, h⟩
    obtain ⟨i, c, hx, _, ha⟩ := (spec _ _).mp h
    simpa only [shakashakaDec, hx, decide_eq_true_eq] using sound ha

end MetaMathlibExt.Complexity.NPComplete.Shakashaka
