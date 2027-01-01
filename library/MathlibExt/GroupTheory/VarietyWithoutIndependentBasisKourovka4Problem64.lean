/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupLawsSharedDefs
import MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4.Group
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# A variety without an independent basis of laws

A fixed finite set of equations relates consecutive laws by passage to a subgroup. This lets
us improve a countermodel to any proposed irredundant law until it satisfies an arbitrarily
long prefix. Mixed differences give a model of each prefix that fails the next law.
-/

noncomputable section

namespace MathlibExt.GroupTheory.VarietyWithoutIndependentBasisKourovka4Problem64Wanted

open MathlibExt.GroupTheory.GroupLawsShared
open MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21Wanted (SatisfiesLaws)
open MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel
open scoped commutatorElement

variable {H : Type} [Group H]

private def probe (x y v w s t : H) : H := mixed x y v w s (t ^ 5)

section Parity

variable {l : Lamp}

-- The parity at a label ignores the affine coordinate of the index.
private theorem parity_move (g : Q) (i : D) (v : Vec) :
    parity ⟨0, 0, i⟩ (move g v) = parity ⟨0, 0, g.face⁻¹ * i⟩ v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single j a =>
    simp only [move_single, parity, act, Finsupp.linearCombination_single, eq_inv_mul_iff_mul_eq]

private def recordFaces (l : Lamp) : G l →* Multiplicative F ≀ᵣ D where
  toFun x := ⟨fun i => Multiplicative.ofAdd (parity ⟨0, 0, i⟩ x.vec), x.base.face⟩
  map_one' := by
    apply RegularWreathProduct.ext
    · funext i
      change Multiplicative.ofAdd (parity ⟨0, 0, i⟩ 0) = 1
      rw [map_zero]; rfl
    · rfl
  map_mul' x y := by
    apply RegularWreathProduct.ext
    · funext i
      change Multiplicative.ofAdd (parity ⟨0, 0, i⟩ (x * y).vec) =
        Multiplicative.ofAdd (parity ⟨0, 0, i⟩ x.vec + parity ⟨0, 0, x.base.face⁻¹ * i⟩ y.vec)
      rw [vec_mul, map_add, parity_move]
    · rfl

private theorem pow_seventeen (u : Multiplicative F ≀ᵣ D) : u ^ 17 = u := by
  have h : (u ^ 8).right = 1 := by
    change RegularWreathProduct.rightHom (u ^ 8) = 1
    rw [map_pow, RegularWreathProduct.rightHom_eq_right]
    have hc := pow_card_eq_one (x := u.right)
    rw [DihedralGroup.card] at hc
    exact hc
  have he : (u ^ 8) ^ 2 = 1 := by
    rw [sq]
    apply RegularWreathProduct.ext
    · funext i
      simp only [RegularWreathProduct.mul_left, Pi.mul_apply, h, inv_one, one_mul]
      exact CharTwo.add_self_eq_zero ((u ^ 8).left i).toAdd
    · simp [h]
  rw [show 17 = 8 * 2 + 1 from rfl, pow_succ, pow_mul, he, one_mul]

private theorem seed_parity_pow (x y : G l) (k : Q) :
    parity k (⁅x ^ 17, y ^ 17⁆ ^ 2).vec = parity k (⁅x, y⁆ ^ 2).vec := by
  have h : recordFaces l (⁅x ^ 17, y ^ 17⁆ ^ 2) = recordFaces l (⁅x, y⁆ ^ 2) := by
    simp only [map_pow, map_commutatorElement, pow_seventeen]
  exact congrArg (fun z => (z.left k.face).toAdd) h

end Parity

section Degrees

-- The first bit ignores a factor of 17; the second ignores a factor of 85.
private def gate (d : ℤ) : F := if 2 ∣ d ∨ 3 ∣ d ∨ 5 ∣ d then 0 else 1

open scoped Classical in
private noncomputable def mark (m : ℕ) (d : ℤ) : F :=
  if ∃ j : ℕ, d.natAbs = 5 ^ (m + 2) * 85 ^ j then 1 else 0

private theorem gate_scale (d : ℤ) : gate (17 * d) = gate d := by
  unfold gate
  congr 1
  exact propext (by omega)

private theorem mark_off (m : ℕ) (d : ℤ) (hd : 2 ∣ d ∨ 3 ∣ d) : mark m d = 0 := by
  refine ite_eq_right ?_
  rintro ⟨j, hj⟩
  have h (p : ℕ) (hp : p.Prime) (h5 : ¬p ∣ 5) (h85 : ¬p ∣ 85) : ¬(p : ℤ) ∣ d := by
    rw [Int.natCast_dvd, hj]
    exact hp.not_dvd_mul (fun h => h5 (hp.dvd_of_dvd_pow h))
      (fun h => h85 (hp.dvd_of_dvd_pow h))
  exact hd.elim (h 2 Nat.prime_two (by decide) (by decide))
    (h 3 Nat.prime_three (by decide) (by decide))

private theorem mark_scale (m : ℕ) (d : ℤ) : mark m (85 * d) = mark m d := by
  unfold mark
  congr 1
  apply propext
  rw [Int.natAbs_mul]
  change (∃ j : ℕ, 85 * d.natAbs = 5 ^ (m + 2) * 85 ^ j) ↔ _
  constructor
  · rintro ⟨_ | j, h⟩
    · have hd : 17 ∣ 5 ^ (m + 2) := by
        rw [pow_zero, mul_one] at h
        rw [← h]
        exact dvd_mul_of_dvd_left (by decide) _
      exact False.elim ((by decide : ¬17 ∣ 5) ((by decide : Nat.Prime 17).dvd_of_dvd_pow hd))
    · refine ⟨j, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 85) ?_⟩
      rw [h, pow_succ]; ring
  · rintro ⟨j, hj⟩
    exact ⟨j + 1, by rw [hj, pow_succ]; ring⟩

private theorem prefix_off {i m : ℕ} (hi : i ≤ m) (d : ℤ) :
    gate d * mark m (5 * (↑(5 ^ i : ℕ) * d)) = 0 := by
  by_cases hd : 5 ∣ d
  · simp [gate, hd]
  suffices mark m (5 * (↑(5 ^ i : ℕ) * d)) = 0 by rw [this, mul_zero]
  refine ite_eq_right ?_
  rintro ⟨j, hj⟩
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at hj
  change 5 * (5 ^ i * d.natAbs) = 5 ^ (m + 2) * 85 ^ j at hj
  rw [← mul_assoc, ← pow_succ'] at hj
  have hv : 5 ^ (i + 2) ∣ 5 ^ (i + 1) * d.natAbs := by
    rw [hj]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)] at hv
  exact hd ((Int.natCast_dvd (m := 5)).mpr hv)

open scoped Classical in
private theorem probe_eval {m : ℕ} (a : Bit gate) (b : Bit (mark m))
    (x y v w s t : G (pair a b)) :
    probe x y v w s t = emit (pair a b) (fun k => parity k (⁅x,y⁆ ^ 2).vec *
      (if ⁅v.base,w.base⁆.pos = 0 then 0 else gate s.base.deg * mark m (5 * t.base.deg))) := by
  rw [probe, mixed_eval]
  apply congrArg (emit _)
  funext k
  rw [show (t ^ 5).base = t.base ^ 5 from map_pow (proj _) t 5, deg_pow, Nat.cast_ofNat]
  by_cases hc : ⁅v.base,w.base⁆.pos = 0
  · simp [hc, delta, Lamp.off]
  have hg (d : ℤ) : gate (3 * d) = 0 := ite_eq_left (by omega)
  have hh (d : ℤ) : mark m (3 * d) = 0 := mark_off _ _ (by omega)
  rw [ite_eq_right hc, delta_pair a b _ _ hc, hg, hg, hh, hh,
    show gate (5 * t.base.deg) = 0 from ite_eq_left (by omega)]
  simp

private theorem joint_scale {m : ℕ} (a : Bit gate) (b : Bit (mark m))
    (x y v w s t : G (pair a b)) :
    probe (x ^ 17) (y ^ 17) (s ^ 17) ⁅s ^ 17, ⁅v,w⁆⁆ (s ^ 17) (t ^ 85) =
      probe x y v w s t := by
  rw [probe_eval a b, probe_eval a b]
  have hc : ⁅(s ^ 17).base, (⁅s ^ 17, ⁅v,w⁆⁆).base⁆ =
      trans (bin (17 * s.base.deg) * (bin (17 * s.base.deg) * ⁅v.base,w.base⁆.pos)) := by
    change ⁅proj _ (s ^ 17), proj _ ⁅s ^ 17, ⁅v,w⁆⁆⁆ = _
    simp only [map_commutatorElement, map_pow, nested, deg_pow, Nat.cast_ofNat]
    rfl
  apply congrArg (emit _)
  funext k
  rw [seed_parity_pow, hc, show (s ^ 17).base = s.base ^ 17 from map_pow (proj _) s 17,
    show (t ^ 85).base = t.base ^ 85 from map_pow (proj _) t 85, deg_pow, deg_pow,
    Nat.cast_ofNat, Nat.cast_ofNat, gate_scale, mul_left_comm (5 : ℤ) 85, mark_scale]
  by_cases hd : s.base.deg = 0
  · simp [hd, gate]
  · have hn := bin_ne (show 17 * s.base.deg ≠ 0 by omega)
    by_cases he : ⁅v.base,w.base⁆.pos = 0
    · rw [ite_eq_left he, ite_eq_left (by rw [he, mul_zero, mul_zero]; rfl)]
    · rw [ite_eq_right he, ite_eq_right (by exact mul_ne_zero hn (mul_ne_zero hn he))]

end Degrees

section Laws

private abbrev Word := FreeGroup ℕ

private theorem map_probe {J : Type} [Group J] (φ : H →* J) (x y v w s t : H) :
    φ (probe x y v w s t) = probe (φ x) (φ y) (φ v) (φ w) (φ s) (φ t) := by
  simp only [probe, mixed, pulse, map_mul, map_pow, map_inv, map_commutatorElement]

private def stageLaw (i : ℕ) : Word :=
  let X := @FreeGroup.of ℕ
  probe (X 0) (X 1) (X 2) (X 3) (X 4) (X 4 ^ (5 ^ i : ℕ))

private def background : Set Word :=
  let X := @FreeGroup.of ℕ
  let x := X 0
  let y := X 1
  let v := X 2
  let w := X 3
  let s := X 4
  let t := X 5
  let c := ⁅X 6, X 7⁆
  let u := probe x y v w s t
  {stageLaw 0, probe x y v w (s * c) t * u⁻¹, probe x y v w s (t * c) * u⁻¹,
    probe x y v w (s ^ 17) (t ^ 85) * u⁻¹,
    probe (x ^ 17) (y ^ 17) (s ^ 17) ⁅s ^ 17, ⁅v,w⁆⁆ (s ^ 17) (t ^ 85) * u⁻¹}

private def Stage (H : Type) [Group H] (i : ℕ) : Prop :=
  ∀ x y v w s : H, probe x y v w s (s ^ (5 ^ i : ℕ)) = 1

private structure Background (H : Type) [Group H] : Prop where
  start : Stage H 0
  first : ∀ x y v w s t a b : H, probe x y v w (s * ⁅a,b⁆) t = probe x y v w s t
  second : ∀ x y v w s t a b : H, probe x y v w s (t * ⁅a,b⁆) = probe x y v w s t
  scale : ∀ x y v w s t : H, probe x y v w (s ^ 17) (t ^ 85) = probe x y v w s t
  joint : ∀ x y v w s t : H,
    probe (x ^ 17) (y ^ 17) (s ^ 17) ⁅s ^ 17, ⁅v,w⁆⁆ (s ^ 17) (t ^ 85) = probe x y v w s t

private def assignEight (x y v w s t a b : H) : ℕ → H
  | 0 => x
  | 1 => y
  | 2 => v
  | 3 => w
  | 4 => s
  | 5 => t
  | 6 => a
  | _ => b

private theorem stage_iff (i : ℕ) : SatisfiesLaws {stageLaw i} H ↔ Stage H i := by
  constructor
  · intro h x y v w s
    have e := h _ rfl (FreeGroup.lift (assignEight x y v w s 1 1 1))
    simp only [stageLaw, map_probe, map_pow, FreeGroup.lift_apply_of] at e
    exact e
  · rintro h _ rfl φ
    rw [stageLaw, map_probe, map_pow]
    exact h _ _ _ _ _

private theorem background_iff : SatisfiesLaws background H ↔ Background H := by
  constructor
  · intro h
    have eqs (x y v w s t a b : H) := fun u (hu : u ∈ background) =>
      h u hu (FreeGroup.lift (assignEight x y v w s t a b))
    simp only [background, Set.forall_mem_insert, Set.forall_mem_singleton, map_mul, map_inv,
      map_commutatorElement, map_probe, map_pow, mul_inv_eq_one, FreeGroup.lift_apply_of] at eqs
    exact ⟨(stage_iff 0).mp (by rintro _ rfl; exact h _ (Set.mem_insert ..)),
      fun x y v w s t a b => (eqs x y v w s t a b).2.1,
      fun x y v w s t a b => (eqs x y v w s t a b).2.2.1,
      fun x y v w s t => (eqs x y v w s t 1 1).2.2.2.1,
      fun x y v w s t => (eqs x y v w s t 1 1).2.2.2.2⟩
  · intro h
    simp only [SatisfiesLaws, background, Set.forall_mem_insert, Set.forall_mem_singleton,
      map_mul, map_inv, map_commutatorElement, map_probe, map_pow, mul_inv_eq_one]
    exact ⟨(stage_iff 0).mpr h.start _ rfl, fun _ => h.first _ _ _ _ _ _ _ _,
      fun _ => h.second _ _ _ _ _ _ _ _, fun _ => h.scale _ _ _ _ _ _,
      fun _ => h.joint _ _ _ _ _ _⟩

end Laws

section Models

private theorem degree_step {l : Lamp} (s a b : G l) :
    (s * ⁅a,b⁆).base.deg = s.base.deg := by
  have h := congrArg Q.deg (comm_square a.base b.base)
  rw [deg_pow, Nat.cast_ofNat] at h
  change 2 * ⁅a.base,b.base⁆.deg = 0 at h
  change (proj l (s * ⁅a,b⁆)).deg = _
  rw [map_mul, map_commutatorElement, deg_mul]
  change s.base.deg + ⁅a.base,b.base⁆.deg = _
  omega

private theorem model_prefix (m : ℕ) : ∃ (J : Type) (_ : Group J),
    Background J ∧ (∀ i ≤ m, Stage J i) ∧ ¬ Stage J (m + 1) := by
  obtain ⟨a⟩ := bit_exists gate (by intro d; unfold gate; congr 1; exact propext (by omega))
    (by rintro _ ⟨r, rfl⟩; exact ite_eq_left (by omega))
  obtain ⟨b⟩ := bit_exists (mark m) (by intro d; unfold mark; congr 1; rw [Int.natAbs_neg])
    (by rintro _ ⟨r, rfl⟩; exact mark_off _ _ (by omega))
  let l := pair a b
  have hstage (i : ℕ) (hi : i ≤ m) : Stage (G l) i := by
    intro x y v w s
    rw [probe_eval a b, show (s ^ (5 ^ i : ℕ)).base = s.base ^ (5 ^ i : ℕ) from
      map_pow (proj l) _ _, deg_pow, prefix_off hi]
    simp only [ite_self, mul_zero]
    rfl
  refine ⟨G (pair a b), inferInstance, ⟨hstage 0 (Nat.zero_le _), ?_, ?_, ?_, ?_⟩, hstage, ?_⟩
  · intro x y v w s t u r
    rw [probe_eval a b, probe_eval a b, degree_step]
  · intro x y v w s t u r
    rw [probe_eval a b, probe_eval a b, degree_step]
  · intro x y v w s t
    rw [probe_eval a b, probe_eval a b,
      show (s ^ 17).base = s.base ^ 17 from map_pow (proj l) s 17,
      show (t ^ 85).base = t.base ^ 85 from map_pow (proj l) t 85,
      deg_pow, deg_pow, Nat.cast_ofNat, Nat.cast_ofNat, gate_scale,
      mul_left_comm (5 : ℤ) 85, mark_scale]
  · intro x y v w s t
    exact joint_scale a b x y v w s t
  · intro h
    obtain ⟨x, y, hxy⟩ := seed_parity l
    let s : G l := ⟨0, 0, ⟨0, 1, 1⟩⟩
    let w : G l := ⟨0, 0, trans 1⟩
    have hd : s.base.deg = 1 := rfl
    have hc : ⁅s.base,w.base⁆.pos ≠ 0 := by
      change ⁅s.base,trans 1⁆.pos ≠ 0
      rw [comm_trans, hd, mul_one]
      exact bin_ne (by decide : (1 : ℤ) ≠ 0)
    have he := h x y s w s
    rw [probe_eval a b, show (s ^ (5 ^ (m + 1) : ℕ)).base = s.base ^ (5 ^ (m + 1) : ℕ) from
      map_pow (proj l) _ _, deg_pow, hd, mul_one, ite_eq_right hc] at he
    have hm : mark m (5 * (↑(5 ^ (m + 1) : ℕ) : ℤ)) = 1 := by
      refine ite_eq_left ⟨0, ?_⟩
      rw [Int.natAbs_mul, Int.natAbs_natCast, pow_zero, mul_one, pow_succ' 5 (m + 1)]
      rfl
    have ho := congrArg (fun z : G l => z.out 1) he
    change parity 1 (⁅x,y⁆ ^ 2).vec * (gate 1 * mark m _) = 0 at ho
    rw [hxy, hm, show gate 1 = 1 by decide, one_mul, one_mul] at ho
    exact one_ne_zero ho

end Models

section Descent

-- A function invariant under right multiplication by commutators factors through
-- abelianization. Apply this separately to the last two arguments of the probe.
private theorem slot_eq (f : H → H) (hf : ∀ s a b : H, f (s * ⁅a,b⁆) = f s)
    {x y : H} (h : Group.Abelianization.of x = Group.Abelianization.of y) : f x = f y := by
  let P : Subgroup H :=
    { carrier := {g | ∀ s, f (s * g) = f s}
      one_mem' := fun s => by rw [mul_one]
      mul_mem' := fun {a b} ha hb s => by rw [← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha s => by simpa using (ha (s * a⁻¹)).symm }
  have hP : commutator H ≤ P := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    exact fun s => hf s a b
  have hd : y⁻¹ * x ∈ commutator H := by
    rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  simpa using hP hd y

private def descent (H : Type) [Group H] : Subgroup H :=
  (powMonoidHom (α := Group.Abelianization H) 17).range.comap Group.Abelianization.of

private theorem power_mem (x : H) : x ^ 17 ∈ descent H :=
  ⟨Group.Abelianization.of x, (map_pow Group.Abelianization.of x 17).symm⟩

private theorem match_power (x : H) (i : ℕ) :
    (x ^ 17) ^ (5 ^ (i + 1) : ℕ) = (x ^ (5 ^ i : ℕ)) ^ 85 := by
  rw [← pow_mul, ← pow_mul, pow_succ]
  congr 1
  ring

private theorem step_down (h : Background H) (i : ℕ) (hi : Stage H i) :
    Stage (descent H) (i + 1) := by
  intro x y v w s
  obtain ⟨a, ha⟩ := s.property
  obtain ⟨r, rfl⟩ := Group.Abelianization.surjective_of H a
  have hs : Group.Abelianization.of s.val = Group.Abelianization.of (r ^ 17) := by
    rw [map_pow]
    exact ha.symm
  have ht := congrArg (fun a => a ^ (5 ^ (i + 1) : ℕ)) hs
  simp only [← map_pow] at ht
  apply (descent H).subtype_injective
  rw [map_probe, map_one, map_pow]
  change probe x.val y.val v.val w.val s.val (s.val ^ (5 ^ (i + 1) : ℕ)) = 1
  rw [slot_eq (fun u => probe x.val y.val v.val w.val u _) (fun u => h.first _ _ _ _ u _) hs,
    slot_eq (probe x.val y.val v.val w.val _) (h.second _ _ _ _ _) ht,
    match_power, h.scale, hi]

private theorem stage_on_subgroup {K : Subgroup H} {i : ℕ} (hi : Stage K i)
    {x y v w s : H} (hx : x ∈ K) (hy : y ∈ K) (hv : v ∈ K) (hw : w ∈ K) (hs : s ∈ K) :
    probe x y v w s (s ^ (5 ^ i : ℕ)) = 1 := by
  have e := congrArg K.subtype (hi ⟨x,hx⟩ ⟨y,hy⟩ ⟨v,hv⟩ ⟨w,hw⟩ ⟨s,hs⟩)
  rw [map_probe, map_pow, map_one] at e
  exact e

private theorem step_up (h : Background H) (i : ℕ) (hi : Stage (descent H) (i + 1)) :
    Stage H i := by
  intro x y v w s
  have hc : ⁅s ^ 17, ⁅v,w⁆⁆ ∈ descent H := by
    refine ⟨1, ?_⟩
    change (1 : Group.Abelianization H) ^ 17 = Group.Abelianization.of ⁅s ^ 17, ⁅v,w⁆⁆
    rw [one_pow, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
  rw [← h.joint, ← match_power]
  exact stage_on_subgroup hi (power_mem x) (power_mem y) (power_mem s) hc (power_mem s)

end Descent

section Consequence

private theorem restrict_laws {L T : Set Word} (h : T ⊆ L) (hL : SatisfiesLaws L H) :
    SatisfiesLaws T H := fun _ hu => hL _ (h hu)

private theorem law_of_mem {L : Set Word} {u : Word} (hu : u ∈ L) : LawConsequence L u := by
  rintro J _ hJ _ rfl
  exact hJ _ hu

-- Quotient by the words forced by finite subsets. Any assignment in the
-- quotient lifts to an endomorphism, which preserves each finite support.
private theorem finite_law {L : Set Word} {u : Word} (h : LawConsequence L u) :
    ∃ T ⊆ L, T.Finite ∧ LawConsequence T u := by
  let N : Subgroup Word :=
    { carrier := {w | ∃ T ⊆ L, T.Finite ∧ LawConsequence T w}
      one_mem' := by
        refine ⟨∅, Set.empty_subset _, Set.finite_empty, ?_⟩
        rintro J _ _ _ rfl φ
        exact map_one φ
      mul_mem' := by
        rintro x y ⟨S, hS, fs, hx⟩ ⟨T, hT, ft, hy⟩
        refine ⟨S ∪ T, Set.union_subset hS hT, fs.union ft, ?_⟩
        rintro J _ hJ _ rfl φ
        rw [map_mul, hx J (restrict_laws Set.subset_union_left hJ) x rfl φ,
          hy J (restrict_laws Set.subset_union_right hJ) y rfl φ, one_mul]
      inv_mem' := by
        rintro x ⟨S, hS, fs, hx⟩
        refine ⟨S, hS, fs, ?_⟩
        rintro J _ hJ _ rfl φ
        rw [map_inv, hx J hJ x rfl φ, inv_one] }
  have : N.Normal := by
    constructor
    rintro x ⟨S, hS, fs, hx⟩ g
    refine ⟨S, hS, fs, ?_⟩
    rintro J _ hJ _ rfl φ
    rw [map_mul, map_mul, hx J hJ x rfl φ, mul_one, map_inv, mul_inv_cancel]
  have hm : SatisfiesLaws L (Word ⧸ N) := by
    intro w hw φ
    choose f hf using fun i : ℕ => QuotientGroup.mk'_surjective N (φ (FreeGroup.of i))
    have he : (QuotientGroup.mk' N).comp (FreeGroup.lift f) = φ := by
      apply FreeGroup.ext_hom
      intro i
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, hf]
    rw [← he, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    refine ⟨{w}, Set.singleton_subset_iff.mpr hw, Set.finite_singleton _, ?_⟩
    rintro J _ hJ _ rfl ψ
    exact hJ w rfl (ψ.comp (FreeGroup.lift f))
  exact (QuotientGroup.eq_one_iff (N := N) u).mp (h _ hm _ rfl (QuotientGroup.mk' N))

private theorem finite_forcing {L E : Set Word} (he : E.Finite)
    (h : ∀ u ∈ E, LawConsequence L u) : ∃ T ⊆ L, T.Finite ∧
      ∀ (J : Type) [Group J], SatisfiesLaws T J → SatisfiesLaws E J := by
  induction E, he using Set.Finite.induction_on with
  | empty => exact ⟨∅, Set.empty_subset _, Set.finite_empty, fun _ _ _ u hu => hu.elim⟩
  | @insert u E _ _ ih =>
    obtain ⟨S, hs, fs, hu⟩ := finite_law (h u (Set.mem_insert ..))
    obtain ⟨T, ht, ft, he⟩ := ih (fun w hw => h w (.inr hw))
    refine ⟨S ∪ T, Set.union_subset hs ht, fs.union ft, ?_⟩
    rintro J _ hJ w (rfl | hw)
    · exact hu J (restrict_laws Set.subset_union_left hJ) _ rfl
    · exact he J (restrict_laws Set.subset_union_right hJ) w hw

private def laws : Set Word := background ∪ Set.range stageLaw

private theorem laws_iff : SatisfiesLaws laws H ↔ Background H ∧ ∀ i, Stage H i := by
  constructor
  · intro h
    refine ⟨background_iff.mp (restrict_laws Set.subset_union_left h), fun i => (stage_iff i).mp ?_⟩
    rintro _ rfl
    exact h _ (.inr (Set.mem_range_self _))
  · rintro ⟨h, hs⟩ w (hw | ⟨i, rfl⟩)
    · exact background_iff.mpr h w hw
    · exact (stage_iff i).mpr (hs i) _ rfl

-- A finite family implied by the complete theory already holds on a prefix.
private theorem prefix_support {E : Set Word} (hf : E.Finite)
    (he : ∀ w ∈ E, LawConsequence laws w) : ∃ m : ℕ,
      ∀ (J : Type) [Group J], Background J → (∀ i ≤ m, Stage J i) → SatisfiesLaws E J := by
  obtain ⟨T, ht, ft, hT⟩ := finite_forcing hf he
  suffices ∃ m : ℕ, ∀ w ∈ T, w ∈ background ∨ ∃ i ≤ m, stageLaw i = w by
    obtain ⟨m, hm⟩ := this
    refine ⟨m, fun J _ hJ hs => hT J ?_⟩
    intro w hw
    rcases hm w hw with hb | ⟨i, hi, rfl⟩
    · exact background_iff.mpr hJ w hb
    · exact (stage_iff i).mpr (hs i hi) _ rfl
  clear hT
  induction T, ft using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ h => h.elim⟩
  | @insert w T _ _ ih =>
    obtain ⟨m, hm⟩ := ih (fun _ h => ht (.inr h))
    rcases ht (Set.mem_insert w T) with hw | ⟨i, rfl⟩
    · refine ⟨m, ?_⟩
      rintro _ (rfl | h)
      · exact .inl hw
      · exact hm _ h
    · refine ⟨max i m, ?_⟩
      rintro _ (rfl | h)
      · exact .inr ⟨i, le_max_left _ _, rfl⟩
      · exact (hm _ h).imp_right fun ⟨j, hj, e⟩ => ⟨j, hj.trans (le_max_right _ _), e⟩

end Consequence

private theorem no_basis : ¬ HasIndependentLawBasis laws := by
  rintro ⟨B, heq, hind⟩
  have valid (b) (hb : b ∈ B) : LawConsequence laws b :=
    (heq b).mp (law_of_mem hb)
  have complete (J : Type) [Group J] (h : SatisfiesLaws B J) : SatisfiesLaws laws J :=
    fun w hw => (heq w).mpr (law_of_mem hw) J h w rfl
  have fe : background.Finite := by simp [background]
  obtain ⟨C, hC, fc, hc⟩ := finite_forcing fe (L := B)
    (fun u hu => (heq u).mpr (law_of_mem (Or.inl hu)))
  -- A prefix suffices for the finite part C but cannot already force all of B.
  obtain ⟨m, hm⟩ := prefix_support fc (fun u hu => valid u (hC hu))
  obtain ⟨J, _, hJ, hs, hn⟩ := model_prefix m
  have hnot : ¬ SatisfiesLaws B J := fun h =>
    hn ((laws_iff.mp (complete J h)).2 (m + 1))
  unfold SatisfiesLaws at hnot
  push Not at hnot
  obtain ⟨b, hb, φ, hφ⟩ := hnot
  have hout : b ∉ C := fun h => hφ (hm J hJ hs b h φ)
  have bg (T : Type) [Group T] (hT : SatisfiesLaws (B \ {b}) T) : Background T := by
    apply background_iff.mp
    apply hc T
    intro w hw
    exact hT w ⟨hC hw, fun e => hout ((Set.mem_singleton_iff.mp e) ▸ hw)⟩
  -- Passing to the subgroup preserves all other basis laws and cannot restore b.
  -- Each passage gains one more law of the sequence.
  have bad (k : ℕ) : ∃ (T : Type) (_ : Group T), SatisfiesLaws (B \ {b}) T ∧
      ¬ SatisfiesLaws {b} T ∧ ∀ i ≤ k, Stage T i := by
    induction k with
    | zero =>
      have h := hind b hb
      unfold LawConsequence at h
      push Not at h
      obtain ⟨T, inst, hT, hfail⟩ := h
      refine ⟨T, inst, hT, hfail, ?_⟩
      intro i hi
      rw [Nat.eq_zero_of_le_zero hi]
      exact (bg T hT).start
    | succ k ih =>
      obtain ⟨T, _, hT, hfail, hp⟩ := ih
      have hD : SatisfiesLaws (B \ {b}) (descent T) := by
        intro w hw ψ
        apply (descent T).subtype_injective
        rw [map_one]
        exact hT w hw ((descent T).subtype.comp ψ)
      refine ⟨descent T, inferInstance, hD, ?_, ?_⟩
      · intro h
        have hall : SatisfiesLaws B (descent T) := by
          intro w hw
          by_cases he : w = b
          · exact h w he
          · exact hD w ⟨hw, he⟩
        have hu := (laws_iff.mp (complete _ hall)).2
        exact hfail (valid b hb T (laws_iff.mpr
          ⟨bg T hT, fun i => step_up (bg T hT) i (hu (i + 1))⟩))
      · rintro (_ | i) hi
        · exact (bg _ hD).start
        · exact step_down (bg T hT) i (hp i (Nat.le_of_succ_le_succ hi))
  obtain ⟨k, hk⟩ := prefix_support (Set.finite_singleton b) (by rintro _ rfl; exact valid _ hb)
  obtain ⟨T, _, hT, hfail, hp⟩ := bad k
  exact hfail (hk T (bg T hT) hp)

@[expose] public section

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.64 (A.
Tarski). UnsolvedMath record UM-00700271 (`KOU-4.64`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Laws and varieties are `SatisfiesLaws` of the Kourovka 11.21 entry, reused here, and consequence is
that of the shared module `MathlibExt.GroupTheory.GroupLawsSharedDefs`: a law is a word of
`FreeGroup ℕ`, the variety defined by a set `W` of laws consists of the groups in which every law of
`W` holds, every variety arises this way, and consequence is semantic over all groups in `Type`
(equivalently, by the completeness theorem, derivability). An independent system of defining
identities of the variety defined by `W` is a set `B` of laws with the same consequences as `W` such
that no member of `B` is a consequence of the others.
-/

/-- Kourovka 4.64 (A. Tarski): some variety of groups has no independent system of defining
identities: for some set `W` of laws, no independent set of laws has the same consequences. -/
def existsVarietyWithoutIndependentBasis : Prop :=
  ∃ W : Set (FreeGroup ℕ), ¬ HasIndependentLawBasis W

/--
There is a set of group laws for which every set of laws with exactly the same consequences
contains a law implied by the remaining ones.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.64 (A.
Tarski); resolution: Yu. G. Kleiman, Some questions in the theory of varieties of groups, Math.
USSR-Izv. 22 (1984), 33-65, abstract: among the results is an example of a group variety that does
not have an independent basis of identities; Kourovka Archive, Problem 4.64
(Kleiman), https://doi.org/10.1070/IM1984v022n01ABEH001433.
-/
public theorem existsVarietyWithoutIndependentBasis_holds :
    existsVarietyWithoutIndependentBasis :=
  ⟨laws, no_basis⟩

end

end MathlibExt.GroupTheory.VarietyWithoutIndependentBasisKourovka4Problem64Wanted
