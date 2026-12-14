/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic

/-!
# Cyclic dilation of unions of residue classes

In one period of a finite family of residue classes, multiplying the residues by zero
minimizes the size of their union, and multiplying them by a unit maximizes it.

The proof is adapted from an earlier formalization of Omkar Baraskar, Prashant Gokhale,
Sarvagya Jain, and Adam Kieżun, *Asymptotic Behavior of Iterated Sets of Remainders* (2026),
arXiv:2609.24412v1, Lemma 4.1.
-/

open scoped BigOperators

private def residueClass {M m : ℕ} [NeZero M] (h : m ∣ M) (c : ZMod M) : Finset (ZMod M) :=
  Finset.univ.filter fun x => ZMod.castHom h (ZMod m) x = ZMod.castHom h (ZMod m) c

private def residueUnion {ι : Type*} {M : ℕ} [NeZero M] (s : Finset ι) {m : ι → ℕ}
    (hm : ∀ i, m i ∣ M) (b : ι → ZMod M) (a : ZMod M) : Finset (ZMod M) :=
  s.biUnion fun i => residueClass (hm i) (a * b i)

private theorem card_mul_le_prime_pow {ι : Type*} {p k : ℕ} [NeZero (p ^ k)] (s : Finset ι)
    (e : ι → ℕ) (he : ∀ i, e i ≤ k) (c : ι → ZMod (p ^ k)) (a : ZMod (p ^ k)) :
    (residueUnion s (fun i => pow_dvd_pow p (he i)) c a).card ≤
      (residueUnion s (fun i => pow_dvd_pow p (he i)) c 1).card := by
  classical
  let f i := ZMod.castHom (pow_dvd_pow p (he i)) (ZMod (p ^ e i))
  let A i := residueClass (pow_dvd_pow p (he i)) (c i)
  let B i := residueClass (pow_dvd_pow p (he i)) (a * c i)
  have memA (i : ι) (x : ZMod (p ^ k)) : x ∈ A i ↔ f i x = f i (c i) := by
    simp only [A, residueClass, f, Finset.mem_filter, Finset.mem_univ, true_and]
  have memB (i : ι) (x : ZMod (p ^ k)) : x ∈ B i ↔ f i x = f i (a * c i) := by
    simp only [B, residueClass, f, Finset.mem_filter, Finset.mem_univ, true_and]
  have hreduce {i j : ι} (hij : e i ≤ e j) {x y : ZMod (p ^ k)}
      (h : f j x = f j y) : f i x = f i y := by
    let reduce := ZMod.castHom (pow_dvd_pow p hij) (ZMod (p ^ e i))
    have hr : (reduce.comp (f j)) x = (reduce.comp (f j)) y := congrArg reduce h
    simpa only [reduce, f, ZMod.castHom_comp] using hr
  have hsub {i j : ι} (hij : e i ≤ e j) {x} (hi : x ∈ A i) (hj : x ∈ A j) :
      A j ⊆ A i := by
    intro y hy
    have hxy := ((memA j y).mp hy).trans ((memA j x).mp hj).symm
    exact (memA i y).mpr ((hreduce hij hxy).trans ((memA i x).mp hi))
  have hmove {i j : ι} (hij : A i ⊆ A j) : B i ⊆ B j := by
    have hc : f j (c i) = f j (c j) := (memA j _).mp (hij ((memA i _).mpr rfl))
    intro x hx
    have hy : x - a * c i + c i ∈ A i := (memA i _).mpr (by
      rw [map_add, map_sub, (memB i x).mp hx, sub_self, zero_add])
    have h := (memA j _).mp (hij hy)
    rw [map_add, map_sub, hc, map_mul, hc] at h
    exact (memB j _).mpr (by
      rw [map_mul]
      exact sub_eq_zero.mp (add_right_cancel (h.trans (zero_add _).symm)))
  have hsize (i : ι) : (B i).card = (A i).card := by
    symm
    apply Finset.card_equiv (Equiv.addRight (a * c i - c i))
    intro x
    change x ∈ A i ↔ x + (a * c i - c i) ∈ B i
    rw [memA, memB, map_add, map_sub, ← add_sub_assoc, sub_eq_iff_eq_add,
      add_comm (f i (a * c i))]
    simp
  -- Distinct maximal classes are disjoint. Retain one index for each such class.
  let T := s.image A
  let J := T.filter fun t => Maximal (· ∈ T) t
  have hrep (t : J) : ∃ i ∈ s, A i = (t : Finset (ZMod (p ^ k))) :=
    Finset.mem_image.mp (Finset.filter_subset _ _ t.property)
  let j (t : J) := (hrep t).choose
  have hj (t : J) : j t ∈ s ∧ A (j t) = (t : Finset (ZMod (p ^ k))) := (hrep t).choose_spec
  have hcover : s.biUnion B ⊆ J.attach.biUnion (fun t => B (j t)) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨t, hit, ht⟩ := T.exists_le_maximal (Finset.mem_image_of_mem A hi)
    let jt : J := ⟨t, Finset.mem_filter.mpr ⟨ht.prop, ht⟩⟩
    have hij : A i ⊆ A (j jt) := (hj jt).2 ▸ hit
    exact Finset.mem_biUnion.mpr ⟨jt, Finset.mem_attach _ _, hmove hij hxi⟩
  have hdisj : (J.attach : Set J).PairwiseDisjoint (fun t => A (j t)) := by
    intro t _ u _ hne
    change Disjoint (A (j t)) (A (j u))
    rw [Finset.disjoint_left]
    intro x hx hy
    have ht := (Finset.mem_filter.mp t.property).2
    have hu := (Finset.mem_filter.mp u.property).2
    apply hne
    apply Subtype.ext
    rcases le_total (e (j t)) (e (j u)) with h | h
    · exact hu.eq_of_ge ht.prop (by simpa only [(hj t).2, (hj u).2] using hsub h hx hy)
    · exact (ht.eq_of_ge hu.prop (by simpa only [(hj t).2, (hj u).2] using hsub h hy hx)).symm
  have hback : J.attach.biUnion (fun t => A (j t)) ⊆ s.biUnion A := by
    intro x hx
    obtain ⟨t, _, hxt⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨j t, (hj t).1, hxt⟩
  simp only [residueUnion, one_mul]
  change (s.biUnion B).card ≤ (s.biUnion A).card
  calc
    (s.biUnion B).card ≤ (J.attach.biUnion (fun t => B (j t))).card := Finset.card_mono hcover
    _ ≤ ∑ t ∈ J.attach, (B (j t)).card := Finset.card_biUnion_le
    _ = ∑ t ∈ J.attach, (A (j t)).card := Finset.sum_congr rfl (fun t _ => hsize (j t))
    _ = (J.attach.biUnion (fun t => A (j t))).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (s.biUnion A).card := Finset.card_mono hback

private theorem card_prime_mul_le_of_crt {ι : Type*} {M p k N : ℕ} [NeZero M]
    (hM : p ^ k * N = M) (hpN : p.Coprime N) (s : Finset ι)
    {m : ι → ℕ} (hm : ∀ i, m i ∣ M) (e n : ι → ℕ) (he : ∀ i, e i ≤ k)
    (hn : ∀ i, n i ∣ N) (hsplit : ∀ i, p ^ e i * n i = m i)
    (hcop : ∀ i, (p ^ e i).Coprime (n i)) (b : ι → ZMod M) :
    (residueUnion s hm b (p : ZMod M)).card ≤ (residueUnion s hm b 1).card := by
  subst hM
  classical
  have : NeZero (p ^ k) := ⟨left_ne_zero_of_mul (NeZero.ne (p ^ k * N))⟩
  have : NeZero N := ⟨right_ne_zero_of_mul (NeZero.ne (p ^ k * N))⟩
  let crt := ZMod.chineseRemainder (hpN.pow_left k)
  let f i := ZMod.castHom (pow_dvd_pow p (he i)) (ZMod (p ^ e i))
  let g i := ZMod.castHom (hn i) (ZMod (n i))
  have split (i : ι) (x c : ZMod (p ^ k * N)) :
      x ∈ residueClass (hm i) c ↔
        f i (crt x).1 = f i (crt c).1 ∧ g i (crt x).2 = g i (crt c).2 := by
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective c
    simp only [residueClass, Finset.mem_filter, Finset.mem_univ, true_and, f, g, map_intCast,
      Prod.fst_intCast, Prod.snd_intCast, ZMod.intCast_eq_intCast_iff]
    rw [← hsplit i, Nat.cast_mul]
    exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop i)).symm
  -- In a fiber over the second CRT coordinate, only the first-coordinate classes remain.
  let selected (d : ZMod (p ^ k * N)) (r : ZMod N) :=
    s.filter fun i => g i r = g i (crt (d * b i)).2
  let fiber (d : ZMod (p ^ k * N)) (r : ZMod N) :=
    (residueUnion s hm b d).filter fun x => (crt x).2 = r
  let slice (d : ZMod (p ^ k * N)) (r : ZMod N) :=
    (selected d r).biUnion fun i => residueClass (pow_dvd_pow p (he i)) (crt (d * b i)).1
  have cardFiber (d : ZMod (p ^ k * N)) (r : ZMod N) : (fiber d r).card = (slice d r).card := by
    apply Finset.card_bij' (fun x _ => (crt x).1) (fun t _ => crt.symm (t, r))
    · intro x hx
      obtain ⟨hx, hr⟩ := Finset.mem_filter.mp hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hleft, hright⟩ := (split i x _).mp hxi
      change (crt x).2 = r at hr
      exact Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_filter.mpr ⟨hi, hr ▸ hright⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleft⟩⟩
    · intro t ht
      obtain ⟨i, hi, hti⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨hi, hright⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, (split i _ _).mpr ?_⟩, ?_⟩
      · simpa only [RingEquiv.apply_symm_apply] using ⟨(Finset.mem_filter.mp hti).2, hright⟩
      · rw [RingEquiv.apply_symm_apply]
    · intro x hx
      have hr : (crt x).2 = r := (Finset.mem_filter.mp hx).2
      rw [← hr, Prod.mk.eta, RingEquiv.symm_apply_apply]
    · intro t _
      rw [RingEquiv.apply_symm_apply]
  let u := ZMod.unitOfCoprime p hpN
  have cartMul (i : ι) :
      crt ((p : ZMod (p ^ k * N)) * b i) = ((p : ZMod (p ^ k)) * (crt (b i)).1,
        (p : ZMod N) * (crt (b i)).2) := by
    rw [map_mul, map_natCast]
    rfl
  have hselected (r : ZMod N) :
      selected (p : ZMod (p ^ k * N)) ((p : ZMod N) * r) = selected 1 r := by
    ext i
    simp only [selected, Finset.mem_filter, cartMul, one_mul]
    simp only [map_mul]
    have hu : IsUnit (g i (p : ZMod N)) := u.isUnit.map (g i)
    exact and_congr_right fun _ => ⟨hu.mul_left_cancel, congrArg (g i (p : ZMod N) * ·)⟩
  have hsum (d : ZMod (p ^ k * N)) :
      (residueUnion s hm b d).card = ∑ r : ZMod N, (fiber d r).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hreindex :
      (∑ r : ZMod N, (fiber (p : ZMod (p ^ k * N)) r).card) =
        ∑ r : ZMod N, (fiber (p : ZMod (p ^ k * N)) ((p : ZMod N) * r)).card := by
    refine Finset.sum_equiv ((Units.mulLeft u).symm) (by simp) fun r _ => ?_
    change (fiber (p : ZMod (p ^ k * N)) r).card =
      (fiber (p : ZMod (p ^ k * N)) ((Units.mulLeft u) ((Units.mulLeft u).symm r))).card
    rw [Equiv.apply_symm_apply]
  rw [hsum, hsum, hreindex]
  apply Finset.sum_le_sum
  intro r _
  rw [cardFiber, cardFiber]
  simpa only [slice, hselected, cartMul, residueUnion, one_mul] using
    card_mul_le_prime_pow (selected 1 r) e he (fun i => (crt (b i)).1) (p : ZMod (p ^ k))

private theorem card_mul_le {ι : Type*} {M : ℕ} [NeZero M] (s : Finset ι)
    {m : ι → ℕ} (hm : ∀ i, m i ∣ M) (b : ι → ZMod M) (a : ZMod M) :
    (residueUnion s hm b a).card ≤ (residueUnion s hm b 1).card := by
  have hM : M ≠ 0 := NeZero.ne M
  have hnat (q : ℕ) : q ≠ 0 → ∀ c : ι → ZMod M,
      (residueUnion s hm c (q : ZMod M)).card ≤ (residueUnion s hm c 1).card := by
    induction q using Nat.recOnMul with
    | zero => simp
    | one => simp
    | prime p hp =>
      intro _ c
      have hm0 i : m i ≠ 0 := ne_zero_of_dvd_ne_zero hM (hm i)
      exact card_prime_mul_le_of_crt (Nat.ordProj_mul_ordCompl_eq_self M p)
        (Nat.coprime_ordCompl hp hM) s hm
        (fun i => (m i).factorization p) (fun i => ordCompl[p] (m i))
        (fun i => ((Nat.factorization_le_iff_dvd (hm0 i) hM).mpr (hm i)) p)
        (fun i => Nat.ordCompl_dvd_ordCompl_of_dvd (hm i) p)
        (fun i => Nat.ordProj_mul_ordCompl_eq_self (m i) p)
        (fun i => (Nat.coprime_ordCompl hp (hm0 i)).pow_left _) c
    | mul q r ihq ihr =>
      intro hqr c
      have hq := ihq (left_ne_zero_of_mul hqr) (fun i => (r : ZMod M) * c i)
      have hr := ihr (right_ne_zero_of_mul hqr) c
      simp only [residueUnion, Nat.cast_mul, mul_assoc, one_mul] at hq hr ⊢
      exact hq.trans hr
  -- Choose a positive natural representative, including when the multiplier is zero.
  have ha : ((a.val + M : ℕ) : ZMod M) = a := by simp
  rw [← ha]
  exact hnat (a.val + M) (Nat.ne_of_gt (Nat.add_pos_right _ (Nat.pos_of_ne_zero hM))) b

private theorem card_range_eq_card_zmod {ι : Type*} {M : ℕ} [NeZero M] (s : Finset ι)
    {m : ι → ℕ} (hm : ∀ i, m i ∣ M) (b : ι → ℤ) (a : ℤ) :
    (s.biUnion fun i => (Finset.range M).filter fun (x : ℕ) =>
        (x : ℤ) ≡ a * b i [ZMOD ↑(m i)]).card =
      (residueUnion s hm (fun i => (b i : ZMod M)) (a : ZMod M)).card := by
  have hmem (x : ℕ) (hx : x < M) :
      x ∈ (s.biUnion fun i => (Finset.range M).filter fun (y : ℕ) =>
          (y : ℤ) ≡ a * b i [ZMOD ↑(m i)]) ↔
        (x : ZMod M) ∈ residueUnion s hm (fun i => (b i : ZMod M)) (a : ZMod M) := by
    simp only [residueUnion, residueClass, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
      Finset.mem_univ, hx, true_and, ← Int.cast_mul, map_intCast, map_natCast]
    simp only [← Int.cast_natCast (R := ZMod _), ZMod.intCast_eq_intCast_iff]
  apply Finset.card_nbij' (fun x : ℕ => (x : ZMod M)) ZMod.val
  · intro x hx
    have ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact (hmem x (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).mp hx
  · intro x hx
    rw [Finset.mem_coe] at hx
    exact (hmem x.val (ZMod.val_lt x)).mpr (by simpa only [ZMod.natCast_zmod_val] using hx)
  · intro x hx
    have ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact ZMod.val_cast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  · intro x _
    exact ZMod.natCast_zmod_val x

public section

namespace Finset

/-- In a finite family of residue classes with moduli dividing `M`, setting all residues to zero
minimizes the size of the union in `range M`. -/
theorem card_biUnion_filter_modEq_zero_le {ι : Type*} [Fintype ι] {M : ℕ}
    {m : ι → ℕ} (hm : ∀ i, m i ∣ M) (b : ι → ℤ) (a : ℤ) :
    (univ.biUnion fun i => (range M).filter fun (x : ℕ) => (x : ℤ) ≡ 0 [ZMOD ↑(m i)]).card ≤
      (univ.biUnion fun i => (range M).filter fun (x : ℕ) =>
        (x : ℤ) ≡ a * b i [ZMOD ↑(m i)]).card := by
  obtain rfl | hM := eq_or_ne M 0
  · simp
  have : NeZero M := ⟨hM⟩
  have hzero := card_range_eq_card_zmod univ hm b 0
  simp only [zero_mul, Int.cast_zero] at hzero
  rw [hzero, card_range_eq_card_zmod _ hm]
  simpa only [residueUnion, Int.cast_zero, one_mul, zero_mul] using
    card_mul_le univ hm (fun i => (a : ZMod M) * (b i : ZMod M)) 0

/-- In a finite family of residue classes with moduli dividing `M`, multiplying the residues
by a number coprime to `M` maximizes the size of the union in `range M`. -/
theorem card_biUnion_filter_modEq_le_of_coprime {ι : Type*} [Fintype ι] {M : ℕ}
    {m : ι → ℕ} (hm : ∀ i, m i ∣ M) (b : ι → ℤ) (a : ℤ) {u : ℕ} (hu : u.Coprime M) :
    (univ.biUnion fun i => (range M).filter fun (x : ℕ) => (x : ℤ) ≡ a * b i [ZMOD ↑(m i)]).card ≤
      (univ.biUnion fun i => (range M).filter fun (x : ℕ) =>
        (x : ℤ) ≡ (u : ℤ) * b i [ZMOD ↑(m i)]).card := by
  obtain rfl | hM := eq_or_ne M 0
  · simp
  have : NeZero M := ⟨hM⟩
  rw [card_range_eq_card_zmod _ hm, card_range_eq_card_zmod _ hm, Int.cast_natCast]
  let v := ZMod.unitOfCoprime u hu
  let c (i : ι) := (b i : ZMod M)
  refine (card_mul_le univ hm c (a : ZMod M)).trans ?_
  change (residueUnion univ hm c 1).card ≤ (residueUnion univ hm c (v : ZMod M)).card
  simpa only [residueUnion, one_mul, ← mul_assoc, Units.inv_mul] using
    card_mul_le univ hm (fun i => (v : ZMod M) * c i) (↑v⁻¹ : ZMod M)

/-- Multiplying the residues of a finite family of residue classes by any two numbers coprime to
the common multiple `M` gives unions of equal size in `range M`. -/
theorem card_biUnion_filter_modEq_eq_of_coprime {ι : Type*} [Fintype ι] {M : ℕ}
    {m : ι → ℕ} (hm : ∀ i, m i ∣ M) (b : ι → ℤ) {u v : ℕ} (hu : u.Coprime M) (hv : v.Coprime M) :
    (univ.biUnion fun i => (range M).filter fun (x : ℕ) =>
      (x : ℤ) ≡ (u : ℤ) * b i [ZMOD ↑(m i)]).card =
      (univ.biUnion fun i => (range M).filter fun (x : ℕ) =>
        (x : ℤ) ≡ (v : ℤ) * b i [ZMOD ↑(m i)]).card :=
  le_antisymm (card_biUnion_filter_modEq_le_of_coprime hm b u hv)
    (card_biUnion_filter_modEq_le_of_coprime hm b v hu)

end Finset
