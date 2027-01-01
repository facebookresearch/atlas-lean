/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CoveringSystem
import MathlibExt.NumberTheory.CoveringSystem.DiscardPrimePower
import MathlibExt.NumberTheory.CoveringSystem.TrifonovCovering
import Mathlib.Data.Nat.BitIndices
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
meta import Lean.Elab.Term
meta import Lean.Meta.Tactic.AuxLemma

/-!
# A lower bound on the largest modulus of a distinct covering system

We exclude a covering by distinct moduli from 5 through 107. After discarding prime powers
and merging the two multiples of 32, separate the classes with a factor of seven. The others
have period 720. Each point of this period they miss needs seven projected classes, and three
singleton layers force all missed points to agree modulo 4, 6, 9, 10 or 15.

The finite search fixes the ordinary classes one by one, identifying equivalent choices
by permutations of prime-power digits. To prune a branch, give nonnegative weights to the
uncovered points. Sum the largest weight each remaining class can cover, counting projected
classes at a discount for the required multiplicity. The kernel checks the weights, capacity
bounds, and exhaustion of the branches independently of the search heuristic.
-/

namespace MetaMathlibExt
namespace MinimumFiveMax

open Finset TrifonovCovering

-- For each of these prime powers q = p^a, we have 107 < q(p+1).
private def powers : List (ℕ × ℕ) :=
  [(2, 6), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1),
    (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1),
    (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1),
    (107, 1)]

private theorem discard {C : Finset (ℤ × ℕ)} (hc : Int.IsCoveringSystem C)
    (hi : Set.InjOn Prod.snd (C : Set (ℤ × ℕ))) (hb : ∀ c ∈ C, c.2 ≤ 107)
    {qs : List (ℕ × ℕ)} (hq : ∀ q ∈ qs, q.1.Prime ∧ 0 < q.2 ∧ 107 < q.1 ^ q.2 * (q.1 + 1)) :
    ∃ D ⊆ C, Int.IsCoveringSystem D ∧ ∀ c ∈ D, ∀ q ∈ qs, ¬ q.1 ^ q.2 ∣ c.2 := by
  induction qs with
  | nil => exact ⟨C, Subset.rfl, hc, by simp⟩
  | cons q qs ih =>
    obtain ⟨D, hs, hd, hn⟩ := ih fun a ha => hq a (List.mem_cons_of_mem _ ha)
    obtain ⟨hp, ha, hlt⟩ := hq q List.mem_cons_self
    have h := isCoveringSystem_filter_not_dvd_of_lt D hd (hi.mono hs) 107
      (fun c h => hb c (hs h)) hp ha hlt
    refine ⟨_, (filter_subset ..).trans hs, h, fun c hmem a he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact (mem_filter.mp hmem).2
    · exact hn c (mem_filter.mp hmem).1 a he

private def moduli : List ℕ :=
  [5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 28, 30, 32, 35, 36, 40, 42, 45, 48,
    56, 60, 63, 70, 72, 80, 84, 90, 96, 105]

private theorem candidates : ∀ n : Fin 108, 5 ≤ n.val →
    (∀ q ∈ powers, ¬ q.1 ^ q.2 ∣ n.val) → n.val ∈ moduli := by decide +kernel

-- Slot 96 is the extra class modulo 48, distinct from the slot for the original 48.
noncomputable section

private meta def modulus (d : ℕ) := if d = 96 then 48 else d

private meta def slots : List ℕ :=
  [5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 96, 60, 72, 80, 90]

private meta def layers : List ℕ := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15]

-- Pad missing classes before merging 32 and 96. The lcm of their quotients is 3.
private theorem merge {C : Finset (ℤ × ℕ)} (hc : Int.IsCoveringSystem C)
    (hi : Set.InjOn Prod.snd (C : Set (ℤ × ℕ))) (hb : ∀ c ∈ C, 5 ≤ c.2 ∧ c.2 ≤ 107) :
    ∃ f : ℕ → ℕ, ∀ z : ℕ,
      (∃ d ∈ slots, z ≡ f d [MOD modulus d]) ∨ ∃ d ∈ layers, z ≡ f (7 * d) [MOD 7 * d] := by
  obtain ⟨D, hs, hd, hn⟩ := discard hc hi (fun c h => (hb c h).2) (qs := powers)
    (by decide +kernel)
  let m : D → ℕ := fun c => c.val.2
  have hm : Function.Injective m := fun i j h => Subtype.ext (hi (hs i.2) (hs j.2) h)
  let r : ℕ → ℤ := Function.extend m (fun c => c.val.1) (fun _ => 0)
  let E := moduli.toFinset.image fun d => (r d, d)
  have he : Int.IsCoveringSystem E := by
    intro z
    obtain ⟨c, hc, hz⟩ := hd z
    obtain ⟨hl, hu⟩ := hb c (hs hc)
    have h : c.2 ∈ moduli := candidates ⟨c.2, by omega⟩ hl (hn c hc)
    refine ⟨_, mem_image_of_mem (fun d => (r d, d)) (List.mem_toFinset.mpr h), ?_⟩
    change z ≡ r (m ⟨c, hc⟩) [ZMOD c.2]
    rwa [show r (m ⟨c, hc⟩) = c.1 from hm.extend_apply _ _ _]
  have hp : ∀ c ∈ E, 0 < c.2 := by
    intro c hc
    obtain ⟨d, h, rfl⟩ := mem_image.mp hc
    exact (show ∀ d ∈ moduli, 0 < d by decide +kernel) d (List.mem_toFinset.mp h)
  have hmem (c : ℤ × ℕ) : c ∈ E ↔ ∃ d ∈ moduli, (r d, d) = c := by
    simp only [E, mem_image, List.mem_toFinset]
  have drop : {c ∈ E | 2 ^ 5 ∣ c.2} = {(r 32, 32), (r 96, 96)} := by
    apply Finset.ext
    intro c
    rw [mem_filter, hmem, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨d, h, rfl⟩, ht⟩
      change 2 ^ 5 ∣ d at ht
      have h' : ∀ n ∈ moduli, 2 ^ 5 ∣ n → n = 32 ∨ n = 96 := by decide +kernel
      rcases h' d h ht with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨32, by decide +kernel, rfl⟩, show 2 ^ 5 ∣ 32 by decide⟩
      · exact ⟨⟨96, by decide +kernel, rfl⟩, show 2 ^ 5 ∣ 96 by decide⟩
  obtain ⟨a, ha⟩ := exists_isCoveringSystem_merge_prime_power E he hp (p := 2) (a := 5)
    (by decide) (by decide) (by rw [drop]; simp)
  rw [drop, lcm_insert, lcm_singleton] at ha
  have heq : 2 ^ (5 - 1) * GCDMonoid.lcm (32 / 2 ^ 5 : ℕ) (normalize (96 / 2 ^ 5)) = 48 := by
    decide +kernel
  rw [heq] at ha
  let f := fun d => if d = 96 then a.natMod 48 else (r d).natMod d
  have convert (z d : ℕ) (b : ℤ) (h : 0 < d) (hz : (z : ℤ) ≡ b [ZMOD d]) :
      z ≡ b.natMod d [MOD d] := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Int.natMod_lt h.ne')]
    simpa only [Int.natMod, ← Int.natCast_emod, Int.toNat_natCast] using congrArg Int.toNat hz
  refine ⟨f, fun z => ?_⟩
  obtain ⟨c, hc, hz⟩ := ha z
  rcases mem_insert.mp hc with rfl | hc
  · exact .inl ⟨96, by decide, convert z 48 a (by decide) hz⟩
  obtain ⟨hc, hnot⟩ := mem_filter.mp hc
  have hpos := hp c hc
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
  have hne : d ≠ 96 := fun h => hnot (show 2 ^ 5 ∣ d from h ▸ (by decide : 2 ^ 5 ∣ 96))
  have h : z ≡ f d [MOD d] := by simpa [f, hne] using convert z d (r d) hpos hz
  have cases : ∀ d ∈ moduli, ¬ 2 ^ 5 ∣ d → d ∈ slots ∨ ∃ e ∈ layers, d = 7 * e := by
    decide +kernel
  rcases cases d (List.mem_toFinset.mp hd) hnot with hslot | ⟨e, he, rfl⟩
  · exact .inl ⟨d, hslot, by simpa [modulus, hne] using h⟩
  · exact .inr ⟨e, he, h⟩

private def cases : List ℕ := [4, 6, 9, 10, 15]

private theorem slots_dvd : ∀ d ∈ slots, modulus d ∣ 720 := by decide +kernel
private theorem layers_dvd : ∀ d ∈ layers, d ∣ 720 := by decide +kernel

-- Every point missed by the ordinary slots needs seven projected classes. In addition,
-- all such points agree modulo g. We keep a prefix of fixed ordinary classes.
private def Possible (g : ℕ) (ps : List (ℕ × ℕ)) (ds : List ℕ) : Prop :=
  ∃ f b : ℕ → ℕ, ∀ z : ℕ, (∃ c ∈ ps, z ≡ c.2 [MOD c.1]) ∨
    (∃ d ∈ ds, z ≡ f d [MOD modulus d]) ∨
    (z % g = 0 ∧ 7 ≤ #{d ∈ layers.toFinset | z ≡ b d [MOD d]})

-- At least three of the seven nonempty fibres of an eleven-element set are singletons.
private theorem three {u : ℕ → ℕ} (hu : ∀ d ∈ layers.toFinset, u d ∈ range 7)
    (hne : ∀ i ∈ range 7, ∃ d ∈ layers.toFinset, u d = i) :
    2 < #{d ∈ layers.toFinset | ∀ e ∈ layers, u e = u d → e = d} := by
  let t := layers.toFinset
  let s := {d ∈ t | ∀ e ∈ layers, u e = u d → e = d}
  have hl (i : ℕ) (hi : i ∈ range 7) :
      2 ≤ #{d ∈ t | u d = i} + #{d ∈ s | u d = i} := by
    obtain ⟨d, hd, hdi⟩ := hne i hi
    have h : d ∈ t.filter (fun x => u x = i) := mem_filter.mpr ⟨hd, hdi⟩
    have hpos := card_pos.mpr ⟨d, h⟩
    by_cases he : #{d ∈ t | u d = i} = 1
    · obtain ⟨a, ha⟩ := card_eq_one.mp he
      have hda := mem_singleton.mp (ha ▸ h : d ∈ ({a} : Finset ℕ))
      have hds : d ∈ s := by
        refine mem_filter.mpr ⟨hd, fun e he heu => ?_⟩
        have hm : e ∈ t.filter (fun x => u x = i) :=
          mem_filter.mpr ⟨List.mem_toFinset.mpr he, heu.trans hdi⟩
        rw [ha, mem_singleton] at hm
        exact hm.trans hda.symm
      have : 0 < #{d ∈ s | u d = i} := card_pos.mpr ⟨d, mem_filter.mpr ⟨hds, hdi⟩⟩
      omega
    · omega
  have hsum (v : Finset ℕ) (hv : v ⊆ t) : ∑ i ∈ range 7, #{d ∈ v | u d = i} = #v := by
    simpa only [sum_const, smul_eq_mul, mul_one] using
      sum_fiberwise_of_maps_to (s := v) (fun d hd => hu d (hv hd)) (fun _ => (1 : ℕ))
  have h := sum_le_sum hl
  rw [sum_add_distrib, hsum t Subset.rfl, hsum s (filter_subset ..), sum_const, card_range,
    smul_eq_mul, show #t = 11 by decide +kernel] at h
  change 2 < #s
  omega

private theorem project {f : ℕ → ℕ} (hf : ∀ z : ℕ,
    (∃ d ∈ slots, z ≡ f d [MOD modulus d]) ∨ ∃ d ∈ layers, z ≡ f (7 * d) [MOD 7 * d]) :
    ∃ g ∈ cases, Possible g [] slots := by
  let u := fun d => f (7 * d) % 7
  let missed := fun z => ¬ ∃ d ∈ slots, z ≡ f d [MOD modulus d]
  have lift (z : ℕ) (hz : missed z) (i) (hi : i ∈ range 7) :
      ∃ d ∈ layers.toFinset, u d = i ∧ z ≡ f (7 * d) [MOD d] := by
    obtain ⟨w, hw, hiw⟩ := Nat.chineseRemainder (by decide : Nat.Coprime 720 7) z i
    rcases hf w with ⟨d, hd, he⟩ | ⟨d, hd, he⟩
    · exact (hz ⟨d, hd, (hw.symm.of_dvd (slots_dvd d hd)).trans he⟩).elim
    · refine ⟨d, List.mem_toFinset.mpr hd, ?_, (hw.symm.of_dvd (layers_dvd d hd)).trans
        (he.of_dvd (dvd_mul_left ..))⟩
      exact Eq.trans ((he.symm.of_dvd (dvd_mul_right ..)).trans hiw)
        (Nat.mod_eq_of_lt (mem_range.mp hi))
  by_cases hex : ∃ z, missed z
  swap
  · exact ⟨4, by decide, f, f, fun z => .inr (.inl (not_not.mp fun h => hex ⟨z, h⟩))⟩
  obtain ⟨t, ht⟩ := hex
  have hu (d : ℕ) (_ : d ∈ layers.toFinset) : u d ∈ range 7 :=
    mem_range.mpr (Nat.mod_lt _ (by decide))
  have hs := three hu fun i hi => by
    obtain ⟨d, hd, he, _⟩ := lift t ht i hi
    exact ⟨d, hd, he⟩
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp hs
  have triples : ∀ a ∈ layers, ∀ b ∈ layers, ∀ c ∈ layers, a ≠ b → a ≠ c → b ≠ c →
      ∃ g ∈ cases, g ∣ (a.lcm b).lcm c := by decide +kernel
  obtain ⟨g, hg, hd⟩ := triples a (List.mem_toFinset.mp (mem_filter.mp ha).1)
    b (List.mem_toFinset.mp (mem_filter.mp hb).1) c (List.mem_toFinset.mp (mem_filter.mp hc).1)
    hab hac hbc
  let shift := 720 - t % 720
  have hs0 : t + shift ≡ 0 [MOD 720] := by unfold shift Nat.ModEq; omega
  have move {z v d : ℕ} (hd : d ∣ 720) (h : z + t ≡ v [MOD d]) : z ≡ v + shift [MOD d] := by
    have h' := (hs0.of_dvd hd).add_left z
    rw [← add_assoc, add_zero] at h'
    exact h'.symm.trans (h.add_right _)
  refine ⟨g, hg, fun d => f d + shift, fun d => f (7 * d) + shift, fun z => .inr ?_⟩
  by_cases hz : missed (z + t)
  swap
  · obtain ⟨d, hd, he⟩ := not_not.mp hz
    exact .inl ⟨d, hd, move (slots_dvd d hd) he⟩
  right
  constructor
  · have singleton {d} (h : d ∈ layers.toFinset ∧ ∀ e ∈ layers, u e = u d → e = d)
        {y : ℕ} (hy : missed y) : y ≡ f (7 * d) [MOD d] := by
      obtain ⟨e, he, heu, hey⟩ := lift y hy (u d) (hu d h.1)
      rwa [h.2 e (List.mem_toFinset.mp he) heu] at hey
    have div {d} (h : d ∈ layers.toFinset ∧ ∀ e ∈ layers, u e = u d → e = d) : d ∣ z := by
      have h' := (singleton h hz).trans (singleton h ht).symm
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' t (by simpa using h'))
    exact Nat.mod_eq_zero_of_dvd (hd.trans (Nat.lcm_dvd (Nat.lcm_dvd (div (mem_filter.mp ha))
      (div (mem_filter.mp hb))) (div (mem_filter.mp hc))))
  · let s := {d ∈ layers.toFinset | z ≡ f (7 * d) + shift [MOD d]}
    have hsub : range 7 ⊆ s.image u := by
      intro i hi
      obtain ⟨d, hd, he, hz⟩ := lift _ hz i hi
      exact mem_image.mpr ⟨d, mem_filter.mpr ⟨hd, move (layers_dvd d (List.mem_toFinset.mp hd))
        hz⟩, he⟩
    exact (card_range 7).symm.le.trans ((card_le_card hsub).trans card_image_le)

-- Along each prime-power chain, two unused children of the same residue may be swapped.
-- The third entry shifts the first child down to its predecessor and leaves the other
-- prime-power coordinates unchanged.
private meta def moves : List (ℕ × ℕ × ℕ) :=
  [(2, 1, 495), (4, 2, 270), (8, 4, 540), (16, 8, 360), (3, 1, 80), (9, 3, 240), (5, 1, 144)]

private def rank (x : ℕ) := x % 16 + x % 9 + x % 5

private theorem move_props : ∀ a ∈ moves, a.2.2 ≤ 720 ∧ a.1 ∣ 720 ∧
    (∀ d ∈ cases ++ slots.map modulus ++ layers, ¬ a.1 ∣ d → d ∣ a.2.2) ∧
    (∀ r : Fin 720, a.2.1 ≤ r.val % a.1 →
      (r.val + a.2.2) % a.1 = r.val % a.1 - a.2.1 ∧ rank (r.val + a.2.2) < rank r.val) := by
  decide +kernel

private def swap (q u v h x : ℕ) :=
  if x % q = u then x + h else if x % q = v then x + (720 - h) else x

private theorem swap_congr {q u v h d x y : ℕ} (hd : d ∣ 720)
    (hs : ¬ q ∣ d → d ∣ h) (he : x ≡ y [MOD d]) :
    swap q u v h x ≡ swap q u v h y [MOD d] := by
  by_cases hq : q ∣ d
  · have eq : x % q = y % q := he.of_dvd hq
    unfold swap
    rw [eq]
    split_ifs <;> first | exact he | exact he.add_right _
  · have hfix (t : ℕ) : swap q u v h t ≡ t [MOD d] := by
      have hh' := Nat.modEq_zero_iff_dvd.mpr (hs hq)
      have hrev := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_sub hd (hs hq))
      unfold swap
      split_ifs
      · simpa only [add_zero] using hh'.add_left t
      · simpa only [add_zero] using hrev.add_left t
      · rfl
    exact (hfix x).trans (he.trans (hfix y).symm)

private theorem swap_surj {q u v h : ℕ} (hq : q ∣ 720) (hh : h ≤ 720) (hu : u < q)
    (he : (u + h) % q = v) (hne : v ≠ u) (t : ℕ) : ∃ y, swap q u v h y ≡ t [MOD 720] := by
  have back : u + h + (720 - h) ≡ u [MOD 720] := by unfold Nat.ModEq; omega
  by_cases htu : t % q = u
  · have ht : t ≡ u [MOD q] := htu.trans (Nat.mod_eq_of_lt hu).symm
    have hv : (t + h) % q = v := Eq.trans (ht.add_right h) he
    refine ⟨t + h, ?_⟩
    simp only [swap, hv, ite_eq_right hne, ite_true]
    unfold Nat.ModEq
    omega
  by_cases htv : t % q = v
  · have ht : t ≡ u + h [MOD q] := htv.trans he.symm
    have hu' : (t + (720 - h)) % q = u :=
      Eq.trans ((ht.add_right _).trans (back.of_dvd hq)) (Nat.mod_eq_of_lt hu)
    refine ⟨t + (720 - h), ?_⟩
    simp only [swap, hu', ite_true]
    unfold Nat.ModEq
    omega
  exact ⟨t, by simp [swap, htu, htv, Nat.ModEq]⟩

private def periods := cases ++ slots.map modulus ++ layers

private theorem period : ∀ d ∈ periods, d ∣ 720 := by decide +kernel

private theorem transport {g : ℕ} {ps : List (ℕ × ℕ)} {ds : List ℕ} {d r : ℕ}
    (hg : g ∈ cases) (hp : ∀ c ∈ ps, c.1 ∈ periods) (hs : ds ⊆ slots) (hd : d ∈ periods)
    (hc : Possible g ((d, r) :: ps) ds) (T : ℕ → ℕ)
    (ht : ∀ t, ∃ y, T y ≡ t [MOD 720])
    (hm : ∀ e ∈ periods, ∀ x y, x ≡ y [MOD e] → T x ≡ T y [MOD e])
    (hf : ∀ c ∈ (g, 0) :: ps, T c.2 ≡ c.2 [MOD c.1]) : Possible g ((d, T r) :: ps) ds := by
  obtain ⟨f, b, hc⟩ := hc
  refine ⟨T ∘ f, T ∘ b, fun t => ?_⟩
  obtain ⟨y, hy⟩ := ht t
  have lift {e v} (he : e ∈ periods) (hv : y ≡ v [MOD e]) : t ≡ T v [MOD e] :=
    (hy.symm.of_dvd (period e he)).trans (hm e he y v hv)
  rcases hc y with ⟨c, he, hv⟩ | ⟨i, hi, hv⟩ | ⟨hy0, hnum⟩
  · left
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, List.mem_cons_self, lift hd hv⟩
    · exact ⟨c, List.mem_cons_of_mem _ he, (lift (hp c he) hv).trans
        (hf c (List.mem_cons_of_mem _ he))⟩
  · exact .inr (.inl ⟨i, hi, lift (by simp [periods, List.mem_map_of_mem (f := modulus)
      (hs hi)]) hv⟩)
  · have hz := (lift (show g ∈ periods by simp [periods, hg])
        (show y ≡ 0 [MOD g] by simpa [Nat.ModEq] using hy0)).trans (hf _ List.mem_cons_self)
    refine .inr (.inr ⟨by simpa [Nat.ModEq] using hz, hnum.trans (card_le_card ?_)⟩)
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, lift (by simp [periods, List.mem_toFinset.mp hi]) he⟩

private meta def mark (q r : ℕ) := q * q + r % q

private meta def record (d r : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | a :: as => (if d % a.1 = 0 then 1 <<< mark a.1 r else 0) ||| record d r as

private theorem recorded {d r : ℕ} {as : List (ℕ × ℕ × ℕ)} {a : ℕ × ℕ × ℕ}
    (ha : a ∈ as) (hd : a.1 ∣ d) : (record d r as).testBit (mark a.1 r) := by
  induction as with
  | nil => simp at ha
  | cons b bs ih =>
    rw [record, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp ha with rfl | h
    · left
      simp [Nat.mod_eq_zero_of_dvd hd, Nat.testBit_shiftLeft]
    · exact .inr (ih h)

private def Known (ps : List (ℕ × ℕ)) (u : ℕ) : Prop :=
  ∀ c ∈ ps, ∀ a ∈ moves, a.1 ∣ c.1 → u.testBit (mark a.1 c.2)

private def allowed (d r u : ℕ) := moves.all fun (q, i, _) =>
  d % q != 0 || r % q < i || u.testBit (mark q r) || u.testBit (q * q + (r % q - i))

private theorem pick {g u i : ℕ} {ps : List (ℕ × ℕ)} {ds : List ℕ} (hg : g ∈ cases)
    (hp : ∀ c ∈ ps, c.1 ∈ periods) (hs : ds ⊆ slots) (hi : i ∈ ds)
    (hu : Known ((g, 0) :: ps) u) (hc : Possible g ps ds) :
    ∃ r < modulus i, allowed (modulus i) r u ∧
      Possible g ((modulus i, r) :: ps) (ds.filter (· != i)) := by
  classical
  let d := modulus i
  let ds' := ds.filter (· != i)
  have hd : d ∈ periods := by simp [d, periods, List.mem_map_of_mem (f := modulus) (hs hi)]
  have hd0 := Nat.pos_of_dvd_of_pos (period d hd) (by decide)
  have existsRank : ∃ n, ∃ y, rank y = n ∧ Possible g ((d, y) :: ps) ds' := by
    obtain ⟨f, b, hc⟩ := hc
    refine ⟨_, f i, rfl, f, b, fun z => ?_⟩
    rcases hc z with ⟨c, he, hv⟩ | ⟨j, hj, he⟩ | h
    · exact .inl ⟨c, List.mem_cons_of_mem _ he, hv⟩
    · by_cases h : j = i
      · subst j; exact .inl ⟨_, List.mem_cons_self, he⟩
      · exact .inr (.inl ⟨j, List.mem_filter.mpr ⟨hj, by simp [h]⟩, he⟩)
    · exact .inr (.inr h)
  obtain ⟨y, hy, hc⟩ := Nat.find_spec existsRank
  refine ⟨y % d, Nat.mod_lt _ hd0, ?_, ?_⟩
  · rw [allowed, List.all_eq_true]
    rintro ⟨q, i, h⟩ ha
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_iff]
    by_contra! hbad
    obtain ⟨⟨⟨hdq, hi⟩, hn⟩, hn'⟩ := hbad
    have hqd := Nat.dvd_of_mod_eq_zero hdq
    unfold mark at hn
    rw [Nat.mod_mod_of_dvd _ hqd] at hi hn hn'
    obtain ⟨hh, hq, he, hr⟩ := move_props (q, i, h) ha
    have hm : (y + h) % q = y % q - i ∧ rank (y + h) < rank y := by
      have e : (y % 720) % q = y % q := Nat.mod_mod_of_dvd y hq
      have hr' := hr ⟨y % 720, Nat.mod_lt y (by decide)⟩ (by simpa only [e] using hi)
      change (y % 720 + h) % q = y % 720 % q - i ∧ rank (y % 720 + h) < rank (y % 720) at hr'
      rw [e, show (y % 720 + h) % q = (y + h) % q from
        ((Nat.mod_modEq y 720).of_dvd hq).add_right h] at hr'
      exact ⟨hr'.1, by unfold rank at *; omega⟩
    have hne : y % q - i ≠ y % q := by
      have hpos := (show ∀ a ∈ moves, 0 < a.2.1 by decide) (q, i, h) ha
      change 0 < i at hpos
      omega
    let T := swap q (y % q) (y % q - i) h
    have hf (c) (hc : c ∈ (g, 0) :: ps) : T c.2 ≡ c.2 [MOD c.1] := by
      have hd' : c.1 ∈ periods := by
        rcases List.mem_cons.mp hc with rfl | hc
        · simp [periods, hg]
        · exact hp c hc
      by_cases hqc : q ∣ c.1
      · have ht := hu c hc (q, i, h) ha hqc
        change u.testBit (q * q + c.2 % q) at ht
        have h1 : c.2 % q ≠ y % q := by intro e; rw [e] at ht; grind
        have h2 : c.2 % q ≠ y % q - i := by intro e; rw [e] at ht; grind
        simp [T, swap, h1, h2, Nat.ModEq]
      · have h1 := Nat.modEq_zero_iff_dvd.mpr (he _ hd' hqc)
        have h2 := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_sub (period _ hd') (he _ hd' hqc))
        unfold T swap
        split_ifs
        · simpa only [add_zero] using h1.add_left c.2
        · simpa only [add_zero] using h2.add_left c.2
        · rfl
    have hc' := transport hg hp (fun _ hj => hs (List.mem_filter.mp hj).1) hd hc T
      (swap_surj hq hh (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos hq (by decide)))
        (by rw [Nat.mod_add_mod]; exact hm.1) hne)
      (fun e he' _ _ => swap_congr (period e he') (he e he')) hf
    have hmin := Nat.find_min' existsRank ⟨T y, rfl, hc'⟩
    rw [← hy] at hmin
    simp only [T, swap, ite_true] at hmin
    exact hm.2.not_ge hmin
  · obtain ⟨f, b, hc⟩ := hc
    refine ⟨f, b, fun z => ?_⟩
    rcases hc z with ⟨c, he, hz⟩ | h
    · left
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨_, List.mem_cons_self, hz.trans (Nat.mod_modEq ..).symm⟩
      · exact ⟨c, List.mem_cons_of_mem _ he, hz⟩
    · exact .inr h

-- Pack weights into base 2^20. Even 720 weights of 511 add without a carry into bit 19.
private meta abbrev base : ℕ := 1048576
private meta def field (d : ℕ) := (1 <<< (20 * d)) - 1
private def rep (d : ℕ) := periodicMask 20 d
private def mask (d r : ℕ) := periodicMask (20 * d) (720 / d) <<< (20 * r)
private meta def digit (x i : ℕ) := (x >>> (20 * i)) % base
private def pack (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * base ^ i

private theorem field_eq (d : ℕ) : field d = base ^ d - 1 := by
  rw [field, Nat.shiftLeft_eq, one_mul, pow_mul]
  rfl

private theorem pack_step (n : ℕ) (f : ℕ → ℕ) :
    pack (n + 1) f = f 0 + base * pack n (fun i => f (i + 1)) := by
  unfold pack
  rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
  simp only [pow_succ', mul_left_comm (f _)]

private theorem digit_pack {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < base) {i : ℕ}
    (hi : i < n) : digit (pack n f) i = f i := by
  rw [digit, Nat.shiftRight_eq_div_pow, pow_mul, show 2 ^ 20 = base by decide]
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [pack_step]
    have h0 := hf 0 (by omega)
    cases i with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < base),
        Nat.div_eq_of_lt h0, zero_add]
      exact ih (fun j hj => hf _ (by omega)) (by omega)

private theorem unpack {x n : ℕ} (hx : x < base ^ n) : pack n (digit x) = x := by
  induction n generalizing x with
  | zero => simp [pack, show x = 0 by simpa using hx]
  | succ n ih =>
    have h : (fun i => digit x (i + 1)) = digit (x / base) := by
      funext i
      simp only [digit, Nat.shiftRight_eq_div_pow, pow_mul, show 2 ^ 20 = base by decide,
        Nat.div_div_eq_div_mul, pow_succ']
    have h' : x / base < base ^ n := (Nat.div_lt_iff_lt_mul (by decide : 0 < base)).mpr
      (by rwa [← pow_succ])
    rw [pack_step, h, ih h', show digit x 0 = x % base by simp [digit], Nat.mod_add_div]

private theorem digit_and (x y i : ℕ) : digit (x &&& y) i = digit x i &&& digit y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit, show base = 2 ^ 20 by decide, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_and]
  cases decide (j < 20) <;> simp

private theorem rep_eq (d : ℕ) : rep d = pack d (fun _ => 1) := by
  unfold rep pack
  induction d with
  | zero => simp [periodicMask_zero]
  | succ d ih =>
    rw [periodicMask_succ (by decide), ih, sum_range_succ']
    simp only [pow_succ', one_mul, ← mul_sum]
    rfl

private theorem mask_eq {d r : ℕ} (hd : d ∣ 720) (hr : r < d) :
    mask d r * 511 = pack 720 (fun i => if i % d = r then 511 else 0) := by
  have hgeom : ∀ k, periodicMask (20 * d) k = ∑ j ∈ range k, base ^ (d * j) := by
    intro k
    induction k with
    | zero => simp [periodicMask_zero]
    | succ k ih =>
      rw [periodicMask_succ (by omega), ih, sum_range_succ', pow_mul,
        show 2 ^ 20 = base by decide, mul_comm (base ^ d)]
      simp only [Nat.mul_succ, Nat.mul_zero, pow_zero, pow_add, ← sum_mul]
  have heq : {i ∈ range 720 | i % d = r} = (range (720 / d)).image (fun j => r + d * j) := by
    ext i
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hi, he⟩
      exact ⟨i / d, (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by rwa [Nat.div_mul_cancel hd]),
        by rw [← he, Nat.mod_add_div]⟩
    · rintro ⟨j, hj, rfl⟩
      have hle := Nat.mul_le_mul_left d hj
      rw [Nat.mul_div_cancel' hd, Nat.mul_succ] at hle
      exact ⟨by omega, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]⟩
  rw [mask, hgeom, Nat.shiftLeft_eq, pow_mul, pack, sum_mul, sum_mul]
  simp only [ite_mul, zero_mul, ← sum_filter, heq]
  rw [sum_image]
  · apply sum_congr rfl
    intro j _
    rw [pow_add, show 2 ^ 20 = base by decide]
    ac_rfl
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (Nat.add_left_cancel h)

private def Small (w : ℕ) := w < base ^ 720 ∧ ∀ i < 720, digit w i ≤ 511

private theorem Small.and {w : ℕ} (hw : Small w) (x : ℕ) : Small (w &&& x) := by
  refine ⟨Nat.and_le_left.trans_lt hw.1, fun i hi => ?_⟩
  rw [digit_and]
  exact Nat.and_le_left.trans (hw.2 i hi)

private theorem mask_digit {d r i : ℕ} (hd : d ∣ 720) (hr : r < d) (hi : i < 720) :
    digit (mask d r * 511) i = if i % d = r then 511 else 0 := by
  rw [mask_eq hd hr, digit_pack (fun j _ => by split <;> decide) hi]

private def mass (w d r : ℕ) := ∑ i ∈ range 720 with i % d = r, digit w i

private theorem mass_lt {w : ℕ} (hw : Small w) (d r : ℕ) : mass w d r < 524288 := by
  unfold mass
  apply lt_of_le_of_lt (sum_le_sum (fun i hi => hw.2 i (mem_range.mp (mem_filter.mp hi).1)))
  rw [sum_const, smul_eq_mul]
  have h := card_filter_le (range 720) (fun i => i % d = r)
  rw [card_range] at h
  omega

private theorem pack_lt {d : ℕ} (hd : 0 < d) {f : ℕ → ℕ} (hf : ∀ i, f i < 524288) :
    pack d f < base ^ d - 1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [pack, sum_range_succ, pow_succ]
    obtain _ | d := d
    · simpa [base] using (show f 0 < 1048575 by have := hf 0; omega)
    · have h := ih (by omega)
      unfold pack at h
      have h' := Nat.mul_le_mul_right (base ^ (d + 1)) (show f (d + 1) ≤ 524288 from (hf _).le)
      rw [mul_comm 524288] at h'
      unfold base at *
      omega

-- Reducing modulo B^d - 1 folds a polynomial into its d residue classes.
private theorem histogram {w : ℕ} (hw : Small w) {d : ℕ} (hd : 0 < d) :
    w % field d = pack d (mass w d) := by
  rw [field_eq]
  have hpow (i : ℕ) : base ^ i ≡ base ^ (i % d) [MOD base ^ d - 1] := by
    have h := (Nat.modEq_sub (show 1 ≤ base ^ d from Nat.one_le_pow _ _ (by decide))).pow (i / d)
    rw [one_pow] at h
    have he := h.mul_left (base ^ (i % d))
    rwa [← pow_mul, ← pow_add, Nat.mod_add_div, mul_one] at he
  have h : pack d (mass w d) = ∑ i ∈ range 720, digit w i * base ^ (i % d) := by
    rw [← sum_fiberwise_of_maps_to (s := range 720) (t := range d)
      (g := fun i => i % d) (fun i _ => mem_range.mpr (Nat.mod_lt _ hd))]
    apply sum_congr rfl
    intro r _
    rw [mass, sum_mul]
    apply sum_congr rfl
    exact fun i hi => by rw [(mem_filter.mp hi).2]
  conv_rhs => rw [← Nat.mod_eq_of_lt (pack_lt hd (mass_lt hw d)), h]
  conv_lhs => rw [← unpack hw.1, pack]
  rw [sum_nat_mod, sum_nat_mod (range 720) (base ^ d - 1) (fun i => digit w i * base ^ (i % d))]
  exact congrArg (· % (base ^ d - 1)) (sum_congr rfl fun i _ => (hpow i).mul_left _)

private theorem total {w : ℕ} (hw : Small w) : w % 1048575 = ∑ i ∈ range 720, digit w i := by
  rw [show 1048575 = field 1 by decide, histogram hw (by decide), pack, range_one,
    sum_singleton, pow_zero, mul_one, mass, filter_true_of_mem (fun _ _ => Nat.mod_one _)]

private theorem hit {w d r : ℕ} (hw : Small w) (hd : d ∣ 720) (hr : r < d) :
    (w &&& (mask d r * 511)) % 1048575 = mass w d r := by
  rw [total (hw.and _), mass, sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [digit_and, mask_digit hd hr (mem_range.mp hi)]
  split
  · rw [show 511 = 2 ^ 9 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by have := hw.2 i (mem_range.mp hi); omega)
  · simp

private meta def above (h ones m : ℕ) := (((524288 - m) * ones + h) >>> 19) &&& ones

private def checkCap (w d caps : ℕ) :=
  let m := digit caps d
  if m < 524288 && above (w % field d) (rep d) (m + 1) == 0 then m else 10000000

private theorem le_checkCap {w d r : ℕ} (hw : Small w) (hr : r < d) (caps : ℕ) :
    mass w d r ≤ checkCap w d caps := by
  have hlt := mass_lt hw d r
  rw [checkCap]
  split
  case isFalse => omega
  rename_i h
  rw [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at h
  let m := digit caps d
  let f := fun i => (524288 - (m + 1)) + mass w d i
  have hf : ∀ i < d, f i < base := by
    intro i _
    have := mass_lt hw d i
    unfold f base
    omega
  have heq : (524288 - (m + 1)) * rep d + w % field d = pack d f := by
    rw [rep_eq, histogram hw (show 0 < d by omega)]
    simp only [pack, f, add_mul, sum_add_distrib, mul_sum, one_mul]
  have hbit : (rep d).testBit (20 * r) := by
    rw [rep, testBit_periodicMask (by decide), decide_eq_true_iff]
    exact ⟨by simp, by omega⟩
  have hz := congrArg (fun x : ℕ => x.testBit (20 * r)) h.2
  change (above _ _ (m + 1)).testBit _ = _ at hz
  rw [above, heq, Nat.testBit_and, hbit, Bool.and_true, Nat.testBit_shiftRight,
    Nat.zero_testBit] at hz
  have hh : (digit (pack d f) r).testBit 19 = false := by
    rw [digit, show base = 2 ^ 20 by decide, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      add_comm (20 * r), hz, Bool.and_false]
  rw [digit_pack hf hr, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hh
  have := hf r hr
  change mass w d r ≤ m
  unfold f base at *
  omega

-- Each remaining slot contributes at most one entry of its histogram. The two slots
-- for modulus 48 have identical bounds, but both terms occur in the sum.
private def sumCap (w caps : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => checkCap w (modulus d) caps + sumCap w caps ds

private def hits (ds : List ℕ) (f : ℕ → ℕ) (z : ℕ) :=
  #{d ∈ ds.toFinset | z ≡ f d [MOD modulus d]}

private theorem le_sumCap {w : ℕ} (hw : Small w) (caps : ℕ) (ds : List ℕ) (f : ℕ → ℕ)
    (hd : ∀ d ∈ ds, modulus d ∣ 720) :
    ∑ i ∈ range 720, hits ds f i * digit w i ≤ sumCap w caps ds := by
  have h : ∑ i ∈ range 720, hits ds f i * digit w i =
      ∑ d ∈ ds.toFinset, mass w (modulus d) (f d % modulus d) := by
    simp only [mass, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [hits, ← smul_eq_mul, ← sum_const, sum_filter]
    rfl
  rw [h]
  clear h
  induction ds with
  | nil => simp [sumCap]
  | cons d ds ih =>
    have ht := ih (fun j hj => hd j (List.mem_cons_of_mem _ hj))
    rw [sumCap, List.toFinset_cons]
    by_cases hm : d ∈ ds.toFinset
    · rw [insert_eq_of_mem hm]
      exact ht.trans (Nat.le_add_left ..)
    · rw [sum_insert hm]
      exact Nat.add_le_add (le_checkCap hw (Nat.mod_lt _
        (Nat.pos_of_dvd_of_pos (hd d List.mem_cons_self) (by decide))) caps) ht

private meta def rest (g : ℕ) := layers.filter (fun d => g % d != 0)
private meta def need (g : ℕ) := (rest g).length - 4

private theorem remaining_hits (g z : ℕ) (b : ℕ → ℕ)
    (h : 7 ≤ #{d ∈ layers.toFinset | z ≡ b d [MOD d]}) : need g ≤ hits (rest g) b z := by
  let t := {d ∈ layers.toFinset | z ≡ b d [MOD d]}
  let s := (rest g).toFinset
  have hs : s ⊆ layers.toFinset := by
    rw [show s = _ from List.toFinset_filter layers (fun d => g % d != 0)]
    exact filter_subset ..
  have hsub : t ⊆ {d ∈ s | z ≡ b d [MOD modulus d]} ∪ (layers.toFinset \ s) := by
    intro d hd
    obtain ⟨hd, he⟩ := mem_filter.mp hd
    by_cases hm : d ∈ s
    · have h' := (show ∀ d ∈ layers, modulus d = d by decide) d (List.mem_toFinset.mp hd)
      exact mem_union_left _ (mem_filter.mpr ⟨hm, by rw [h']; exact he⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hd, hm⟩)
  have ht := (card_le_card hsub).trans (card_union_le ..)
  rw [card_sdiff_of_subset hs, show #layers.toFinset = 11 by decide +kernel] at ht
  have hh : #s = (rest g).length := List.toFinset_card_of_nodup
    ((show layers.Nodup by decide).filter _)
  have hle := card_le_card hs
  rw [show #layers.toFinset = 11 by decide +kernel] at hle
  change 7 ≤ #t at h
  change (rest g).length - 4 ≤ #{d ∈ s | z ≡ b d [MOD modulus d]}
  omega

private def bound (g w caps : ℕ) (ds : List ℕ) :=
  need g * sumCap w caps ds + sumCap (w &&& (mask g 0 * 511)) (caps >>> 1820) (rest g)

-- Charge each point either to an ordinary class, at full price, or to at least `need g`
-- projected classes. Only points in the distinguished progression can take the latter option.
private theorem capacity {g w : ℕ} {ds : List ℕ} (hg : g ∈ cases) (hs : ds ⊆ slots)
    (hw : Small w) (caps : ℕ) (extra : ℕ → ℕ) {f b : ℕ → ℕ}
    (hc : ∀ i < 720, 0 < digit w i → extra i = digit w i ∨
      (∃ d ∈ ds, i ≡ f d [MOD modulus d]) ∨
        (i % g = 0 ∧ 7 ≤ #{d ∈ layers.toFinset | i ≡ b d [MOD d]})) :
    need g * (w % 1048575) ≤ bound g w caps ds + need g * ∑ i ∈ range 720, extra i := by
  let v := w &&& (mask g 0 * 511)
  have hd : g ∣ 720 := (show ∀ g ∈ cases, g ∣ 720 by decide) _ hg
  have hb : ∀ d ∈ rest g, modulus d ∣ 720 := fun d h =>
    (show ∀ d ∈ layers, modulus d ∣ 720 by decide +kernel) d (List.mem_filter.mp h).1
  have hA := le_sumCap hw caps ds f fun d h => slots_dvd d (hs h)
  have hB := le_sumCap (hw.and (mask g 0 * 511)) (caps >>> 1820) (rest g) b hb
  unfold bound
  refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (need g) hA) hB)
    (Nat.le_refl _))
  rw [total hw, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases hz : digit w i = 0
  · simp [hz]
  rcases hc i (mem_range.mp hi) (Nat.pos_of_ne_zero hz) with he | ⟨d, hm, he⟩ | ⟨he, h⟩
  · rw [he]
    exact Nat.le_add_left ..
  · have hh : 1 ≤ hits ds f i := card_pos.mpr
      ⟨d, mem_filter.mpr ⟨List.mem_toFinset.mpr hm, he⟩⟩
    have hl : digit w i ≤ hits ds f i * digit w i := Nat.le_mul_of_pos_left _ hh
    exact (Nat.mul_le_mul_left _ hl).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  · have hwe : digit v i = digit w i := by
      unfold v
      rw [digit_and, mask_digit hd (Nat.pos_of_dvd_of_pos hd (by decide))
        (mem_range.mp hi), ite_eq_left he, show 511 = 2 ^ 9 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by have := hw.2 i (mem_range.mp hi); omega)
    have hle := Nat.mul_le_mul_right (digit v i) (remaining_hits g i b h)
    exact (show need g * digit w i ≤ hits (rest g) b i * digit v i by rw [← hwe]; exact hle).trans
      ((Nat.le_add_left ..).trans (Nat.le_add_right ..))

-- The checker receives only upper bounds and weights. A bad bound incurs a penalty
-- greater than the total weight. A prior node cites a previously proved subtree.
private def full := mask 1 0 * 511
private def remove (x d r : ℕ) := x &&& (full ^^^ (mask d r * 511))
private def Clean (ps : List (ℕ × ℕ)) (x : ℕ) : Prop :=
  ∀ i < 720, 0 < digit x i → ∀ c ∈ ps, ¬ i ≡ c.2 [MOD c.1]
private def Closed (g : ℕ) (ds : List ℕ) (x u : ℕ) : Prop :=
  ∀ ps, g ∈ cases → ds ⊆ slots → (∀ c ∈ ps, c.1 ∈ periods) →
    Known ((g, 0) :: ps) u → Small x → Clean ps x → ¬ Possible g ps ds

private inductive Cert where
  | prior (g : ℕ) (ds : List ℕ) (x u : ℕ) (h : Closed g ds x u)
  | node (key weights caps : ℕ) (next : List (ℕ × Cert))

private def check (g : ℕ) : ℕ → List ℕ → ℕ → ℕ → Cert → Bool
  | 0, _, _, _, _ => false
  | _ + 1, ds, x, u, .prior g' ds' x' u' _ =>
    g == g' && ds == ds' && x == x' && u == u'
  | fuel + 1, ds, x, u, .node i weights caps next =>
    let w := weights >>> 32
    let t := need g * (w % 1048575)
    (w &&& x) == w &&
      (if i = 0 then decide (bound g w caps ds < t) else
        let d := modulus i
        let ds' := ds.filter (· != i)
        ds.contains i && (List.range d).all fun r =>
          !allowed d r u ||
            decide (bound g w caps ds' + need g * ((w &&& (mask d r * 511)) % 1048575) < t) ||
            next.any fun (j, c) => j == r && check g fuel ds' (remove x d r)
              (u ||| record d r moves) c)

private theorem clean_remove {ps : List (ℕ × ℕ)} {x d r : ℕ} (hx : Clean ps x)
    (hd : d ∣ 720) (hr : r < d) : Clean ((d, r) :: ps) (remove x d r) := by
  intro i hi hw c hc
  rw [remove, digit_and] at hw
  rcases List.mem_cons.mp hc with rfl | hc
  · intro he
    have h : i % d = r := Eq.trans he (Nat.mod_eq_of_lt hr)
    have hxor (a b : ℕ) : digit (a ^^^ b) i = digit a i ^^^ digit b i := by
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [digit, show base = 2 ^ 20 by decide, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, Nat.testBit_xor]
      cases decide (j < 20) <;> simp
    have hfull : digit full i = 511 := by
      unfold full
      have ht := mask_digit (d := 1) (r := 0) (by decide) (by decide) hi
      rw [ite_eq_left (Nat.mod_one _)] at ht
      exact ht
    have hmask : digit (mask d r * 511) i = 511 := (mask_digit hd hr hi).trans (ite_eq_left h)
    rw [hxor, hfull, hmask, Nat.xor_self, Nat.and_zero] at hw
    exact hw.false
  · exact hx i hi (hw.trans_le Nat.and_le_left) c hc

private theorem known_add {g d r u : ℕ} {ps : List (ℕ × ℕ)} (hu : Known ((g, 0) :: ps) u) :
    Known ((g, 0) :: (d, r) :: ps) (u ||| record d r moves) := by
  intro c hc a ha hd
  rw [Nat.testBit_or, Bool.or_eq_true]
  rcases List.mem_cons.mp hc with rfl | hc
  · exact .inl (hu _ List.mem_cons_self a ha hd)
  rcases List.mem_cons.mp hc with rfl | hc
  · exact .inr (recorded ha hd)
  exact .inl (hu _ (List.mem_cons_of_mem _ hc) a ha hd)

private theorem check_sound (g fuel : ℕ) (ds : List ℕ) (x u : ℕ) (c : Cert)
    (h : check g fuel ds x u c) : Closed g ds x u := by
  induction fuel generalizing ds x u c with
  | zero => simp [check] at h
  | succ n ih =>
    cases c with
    | prior g' ds' x' u' hc =>
      simp only [check, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      exact hc
    | node i weights caps next =>
      intro ps hg hs hp hu hx hclean hc
      let w := weights >>> 32
      rw [check, Bool.and_eq_true, beq_iff_eq] at h
      have he : w &&& x = w := h.1
      have hw : Small w := by rw [← he, Nat.and_comm]; exact hx.and _
      have hmiss (z) (hz : z < 720) (hwz : 0 < digit w z) (c) (hc : c ∈ ps) :
          ¬z ≡ c.2 [MOD c.1] := by
        have h' := congrArg (fun t => digit t z) he
        change digit (w &&& x) z = digit w z at h'
        rw [digit_and] at h'
        exact hclean z hz (hwz.trans_le (h' ▸ Nat.and_le_right)) c hc
      have hbranch := h.2
      split at hbranch
      · obtain ⟨f, b, hf⟩ := hc
        have hl := capacity hg hs hw caps (fun _ => 0) (f := f) (b := b) fun z hz hwz =>
          .inr ((hf z).resolve_left fun ⟨c, h, he⟩ => hmiss z hz hwz c h he)
        exact (decide_eq_true_iff.mp hbranch).not_ge (by simpa [w] using hl)
      · rw [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at hbranch
        let ds' := ds.filter (· != i)
        have hs' : ds' ⊆ slots := fun _ hj => hs (List.mem_filter.mp hj).1
        obtain ⟨r, hr, har, hc⟩ := pick hg hp hs hbranch.1 hu hc
        have hd := slots_dvd i (hs hbranch.1)
        have hh := hbranch.2 r (List.mem_range.mpr hr)
        simp only [Bool.or_eq_true, har, Bool.not_true, Bool.false_eq_true, false_or,
          decide_eq_true_iff, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hh
        rcases hh with hbad | ⟨⟨j, c⟩, _, hrc⟩
        · obtain ⟨f, b, hf⟩ := hc
          rw [hit hw hd hr, mass, sum_filter] at hbad
          apply hbad.not_ge
          refine capacity hg hs' hw caps _ (f := f) (b := b) ?_
          intro z hz hwz
          rcases hf z with ⟨p, hp', he⟩ | h
          · rcases List.mem_cons.mp hp' with rfl | hp'
            · have hr' : z % modulus i = r := Eq.trans he (Nat.mod_eq_of_lt hr)
              exact .inl (ite_eq_left hr')
            · exact (hmiss z hz hwz _ hp' he).elim
          · exact .inr h
        · obtain ⟨rfl, hh⟩ := hrc
          refine ih _ _ _ _ hh _ hg hs' ?_ (known_add hu) (hx.and _) (clean_remove hclean hd hr) hc
          intro p he
          rcases List.mem_cons.mp he with rfl | he
          · exact show modulus i ∈ periods by
              simp [periods, List.mem_map_of_mem (f := modulus) (hs hbranch.1)]
          · exact hp p he

-- Search for certificates. All choices, including the maxima and the branches omitted,
-- are checked above. The search uses the same parallel histograms as the checker.
meta section

open Lean Meta

private structure Slot where
  key : ℕ
  d : ℕ
  bits : ℕ
  ones : ℕ
  stride : ℕ
  predecessors : Array ℕ

private def prepare (i : ℕ) : Slot := Id.run do
  let d := modulus i
  let mut rs := #[]
  for r in [:d] do
    let mut q := 0
    for (a, b, _) in moves do
      if d % a == 0 && r % a >= b then q := q ||| (1 <<< (mark a r - b))
    rs := rs.push q
  return ⟨i, d, field d, field d / 1048575, field 720 / field d, rs⟩

private def eligible (s : Slot) (u : ℕ) : ℕ := Id.run do
  let mut e := 0
  for r in [:s.d] do
    let q := s.predecessors[r]!
    if q &&& u == q then e := e ||| (1 <<< (20 * r))
  return e

-- Raise the trial upper bound to the last digit exceeding it until no digit remains.
private def peak (h ones : ℕ) : ℕ × ℕ := Id.run do
  let mut best := 0
  let mut bits := h
  for _ in [:90] do
    if bits == 0 then break
    best := digit h (bits.log2 / 20)
    bits := above h ones (best + 1)
  return (best, above h ones best)

private structure Pick where
  score : ℕ := 0
  key : ℕ := 0
  valid : ℕ := 0
  caps : ℕ := 0
  w : ℕ := 0

-- Start with uniform weights inside and outside the distinguished class. If these fail
-- to separate, reduce the weight at points hit by many maximizing classes. This moves
-- against a subgradient of the sum of the maxima minus the required coverage.
private def choose (x inner : ℕ) (a b : List Slot) (k used : ℕ) : Pick := Id.run do
  let inside := x &&& inner
  let outside := x ^^^ inside
  let mut ans : Pick := {}
  let mut win := 0
  let mut loss := 10000000
  let mut w := 0
  let opts := a.map fun s => (s, eligible s used)
  for it in [:14] do
    let v := #[0, 1, 2, 4, win][min it 4]!
    if it ≤ 4 then w := 32 * (max 1 v * outside + (if v == 0 then 0 else inside))
    let t := w % 1048575
    let mut caps := 0
    let mut cost := 0
    let mut grad := 0
    let mut hs := #[]
    let step := if it < 6 then 9 else if it < 9 then 5 else if it < 13 then 3 else 1
    for pass in [false, true] do
      let p := if pass then w &&& (inner * 511) else w
      let c := if pass then 1 else k
      for s in (if pass then b else a) do
        let h := p % s.bits
        let (mx, bits) := peak h s.ones
        caps := caps ||| (mx <<< (20 * (s.d + (if pass then 91 else 0))))
        cost := cost + c * mx
        if !pass && it < 4 then hs := hs.push (h, mx)
        if it ≥ 4 then
          let n := k * (bits % 1048575)
          let z := (step * c + n / 2) / n
          if z > 0 then
            let h := bits * s.stride
            grad := grad + z * (if pass then h &&& inner else h)
    if cost < k * t then return {w, caps}
    let gap := (cost - k * t) / k
    if it < 4 then
      if gap / max v 1 ≤ loss then
        win := v
        loss := gap / max v 1
      for (s, e) in opts, (h, mx) in hs do
        if mx == 0 then continue
        let valid := above h s.ones (mx - gap) &&& e
        let score := 100 * mx * mx / (max v 1 * max v 1 * (valid % 1048575))
        if score > ans.score then ans := ⟨score, s.key, valid, caps, w⟩
      if it == 3 && loss > 6 * (x % 1048575) then break
    else
      let upd := w + x * step + ((field 720 / 1048575) <<< 19) - grad
      w := upd &&& (((upd >>> 19) &&& x) * 511)
  return ans

-- Make a separate kernel lemma for each large subtree. The low 32 bits distinguish
-- large literals with many trailing zeros in the kernel's expression cache.
private def tree (g : ℕ) (ds : List Slot) (x used : ℕ) : ℕ → MetaM (Expr × ℕ)
  | 0 => throwError "incomplete covering certificate"
  | n + 1 => do
    let b := (rest g).map prepare
    let p := choose x (field 720 / field g) ds b (need g) used
    let d := modulus p.key
    let mut kids := #[]
    let mut size := 1
    for r in [:d] do
      if p.valid.testBit (20 * r) then
        let y := x ^^^ (x &&& ((field 720 / field d) <<< (20 * r)))
        let (sub, sz) ← tree g (ds.filter (fun j => j.key != p.key)) y
          (used ||| record d r moves) n
        size := size + sz
        kids := kids.push (mkApp4 (mkConst ``Prod.mk [.zero, .zero])
          (mkConst ``Nat) (mkConst ``Cert) (mkNatLit r) sub)
    let ty := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkConst ``Cert)
    let cs := kids.foldr (fun kid acc => mkApp3 (mkConst ``List.cons [.zero]) ty kid acc)
      (mkApp (mkConst ``List.nil [.zero]) ty)
    let tag := p.w % 4294967291
    let node := mkApp4 (mkConst ``Cert.node) (mkNatLit p.key) (mkNatLit ((p.w <<< 32) + tag))
      (mkNatLit (p.caps + tag)) cs
    if size < 380 then return (node, size)
    let args := #[mkNatLit g, toExpr (ds.map Slot.key), mkNatLit (x * 511), mkNatLit used]
    let type := mkAppN (mkConst ``Closed) args
    let proof := mkApp6 (mkConst ``check_sound) (mkNatLit g) (mkNatLit 22) args[1]! args[2]!
      args[3]! node
    let name ← mkAuxLemma [] type (mkApp proof (← mkEqRefl (mkConst ``Bool.true))) (cache := false)
    return (mkApp (mkAppN (mkConst ``Cert.prior) args) (mkConst name), 1)

end

local elab "coverTree%" g:num : term => do
  return (← tree g.getNat (slots.map prepare) (field 720 / 1048575)
    (record g.getNat 0 moves) 22).1

private def rejected (g : ℕ) (c : Cert) := check g 22 slots full (record g 0 moves) c

private theorem exclude {g : ℕ} (hg : g ∈ cases) (h : ∃ c, rejected g c) :
    ¬Possible g [] slots := by
  obtain ⟨c, hc⟩ := h
  refine check_sound g 22 slots full (record g 0 moves) c hc [] hg (by simp) (by simp) ?_ ?_
    (by simp [Clean])
  · intro p hp a ha hd
    obtain rfl := List.mem_singleton.mp hp
    exact recorded ha hd
  · have hf : full = pack 720 (fun _ => 511) := by
      unfold full
      rw [mask_eq (d := 1) (r := 0) (by decide) (by decide)]
      simp only [Nat.mod_one, ite_true]
    rw [hf]
    refine ⟨lt_of_lt_of_le (pack_lt (by decide) (by intros; decide)) (Nat.sub_le ..), ?_⟩
    intro i hi
    rw [digit_pack (fun _ _ => by decide) hi]

-- The five checks are independent. Large trees are split into kernel lemmas by `tree`.
set_option maxHeartbeats 20000000 in
-- This is the largest case, with over seventy thousand search nodes.
private theorem caseFour : ∃ c, rejected 4 c :=
  ⟨coverTree% 4, by decide +kernel⟩

set_option maxHeartbeats 12000000 in
-- The progression modulo six requires over thirty thousand nodes.
private theorem caseSix : ∃ c, rejected 6 c :=
  ⟨coverTree% 6, by decide +kernel⟩

set_option maxHeartbeats 5000000 in
-- The progression modulo ten requires several thousand nodes.
private theorem caseTen : ∃ c, rejected 10 c :=
  ⟨coverTree% 10, by decide +kernel⟩

set_option maxHeartbeats 1500000 in
-- Allow for certificate generation and kernel reduction over the period of 720.
private theorem caseNine : ∃ c, rejected 9 c :=
  ⟨coverTree% 9, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
-- Allow for certificate generation and kernel reduction over the period of 720.
private theorem caseFifteen : ∃ c, rejected 15 c :=
  ⟨coverTree% 15, by decide +kernel⟩

private theorem impossible (g : ℕ) (hg : g ∈ cases) : ¬ Possible g [] slots := by
  apply exclude hg
  simp only [cases, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact caseFour
  · exact caseSix
  · exact caseNine
  · exact caseTen
  · exact caseFifteen

end

end MinimumFiveMax

open MinimumFiveMax

/-- **Krukenberg's conjecture for minimum modulus five.** Let $C$ be a distinct covering
system: a finite set of congruences $x \equiv r \pmod m$ with $r \in \mathbb{Z}$ and
$m \in \mathbb{N}$, no two with the same modulus, such that every integer satisfies at least one
of them. If every modulus of $C$ is at least $5$ and some modulus equals $5$, then some modulus
of $C$ is at least $108$.

Source: Jonah Klein, *On a Conjecture of Krukenberg and a Problem of Dalton and Trifonov*,
INTEGERS 26 (2026), Article A38, Theorem 1 (`integers-2026-A38-thm-1`). -/
public theorem exists_modulus_ge_108_of_distinct_covering_min_five
    (classes : Finset (ℤ × ℕ)) (hcov : Int.IsCoveringSystem classes)
    (hdist : Set.InjOn Prod.snd (classes : Set (ℤ × ℕ))) (hmin : ∀ c ∈ classes, 5 ≤ c.2)
    (hfive : ∃ c ∈ classes, c.2 = 5) : ∃ c ∈ classes, 108 ≤ c.2 := by
  obtain ⟨c, hc, _⟩ := hfive
  obtain ⟨m, hm, hmax⟩ := classes.exists_max_image Prod.snd ⟨c, hc⟩
  refine ⟨m, hm, ?_⟩
  by_contra! hlt
  obtain ⟨_, hf⟩ := merge hcov hdist fun d hd =>
    ⟨hmin d hd, (hmax d hd).trans (Nat.le_of_lt_succ hlt)⟩
  obtain ⟨g, hg, hp⟩ := project hf
  exact impossible g hg hp

end MetaMathlibExt
