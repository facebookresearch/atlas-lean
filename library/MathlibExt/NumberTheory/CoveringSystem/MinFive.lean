/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import MathlibExt.NumberTheory.CoveringSystem
import Mathlib.Data.Nat.BitIndices
import MathlibExt.NumberTheory.CoveringSystem.TrifonovCovering

/-!
# A lower bound on the period of a distinct covering system

The least common multiple of the moduli of a distinct covering system with smallest modulus
five is at least 1440.
-/

namespace MetaMathlibExt
namespace MinimumFive

open Finset TrifonovCovering

-- Store a set as a base-2048 numeral with digits in {0, 1}. The digit sum fits in one digit.
private def Encodes (x : ℕ) (s : Finset ℕ) : Prop :=
  (∀ i, x.testBit i → 11 ∣ i) ∧ (∀ j, x.testBit (11 * j) ↔ j ∈ s)

private theorem Encodes.count {x : ℕ} {s : Finset ℕ} (hx : Encodes x s) (hs : #s < 2047) :
    x % 2047 = #s := by
  have hi : x.bitIndices.toFinset = s.image (11 * ·) := by
    ext i
    rw [List.mem_toFinset, Nat.mem_bitIndices, mem_image]
    constructor
    · intro h
      obtain ⟨j, rfl⟩ := hx.1 i h
      exact ⟨j, (hx.2 j).mp h, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact (hx.2 j).mpr hj
  have he : (∑ j ∈ s, 2 ^ (11 * j)) = x := by
    have h := List.sum_toFinset (fun i => 2 ^ i) (Nat.bitIndices_nodup (n := x))
    rw [Nat.sum_map_two_pow_bitIndices, hi, sum_image] at h
    · exact h
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 11) hij
  have hpow (j : ℕ) : 2 ^ (11 * j) % 2047 = 1 := by
    rw [pow_mul, Nat.pow_mod, show 2 ^ 11 % 2047 = 1 by decide, one_pow]
    rfl
  rw [← he, sum_nat_mod]
  simp only [hpow, sum_const, smul_eq_mul, mul_one, Nat.mod_eq_of_lt hs]

private theorem encodes_range (n : ℕ) : Encodes (periodicMask 11 n) (range n) := by
  constructor
  · intro i h
    rw [testBit_periodicMask (by decide : 0 < 11), decide_eq_true_iff] at h
    exact Nat.dvd_of_mod_eq_zero h.1
  · intro j
    rw [testBit_periodicMask (by decide : 0 < 11), decide_eq_true_iff, mem_range]
    simp

private def mask (n d r : ℕ) := periodicMask (11 * d) (n / d) <<< (11 * r)

private theorem test_mask {n d r j : ℕ} (hd : d ∣ n) (hr : r < d) (hj : j < n) :
    (mask n d r).testBit (11 * j) ↔ j % d = r := by
  rw [mask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff,
    testBit_periodicMask (by omega : 0 < 11 * d), decide_eq_true_iff, mul_assoc,
    Nat.mul_div_cancel' hd, ← Nat.mul_sub, Nat.mul_mod_mul_left]
  constructor
  · rintro ⟨hle, hz, _⟩
    have h : r ≡ j [MOD d] := (Nat.modEq_iff_dvd' (by omega : r ≤ j)).mpr
      (Nat.dvd_of_mod_eq_zero (by omega))
    exact Eq.trans h.symm (Nat.mod_eq_of_lt hr)
  · intro h
    have := Nat.mod_le j d
    have := Nat.sub_mod_eq_zero_of_mod_eq (h.trans (Nat.mod_eq_of_lt hr).symm)
    omega

private theorem Encodes.split {n d r x : ℕ} {s : Finset ℕ} (hx : Encodes x s)
    (hs : s ⊆ range n) (hd : d ∣ n) (hr : r < d) :
    Encodes (x &&& mask n d r) {j ∈ s | j % d = r} ∧
    Encodes (x ^^^ (x &&& mask n d r)) {j ∈ s | j % d ≠ r} := by
  have h (j : ℕ) : (x &&& mask n d r).testBit (11 * j) ↔ j ∈ s ∧ j % d = r := by
    rw [Nat.testBit_and, Bool.and_eq_true, hx.2]
    exact and_congr_right fun hj => test_mask hd hr (mem_range.mp (hs hj))
  refine ⟨⟨?_, fun j => by rw [h, mem_filter]⟩, ?_, ?_⟩
  · intro i hi
    rw [Nat.testBit_and, Bool.and_eq_true] at hi
    exact hx.1 i hi.1
  · intro i hi
    apply hx.1
    rw [Nat.testBit_xor, Nat.testBit_and] at hi
    cases e : x.testBit i
    · simp [e] at hi
    · rfl
  · intro j
    have he : ∀ a b : Bool, (a ^^ (a && b)) ↔ a = true ∧ ¬(a && b) = true := by
      decide
    rw [Nat.testBit_xor, Nat.testBit_and, he, ← Nat.testBit_and, h, hx.2, mem_filter]
    tauto

-- A class modulo d meets at most n/d points in the whole period. Once one residue attains
-- that maximum we need not try the others.
private def best (n x d : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 =>
    let h := (x &&& mask n d r) % 2047
    if n / d ≤ h then h else max h (best n x d r)

private theorem le_best {n x d r : ℕ} {s : Finset ℕ} (hx : Encodes x s) (hs : s ⊆ range n)
    (hn : n < 2047) (hd : d ∣ n) {k : ℕ} (hr : r < k) (hk : k ≤ d) :
    #{j ∈ s | j % d = r} ≤ best n x d k := by
  have bound : #{j ∈ s | j % d = r} ≤ n / d := by
    rw [← card_range (n / d)]
    apply card_le_card_of_injOn (· / d)
    · intro i hi
      rw [mem_coe, mem_range, Nat.div_lt_iff_lt_mul (by omega : 0 < d), Nat.div_mul_cancel hd]
      exact mem_range.mp (hs (mem_filter.mp hi).1)
    · intro i hi j hj hij
      change i / d = j / d at hij
      rw [← Nat.mod_add_div i d, ← Nat.mod_add_div j d, (mem_filter.mp hi).2,
        (mem_filter.mp hj).2, hij]
  induction k with
  | zero => omega
  | succ k ih =>
    rw [best]
    dsimp only
    split
    · omega
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl | h
    · apply le_max_of_le_left
      exact ((hx.split hs hd hk).1.count (lt_of_le_of_lt
        ((card_filter_le ..).trans (card_le_card hs)) (by simpa using hn))).symm.le
    · exact le_max_of_le_right (ih h (by omega))

private def cap (n x : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => best n x d d + cap n x ds

-- Bound how many points of t ⊆ s the remaining moduli can cover, allowing each of them
-- its most favourable residue on s independently of the others.
private theorem le_cap {n x : ℕ} {s t : Finset ℕ} (hx : Encodes x s) (hs : s ⊆ range n)
    (hn : n < 2047) (ht : t ⊆ s) {ds : List ℕ} (hd : ∀ d ∈ ds, 0 < d ∧ d ∣ n)
    {f : ℕ → ℕ} (hc : ∀ j ∈ t, ∃ d ∈ ds, j ≡ f d [MOD d]) : #t ≤ cap n x ds := by
  induction ds generalizing t with
  | nil =>
    have he : t = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => by simpa using hc j hj
    simp [he]
  | cons d ds ih =>
    obtain ⟨hp, hdvd⟩ := hd d List.mem_cons_self
    rw [cap, ← card_filter_add_card_filter_not (s := t) (fun j => j % d = f d % d)]
    refine Nat.add_le_add ((card_le_card (filter_subset_filter _ ht)).trans
      (le_best hx hs hn hdvd (Nat.mod_lt _ hp) le_rfl)) ?_
    apply ih ((filter_subset ..).trans ht) (fun e he => hd e (List.mem_cons_of_mem _ he))
    intro j hj
    obtain ⟨hj, hne⟩ := mem_filter.mp hj
    obtain ⟨e, he, h⟩ := hc j hj
    rcases List.mem_cons.mp he with rfl | he
    · exact (hne h).elim
    · exact ⟨e, he, h⟩

-- The prefix is a list of (modulus, residue) pairs. The remaining moduli are unassigned.
private def Possible (ps : List (ℕ × ℕ)) (ds : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, ∀ z : ℕ, (∃ c ∈ ps, z ≡ c.2 [MOD c.1]) ∨ ∃ d ∈ ds, z ≡ f d [MOD d]

private theorem Possible.cons {ps : List (ℕ × ℕ)} {d : ℕ} {ds : List ℕ}
    (hc : Possible ps (d :: ds)) (hd : 0 < d) : ∃ r < d, Possible ((d, r) :: ps) ds := by
  obtain ⟨f, hf⟩ := hc
  refine ⟨f d % d, Nat.mod_lt _ hd, f, fun z => ?_⟩
  rcases hf z with ⟨c, h, hz⟩ | ⟨e, h, hz⟩
  · exact .inl ⟨c, List.mem_cons_of_mem _ h, hz⟩
  rcases List.mem_cons.mp h with rfl | he
  · exact .inl ⟨_, List.mem_cons_self, hz.trans (Nat.mod_modEq ..).symm⟩
  · exact .inr ⟨e, he, hz⟩

private theorem affine_surj {n a : ℕ} (hn : 0 < n) (ha : n.gcd a = 1) (b z : ℕ) :
    ∃ y : ℕ, z ≡ a * y + b [MOD n] := by
  let g : Fin n → Fin n := fun y => ⟨(a * y.val + b) % n, Nat.mod_lt _ hn⟩
  have hg : Function.Injective g := by
    intro i j h
    have he : a * i.val + b ≡ a * j.val + b [MOD n] := congrArg Fin.val h
    exact Fin.ext
      (((he.add_right_cancel' b).cancel_left_of_coprime ha).eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hg ⟨z % n, Nat.mod_lt _ hn⟩
  exact ⟨y, congrArg Fin.val hy.symm⟩

-- An affine permutation fixing the prefix can rule out a nonminimal next residue.
private def smaller (n d r : ℕ) (ps : List (ℕ × ℕ)) (ab : ℕ × ℕ) : Bool :=
  (ab.1 * r + ab.2) % d < r && n.gcd ab.1 == 1 && ps.all fun c =>
    (ab.1 * c.2 + ab.2) % c.1 == c.2

private theorem Possible.reduce {n d r : ℕ} {ps : List (ℕ × ℕ)} {ds : List ℕ}
    (hc : Possible ((d, r) :: ps) ds) (hn : 0 < n) (hd : d ∣ n)
    (hp : ∀ c ∈ ps, c.1 ∣ n) (hs : ∀ e ∈ ds, e ∣ n) {ab : ℕ × ℕ}
    (h : smaller n d r ps ab) : ∃ t < r, Possible ((d, t) :: ps) ds := by
  obtain ⟨a, b⟩ := ab
  simp only [smaller, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨f, hf⟩ := hc
  refine ⟨_, h.1.1, fun e => a * f e + b, fun z => ?_⟩
  obtain ⟨y, hy⟩ := affine_surj hn h.1.2 b z
  have lift {e w : ℕ} (he : e ∣ n) (hw : y ≡ w [MOD e]) : z ≡ a * w + b [MOD e] :=
    (hy.of_dvd he).trans ((hw.mul_left _).add_right _)
  rcases hf y with ⟨c, he, hw⟩ | ⟨e, he, hw⟩
  · left
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, List.mem_cons_self, (lift hd hw).trans (Nat.mod_modEq ..).symm⟩
    · refine ⟨c, List.mem_cons_of_mem _ he, (lift (hp c he) hw).trans ?_⟩
      exact (Nat.mod_modEq (a * c.2 + b) c.1).symm.trans
        (by rw [h.2 c he])
  · exact .inr ⟨e, he, lift (hs e he) hw⟩

-- Each step supplies a modulus and a list of candidate affine symmetries. A candidate is
-- used only after checking its action on the current prefix. The unbranched tail contributes
-- only to the bound on the number of points that could still be covered.
private abbrev Steps := List (ℕ × List (ℕ × ℕ))

private def reject (n : ℕ) (rest : List ℕ) : Steps → List (ℕ × ℕ) → ℕ → Bool
  | [], _, x => decide (cap n x rest < x % 2047)
  | (d, moves) :: ds, ps, x =>
    let b := cap n x (ds.map Prod.fst ++ rest)
    (List.range d).all fun r => moves.any (smaller n d r ps) ||
      let y := x ^^^ (x &&& mask n d r)
      decide (b < y % 2047) || reject n rest ds ((d, r) :: ps) y

private theorem reject_sound {n x : ℕ} (hn : 0 < n) (hl : n < 2047) {rest : List ℕ}
    {ds : Steps} {ps : List (ℕ × ℕ)} {s : Finset ℕ}
    (hd : ∀ d ∈ ds.map Prod.fst ++ rest, 0 < d ∧ d ∣ n) (hp : ∀ c ∈ ps, c.1 ∣ n)
    (hx : Encodes x s) (hs : s ⊆ range n) (hu : ∀ j ∈ s, ∀ c ∈ ps, ¬j ≡ c.2 [MOD c.1])
    (hr : reject n rest ds ps x) : ¬Possible ps (ds.map Prod.fst ++ rest) := by
  classical
  intro hc
  have hlt : #s < 2047 := (card_le_card hs).trans_lt (by simpa using hl)
  induction ds generalizing ps x s with
  | nil =>
    obtain ⟨f, hf⟩ := hc
    have hle := le_cap hx hs hl (Subset.refl s) hd (f := f) fun j hj =>
      (hf j).resolve_left fun ⟨c, h, hz⟩ => hu j hj c h hz
    rw [reject, decide_eq_true_iff, hx.count hlt] at hr
    exact hr.not_ge hle
  | cons step ds ih =>
    obtain ⟨d, moves⟩ := step
    simp only [List.map_cons, List.cons_append] at hd hc
    obtain ⟨hpos, hdvd⟩ := hd d List.mem_cons_self
    have ht (e) (he : e ∈ ds.map Prod.fst ++ rest) := hd e (List.mem_cons_of_mem _ he)
    have hex := hc.cons hpos
    let r := Nat.find hex
    obtain ⟨hrd, hposs⟩ : r < d ∧ Possible ((d, r) :: ps) (ds.map Prod.fst ++ rest) :=
      Nat.find_spec hex
    rw [reject, List.all_eq_true] at hr
    have hb := hr r (List.mem_range.mpr hrd)
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_iff] at hb
    have hy := (hx.split hs hdvd hrd).2
    have hsub : {j ∈ s | j % d ≠ r} ⊆ s := filter_subset ..
    have hsmall := (card_le_card hsub).trans_lt hlt
    have hu' (j) (hj : j ∈ s) (hne : j % d ≠ r) (c) (hc : c ∈ (d, r) :: ps) :
        ¬j ≡ c.2 [MOD c.1] := by
      rcases List.mem_cons.mp hc with rfl | h
      · exact fun he => hne (Eq.trans he (Nat.mod_eq_of_lt hrd))
      · exact hu j hj c h
    rcases hb with ⟨ab, _, hab⟩ | hcap | hrec
    · obtain ⟨t, htr, ht'⟩ := hposs.reduce hn hdvd hp (fun e he => (ht e he).2) hab
      exact htr.not_ge (Nat.find_min' hex ⟨htr.trans hrd, ht'⟩)
    · obtain ⟨f, hf⟩ := hposs
      rw [hy.count hsmall] at hcap
      apply hcap.not_ge
      apply le_cap hx hs hl hsub ht (f := f)
      intro j hj
      obtain ⟨hj, hne⟩ := mem_filter.mp hj
      exact (hf j).resolve_left fun ⟨c, h, hz⟩ => hu' j hj hne c h hz
    · apply ih ht _ hy (hsub.trans hs) _ hrec hposs hsmall
      · intro c h
        rcases List.mem_cons.mp h with rfl | h
        · exact hdvd
        · exact hp c h
      · intro j hj
        exact hu' j (mem_filter.mp hj).1 (mem_filter.mp hj).2

-- The four longer searches use the indicated small moduli first. The entries (a, b) are
-- suggestions for the map z ↦ a*z + b, not assumptions about the residues in a covering.
private def steps (n : ℕ) : Steps :=
  let first : Steps := [(5, [(1, 4)]), (6, [(1, 5)])]
  let eight : Steps := [(8, [(1, 30)]), (9, [(11, 240), (1, 240), (17, 120)])]
  let ten := [(37, 0), (217, 0), (17, 0), (7, 0), (73, 0), (13, 0), (19, 0)]
  if n = 720 then
    first ++ eight ++ [(10, ten), (12, [(91, 0), (41, 0)]),
      (16, [(271, 360), (91, 0), (181, 360), (181, 0), (1, 360)]), (15, []), (36, []), (18, [])]
  else if n = 840 then
    first ++ [(7, [(1, 90)]), (8, [(1, 630)]), (10, ten),
      (14, [(241, 0), (11, 0), (61, 0), (41, 0), (481, 0), (31, 0), (361, 0)]), (12, [(281, 0)])]
  else if n = 1080 then
    first ++ eight ++ [(10, ten), (12, [(91, 0)]), (15, []), (18, []), (27, [(1, 720)])]
  else if n = 1260 then
    first ++ [(7, [(1, 90)]), (9, [(11, 420), (1, 420)]), (10, ten),
      (14, [(37, 0), (11, 0), (109, 0), (61, 0), (271, 0), (19, 0), (451, 0), (31, 0),
        (181, 0), (361, 0)]), (12, [(1, 630), (71, 630)]), (15, []), (18, [(211, 0), (421, 0)]),
      (20, [(631, 0)])]
  else
    (first ++ [(8, [(1, 30)])]).filter fun c => n % c.1 == 0

private def tailModuli (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun d =>
    5 ≤ d && n % d == 0 && !((steps n).map Prod.fst).contains d

private def excluded (n : ℕ) : Bool :=
  (steps n).all (fun c => 0 < c.1 && n % c.1 == 0) &&
    reject n (tailModuli n) (steps n) [] (periodicMask 11 n)

private theorem excluded_sound {n : ℕ} (hn : 0 < n) (hl : n < 2047) (he : excluded n) :
    ¬Possible [] ((steps n).map Prod.fst ++ tailModuli n) := by
  rw [excluded, Bool.and_eq_true, List.all_eq_true] at he
  refine reject_sound hn hl ?_ (by simp) (encodes_range n) (Subset.refl _) (by simp) he.2
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    simpa [Nat.dvd_iff_mod_eq_zero] using he.1 c hc
  · simp only [tailModuli, List.mem_filter, Bool.and_eq_true, decide_eq_true_iff,
      beq_iff_eq] at h
    exact ⟨by have := h.2.1.1; omega, Nat.dvd_of_mod_eq_zero h.2.1.2⟩

private theorem possible_of_cover (classes : Finset (ℤ × ℕ)) (hcov : Int.IsCoveringSystem classes)
    (hdist : Set.InjOn Prod.snd (classes : Set (ℤ × ℕ))) (hmin : ∀ c ∈ classes, 5 ≤ c.2)
    {n : ℕ} (hn : 0 < n) (hdvd : ∀ c ∈ classes, c.2 ∣ n) :
    Possible [] ((steps n).map Prod.fst ++ tailModuli n) := by
  let m : classes → ℕ := fun c => c.val.2
  let r : classes → ℕ := fun c => c.val.1.natMod c.val.2
  have hi : Function.Injective m := fun i j h => Subtype.ext (hdist i.property j.property h)
  refine ⟨Function.extend m r (fun _ => 0), fun z => ?_⟩
  obtain ⟨c, hc, hz⟩ := hcov z
  have hp := hmin c hc
  have hd := hdvd c hc
  refine .inr ⟨m ⟨c, hc⟩, ?_, ?_⟩
  · change c.2 ∈ _
    rw [List.mem_append]
    by_cases hm : c.2 ∈ (steps n).map Prod.fst
    · exact .inl hm
    · right
      have hle := Nat.le_of_dvd hn hd
      simp [tailModuli, hm, hp, Nat.mod_eq_zero_of_dvd hd, Nat.lt_succ_of_le hle]
  · rw [hi.extend_apply]
    change z ≡ c.1.natMod c.2 [MOD c.2]
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Int.natMod_lt (by omega : c.2 ≠ 0))]
    simpa only [Int.natMod, ← Int.natCast_emod, Int.toNat_natCast] using congrArg Int.toNat hz

-- Keep the four longer reductions separate to bound the kernel's working set.
set_option maxHeartbeats 900000 in
-- The kernel explores ten levels of residue choices for this period.
private theorem excluded_720 : excluded 720 := by decide +kernel

private theorem excluded_840 : excluded 840 := by decide +kernel

set_option maxHeartbeats 350000 in
-- The kernel checks the capacity bounds through the branching on modulus 27.
private theorem excluded_1080 : excluded 1080 := by decide +kernel

set_option maxHeartbeats 3200000 in
-- This is the largest search, with 32 eligible divisors and ten levels of branching.
private theorem excluded_1260 : excluded 1260 := by decide +kernel

set_option maxHeartbeats 400000 in
-- One kernel reduction checks the other 283 multiples of five.
private theorem excluded_small {n : ℕ} (hn : 0 < n) (h : n < 1440) (hd : 5 ∣ n) :
    excluded n := by
  have easy : (List.range 287).all (fun i =>
      let m := 5 * (i + 1)
      [720, 840, 1080, 1260].contains m || excluded m) := by decide +kernel
  obtain ⟨k, rfl⟩ := hd
  obtain _ | i := k
  · simp at hn
  have he := List.all_eq_true.mp easy i (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with (h | h | h | h) | h
  · rw [h]; exact excluded_720
  · rw [h]; exact excluded_840
  · rw [h]; exact excluded_1080
  · rw [h]; exact excluded_1260
  · exact h

end MinimumFive

open MinimumFive

/-- **Least common multiple of a covering system with minimum modulus five.** Let $C$ be a
distinct covering system: a finite set of congruences $x \equiv r \pmod m$ with
$r \in \mathbb{Z}$ and $m \in \mathbb{N}$, no two with the same modulus, such that every integer
satisfies at least one of them. If every modulus of $C$ is at least $5$ and some modulus equals
$5$, then the least common multiple of the moduli of $C$ is at least $1440$.

Source: Jonah Klein, *On a Conjecture of Krukenberg and a Problem of Dalton and Trifonov*,
INTEGERS 26 (2026), Article A38, Theorem 3 (`integers-2026-A38-thm-3`) (not read; unverified). -/
public theorem lcm_moduli_ge_1440_of_distinct_covering_min_five
    (classes : Finset (ℤ × ℕ)) (hcov : Int.IsCoveringSystem classes)
    (hdist : Set.InjOn Prod.snd (classes : Set (ℤ × ℕ))) (hmin : ∀ c ∈ classes, 5 ≤ c.2)
    (hfive : ∃ c ∈ classes, c.2 = 5) : 1440 ≤ classes.lcm Prod.snd := by
  by_contra! h
  have hn : 0 < classes.lcm Prod.snd := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr fun c hc => (lt_of_lt_of_le (by decide : 0 < 5) (hmin c hc)).ne')
  obtain ⟨c, hc, he⟩ := hfive
  have hd : 5 ∣ classes.lcm Prod.snd := he ▸ Finset.dvd_lcm (f := Prod.snd) hc
  exact excluded_sound hn (by omega) (excluded_small hn h hd)
    (possible_of_cover classes hcov hdist hmin hn fun _ hmem => Finset.dvd_lcm hmem)

end MetaMathlibExt
