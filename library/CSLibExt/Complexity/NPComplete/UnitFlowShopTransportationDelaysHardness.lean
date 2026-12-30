/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysDefs
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to the two-machine unit flow shop with transportation delays

Use the exact four-item packing construction from three-coloring. In a tight schedule the
machine orders are permutations of two consecutive blocks of slots. Each item moves forward
by a multiple of the number of bins, and one job in each residue class returns to the first
slot of that class. The sum of the displacements in the class recovers the bin capacity.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays

open Finset Function
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

-- Relabel the operations and move their starts to the earliest and latest available slots.
private theorem rankSlots {J : Type} [Fintype J] {N : ℕ} (hN : Fintype.card J = N)
    (s : J → ℕ) (hs : Injective s) : ∃ e : J ≃ Fin N, ∀ j, (e j).val ≤ s j := by
  let S (j : J) := univ.filter fun k => s k < s j
  have lt {i j} (h : s i < s j) : (S i).card < (S j).card := by
    apply card_lt_card
    exact ⟨fun k hk => mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hk).2 h⟩,
      fun H => lt_irrefl _ (mem_filter.mp (H (mem_filter.mpr ⟨mem_univ i, h⟩))).2⟩
  let f : J → Fin N := fun j => ⟨(S j).card, by
    rw [← hN, ← card_univ]
    exact card_lt_card (filter_ssubset.mpr ⟨j, mem_univ _, lt_irrefl _⟩)⟩
  have hf : Injective f := by
    intro i j h
    have he : (S i).card = (S j).card := congrArg Fin.val h
    exact hs (le_antisymm (le_of_not_gt fun h => (lt h).ne he.symm)
      (le_of_not_gt fun h => (lt h).ne he))
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).2
    ⟨hf, by simp [hN]⟩), fun j => ?_⟩
  change (S j).card ≤ s j
  rw [← card_range (s j)]
  exact card_le_card_of_injOn s (fun k hk => mem_range.mpr (mem_filter.mp hk).2) hs.injOn

private theorem compact {i : UnitFlowShopTransportationDelaysInstance} {J : Type} [Fintype J]
    {N : ℕ} (e : J ≃ Job i) (hN : Fintype.card J = N) (hK : i.2 = N + N)
    (h : UnitFlowShopTransportationDelaysFeasible i) :
    ∃ x y : J ≃ Fin N, ∀ j, (x j).val + 1 + delay i (e j) ≤ N + (y j).val := by
  obtain ⟨σ, ⟨hinj, hlag⟩, hend⟩ := h
  obtain ⟨x, hx⟩ := rankSlots hN (σ 0 ∘ e) ((hinj 0).1.comp e.injective)
  obtain ⟨z, hz⟩ := rankSlots hN (fun j => i.2 - (σ 1 (e j) + 1)) (by
    intro a b hab
    apply e.injective
    apply (hinj 1).1
    dsimp only at hab
    have := hend (e a)
    have := hend (e b)
    omega)
  refine ⟨x, z.trans Fin.revPerm, fun j => ?_⟩
  have h₁ : (x j).val ≤ σ 0 (e j) := hx j
  have h₂ := hz j
  have := hlag (e j)
  change _ ≤ N + (z j).rev.val
  rw [Fin.val_rev]
  have := hend (e j)
  omega

private theorem realize {i : UnitFlowShopTransportationDelaysInstance} {J : Type} {N : ℕ}
    (e : J ≃ Job i) (hK : i.2 = N + N) (x y : J → ℕ) (hx : Injective x) (hy : Injective y)
    (hend : ∀ j, y j < N) (hlag : ∀ j, x j + 1 + delay i (e j) ≤ N + y j) :
    UnitFlowShopTransportationDelaysFeasible i := by
  let σ (m : Fin 2) (j : Job i) := if m = 0 then x (e.symm j) else N + y (e.symm j)
  refine ⟨σ, ⟨fun m => ⟨?_, fun _ _ h => h⟩, ?_⟩, ?_⟩
  · by_cases hm : m = 0
    · intro a b h
      simp only [σ, hm, ↓reduceIte] at h
      exact e.symm.injective (hx h)
    · intro a b h
      simp only [σ, hm, ↓reduceIte, Nat.add_left_cancel_iff] at h
      exact e.symm.injective (hy h)
  · intro j
    simpa [σ] using hlag (e.symm j)
  · intro j
    simpa [σ, hK, Nat.add_assoc] using Nat.succ_le_of_lt (hend (e.symm j))

-- The job list consists of item jumps, return jumps and stationary jobs, in that order.
private def shop (as : List ℕ) (p M N d : ℕ) : UnitFlowShopTransportationDelaysInstance :=
  (as.map (fun a => N - 1 + p * (a + M)) ++ List.replicate p (p - 1) ++
    List.replicate d (N - 1), N + N)

private abbrev Moves (k p d : ℕ) := (Fin k ⊕ Fin p) ⊕ Fin d

private theorem label (as : List ℕ) (p M N d : ℕ) :
    ∃ e : Moves as.length p d ≃ Job (shop as p M N d), ∀ j,
      delay (shop as p M N d) (e j) = Sum.elim
        (Sum.elim (fun i => N - 1 + p * (as.get i + M)) (fun _ => p - 1)) (fun _ => N - 1) j := by
  let f : Moves as.length p d ≃ Fin (as.length + p + d) :=
    (finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv
  refine ⟨f.trans (finCongr (by simp [shop, add_assoc])), ?_⟩
  rintro ((i | b) | z)
  · change (shop as p M N d).1[i.val]'(by simp [shop]; omega) = _
    unfold shop
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp),
      List.getElem_map]
    rfl
  · change (shop as p M N d).1[as.length + b.val]'(by simp [shop]; omega) = _
    unfold shop
    rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp),
      List.getElem_replicate]
    rfl
  · change (shop as p M N d).1[as.length + p + z.val]'(by simp [shop]; omega) = _
    unfold shop
    rw [List.getElem_append_right (by simp), List.getElem_replicate]
    rfl

-- A chain's right endpoints are its left endpoints with the origin replaced by the total.
private theorem chain {k : ℕ} (s : Finset (Fin k)) (w : Fin k → ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ s, f ((∑ j ∈ s with j < i, w j) + w i)) + f 0 =
      (∑ i ∈ s, f (∑ j ∈ s with j < i, w j)) + f (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have ha : a ∉ s := fun H => lt_irrefl _ (h a H)
    have lower (i) (hi : i ∈ s) : (insert a s).filter (· < i) = s.filter (· < i) := by
      rw [filter_insert, ite_eq_right (not_lt_of_gt (h i hi))]
    have top : (insert a s).filter (· < a) = s := by
      rw [filter_insert, ite_eq_right (lt_irrefl _), filter_true_of_mem h]
    rw [sum_insert ha, sum_insert ha, sum_insert ha, top, add_comm (w a)]
    have replace (g : Fin k → ℕ → ℕ) :
        (∑ i ∈ s, g i (∑ j ∈ insert a s with j < i, w j)) =
        ∑ i ∈ s, g i (∑ j ∈ s with j < i, w j) :=
      sum_congr rfl fun i hi => by rw [lower i hi]
    rw [replace (fun i t => f (t + w i)), replace (fun _ => f)]
    omega

-- Stationary jobs fill slots outside the chains. Equality of all endpoint sums then
-- forces the second machine to use the same slots, once each.
private theorem fill {I : Type} [Fintype I] {d N : ℕ} (size : Fintype.card I + d = N)
    (x y : I → ℕ) (inj : Injective x) (bound : ∀ i, x i < N)
    (balance : ∀ f : ℕ → ℕ, ∑ i, f (y i) = ∑ i, f (x i)) :
    ∃ z : Fin d → ℕ, Injective (Sum.elim x z) ∧ Injective (Sum.elim y z) ∧
      ∀ j, Sum.elim y z j < N := by
  classical
  have sub : univ.image x ⊆ range N := image_subset_iff.mpr fun i _ => mem_range.mpr (bound i)
  have card : (range N \ univ.image x).card = d := by
    rw [card_sdiff_of_subset sub, card_range, card_image_of_injective _ inj, card_univ, ← size]
    omega
  let e := (equivFinOfCardEq card).symm
  let z := fun j => (e j).val
  have inj' : Injective (Sum.elim x z) := by
    refine Sum.elim_injective.mpr ⟨inj, Subtype.val_injective.comp e.injective, fun i j h => ?_⟩
    exact (mem_sdiff.mp (e j).property).2 (mem_image.mpr ⟨i, mem_univ _, h⟩)
  let X := Sum.elim x z
  let Y := Sum.elim y z
  have hsize : (univ : Finset (I ⊕ Fin d)).card = N := by simp [size]
  have hx : univ.image X = range N := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr ?_)
    · rw [card_range, card_image_of_injective _ inj', hsize]
    rintro (i | j) _
    · exact mem_range.mpr (bound i)
    · exact (mem_sdiff.mp (e j).property).1
  have cover : range N ⊆ univ.image Y := by
    intro k hk
    let f := fun t : ℕ => if t = k then 1 else 0
    have h : ∑ j, f (Y j) = 1 := by
      calc
        _ = ∑ j, f (X j) := by simp only [X, Y, Fintype.sum_sum_type, Sum.elim_inl,
          Sum.elim_inr, balance f]
        _ = 1 := by rw [← sum_image inj'.injOn, hx]; simp [f, hk]
    by_contra hk'
    have zero : ∑ j, f (Y j) = 0 := by
      exact sum_eq_zero fun j hj => ite_eq_right fun he => hk' (mem_image.mpr ⟨j, hj, he⟩)
    omega
  have hy := eq_of_subset_of_card_le cover (card_image_le.trans (by rw [hsize, card_range]))
  refine ⟨z, inj', ?_, fun j => mem_range.mp (hy.symm ▸ mem_image_of_mem Y (mem_univ j))⟩
  apply Set.injOn_univ.mp
  rw [← coe_univ, ← card_image_iff, ← hy, card_range, hsize]

private theorem forward {as : List ℕ} {p M C N d : ℕ} (hp : 0 < p)
    (hM : 0 < M) (hN : N = p * C + p) (size : as.length + p + d = N)
    (bin : Fin as.length → Fin p)
    (total : ∀ b, (∑ i with bin i = b, (as.get i + M)) = C) :
    UnitFlowShopTransportationDelaysFeasible (shop as p M N d) := by
  let w (i : Fin as.length) := as.get i + M
  let S (b : Fin p) := univ.filter fun i => bin i = b
  let L (i : Fin as.length) := ∑ j ∈ S (bin i) with j < i, w j
  have step (i) {T : Finset (Fin as.length)} (hi : i ∈ T)
      (h : ((S (bin i)).filter fun j => j < i) ⊆ T) : L i < ∑ j ∈ T, w j := by
    have H := sum_le_sum_of_subset (f := w) (insert_subset hi h)
    rw [sum_insert (by simp)] at H
    have : 0 < w i := by unfold w; omega
    unfold L
    omega
  have lt (i) : L i < C := by
    rw [← total (bin i)]
    exact step i (by simp) (filter_subset _ _)
  have strict {i j} (hb : bin i = bin j) (h : i < j) : L i < L j := by
    apply step i (by simp [S, h, hb])
    rw [hb]
    exact fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1, lt_trans (mem_filter.mp hk).2 h⟩
  let slot (b : Fin p) (r : ℕ) := b.val + p * r
  have unique {a b l r} (h : slot a l = slot b r) : a = b ∧ l = r := by
    have he := congrArg (· % p) h
    simp only [slot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)] at he
    exact ⟨Fin.ext he, Nat.mul_left_cancel hp (by unfold slot at h; omega)⟩
  let x := Sum.elim (fun i => slot (bin i) (L i)) (fun b => slot b C)
  let y := Sum.elim (fun i => slot (bin i) (L i + w i)) (fun b => slot b 0)
  have inj : Injective x := by
    refine Sum.elim_injective.mpr ⟨?_, fun a b h => (unique h).1,
      fun i b h => (lt i).ne (unique h).2⟩
    intro i j h
    obtain ⟨hb, he⟩ := unique h
    exact le_antisymm (le_of_not_gt fun l => (strict hb.symm l).ne he.symm)
      (le_of_not_gt fun l => (strict hb l).ne he)
  have bound : ∀ j, x j < N := by
    rintro (i | b)
    · change slot (bin i) (L i) < N
      have := Nat.mul_le_mul_left p (lt i).le
      unfold slot
      omega
    · change slot b C < N
      unfold slot
      omega
  have balance (f : ℕ → ℕ) : ∑ i, f (y i) = ∑ i, f (x i) := by
    simp only [Fintype.sum_sum_type, x, y, Sum.elim_inl, Sum.elim_inr]
    rw [← sum_fiberwise univ bin (fun i => f (slot (bin i) (L i + w i))),
      ← sum_fiberwise univ bin (fun i => f (slot (bin i) (L i))), ← sum_add_distrib,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    have h := chain (S b) w (fun t => f (slot b t))
    rw [show ∑ i ∈ S b, w i = C from total b] at h
    refine Eq.trans (congrArg (· + f (slot b 0)) (sum_congr rfl ?_))
      (h.trans (congrArg (· + f (slot b C)) (sum_congr rfl ?_))) <;>
      intro i hi <;> unfold L <;> rw [(mem_filter.mp hi).2]
  obtain ⟨z, hx, hy, hend⟩ := fill (d := d) (by simpa using size) x y inj bound balance
  obtain ⟨e, he⟩ := label as p M N d
  apply realize e rfl _ _ hx hy hend
  rintro ((i | b) | j) <;> rw [he] <;>
    simp only [x, y, slot, w, Sum.elim_inl, Sum.elim_inr, Nat.mul_add, Nat.mul_zero] <;> omega

-- Summing the minimum separations leaves no slack. Apply the same identity on
-- each residue class, using the fact that every jump is divisible by p.
private theorem backward {as : List ℕ} {p M C N d : ℕ} (hp : 0 < p)
    (hN : N = p * C + p) (size : as.length + p + d = N)
    (total : (∑ i, (as.get i + M)) = p * C)
    (h : UnitFlowShopTransportationDelaysFeasible (shop as p M N d)) :
    ∃ bin : Fin as.length → Fin p, ∀ b, (∑ i with bin i = b, (as.get i + M)) = C := by
  obtain ⟨e, he⟩ := label as p M N d
  obtain ⟨x, y, lag⟩ := compact e (N := N) (by simpa using size) rfl h
  let J := Moves as.length p d
  let P : J → ℕ := Sum.elim (Sum.elim (fun i => as.get i + M) (fun _ => 0)) (fun _ => 0)
  let Q : J → ℕ := Sum.elim (Sum.elim (fun _ => 0) (fun _ => C)) (fun _ => 0)
  have le (j : J) (_ : j ∈ univ) : (x j).val + p * P j ≤ (y j).val + p * Q j := by
    have hl := lag j
    rw [he] at hl
    rcases j with ((i | b) | r) <;>
      simp only [P, Q, Sum.elim_inl, Sum.elim_inr, Nat.mul_zero] at hl ⊢ <;> omega
  have same (f : ℕ → ℕ) : ∑ j, f (x j).val = ∑ j, f (y j).val :=
    (x.sum_comp (fun t => f t.val)).trans (y.sum_comp (fun t => f t.val)).symm
  have tight (j : J) : (x j).val + p * P j = (y j).val + p * Q j := by
    apply (sum_eq_sum_iff_of_le le).mp _ j (mem_univ _)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      show ∑ j, (x j).val = ∑ j, (y j).val from same id]
    simp only [J, Moves, P, Q, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, total,
      sum_const_zero, Nat.zero_add, Nat.add_zero, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
  let bin (i : Fin as.length) : Fin p := ⟨(x (.inl (.inl i))).val % p, Nat.mod_lt _ hp⟩
  let ret (b : Fin p) := y (.inl (.inr b))
  have small (b : Fin p) : (ret b).val < p := by
    have ht := tight (.inl (.inr b))
    simp only [P, Q, Sum.elim_inl, Sum.elim_inr, Nat.mul_zero] at ht
    unfold ret
    omega
  let r : Fin p → Fin p := fun b => ⟨(ret b).val, small b⟩
  have hr : Bijective r := by
    apply Finite.injective_iff_bijective.mp
    intro a b h
    have eq : ret a = ret b := Fin.ext (congrArg (@Fin.val p) h)
    exact Sum.inr.inj (Sum.inl.inj (y.injective eq))
  refine ⟨bin, fun b => Nat.mul_left_cancel hp ?_⟩
  let F (t a : ℕ) := if t % p = b.val then a else 0
  have eq (j : J) : F (x j).val (x j).val + F (x j).val (p * P j) =
      F (y j).val (y j).val + F (y j).val (p * Q j) := by
    have hm := congrArg (· % p) (tight j)
    simp only [Nat.add_mul_mod_self_left] at hm
    unfold F
    rw [hm]
    split
    · exact tight j
    · rfl
  have H := Fintype.sum_congr _ _ eq
  rw [sum_add_distrib, sum_add_distrib, same (fun t => F t t)] at H
  have hsum := Nat.add_left_cancel H
  have items (i) : F (x (.inl (.inl i))).val (p * (as.get i + M)) =
      if bin i = b then p * (as.get i + M) else 0 := by simp [F, bin, Fin.ext_iff]
  have returns : ∑ a, F (ret a).val (p * C) = p * C := by
    rw [Fintype.sum_bijective r hr _ (fun a => if a = b then p * C else 0) ?_,
      Fintype.sum_ite_eq']
    intro a
    simp [F, r, Nat.mod_eq_of_lt (small a), Fin.ext_iff]
  have zero (t) : F t 0 = 0 := by simp [F]
  simp only [J, Moves, P, Q, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Nat.mul_zero,
    zero, items, sum_const_zero, Nat.add_zero, Nat.zero_add] at hsum
  rw [mul_sum, sum_filter]
  exact hsum.trans returns

-- The common offset exceeds the entire unshifted sum. Thus a bin has the adjusted
-- weight C exactly when it has four entries and unshifted weight B.
private def fromBins (as : List ℕ) (p B : ℕ) :=
  let M := p * B + 1
  let C := B + 4 * M
  shop as p M (p * C + p) (p * (B + 4 * (p * B)))

private theorem fromBins_iff (as : List ℕ) (p B : ℕ) (hp : 0 < p)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B) :
    UnitFlowShopTransportationDelaysFeasible (fromBins as p B) ↔ ExactFourBin p B as := by
  let M := p * B + 1
  let C := B + 4 * M
  let N := p * C + p
  let d := p * (B + 4 * (p * B))
  have size : as.length + p + d = N := by rw [hlen]; unfold d N C M; ring
  have sum : ∑ i, as.get i = p * B := by rw [← List.sum_ofFn, List.ofFn_get, hsum]
  have total : (∑ i, (as.get i + M)) = p * C := by
    rw [sum_add_distrib, sum, sum_const, card_univ, Fintype.card_fin, hlen, smul_eq_mul]
    unfold C
    ring
  constructor
  · intro h
    obtain ⟨bin, hb⟩ := backward hp rfl size total h
    have both (b) : (univ.filter fun i => bin i = b).card = 4 ∧
        (∑ i with bin i = b, as.get i) = B := by
      have hh := hb b
      rw [sum_add_distrib, sum_const, smul_eq_mul] at hh
      let S := univ.filter fun i => bin i = b
      have le : ∑ i ∈ S, as.get i ≤ p * B := (sum_le_sum_of_subset (subset_univ S)).trans sum.le
      have lt : B < M := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left B hp)
      have card : S.card = 4 := by
        rcases lt_trichotomy S.card 4 with hl | he | hg
        · have := Nat.mul_le_mul_right M (show S.card ≤ 3 by omega)
          unfold S at *
          unfold C M at *
          omega
        · exact he
        · have := Nat.mul_le_mul_right M (show 5 ≤ S.card by omega)
          unfold S at *
          unfold C at *
          omega
      rw [show (univ.filter fun i => bin i = b).card = 4 from card] at hh
      exact ⟨card, Nat.add_right_cancel hh⟩
    exact ⟨bin, fun b => (both b).1, fun b => (both b).2⟩
  · rintro ⟨bin, hc, hs⟩
    apply forward hp (Nat.succ_pos _) rfl size bin
    intro b
    rw [sum_add_distrib, hs, sum_const, hc, smul_eq_mul]

-- Count the three coordinates of the coloring gadget together, by summing arbitrary
-- test functions. This gives the multiplicities as well as the coordinate bounds.
private abbrev Edges := List (ℕ × ℕ)
private abbrev Triple := ℕ × ℕ × ℕ

private theorem blocks (f : ℕ → ℕ) (m k : ℕ) :
    ∑ i ∈ range (m * k), f i = ∑ e ∈ range m, ∑ v ∈ range k, f (e * k + v) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ _ m, ih]

private theorem rotateSum (f : ℕ → ℕ) (m : ℕ) :
    ∑ e ∈ range m, f ((e + 1) % m) = ∑ e ∈ range m, f e := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [sum_range_succ, sum_range_succ' f, Nat.mod_self]
    exact congrArg (· + f 0) (sum_congr rfl fun e he => by
      rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (mem_range.mp he))])

private def portXY (f g : ℕ → ℕ) (a u w v c : ℕ) :=
  if v = u then f a + g (a + c)
  else if v = w then f (a + 1) + g (a + c)
  else f (a + 3 + dummyRank u w v) + g (a + 3 + dummyRank u w v)

-- The two endpoints occupy ranks 0 and 1; the free triple uses 2. The remaining
-- vertices fill the intervening ranks in order. For Y the first three ranks rotate
-- through the colors instead, with the same aggregate contribution.
private theorem ports (f g : ℕ → ℕ) (a n u w : ℕ) (hu : u < n) (hw : w < n) (hne : u ≠ w) :
    (∑ c ∈ range 3, (f (a + 2) + g (a + c))) +
      (∑ v ∈ range n, ∑ c ∈ range 3, portXY f g a u w v c) =
    3 * ∑ i ∈ range (n + 1), (f (a + i) + g (a + i)) := by
  let r (v : ℕ) := if v = n then 2 else if v = u then 0 else if v = w then 1
    else 3 + dummyRank u w v
  let R : Fin (n + 1) → Fin (n + 1) := fun v => ⟨r v, by
    simp only [r, dummyRank]; split_ifs <;> omega⟩
  have inj : Injective R := by
    intro i j h
    have hr : r i = r j := congrArg Fin.val h
    apply Fin.ext
    simp only [r, dummyRank] at hr
    split_ifs at hr <;> omega
  let F (i : ℕ) := f (a + i) + g (a + i)
  have perm : ∑ v ∈ range n, F (r v) + F 2 = ∑ i ∈ range (n + 1), F i := by
    have eq : ∑ v ∈ range (n + 1), F (r v) = ∑ i ∈ range (n + 1), F i := by
      rw [sum_range, sum_range]
      exact Fintype.sum_bijective R (Finite.injective_iff_bijective.mp inj) _ _ (fun _ => rfl)
    rw [sum_range_succ, show r n = 2 by simp [r]] at eq
    exact eq
  have correction (c : ℕ) :
      (∑ v ∈ range n, portXY f g a u w v c) + g a + g (a + 1) =
      (∑ v ∈ range n, F (r v)) + g (a + c) + g (a + c) := by
    have key (v : ℕ) (hv : v ∈ range n) :
        portXY f g a u w v c + (if v = u then g a else 0) + (if v = w then g (a + 1) else 0) =
        F (r v) + (if v = u then g (a + c) else 0) + (if v = w then g (a + c) else 0) := by
      simp only [portXY, F, r, (mem_range.mp hv).ne, ↓reduceIte]
      split_ifs <;> simp only [Nat.add_zero, ← Nat.add_assoc] <;> omega
    simpa only [sum_add_distrib, sum_ite_eq', mem_range, hu, hw, ↓reduceIte] using
      sum_congr rfl key
  rw [sum_comm (s := range n), ← perm]
  simp only [sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero,
    zero_add, Nat.add_zero, F]
  unfold F at correction
  have h₀ := correction 0
  simp only [Nat.add_zero] at h₀
  have h₁ := correction 1
  have h₂ := correction 2
  omega

private theorem mapRange (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range]

private theorem grid (n m : ℕ) (t : ℕ → ℕ → ℕ → Triple) (W : Triple → ℕ) :
    let row := fun c => (List.range n).flatMap fun v => (List.range m).map (t c v)
    ((row 0 ++ row 1 ++ row 2).map W).sum =
      ∑ e ∈ range m, ∑ v ∈ range n, ∑ c ∈ range 3, W (t c v e) := by
  intro row
  have single (c) : ((row c).map W).sum =
      ∑ e ∈ range m, ∑ v ∈ range n, W (t c v e) := by
    rw [sum_comm]
    simp only [row, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
      Function.comp_def, mapRange]
  simp only [List.map_append, List.sum_append, single, sum_range_succ _ 2, sum_range_succ _ 1,
    sum_range_succ _ 0, sum_range_zero, zero_add, sum_add_distrib]

private theorem census (n : ℕ) (es : Edges)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (f g h : ℕ → ℕ) :
    let F := fun i => f i + g i + h i
    ((colorTriples n es).map fun t => f t.1 + g t.2.1 + h t.2.2).sum +
      (∑ i ∈ range (3 * n * es.length), F i) =
      3 * ∑ i ∈ range ((4 * n + 1) * es.length), F i := by
  intro F
  let m := es.length
  let cut := 3 * n * m
  let A := fun e => cut + e * (n + 1)
  let L := fun e v c => 3 * (e * n + v) + c
  let E := fun e => es.getD e (0, 0)
  let W := fun t : Triple => f t.1 + g t.2.1 + h t.2.2
  let low := fun (φ : ℕ → ℕ) e => ∑ v ∈ range n, ∑ c ∈ range 3, φ (L e v c)
  let high := fun (φ : ℕ → ℕ) e => ∑ v ∈ range (n + 1), φ (A e + v)
  have lo : ∑ i ∈ range cut, F i = ∑ e ∈ range m, low F e := by
    rw [show cut = m * n * 3 by unfold cut; ring, blocks, blocks]
    simp only [low, L, Nat.mul_comm 3]
  have both : ∑ i ∈ range ((4 * n + 1) * m), F i =
      (∑ e ∈ range m, low F e) + ∑ e ∈ range m, high F e := by
    rw [show (4 * n + 1) * m = cut + m * (n + 1) by unfold cut; ring,
      sum_range_add, lo, blocks]
    simp only [high, A, Nat.add_assoc]
  have free : ((freeTriples n m 0 ++ freeTriples n m 1 ++ freeTriples n m 2).map W).sum =
      ∑ e ∈ range m, ∑ c ∈ range 3, (f (A e + 2) + g (A e + c) + h (A e + n)) := by
    simp only [freeTriples, W, List.map_append, List.sum_append, List.map_map, comp_def,
      mapRange, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero,
      zero_add, sum_add_distrib, A, cut]
  have pass : ((passTriples n m 0 ++ passTriples n m 1 ++ passTriples n m 2).map W).sum =
      ∑ e ∈ range m, ∑ v ∈ range n, ∑ c ∈ range 3,
        (f (L e v c) + g (L e v c) + h (A e + v)) :=
    grid n m (fun c v e => (L e v c, L e v c, A e + v)) W
  have absorb : ((absorbTriples n m 0 ++ absorbTriples n m 1 ++ absorbTriples n m 2).map W).sum =
      ∑ e ∈ range m, low F e := by
    refine (grid n m (fun c v e => (L e v c, L ((e + 1) % m) v c, L e v c)) W).trans ?_
    simp only [low, F, W, sum_add_distrib]
    exact congrArg (fun s => (∑ e ∈ range m, low f e) + s + ∑ e ∈ range m, low h e)
      (rotateSum (low g) m)
  have port : ((portTriples n es 0 ++ portTriples n es 1 ++ portTriples n es 2).map W).sum =
      ∑ e ∈ range m, ∑ v ∈ range n, ∑ c ∈ range 3,
        (portXY f g (A e) (E e).1 (E e).2 v c + h (L e v c)) := by
    let t := fun c v e =>
      if v = (E e).1 then (A e, A e + c, L e v c)
      else if v = (E e).2 then (A e + 1, A e + c, L e v c)
      else let d := A e + 3 + dummyRank (E e).1 (E e).2 v; (d, d, L e v c)
    refine (grid n m t W).trans ?_
    refine sum_congr rfl fun e _ => sum_congr rfl fun v _ => sum_congr rfl fun c _ => ?_
    simp only [W, t, portXY]; split_ifs <;> rfl
  change ((colorTriples n es).map W).sum + (∑ i ∈ range cut, F i) =
    3 * ∑ i ∈ range ((4 * n + 1) * m), F i
  unfold colorTriples
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append, List.map_append,
    List.sum_append, free, pass, absorb, port, lo, both]
  simp only [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro e he
  have hE : E e ∈ es := by
    have he' : e < es.length := mem_range.mp he
    simp [E, List.getElem?_eq_getElem he']
  obtain ⟨hu, hw, hne⟩ := hes _ hE
  have xy := ports f g (A e) n _ _ hu hw hne
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul] at xy
  simp only [low, high, F, sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum]
  rw [sum_range_succ (fun v => h (A e + v)) n]
  omega

private theorem frequency {ts : List Triple} {cut q : ℕ} (coord : Triple → ℕ)
    (census' : ∀ f : ℕ → ℕ, (ts.map fun t => f (coord t)).sum + (∑ i ∈ range cut, f i) =
      3 * ∑ i ∈ range q, f i) :
    (∀ t ∈ ts, coord t < q) ∧
    ∀ i < q, (ts.filter (fun t => decide (coord t = i))).length = if i < cut then 2 else 3 := by
  have counts (i : ℕ) : (ts.filter (fun t => decide (coord t = i))).length +
      (if i < cut then 1 else 0) = 3 * (if i < q then 1 else 0) := by
    have count (l : List Triple) : (l.map fun t => if coord t = i then 1 else 0).sum =
        (l.filter fun t => decide (coord t = i)).length := by
      induction l with
      | nil => rfl
      | cons t l ih => by_cases ht : coord t = i <;> simp [ht, ih, Nat.add_comm]
    simpa only [count, sum_ite_eq', mem_range] using census' (fun j => if j = i then 1 else 0)
  constructor
  · intro t ht
    have pos := List.length_pos_of_mem (show t ∈ ts.filter (fun s => decide (coord s = coord t))
      by simp [ht])
    have := counts (coord t)
    split_ifs at this <;> omega
  · intro i hi
    have := counts i
    split_ifs at * <;> omega

open Cslib.Complexity.Karp

private def reduceGraph (n : ℕ) (es : Edges) :=
  fromBins (colorItems n es) ((9 * n + 3) * es.length) (binTarget ((4 * n + 1) * es.length))

private theorem graph_iff (n : ℕ) (es : Edges) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (edgeGraph n es).Colorable 3 ↔ UnitFlowShopTransportationDelaysFeasible (reduceGraph n es) := by
  let ts := colorTriples n es
  let cut := 3 * n * es.length
  let q := (4 * n + 1) * es.length
  let p := (9 * n + 3) * es.length
  have hq : 1 ≤ q := Nat.mul_pos (by omega) hm
  have hp : 1 ≤ p := Nat.mul_pos (by omega) hm
  have hc : cut ≤ q := Nat.mul_le_mul_right _ (by omega)
  have len : ts.length + cut = 3 * q := by
    simpa only [Nat.add_zero, List.map_const', List.sum_replicate, smul_eq_mul, sum_const,
      card_range, mul_one] using census n es he (fun _ => 1) (fun _ => 0) (fun _ => 0)
  have heq : ts.length = p := by
    have : 3 * q = p + cut := by unfold p q cut; ring
    omega
  have hx := frequency (ts := ts) (cut := cut) (q := q) (·.1) (fun f => by
    simpa only [Nat.add_zero] using census n es he f (fun _ => 0) (fun _ => 0))
  have hy := frequency (ts := ts) (cut := cut) (q := q) (·.2.1) (fun g => by
    simpa only [Nat.zero_add, Nat.add_zero] using census n es he (fun _ => 0) g (fun _ => 0))
  have hz := frequency (ts := ts) (cut := cut) (q := q) (·.2.2) (fun h => by
    simpa only [Nat.zero_add] using census n es he (fun _ => 0) (fun _ => 0) h)
  have bounds : ThreeDimensionalMatching.WellFormed (q, ts) := fun t ht =>
    ⟨hx.1 t ht, hy.1 t ht, hz.1 t ht⟩
  have hl : ts.length = 3 * q - cut := by omega
  have hlen := (fourBinItems_length_and_pos q cut ts hq hc hl).1
  have hs := fourBinItems_sum q cut ts hq hc hl bounds hx.2 hy.2 hz.2
  have equiv := threeDM_iff_exactFourBin q cut ts hq bounds hx.2 hy.2 hz.2
  rw [heq] at hs hlen equiv
  exact (colorable_iff_threeDM n es hn hm he).trans (equiv.trans
    (fromBins_iff _ p _ hp hlen hs).symm)

open Cslib.Complexity.PolynomialEncoding BitstringEncoding ComplexityTheory

-- Keep the vertex count in unary. The two loops use list lengths, not binary bounds.
private abbrev Tally := List (List Bool)
private abbrev Graph := Tally × Edges
private abbrev Cell := (Graph × ℕ) × (ℕ × ℕ) × ℕ

private theorem polyTriples : PolyRaw (fun a : Graph => colorTriples a.1.length a.2) := by
  have free (c : ℕ) : PolyRaw (fun a : Graph => freeTriples a.1.length a.2.length c) := by
    unfold freeTriples
    refine PolyRaw.listMap (PolyRaw.snd.comp PolyRaw.rangeLength) ?_
    have n : PolyRaw (fun a : Graph × ℕ => a.1.1.length) :=
      PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.length)
    have m : PolyRaw (fun a : Graph × ℕ => a.1.2.length) :=
      PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.length)
    have base := (((PolyRaw.const 3).natMul n).natMul m).natAdd (PolyRaw.snd.natMul
      (n.comp PolyRaw.succ))
    exact (base.natAdd (PolyRaw.const 2)).pair ((base.natAdd (PolyRaw.const c)).pair
      (base.natAdd n))
  have rows (t : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ → Triple)
      (ht : PolyRaw (fun p : Cell => t p.1.1.1.length p.1.1.2.length p.1.2 p.2.2 p.2.1)) :
      PolyRaw (fun a : Graph => (List.range a.1.length).flatMap fun v =>
        (List.range a.2.length).map fun e => t a.1.length a.2.length v e (a.2.getD e (0, 0))) := by
    have hg : PolyRaw (fun a : Graph => (List.range a.1.length).flatMap fun v =>
        a.2.zipIdx.map fun u => t a.1.length a.2.length v u.2 u.1) := by
      apply PolyRaw.listFlatMap (PolyRaw.fst.comp PolyRaw.rangeLength)
      exact PolyRaw.listMapIdx (f := fun (av : Graph × ℕ) u =>
        t av.1.1.length av.1.2.length av.2 u.2 u.1)
        (PolyRaw.fst.comp PolyRaw.snd) ht
    apply hg.congr
    intro a
    apply List.flatMap_congr
    intro v _
    apply List.ext_getElem (by simp)
    intro e he _
    simp [List.getElem?_eq_getElem (show e < a.2.length by simpa using he)]
  have g : PolyRaw (fun p : Cell => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have n := g.comp (PolyRaw.fst.comp PolyRaw.length)
  have m := g.comp (PolyRaw.snd.comp PolyRaw.length)
  have v : PolyRaw (fun p : Cell => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have e : PolyRaw (fun p : Cell => p.2.2) := PolyRaw.snd_snd
  have low (c : ℕ) {i : Cell → ℕ} (hi : PolyRaw i) :=
    ((PolyRaw.const 3).natMul ((hi.natMul n).natAdd v)).natAdd (PolyRaw.const c)
  have a := (((PolyRaw.const 3).natMul n).natMul m).natAdd (e.natMul (n.comp PolyRaw.succ))
  have pass (c : ℕ) : PolyRaw (fun x : Graph => passTriples x.1.length x.2.length c) := by
    apply rows (fun n m v e _ => let l := 3 * (e * n + v) + c; (l, l, 3 * n * m + e * (n + 1) + v))
    exact (low c e).pair ((low c e).pair (a.natAdd v))
  have absorb (c : ℕ) : PolyRaw (fun x : Graph => absorbTriples x.1.length x.2.length c) := by
    apply rows (fun n m v e _ => let l := fun i => 3 * (i * n + v) + c; (l e, l ((e + 1) % m), l e))
    have next := ((e.comp PolyRaw.succ).pair m).comp BinaryNatArith.natMod_raw
    exact (low c e).pair ((low c next).pair (low c e))
  have port (c : ℕ) : PolyRaw (fun x : Graph => portTriples x.1.length x.2 c) := by
    apply rows (fun n m v e t =>
      let l := 3 * (e * n + v) + c
      let A := 3 * n * m + e * (n + 1)
      if v = t.1 then (A, A + c, l) else if v = t.2 then (A + 1, A + c, l)
      else let r := A + 3 + dummyRank t.1 t.2 v; (r, r, l))
    have u : PolyRaw (fun p : Cell => p.2.1.1) := PolyRaw.snd_fst.comp PolyRaw.fst
    have w : PolyRaw (fun p : Cell => p.2.1.2) := PolyRaw.snd_fst.comp PolyRaw.snd
    have earlier {i : Cell → ℕ} (hi : PolyRaw i) :=
      ((hi.pair v).comp PolyRaw.natLt).ite (PolyRaw.const 1) (PolyRaw.const 0)
    have r := (a.natAdd (PolyRaw.const 3)).natAdd ((v.natSub (earlier u)).natSub (earlier w))
    have yz := (a.natAdd (PolyRaw.const c)).pair (low c e)
    have H := ((v.pair u).comp PolyRaw.natEq).ite (a.pair yz)
      (((v.pair w).comp PolyRaw.natEq).ite ((a.comp PolyRaw.succ).pair yz)
        (r.pair (r.pair (low c e))))
    simpa only [decide_eq_true_eq, dummyRank] using H
  have three {t : ℕ → Graph → List Triple} (ht : ∀ c, PolyRaw (t c)) :=
    ((ht 0).append (ht 1)).append (ht 2)
  exact (((three free).append (three pass)).append (three absorb)).append (three port)

-- Keep size bounds along with the binary computations, since the stationary jobs
-- are written out one by one. Only the lengths of the input lists need initial bounds.
private def Small (f : Graph → ℕ) :=
  PolyRaw f ∧ ∃ r : Polynomial ℕ, ∀ a, f a ≤ r.eval (bitEncode a).length

private theorem Small.list {f : Graph → ℕ} (hf : Small f) :
    PolyRaw (fun a => List.range (f a)) := by
  obtain ⟨h, r, hr⟩ := hf
  exact h.range r hr

private theorem Small.num (k : ℕ) : Small (fun _ => k) :=
  ⟨PolyRaw.const k, Polynomial.C k, by simp⟩

private theorem Small.add {f g : Graph → ℕ} (hf : Small f) (hg : Small g) :
    Small (fun a => f a + g a) := by
  obtain ⟨h, r, hr⟩ := hf
  obtain ⟨k, s, hs⟩ := hg
  refine ⟨h.natAdd k, r + s, fun a => ?_⟩
  rw [Polynomial.eval_add]
  exact Nat.add_le_add (hr a) (hs a)

private theorem Small.mul {f g : Graph → ℕ} (hf : Small f) (hg : Small g) :
    Small (fun a => f a * g a) := by
  obtain ⟨h, r, hr⟩ := hf
  obtain ⟨k, s, hs⟩ := hg
  refine ⟨h.natMul k, r * s, fun a => ?_⟩
  rw [Polynomial.eval_mul]
  exact Nat.mul_le_mul (hr a) (hs a)

private theorem polyValue {α : Type} [BitstringEncoding α] {q a b c d e : α → ℕ}
    (hq : PolyRaw q) (ha : PolyRaw a) (hb : PolyRaw b) (hc : PolyRaw c) (hd : PolyRaw d)
    (he : PolyRaw e) : PolyRaw (fun x => binVal (q x) (a x) (b x) (c x) (d x) (e x)) := by
  have r := (PolyRaw.const 4).natMul hq
  have r₂ := r.natMul r
  have mul9 {v : α → ℕ} (hv : PolyRaw v) := (PolyRaw.const 9).natMul hv
  simp only [binVal, pow_succ, pow_zero, Nat.one_mul]
  exact ((((ha.natMul (mul9 (r₂.natMul r))).natAdd (hb.natMul (mul9 r₂))).natAdd
    (hc.natMul (mul9 r))).natAdd (hd.natMul (PolyRaw.const 9))).natAdd he

private theorem polyGraph : PolyRaw (fun a : Graph => reduceGraph a.1.length a.2) := by
  have bounds (a : Graph) : a.1.length ≤ (bitEncode a).length ∧
      a.2.length ≤ (bitEncode a).length := by
    have := PolyRaw.length_le_encode_list a.1
    have := PolyRaw.length_le_encode_list a.2
    simp [PolyRaw.encode_prod]; omega
  have n : Small (fun a => a.1.length) := ⟨PolyRaw.fst.comp PolyRaw.length,
    Polynomial.X, fun a => by simpa using (bounds a).1⟩
  have m : Small (fun a => a.2.length) := ⟨PolyRaw.snd.comp PolyRaw.length,
    Polynomial.X, fun a => by simpa using (bounds a).2⟩
  have p := (((Small.num 9).mul n).add (Small.num 3)).mul m
  have q := (((Small.num 4).mul n).add (Small.num 1)).mul m
  have cut := ((PolyRaw.const 3).natMul n.1).natMul m.1
  let Q := fun a : Graph => (4 * a.1.length + 1) * a.2.length
  have prev : Small (fun a => Q a - 1) := by
    obtain ⟨h, r, hr⟩ := q
    exact ⟨h.natSub (PolyRaw.const 1), r, fun a => (Nat.sub_le _ _).trans (hr a)⟩
  have R := (Small.num 4).mul q
  have R₂ := R.mul R
  have B : Small (fun a => binTarget (Q a)) := by
    have w {v : Graph → ℕ} (hv : Small v) := (Small.num 9).mul hv
    simp only [binTarget, binVal, pow_succ, pow_zero, Nat.one_mul]
    exact (((((Small.num 85).mul (w (R₂.mul R))).add (prev.mul (w R₂))).add
      (prev.mul (w R))).add (prev.mul (Small.num 9))).add (Small.num 5)
  have xyz {u v : Graph → ℕ → ℕ} (hu : PolyRaw (fun i : Graph × ℕ => u i.1 i.2))
      (hv : PolyRaw (fun i : Graph × ℕ => v i.1 i.2)) :
      PolyRaw (fun a : Graph => (List.range (Q a)).flatMap fun i =>
        if i < 3 * a.1.length * a.2.length then [u a i, v a i] else [u a i, v a i, v a i]) := by
    apply PolyRaw.listFlatMap q.list
    have lt := (PolyRaw.snd.pair (PolyRaw.fst.comp cut)).comp PolyRaw.natLt
    simpa only [decide_eq_true_eq] using
      lt.ite (hu.cons hv.singleton) (hu.cons (hv.cons hv.singleton))
  have q' : PolyRaw (fun i : Graph × ℕ => Q i.1) := PolyRaw.fst.comp q.1
  have idx := (PolyRaw.fst.comp prev.1).natSub PolyRaw.snd
  have x (c : ℕ) := polyValue q' (PolyRaw.const 1) (PolyRaw.const 0) (PolyRaw.const 0) idx
    (PolyRaw.const c)
  have y (c : ℕ) := polyValue q' (PolyRaw.const 4) (PolyRaw.const 0) idx (PolyRaw.const 0)
    (PolyRaw.const c)
  have z (c : ℕ) := polyValue q' (PolyRaw.const 16) idx (PolyRaw.const 0) (PolyRaw.const 0)
    (PolyRaw.const c)
  have tx : PolyRaw (fun a : Graph => xItems (Q a) (3 * a.1.length * a.2.length)) :=
    xyz (x 2) (x 1)
  have ty : PolyRaw (fun a : Graph => yItems (Q a) (3 * a.1.length * a.2.length)) :=
    xyz (y 2) (y 1)
  have tz : PolyRaw (fun a : Graph => zItems (Q a) (3 * a.1.length * a.2.length)) :=
    xyz (z 0) (z 2)
  have tt : PolyRaw (fun a : Graph => tItems (Q a) (colorTriples a.1.length a.2)) := by
    unfold tItems
    apply PolyRaw.listMap polyTriples
    exact polyValue (PolyRaw.fst.comp q.1) (PolyRaw.const 64) (PolyRaw.snd_snd.comp PolyRaw.snd)
      (PolyRaw.snd_snd.comp PolyRaw.fst) PolyRaw.snd_fst (PolyRaw.const 1)
  have items : PolyRaw (fun a : Graph => colorItems a.1.length a.2) :=
    ((tx.append ty).append tz).append tt
  have D := p.mul (B.add ((Small.num 4).mul (p.mul B)))
  have M := (p.1.natMul B.1).comp PolyRaw.succ
  have N := (p.1.natMul (B.1.natAdd ((PolyRaw.const 4).natMul M))).natAdd p.1
  have rep {f g : Graph → ℕ} (hf : Small f) (hg : PolyRaw g) :
      PolyRaw (fun a => List.replicate (f a) (g a)) := by
    refine (PolyRaw.listMap (f := fun a _ => g a) hf.list (PolyRaw.fst.comp hg)).congr ?_
    intro a
    simp [List.map_const']
  have first := N.natSub (PolyRaw.const 1)
  unfold reduceGraph fromBins shop
  refine PolyRaw.pair ((PolyRaw.append (PolyRaw.listMap items ?_)
    (rep p (p.1.natSub (PolyRaw.const 1)))).append (rep D first)) (N.natAdd N)
  exact (PolyRaw.fst.comp first).natAdd ((PolyRaw.fst.comp p.1).natMul
    (PolyRaw.snd.natAdd (PolyRaw.fst.comp M)))

-- A tally is a list of empty bitstrings, so its payload has one zero per entry.
-- Only the first endpoint of each edge is inside two delimiters.
private def marks (n : ℕ) : Tally := List.replicate n []

private def reframe (first bit : Bool) : Bool × List Bool :=
  if bit then (first, if first then [true, true, true, false] else [true, false])
  else (!first, if first then [true, false] else [false])

open StreamScan

private theorem reframe_eq (n : ℕ) (es : Edges) :
    scan reframe (fun _ => []) false (encodeE n es) =
      bitEncode (marks n, es.map fun e => (marks e.1, marks e.2)) := by
  let run := scan reframe (fun _ => [])
  have number (k : ℕ) (r : List Bool) :
      run false (List.replicate k true ++ false :: r) =
        delimit (bitEncode (marks k)) ++ run true r := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, show marks (k + 1) = [] :: marks k
        from List.replicate_succ, PolyRaw.encode_cons, PolyRaw.encode_nil]
      exact congrArg (fun l => true :: false :: l) ih
  change run false (encodeE n es) = _
  rw [encodeE_eq, PolyRaw.encode_pair, number]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    rw [List.map_cons, PolyRaw.encode_cons, PolyRaw.encode_pair, ← ih]
    simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    induction u with
    | zero => exact congrArg (fun l => true :: false :: l) (number v _)
    | succ u ih' =>
      rw [List.replicate_succ, List.cons_append, show marks (u + 1) = [] :: marks u
        from List.replicate_succ, PolyRaw.encode_cons, PolyRaw.encode_nil]
      exact congrArg (fun l => true :: true :: true :: false :: l) ih'

private theorem encoder : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ n es, f (encodeE n es) = bitEncode (reduceGraph n es) := by
  have read : PolyRaw (fun a : Tally × List (Tally × Tally) =>
      (a.1, a.2.map fun e => (e.1.length, e.2.length))) := by
    refine PolyRaw.pair PolyRaw.fst (PolyRaw.listMap PolyRaw.snd ?_)
    exact (PolyRaw.snd_fst.comp PolyRaw.length).pair (PolyRaw.snd_snd.comp PolyRaw.length)
  obtain ⟨g, hg, he⟩ := read.comp polyGraph
  refine ⟨_, (polyScan reframe (fun _ => []) false).comp hg, fun n es => ?_⟩
  simp only [comp_apply, reframe_eq, he, marks, List.length_replicate, List.map_map, comp_def,
    Prod.mk.eta, List.map_id']

/-- **SAT reduces to FLOW SHOP WITH TRANSPORTATION DELAYS `F2|p_ij=1;t_i|C_max`.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Yu, Hoogeveen and Lenstra (2004); Yu (1996). -/
public theorem satDec_polyManyOneRed_unitFlowShopTransportationDelays :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitFlowShopTransportationDelaysDec := by
  obtain ⟨f, hf, encode⟩ := encoder
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  have correct (n : ℕ) (es : Edges) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
      (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
      col3Dec (encodeE n es) = unitFlowShopTransportationDelaysDec (f (encodeE n es)) := by
    classical
    have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(he e h).1, (he e h).2.1⟩
    rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, encode]
    rw [and_iff_right hb, graph_iff n es hn hm he]
    simp only [unitFlowShopTransportationDelaysDec, bitDecode_bitEncode]
    exact ⟨fun h => decide_eq_true ⟨trivial, h⟩, fun h => (of_decide_eq_true h).2⟩
  rw [satDec_eq_col3Dec_reduceCol, comp_apply]
  unfold reduceCol
  split
  · rename_i φ _
    have h := colGood_colSt φ
    apply correct (colSt φ).next (colSt φ).em.reverse h.three_le
    · exact List.length_pos_of_mem (List.mem_reverse.mpr h.palette.1)
    · exact fun e he => h.em_lt e (List.mem_reverse.mp he)
  · exact correct 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
      (by decide) (by decide) (by decide)

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays
