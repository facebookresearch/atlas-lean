/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CyclicBandwidthMemNP
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Complexity.NPComplete.L21LabelingSatDecPolyManyOneRedL21Labeling
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to CYCLIC BANDWIDTH

Start with the pairs that must not be consecutive in an undirected Hamiltonian path.
On a cycle of size `2n + 3`, doubling positions takes pairs at distance `n + 1` exactly
to consecutive pairs. To force a linear order in this doubled cycle, add `n + 1` vertices
that cannot be consecutive with any original vertex, and two unrestricted vertices.
The latter must separate the two groups, leaving the original vertices in a single block.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CyclicBandwidth

open Bandwidth (BandwidthInstance)
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Edges := List (ℕ × ℕ)
private abbrev Slot (n : ℕ) := Fin (2 * n + 3)

-- The two possible linear differences between neighbors on the cycle are 1 and 2n + 2.
private def Apart (n x y : ℕ) : Prop :=
  x + 1 ≠ y ∧ y + 1 ≠ x ∧ x + (2 * n + 2) ≠ y ∧ y + (2 * n + 2) ≠ x

private def twice {n : ℕ} (x : Slot n) : Slot n :=
  ⟨if x.val ≤ n + 1 then 2 * x.val else 2 * x.val - (2 * n + 3), by split <;> omega⟩

private theorem twice_injective {n : ℕ} : Function.Injective (twice (n := n)) := by
  intro x y h
  have := congrArg Fin.val h
  simp only [twice] at this
  apply Fin.ext
  split_ifs at this <;> omega

private theorem dist_iff {n : ℕ} (x y : Slot n) :
    cyclicDist (2 * n + 3) x y ≤ n ↔ Apart n (twice x) (twice y) := by
  simp only [cyclicDist, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt, Nat.dist, Apart, twice]
  split_ifs <;> omega

private theorem layout_iff {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < 2 * n + 3 ∧ e.2 < 2 * n + 3) :
    CyclicBandwidthFeasible (2 * n + 3, es, n) ↔
      ∃ p : Equiv.Perm (Slot n), ∀ u v : Slot n, (u.val, v.val) ∈ es → Apart n (p u) (p v) := by
  constructor
  · rintro ⟨l, hl, he⟩
    have hm (v : Slot n) := hl.mem_iff.mpr (List.mem_range.mpr v.isLt)
    let pos (v : Slot n) : Slot n := ⟨l.idxOf v.val, by
      simpa only [hl.length_eq, List.length_range] using List.idxOf_lt_length_of_mem (hm v)⟩
    have hi : Function.Injective pos := fun u _ h =>
      Fin.ext ((List.idxOf_inj (hm u)).mp (congrArg Fin.val h))
    have hd := twice_injective.comp hi
    exact ⟨Equiv.ofBijective _ ⟨hd, Finite.surjective_of_injective hd⟩,
      fun u v h => (dist_iff (pos u) (pos v)).mp (he _ h)⟩
  · rintro ⟨p, hp⟩
    let d : Equiv.Perm (Slot n) :=
      Equiv.ofBijective twice ⟨twice_injective, Finite.surjective_of_injective twice_injective⟩
    let pos := p.trans d.symm
    let l := List.ofFn (Fin.val ∘ pos.symm)
    have hl : l.Perm (List.range (2 * n + 3)) := by
      have h : List.ofFn (@Fin.val (2 * n + 3)) = List.range (2 * n + 3) := by
        apply List.ext_getElem (by simp)
        intro i hi hj
        rw [List.getElem_ofFn, List.getElem_range]
      rw [← h]
      exact Equiv.Perm.ofFn_comp_perm pos.symm Fin.val
    have idx (v : Slot n) : l.idxOf v.val = (pos v).val := by
      have hi : (pos v).val < l.length := by rw [List.length_ofFn]; exact (pos v).isLt
      have h : l[(pos v).val] = v.val := by
        simp only [l, List.getElem_ofFn, Function.comp_apply]
        exact congrArg Fin.val (pos.symm_apply_apply v)
      rw [← h, (hl.nodup_iff.mpr List.nodup_range).idxOf_getElem]
    refine ⟨l, hl, ?_⟩
    rintro ⟨u, v⟩ huv
    let a : Slot n := ⟨u, (hb _ huv).1⟩
    let b : Slot n := ⟨v, (hb _ huv).2⟩
    change cyclicDist (2 * n + 3) (l.idxOf a.val) (l.idxOf b.val) ≤ n
    rw [idx, idx, dist_iff]
    change Apart n (d (d.symm (p a))) (d (d.symm (p b)))
    simpa using hp a b huv

-- Rotate so that a prescribed vertex is at zero, preserving cyclic adjacency.
private def shift {n : ℕ} (c x : Slot n) : Slot n :=
  ⟨if c.val ≤ x.val then x.val - c.val else x.val + (2 * n + 3) - c.val, by split <;> omega⟩

private theorem shift_injective {n : ℕ} (c : Slot n) : Function.Injective (shift c) := by
  intro x y h
  have := congrArg Fin.val h
  simp only [shift] at this
  apply Fin.ext
  split_ifs at this <;> omega

private theorem Apart.shift {n : ℕ} {x y : Slot n} (h : Apart n x y) (c : Slot n) :
    Apart n (shift c x) (shift c y) := by
  simp only [Apart, CyclicBandwidth.shift] at *
  split_ifs <;> omega

-- Original vertices are below n. The vertices strictly between n and 2n + 2
-- must avoid them. Only n and 2n + 2 can sit at the boundary of the two groups.
private abbrev old {n : ℕ} : Fin n → Slot n := Fin.castLE (by omega)

private theorem block {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Slot n))
    (hz : (p ⟨n + 1, by omega⟩).val = 0)
    (hsep : ∀ u : Fin n, ∀ v : Slot n, n < v.val → v.val < 2 * n + 2 →
      Apart n (p (old u)) (p v)) :
    ∃ a : ℕ, ∀ u : Fin n, a ≤ (p (old u)).val ∧ (p (old u)).val < a + n := by
  let f (u : Fin n) := (p (old u)).val
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨l, -, hl⟩ := Finset.univ.exists_min_image f hne
  obtain ⟨r, -, hr⟩ := Finset.univ.exists_max_image f hne
  have bounds (u : Fin n) : f l ≤ f u ∧ f u ≤ f r :=
    ⟨hl u (Finset.mem_univ _), hr u (Finset.mem_univ _)⟩
  have inside (u : Fin n) : 1 < f u ∧ f u < 2 * n + 2 := by
    let d : Slot n := ⟨n + 1, by omega⟩
    have h := hsep u d (by simp [d]) (by simp [d]; omega)
    have hne : (p (old u)).val ≠ (p d).val :=
      Fin.val_ne_of_ne (p.injective.ne (fun he => by
        have : u.val = n + 1 := congrArg (@Fin.val (2 * n + 3)) he
        omega))
    change (p d).val = 0 at hz
    unfold Apart at h
    dsimp only [f]
    omega
  -- A neighbor of an original is either original itself or one of the two separators.
  have neighbor (v : Slot n) (u : Fin n)
      (h : (p v).val + 1 = f u ∨ f u + 1 = (p v).val) :
      v.val < n ∨ v.val = n ∨ v.val = 2 * n + 2 := by
    by_contra! hbad
    have h' := hsep u v (by omega) (by omega)
    unfold Apart at h'
    dsimp only [f] at h
    omega
  have left := inside l
  have right := inside r
  have lr := (bounds l).2
  obtain ⟨x, hx⟩ := p.surjective ⟨f l - 1, by omega⟩
  obtain ⟨y, hy⟩ := p.surjective ⟨f r + 1, by omega⟩
  have hx' : (p x).val = f l - 1 := congrArg Fin.val hx
  have hy' : (p y).val = f r + 1 := congrArg Fin.val hy
  have out (v : Slot n) (hv : v.val < n) : f l ≤ (p v).val ∧ (p v).val ≤ f r :=
    bounds ⟨v.val, hv⟩
  have xs : x.val = n ∨ x.val = 2 * n + 2 := by
    rcases neighbor x l (by omega) with h | h
    · have := out x h; omega
    · exact h
  have ys : y.val = n ∨ y.val = 2 * n + 2 := by
    rcases neighbor y r (by omega) with h | h
    · have := out y h; omega
    · exact h
  have xy : x.val ≠ y.val := Fin.val_ne_of_ne (by rintro rfl; omega)
  -- Both separators are outside the interval, so induction fills it with originals.
  have full : Finset.Icc (f l) (f r) ⊆ Finset.univ.image f := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    obtain ⟨hlo, hhi⟩ := hi
    induction i, hlo using Nat.le_induction with
    | base => exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
    | succ i hlo ih =>
      obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (ih (by omega))
      obtain ⟨v, hv⟩ := p.surjective ⟨i + 1, by omega⟩
      have hv' : (p v).val = i + 1 := congrArg Fin.val hv
      have vx : v.val ≠ x.val := Fin.val_ne_of_ne (by rintro rfl; omega)
      have vy : v.val ≠ y.val := Fin.val_ne_of_ne (by rintro rfl; omega)
      have := neighbor v u (by omega)
      exact Finset.mem_image.mpr ⟨⟨v.val, by omega⟩, Finset.mem_univ _, hv'⟩
  have hlen := (Finset.card_le_card full).trans Finset.card_image_le
  rw [Nat.card_Icc, Finset.card_univ, Fintype.card_fin] at hlen
  refine ⟨f l, fun u => ⟨(bounds u).1, ?_⟩⟩
  change f u < f l + n
  have := (bounds u).2
  omega

private def padding (n : ℕ) := List.range' (n + 1) (n + 1)

private def build (n : ℕ) (es : Edges) : BandwidthInstance :=
  (2 * n + 3, es ++ (List.range n).product (padding n), n)

private theorem mem_build {n u v : ℕ} {es : Edges} :
    (u, v) ∈ (build n es).2.1 ↔ (u, v) ∈ es ∨ u < n ∧ n < v ∧ v < 2 * n + 2 := by
  simp [build, padding, List.mem_range'_1, two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem correct {n : ℕ} {es : Edges} (hd : es.Nodup)
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    (WellFormed (build n es) ∧ CyclicBandwidthFeasible (build n es)) ↔
      0 < n ∧ ∃ r : Fin n → Fin n, Function.Injective r ∧ ∀ u v : Fin n, (u.val, v.val) ∈ es →
        (r u).val + 1 ≠ (r v).val ∧ (r v).val + 1 ≠ (r u).val := by
  have orient : ∀ e ∈ (build n es).2.1, e.1 < e.2 ∧ e.2 < 2 * n + 3 := by
    rintro ⟨u, v⟩ h
    rcases mem_build.mp h with h | h
    · have := he _ h
      dsimp only at this ⊢
      omega
    · dsimp only
      omega
  have hb : ∀ e ∈ (build n es).2.1, e.1 < 2 * n + 3 ∧ e.2 < 2 * n + 3 := by
    intro e h
    obtain ⟨h₁, h₂⟩ := orient e h
    exact ⟨h₁.trans h₂, h₂⟩
  have hw : Bandwidth.WellFormed (build n es) := by
    have hp : (padding n).Nodup := List.nodup_range' 1
    refine ⟨hd.append (List.nodup_range.product hp) (List.disjoint_left.mpr ?_), ?_⟩
    · rintro ⟨u, v⟩ h h'
      exact (he _ h).2.asymm (List.mem_range'_1.mp (List.mem_product.mp h').2).1
    · intro e h
      exact ⟨(hb e h).1, (hb e h).2, (orient e h).1.ne,
        fun hr => (orient e h).1.asymm (orient _ hr).1⟩
  rw [show build n es = (2 * n + 3, (build n es).2.1, n) from rfl, layout_iff hb]
  constructor
  · rintro ⟨⟨_, hn, _⟩, q, hq⟩
    change 0 < n at hn
    let c := q ⟨n + 1, by omega⟩
    have hi := (shift_injective c).comp q.injective
    let p := Equiv.ofBijective _ ⟨hi, Finite.surjective_of_injective hi⟩
    have hp (u v : Slot n) (h : (u.val, v.val) ∈ (build n es).2.1) : Apart n (p u) (p v) :=
      (hq u v h).shift c
    have hz : (p ⟨n + 1, by omega⟩).val = 0 := by
      change (shift c c).val = 0
      simp [shift]
    obtain ⟨a, ha⟩ := block hn p hz fun u v h₁ h₂ =>
      hp (old u) v (mem_build.mpr (.inr ⟨u.isLt, h₁, h₂⟩))
    let r (u : Fin n) : Fin n := ⟨(p (old u)).val - a, by have := ha u; omega⟩
    refine ⟨hn, r, ?_, ?_⟩
    · intro u v h
      have hu := ha u
      have hv := ha v
      have heq := congrArg Fin.val h
      dsimp only [r] at heq
      have h' : old u = old v := p.injective (Fin.ext (by omega))
      exact Fin.castLE_inj.mp h'
    · intro u v h
      have hu := ha u
      have hv := ha v
      have h' := hp (old u) (old v) (mem_build.mpr (.inl h))
      unfold Apart at h'
      dsimp only [r]
      omega
  · rintro ⟨hn, r, hr, ha⟩
    let pos (v : Slot n) : Slot n := if h : v.val < n then old (r ⟨v.val, h⟩) else v
    have hi : Function.Injective pos := by
      intro u v h
      simp only [pos] at h
      split_ifs at h
      · have := congrArg Fin.val (hr (Fin.castLE_inj.mp h))
        exact Fin.ext this
      · simp only [old, Fin.ext_iff, Fin.val_castLE] at h
        omega
      · simp only [old, Fin.ext_iff, Fin.val_castLE] at h
        omega
      · exact h
    refine ⟨⟨hw, hn, show n ≤ 2 * n + 3 by omega⟩,
      Equiv.ofBijective pos ⟨hi, Finite.surjective_of_injective hi⟩, ?_⟩
    intro u v h
    change Apart n (pos u) (pos v)
    rcases mem_build.mp h with h | ⟨hu, hv, hv'⟩
    · obtain ⟨huv, hv⟩ := he _ h
      have hu := huv.trans hv
      have := ha ⟨u.val, hu⟩ ⟨v.val, hv⟩ h
      simp only [pos, dite_eq_left hu, dite_eq_left hv, old, Fin.val_castLE, Apart]
      omega
    · simp only [pos, dite_eq_left hu, dite_eq_right hv.not_gt, old, Fin.val_castLE, Apart]
      omega

open PolyRaw (comp fst snd pair const natAdd natMul)
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance hamiltonianPathUndirectedDec)
open L21Labeling (validatedComplement validatedComplement_spec polyValidatedComplement)

private def transform (g : HamiltonianPathUndirectedInstance) : BandwidthInstance :=
  build (validatedComplement g).1 (validatedComplement g).2

private theorem transform_correct (g : HamiltonianPathUndirectedInstance) :
    (HamiltonianPathUndirected.WellFormed g ∧
      HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible g) ↔
      WellFormed (transform g) ∧ CyclicBandwidthFeasible (transform g) := by
  obtain ⟨_, hd, hm, hp⟩ := validatedComplement_spec g
  refine hp.trans (correct hd ?_).symm
  rintro ⟨u, v⟩ he
  obtain ⟨huv, hv, _⟩ := (hm u v).mp he
  exact ⟨huv, hv⟩

-- Enumerate the padding from the validated complement's explicit vertex list.
private theorem polyTransform : PolyRaw transform := by
  have hv := comp polyValidatedComplement fst
  have ho := comp polyValidatedComplement snd
  have hn : PolyRaw fun g => (validatedComplement g).1 :=
    (comp hv PolyRaw.length).congr fun _ => List.length_range
  have hr : PolyRaw fun g => List.range ((validatedComplement g).1 + 1) :=
    (PolyRaw.append hv (PolyRaw.singleton hn)).congr fun _ => List.range_succ.symm
  have hbase := comp (fst (α := HamiltonianPathUndirectedInstance) (β := ℕ)) (comp hn PolyRaw.succ)
  have hp : PolyRaw fun g => padding (validatedComplement g).1 := by
    refine (PolyRaw.listMap (f := fun g j => (validatedComplement g).1 + 1 + j) hr
      (natAdd hbase snd)).congr fun g => ?_
    simp [padding, List.range'_eq_map_range]
  have hprod : PolyRaw fun g =>
      (List.range (validatedComplement g).1).product (padding (validatedComplement g).1) :=
    PolyRaw.listFlatMap (f := fun g i => (padding (validatedComplement g).1).map (Prod.mk i)) hv
      (PolyRaw.listMap (f := fun q j => (q.2, j)) (comp fst hp) (pair (comp fst snd) snd))
  exact pair (natAdd (natMul (const 2) hn) (const 3)) (pair (PolyRaw.append ho hprod) hn)

/-- **SAT reduces to CYCLIC BANDWIDTH.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Leung, Vornberger and Witthoff (1984); Garey and Johnson
(1979), [GT40] (linear version). -/
public theorem satDec_polyManyOneRed_cyclicBandwidth :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cyclicBandwidthDec := by
  apply Cslib.Complexity.PolyManyOneRed.trans
    HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected
  have hf := PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    polyTransform (0, [], 0)
  refine ⟨_, hf.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff]
  cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none => simp [hamiltonianPathUndirectedDec, cyclicBandwidthDec, hx, WellFormed]
  | some g =>
    simpa [hamiltonianPathUndirectedDec, cyclicBandwidthDec, hx] using transform_correct g

end MetaMathlibExt.Complexity.NPComplete.CyclicBandwidth
