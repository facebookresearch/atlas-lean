/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Avoid2313124
import MathlibExt.Combinatorics.Enumerative.MinimalDescentPermutationsLadder
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Odd Fibonacci numbers from a vincular pattern

A 321-avoider is an increasing shuffle of its records and its nonrecords. Avoiding
vincular 2143 forces every nonrecord value below the top of the first descent.
With `m` nonrecords in a permutation of length `N + 1`, their ordered values followed
by their shifted positions form a `2m`-subset of an interval of length `N + m`.

Gil, Xu and Zhu, *Odd-Indexed Fibonacci Numbers via Pattern-Avoiding Permutations*,
§2 and Proposition 4 (pp. 3, 6–7), describe the two increasing subsequences and prove the
count by a recurrence. Here the proof counts by the number of nonrecords instead.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

/-- The vincular pattern `2143`: a classical `2143`
occurrence at positions `i₁ < i₂ < i₃ < i₄` with
`i₂ = i₁ + 1`, i.e. `σ(i₁ + 1) < σ(i₁) < σ(i₄) < σ(i₃)`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Section 1 (vincular
pattern `2143`). -/
def HasVincular2143 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ i i' j k : Fin n, i'.val = i.val + 1 ∧ i' < j ∧ j < k ∧
    σ i' < σ i ∧ σ i < σ k ∧ σ k < σ j

namespace VincularFibonacci

private abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
private abbrev Avoids {n} (p : Perm n) := ¬ HasPattern p pat321 ∧ ¬ HasVincular2143 p

-- A low entry is not a left-to-right maximum. Record entries always increase;
-- avoiding 321 says that the low entries increase as well.
private def low {n} (p : Perm n) := Finset.univ.filter fun i => ∃ j < i, p i < p j

private lemma mem_low {n} {p : Perm n} {i : Fin n} : i ∈ low p ↔ ∃ j < i, p i < p j := by
  simp [low]

private lemma record_gt {n} {p : Perm n} {i j : Fin n} (hj : j ∉ low p) (hij : i < j) :
    p i < p j := lt_of_le_of_ne (le_of_not_gt fun h => hj (mem_low.mpr ⟨i, hij, h⟩))
      (p.injective.ne hij.ne)

private lemma low_mono {n} {p : Perm n} (h : ¬ HasPattern p pat321) :
    StrictMonoOn p (low p : Set (Fin n)) := by
  intro i hi j _ hij
  by_contra! hji
  have hjlt := lt_of_le_of_ne hji (p.injective.ne hij.ne.symm)
  obtain ⟨a, ha, hai⟩ := mem_low.mp hi
  exact h ((hasPattern_pat321_iff p).mpr ⟨a, i, j, ha, hij, hjlt, hai⟩)

private def Anchor {n} (p : Perm n) (I : Finset (Fin n)) :=
  I = ∅ ∨ ∃ z, z ∉ I ∧ ∀ i ∈ I, z < i ∧ p i < p z

private lemma anchor_of_avoids {n} {p : Perm n} (h : Avoids p) : Anchor p (low p) := by
  classical
  rcases (low p).eq_empty_or_nonempty with e | hne
  · exact Or.inl e
  let u := (low p).min' hne
  have hu : u ∈ low p := (low p).min'_mem hne
  obtain ⟨j, hj, hju⟩ := mem_low.mp hu
  let z : Fin n := ⟨u.val - 1, by have := u.isLt; omega⟩
  have zu : z.val + 1 = u.val := by have : j.val < u.val := hj; dsimp [z]; omega
  have zlt : z < u := by change z.val < u.val; omega
  have hz : z ∉ low p := fun hz => (not_lt_of_ge ((low p).min'_le z hz)) zlt
  have down : p u < p z := by
    by_cases e : j = z
    · simpa [e] using hju
    · have jl : j < z := by apply Fin.lt_def.mpr; have := Fin.val_ne_of_ne e; omega
      exact hju.trans (record_gt hz jl)
  refine Or.inr ⟨z, hz, fun i hi => ⟨zlt.trans_le ((low p).min'_le i hi), ?_⟩⟩
  by_contra! hzi
  have ne : z ≠ i := fun e => hz (e ▸ hi)
  have ltzi := lt_of_le_of_ne hzi (p.injective.ne ne)
  obtain ⟨d, hd, hdi⟩ := mem_low.mp hi
  have hzd : z < d := by
    rcases lt_trichotomy z d with hh | rfl | hh
    · exact hh
    · exact (lt_asymm ltzi hdi).elim
    · exact (lt_asymm ((record_gt hz hh).trans ltzi) hdi).elim
  have hud : u < d := by
    have hne' : u ≠ d := fun e => (lt_asymm ((e ▸ down).trans ltzi) hdi)
    apply Fin.lt_def.mpr; have := Fin.val_ne_of_ne hne'; omega
  exact h.2 ⟨z, u, d, i, zu.symm, hud, hd, down, ltzi, hdi⟩

private abbrev Increasing {n} (p : Perm n) (I : Finset (Fin n)) :=
  StrictMonoOn p (I : Set (Fin n)) ∧ StrictMonoOn p (Iᶜ : Finset (Fin n))

-- Two increasing subsequences and an earlier record above all lows determine the avoidance class.
private lemma avoids_of_anchor {n} {p : Perm n} {I : Finset (Fin n)} (hm : Increasing p I)
    (h : Anchor p I) : low p = I ∧ Avoids p := by
  classical
  have high {j : Fin n} (hj : j ∉ I) (i : Fin n) (hij : i < j) : p i < p j := by
    by_cases hi : i ∈ I
    · rcases h with e | ⟨z, hz, H⟩
      · simp [e] at hi
      · exact (H i hi).2.trans (hm.2 (Finset.mem_compl.mpr hz) (Finset.mem_compl.mpr hj)
          ((H i hi).1.trans hij))
    · exact hm.2 (Finset.mem_compl.mpr hi) (Finset.mem_compl.mpr hj) hij
  have eqn : low p = I := by
    ext i; constructor
    · rintro hi; by_contra hni; obtain ⟨j, hj, hji⟩ := mem_low.mp hi
      exact lt_asymm hji (high hni j hj)
    · intro hi; rcases h with e | ⟨z, _, H⟩
      · simp [e] at hi
      · exact mem_low.mpr ⟨z, H i hi⟩
  have bottom {a b : Fin n} (hab : a < b) (hba : p b < p a) : b ∈ I :=
    eqn ▸ mem_low.mpr ⟨a, hab, hba⟩
  refine ⟨eqn, ?_, ?_⟩
  · intro bad; obtain ⟨a, b, c, hab, hbc, hcb, hba⟩ := (hasPattern_pat321_iff p).mp bad
    exact lt_asymm hcb (hm.1 (bottom hab hba) (bottom hbc hcb) hbc)
  · rintro ⟨a, b, d, c, e, hbd, hdc, hba, hac, hcd⟩
    have hab : a < b := by change a.val < b.val; omega
    have hb := bottom hab hba; have hc := bottom hdc hcd
    have ha : a ∉ I := fun ha => lt_asymm hba (hm.1 ha hb hab)
    rcases h with emp | ⟨z, hz, H⟩
    · simp [emp] at hb
    · have hzb := (H b hb).1
      have hza : z ≤ a := by change z.val ≤ a.val; omega
      exact (not_lt_of_ge (hm.2.monotoneOn (Finset.mem_compl.mpr hz) (Finset.mem_compl.mpr ha) hza))
        (hac.trans (H c hc).2)

-- If u is the first low position, the first u positions are records. Their maximum
-- exceeds all lows exactly when the low values fit below position u shifted by their count.
private abbrev Separated {n} (I V : Finset (Fin n)) :=
  ∀ i ∈ I, ∀ v ∈ V, v.val + 1 < i.val + I.card

private lemma separation {n} {p : Perm n} {I : Finset (Fin n)} (hm : Increasing p I) :
    Anchor p I ↔ Separated I (I.image p) := by
  classical
  constructor
  · intro h i hi v hv
    rcases h with emp | ⟨z, hz, H⟩
    · simp [emp] at hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have sub : Finset.Iic (p x) ⊆ (Finset.Iio z).image p ∪ I.image p := by
      intro y hy; let j := p.symm y
      by_cases hj : j ∈ I
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, p.apply_symm_apply y⟩)
      · have hjz : j < z := by
          by_contra! hle
          have h' := hm.2.monotoneOn (Finset.mem_compl.mpr hz) (Finset.mem_compl.mpr hj) hle
          have ej : p j = y := p.apply_symm_apply y
          exact (not_lt_of_ge (Finset.mem_Iic.mp hy)) (((H x hx).2.trans_le h').trans_eq ej)
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨j, Finset.mem_Iio.mpr hjz, p.apply_symm_apply y⟩)
    have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    simp only [Fin.card_Iic, Fin.card_Iio, Finset.card_image_of_injective _ p.injective] at le
    have := (H i hi).1; omega
  · intro sep; rcases I.eq_empty_or_nonempty with emp | hn
    · exact Or.inl emp
    let u := I.min' hn
    let V := I.image p
    let v := V.max' (hn.image p)
    have hu : u ∈ I := I.min'_mem hn
    have hv : v ∈ V := V.max'_mem _
    have below : ∃ z < u, v < p z := by
      by_contra! nh
      have disj : Disjoint ((Finset.Iio u).image p) V := by
        apply Finset.disjoint_left.mpr; intro y hy hyv
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp hyv
        exact (Finset.mem_Iio.mp hz).not_ge (p.injective eq ▸ I.min'_le i hi)
      have sub : (Finset.Iio u).image p ∪ V ⊆ Finset.Iic v := by
        intro y hy; rcases Finset.mem_union.mp hy with hy | hy
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_Iic.mpr (nh z (Finset.mem_Iio.mp hz))
        · exact Finset.mem_Iic.mpr (V.le_max' y hy)
      have le := Finset.card_le_card sub
      rw [Finset.card_union_of_disjoint disj] at le
      simp only [V, Finset.card_image_of_injective _ p.injective, Fin.card_Iio, Fin.card_Iic] at le
      exact (sep u hu v hv).not_ge le
    obtain ⟨z, hz, hi⟩ := below
    refine Or.inr ⟨z, fun h => hz.not_ge (I.min'_le z h), fun i h => ?_⟩
    exact ⟨hz.trans_le (I.min'_le i h), (V.le_max' _ (Finset.mem_image_of_mem p h)).trans_lt hi⟩

private abbrev Pick (n m : ℕ) := {s : Finset (Fin n) // s.card = m}
private abbrev Board (n m : ℕ) :=
  {w : Pick n m × Pick n m // Separated w.1.val w.2.val}
private abbrev Avoider (n : ℕ) := {p : Perm n // Avoids p}

private def enumeratePick {n m} (a : Pick n m) := a.val.orderEmbOfFin a.property

private lemma in_pick {n m} (a : Pick n m) (i) : enumeratePick a i ∈ a.val :=
  a.val.orderEmbOfFin_mem _ i

private lemma exists_index {n m} (a : Pick n m) {x} (hx : x ∈ a.val) :
    ∃ i, enumeratePick a i = x := by
  change x ∈ Set.range (a.val.orderEmbOfFin a.property)
  rwa [a.val.range_orderEmbOfFin]

open MetaMathlibExt.MinimalDescentPermutations in
private lemma match_unique {n m} (a b : Pick n m) :
    ∃! p : Perm n, Increasing p a.val ∧ a.val.image p = b.val := by
  classical
  let h := a.property.trans b.property.symm
  let p := pieceIso a.val b.val h
  have maps : ∀ i, i ∈ a.val ↔ p i ∈ b.val := fun i =>
    ⟨pieceIso_mem h, fun hi => by_contra fun ha => pieceIso_not_mem h ha hi⟩
  refine ⟨p, ⟨⟨fun _ hx _ hy hxy => pieceIso_lt_of_mem h hx hy hxy,
      fun _ hx _ hy hxy => pieceIso_lt_of_not_mem h (Finset.mem_compl.mp hx)
        (Finset.mem_compl.mp hy) hxy⟩, ?_⟩, ?_⟩
  · ext y; obtain ⟨i, rfl⟩ := p.surjective y
    simpa only [Finset.mem_image, p.injective.eq_iff, exists_eq_right] using maps i
  · rintro q ⟨⟨hm, hc⟩, e⟩
    apply eq_pieceIso h q
    · intro i hi; rw [← e]; exact Finset.mem_image_of_mem q hi
    · intro i hi; rw [← e]; simpa [q.injective.eq_iff] using hi
    · exact fun _ hx _ hy hxy => hm hx hy hxy
    · exact fun _ hx _ hy hxy => hc (Finset.mem_compl.mpr hx) (Finset.mem_compl.mpr hy) hxy

private def lowCount {N} (p : Avoider (N + 1)) : Fin (N + 1) :=
  ⟨(low p.val).card, by
    have hz : (0 : Fin (N + 1)) ∉ low p.val := by simp [mem_low]
    simpa only [Fintype.card_fin] using Finset.card_lt_univ_of_notMem hz⟩

private noncomputable def fiberBoard (N : ℕ) (m : Fin (N + 1)) :
    {p : Avoider (N + 1) // lowCount p = m} ≃ Board (N + 1) m := by
  classical
  have inc (p : Avoider (N + 1)) : Increasing p.val (low p.val) :=
    ⟨low_mono p.property.1, fun _ _ _ hj e => record_gt (Finset.mem_compl.mp hj) e⟩
  let encode (x : {p : Avoider (N + 1) // lowCount p = m}) : Board (N + 1) m := by
    let p := x.val.val
    have hc : (low p).card = m.val := congrArg Fin.val x.property
    have hv := (Finset.card_image_of_injective (low p) p.injective).trans hc
    exact ⟨(⟨low p, hc⟩, ⟨(low p).image p, hv⟩),
      (separation (inc x.val)).mp (anchor_of_avoids x.val.property)⟩
  refine Equiv.ofBijective encode ⟨?_, ?_⟩
  · intro x y e
    have a := congrArg (fun w : Board (N + 1) m => w.val.1.val) e
    have b := congrArg (fun w : Board (N + 1) m => w.val.2.val) e
    change low x.val.val = low y.val.val at a
    change (low x.val.val).image _ = (low y.val.val).image _ at b
    obtain ⟨_, _, uniq⟩ := match_unique (encode x).val.1 (encode x).val.2
    apply Subtype.ext; apply Subtype.ext
    refine (uniq x.val.val ⟨inc x.val, rfl⟩).trans (uniq y.val.val ?_).symm
    change Increasing y.val.val (low x.val.val) ∧ (low x.val.val).image _ = _
    rw [a]; exact ⟨inc y.val, b.symm⟩
  · rintro ⟨⟨a, b⟩, sep⟩
    obtain ⟨p, ⟨hm, eqn⟩, _⟩ := match_unique a b
    have ⟨lo, av⟩ := avoids_of_anchor hm ((separation hm).mpr (by rwa [eqn]))
    refine ⟨⟨⟨p, av⟩, Fin.ext (by change (low p).card = _; rw [lo]; exact a.property)⟩, ?_⟩
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
    · exact lo
    · change (low p).image p = b.val; rwa [lo]

private abbrev Emb (n m : ℕ) := Fin m ↪o Fin n

private noncomputable def enumEquiv (n m : ℕ) : Pick n m ≃ Emb n m :=
  Set.powersetCard.ofFinEmbEquiv.symm

private abbrev TwoHalves (N m : ℕ) := {w : Emb (N + 1) m × Emb (N + 1) m //
  ∀ i j, (w.2 j).val + 1 < (w.1 i).val + m}

private noncomputable def halves (N m) : Board (N + 1) m ≃ TwoHalves N m := by
  apply Equiv.subtypeEquiv ((enumEquiv (N + 1) m).prodCongr (enumEquiv (N + 1) m))
  intro w; change Separated w.1.val w.2.val ↔
    ∀ i j, (enumeratePick w.2 j).val + 1 < (enumeratePick w.1 i).val + m
  constructor
  · intro h i j; simpa only [w.1.property] using h _ (in_pick w.1 i) _ (in_pick w.2 j)
  · intro h x hx v hv
    obtain ⟨i, rfl⟩ := exists_index w.1 hx; obtain ⟨j, rfl⟩ := exists_index w.2 hv
    simpa only [w.1.property] using h i j

-- There are at least as many places before and after the image of an index as before
-- and after that index itself. These inequalities make the split and shift reversible.
private lemma room {n m} (g : Emb n m) (i : Fin m) :
    i.val ≤ (g i).val ∧ (g i).val + m ≤ n + i.val := by
  have lo := Finset.card_le_card_of_injOn (s := Finset.Iio i) (t := Finset.Iio (g i)) g
    (fun _ h => Finset.mem_Iio.mpr (g.strictMono (Finset.mem_Iio.mp h))) g.injective.injOn
  have hi := Finset.card_le_card_of_injOn (s := Finset.Ioi i) (t := Finset.Ioi (g i)) g
    (fun _ h => Finset.mem_Ioi.mpr (g.strictMono (Finset.mem_Ioi.mp h))) g.injective.injOn
  simp only [Fin.card_Iio] at lo; simp only [Fin.card_Ioi] at hi
  have := i.isLt; have := (g i).isLt; omega

private def valueSlot {N m} (w : TwoHalves N m) (j : Fin m) : Fin (N + m) :=
  ⟨(w.val.2 j).val, by have := (w.val.2 j).isLt; have := j.isLt; omega⟩

private def positionSlot {N m} (w : TwoHalves N m) (i : Fin m) : Fin (N + m) :=
  ⟨(w.val.1 i).val + m - 1, by have := (w.val.1 i).isLt; have := i.isLt; omega⟩

private def pack {N m} (w : TwoHalves N m) : Emb (N + m) (m + m) := by
  apply OrderEmbedding.ofStrictMono (Fin.addCases (valueSlot w) (positionSlot w))
  intro i j h; cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [Fin.addCases_left, Fin.addCases_right]
  · exact w.val.2.strictMono h
  · rename_i a b; have := w.property b a
    change (w.val.2 a).val < (w.val.1 b).val + m - 1; omega
  · exact False.elim (by simp [Fin.lt_def] at h; omega)
  · rename_i a b; have h' := w.val.1.strictMono ((Fin.natAdd_lt_natAdd_iff m).mp h)
    change (w.val.1 a).val + m - 1 < (w.val.1 b).val + m - 1; have := a.isLt; omega

private def unpack {N m} (g : Emb (N + m) (m + m)) : TwoHalves N m := by
  let v (i : Fin m) : Fin (N + 1) := ⟨(g (i.castAdd m)).val, by
    have h := (room g (i.castAdd m)).2; simp only [Fin.val_castAdd] at h; omega⟩
  let x (i : Fin m) : Fin (N + 1) := ⟨(g (i.natAdd m)).val + 1 - m, by
    have := (g (i.natAdd m)).isLt; omega⟩
  have vx : StrictMono v := fun _ _ h => g.strictMono ((Fin.strictMono_castAdd m) h)
  have xx : StrictMono x := by
    intro a b h; have hg := g.strictMono ((Fin.natAdd_lt_natAdd_iff m).mpr h)
    have lo := (room g (a.natAdd m)).1; simp only [Fin.val_natAdd] at lo
    change (g (a.natAdd m)).val + 1 - m < (g (b.natAdd m)).val + 1 - m; omega
  refine ⟨(OrderEmbedding.ofStrictMono x xx, OrderEmbedding.ofStrictMono v vx), fun i j => ?_⟩
  change (g (j.castAdd m)).val + 1 < (g (i.natAdd m)).val + 1 - m + m
  have lo := (room g (i.natAdd m)).1; simp only [Fin.val_natAdd] at lo
  have h := g.strictMono (show j.castAdd m < i.natAdd m by simp [Fin.lt_def]; omega)
  omega

private lemma pack_left {N m} (w : TwoHalves N m) (i : Fin m) :
    (pack w (i.castAdd m)).val = (w.val.2 i).val := by
  change (Fin.addCases (motive := fun _ => Fin (N + m)) (valueSlot w) (positionSlot w)
    (i.castAdd m)).val = _
  rw [Fin.addCases_left]; rfl

private lemma pack_right {N m} (w : TwoHalves N m) (i : Fin m) :
    (pack w (i.natAdd m)).val = (w.val.1 i).val + m - 1 := by
  change (Fin.addCases (motive := fun _ => Fin (N + m)) (valueSlot w) (positionSlot w)
    (i.natAdd m)).val = _
  rw [Fin.addCases_right]; rfl

-- The first m entries encode low values; undo the shift on the last m to recover positions.
private noncomputable def packing (N m) : TwoHalves N m ≃ Emb (N + m) (m + m) where
  toFun := pack
  invFun := unpack
  left_inv w := by
    apply Subtype.ext; apply Prod.ext <;> apply RelEmbedding.ext <;> intro i <;> apply Fin.ext
    · change (pack w (i.natAdd m)).val + 1 - m = _
      rw [pack_right]; have := i.isLt; omega
    · exact pack_left w i
  right_inv g := by
    apply RelEmbedding.ext; intro i; cases i using Fin.addCases <;> apply Fin.ext
    · rw [pack_left]; rfl
    · rename_i j; rw [pack_right]
      change (g (j.natAdd m)).val + 1 - m + m - 1 = _
      have lo := (room g (j.natAdd m)).1; simp only [Fin.val_natAdd] at lo; omega

private lemma card_pick (n m : ℕ) : Nat.card (Pick n m) = n.choose m := by
  simp [Pick, Nat.card_eq_fintype_card, Fintype.card_finset_len]

private lemma card_fiber (N : ℕ) (m : Fin (N + 1)) :
    Nat.card {p : Avoider (N + 1) // lowCount p = m} = (N + m.val).choose (m.val + m.val) := by
  rw [Nat.card_congr <| (fiberBoard N m).trans ((halves N m).trans ((packing N m).trans
    (enumEquiv _ _).symm)), card_pick]

private lemma count_all (N : ℕ) : Nat.card (Avoider (N + 1)) = Nat.fib (2 * N + 1) := by
  classical
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (@lowCount N)), Nat.card_sigma]
  simp_rw [card_fiber]
  rw [Fin.sum_univ_eq_sum_range (fun m => (N + m).choose (m + m)), Nat.fib_succ_eq_sum_choose,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ Nat.choose,
    show (2 * N).succ = N + (N + 1) by omega,
    Finset.sum_range_add (fun k => k.choose (2 * N - k)) N (N + 1)]
  have zero : (∑ k ∈ Finset.range N, k.choose (2 * N - k)) = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    exact Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hk; omega)
  rw [zero, zero_add]
  apply Finset.sum_congr rfl; intro m hm
  have le : m ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [show 2 * N - (N + m) = N + m - (m + m) by omega, Nat.choose_symm (by omega)]

end VincularFibonacci

open VincularFibonacci in
/-- **Proposition 4**: `|Sₙ(321, 2143)| = F_{2n-1}` for the
vincular pattern `2143`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Proposition 4. -/
public theorem card_avoid_321_vincular2143 (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {σ : Equiv.Perm (Fin n) //
      ¬ HasPattern σ pat321 ∧ ¬ HasVincular2143 σ} =
      Nat.fib (2 * n - 1) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa only [show 2 * (N + 1) - 1 = 2 * N + 1 by omega] using count_all N

end MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted
