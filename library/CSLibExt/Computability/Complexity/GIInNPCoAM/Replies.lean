/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.GIInNPCoAM.SparseGraphs
public import CSLibExt.Computability.Complexity.GIInNPCoAM.PublicCoins
public import CSLibExt.Computability.Complexity.GIInNPCoAM.AffineVerifier
import Mathlib.Data.List.FinRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.Data.List.OfFn

/-!
# Certificates for individual public-coin strings

A valid reply lists both active vertex sets and a trial index below eight. If the counts differ,
the list of tables must be empty. If they agree, four tables must give a hash hit in the selected
trial. Each table numbers the active labels of one input graph and lists their images under an
automorphism in the same order.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.GIInNPCoAM.Internal

open MulAction MathlibExt.Complexity.AffineHash MetaMathlibExt.BitstringEncoding
open scoped Pointwise

/-- Endpoint occurrences of the in-range edges, retaining repetitions. -/
def ends (n : ℕ) (es : Edges) :=
  ((es.filter fun p => decide (p.1 < n ∧ p.2 < n)).flatMap fun e => [e.1, e.2])

/-- A list enumerates each active label exactly once. -/
def Names (n : ℕ) (es : Edges) (l : List ℕ) :=
  l.Nodup ∧ (∀ v ∈ l, v ∈ ends n es) ∧ ∀ v ∈ ends n es, v ∈ l

private theorem mem_ends {n u : ℕ} {es : Edges} :
    u ∈ ends n es ↔ ∃ a : ↥(active n es), a.val.val = u := by
  simp only [ends, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, or_false, Prod.exists]
  constructor
  · rintro ⟨v, w, ⟨he, hv, hw⟩, rfl | rfl⟩
    · exact ⟨⟨⟨_, hv⟩, mem_active.mpr (Or.inl ⟨⟨_, hw⟩, he⟩)⟩, rfl⟩
    · exact ⟨⟨⟨_, hw⟩, mem_active.mpr (Or.inr ⟨⟨_, hv⟩, he⟩)⟩, rfl⟩
  · rintro ⟨⟨v, hv⟩, rfl⟩
    obtain ⟨w, h⟩ | ⟨w, h⟩ := mem_active.mp hv
    · exact ⟨_, _, ⟨h, v.isLt, w.isLt⟩, Or.inl rfl⟩
    · exact ⟨_, _, ⟨h, w.isLt, v.isLt⟩, Or.inr rfl⟩

/-- Original vertex labels in the specified order of the active vertices. -/
def labels {n m : ℕ} {es : Edges} (e : Fin m ≃ ↥(active n es)) :=
  List.ofFn (fun i => (e i).val.val)

private theorem names_labels {n m : ℕ} {es : Edges} (e : Fin m ≃ ↥(active n es)) :
    Names n es (labels e) := by
  refine ⟨List.nodup_ofFn.mpr (Fin.val_injective.comp (Subtype.val_injective.comp e.injective)),
      ?_,
      ?_⟩
  · intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact mem_ends.mpr ⟨e i, rfl⟩
  · intro v hv
    obtain ⟨a, rfl⟩ := mem_ends.mp hv
    exact List.mem_ofFn.mpr ⟨e.symm a, by simp⟩

/-- A valid list of names induces a numbering of the active vertices by its positions. -/
theorem names_present {n : ℕ} {es : Edges} {l : List ℕ} (h : Names n es l) :
    ∃ e : Fin l.length ≃ ↥(active n es), labels e = l := by
  have pick (i : Fin l.length) : ∃ a : ↥(active n es), a.val.val = l.get i :=
    mem_ends.mp (h.2.1 _ (List.get_mem l i))
  let f := fun i => (pick i).choose
  have val (i) : (f i).val.val = l.get i := (pick i).choose_spec
  have inj : Function.Injective f := fun i j he => List.nodup_iff_injective_get.mp h.1
    ((val i).symm.trans ((congrArg (fun a : ↥(active n es) => a.val.val) he).trans (val j)))
  have sur : Function.Surjective f := by
    intro a
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (h.2.2 _ (mem_ends.mpr ⟨a, rfl⟩))
    exact ⟨i, Subtype.ext (Fin.ext ((val i).trans hi))⟩
  refine ⟨Equiv.ofBijective f ⟨inj, sur⟩, ?_⟩
  change (List.ofFn fun i => (f i).val.val) = _
  simp only [val, List.ofFn_get]

/-- The length of a valid list of labels is independent of the chosen enumeration. -/
theorem names_length {n : ℕ} {es : Edges} {l : List ℕ} (h : Names n es l) :
    l.length = (active n es).card := by
  obtain ⟨e, -⟩ := names_present h
  simpa using Fintype.card_congr e


open MathlibExt.Complexity.AffineHash MulAction
open scoped Pointwise

private theorem names_ofFn_iff {n m : ℕ} {es : Edges} {f : Fin m → ℕ} :
    Names n es (List.ofFn f) ↔ ∃ e : Fin m ≃ ↥(active n es), ∀ i, (e i).val.val = f i := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := names_present h
    let k := finCongr (List.length_ofFn (f := f)).symm
    refine ⟨k.trans e, fun i => ?_⟩
    have eq := congrArg (fun l : List ℕ => l.getD i.val 0) he
    simpa [labels, List.getD_eq_getElem, i.isLt, k] using eq
  · rintro ⟨e, he⟩
    simpa only [labels, he] using names_labels e

/-- The input adjacency relation transported along a numbering of active vertices. -/
def labelledGraph {n m : ℕ} {es : Edges} (e : Fin m ≃ ↥(active n es)) : Digraph m :=
  {p | ((e p.1).val.val, (e p.2).val.val) ∈ es}

private theorem in_orbit_iff_labels {n m : ℕ} {es : Edges} (hm : (active n es).card = m) {H :
    Digraph m} :
    H ∈ orbit (Equiv.Perm (Fin m)) (compGraph es hm) ↔
      ∃ e : Fin m ≃ ↥(active n es), H = labelledGraph e := by
  let c := ((active n es).orderIsoOfFin hm).toEquiv
  rw [digraph_orbit_iff]
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨σ.symm.trans c, Set.ext fun ⟨a, b⟩ => ?_⟩
    have he := (h (σ.symm a) (σ.symm b)).symm
    rw [σ.apply_symm_apply, σ.apply_symm_apply] at he
    exact he
  · rintro ⟨e, rfl⟩
    refine ⟨c.trans e.symm, fun a b => ?_⟩
    change ((c a).val.val, (c b).val.val) ∈ es ↔
      ((e (e.symm (c a))).val.val, (e (e.symm (c b))).val.val) ∈ es
    simp only [Equiv.apply_symm_apply]

private theorem perm_fixes_iff {m : ℕ} {H : Digraph m} {π : Equiv.Perm (Fin m)} :
    π ∈ stabilizer (Equiv.Perm (Fin m)) H ↔ ∀ a b, (a, b) ∈ H ↔ (π a, π b) ∈ H := by
  rw [mem_stabilizer_iff]
  constructor
  · intro h a b
    have h' := (Set.smul_mem_smul_set_iff (a := π) (x := (a, b)) (s := H)).symm
    rwa [h] at h'
  · intro h
    ext ⟨a, b⟩
    obtain ⟨a, rfl⟩ := π.surjective a
    obtain ⟨b, rfl⟩ := π.surjective b
    exact (Set.smul_mem_smul_set_iff (a := π) (x := (a, b)) (s := H)).trans (h a b)

/-- Both columns enumerate active vertices and correspond rowwise by an automorphism. -/
def blockOK (n : ℕ) (es t : Edges) :=
  Names n es (t.map Prod.fst) ∧ Names n es (t.map Prod.snd) ∧
    ∀ p ∈ t, ∀ q ∈ t, ((p.1, q.1) ∈ es ↔ (p.2, q.2) ∈ es)

/-- The list of original vertex labels paired with their images under a permutation. -/
def tableOf {n m : ℕ} {es : Edges} (e : Fin m ≃ ↥(active n es)) (π : Equiv.Perm (Fin m)) : Edges :=
  List.ofFn fun i => ((e i).val.val, (e (π i)).val.val)

private theorem blockOK_iff {n m : ℕ} {es t : Edges} (hm : (active n es).card = m) :
    blockOK n es t ↔ ∃ (e : Fin m ≃ ↥(active n es)) (π : Equiv.Perm (Fin m)),
      t = tableOf e π ∧ π ∈ stabilizer (Equiv.Perm (Fin m)) (labelledGraph e) := by
  constructor
  · rintro ⟨hs, ht, adj⟩
    have len : t.length = m := by simpa using (names_length hs).trans hm
    let f (i : Fin m) := t.get (Fin.cast len.symm i)
    have hf : List.ofFn f = t := (List.ofFn_congr len.symm f).trans (by simp [f])
    rw [← hf, List.map_ofFn] at hs ht
    obtain ⟨e, he⟩ := names_ofFn_iff.mp hs
    obtain ⟨e', he'⟩ := names_ofFn_iff.mp ht
    let π := e'.trans e.symm
    have heq (i : Fin m) : e (π i) = e' i := e.apply_symm_apply _
    refine ⟨e, π, ?_, perm_fixes_iff.mpr fun a b => ?_⟩
    · rw [← hf]
      unfold tableOf
      apply congrArg List.ofFn
      funext i
      exact Prod.ext (he i).symm (by rw [heq, he']; rfl)
    · have mem (i : Fin m) : f i ∈ t := List.get_mem _ _
      change ((e a).val.val, (e b).val.val) ∈ es ↔ ((e (π a)).val.val, (e (π b)).val.val) ∈ es
      rw [heq, heq, he, he, he', he']
      exact adj (f a) (mem a) (f b) (mem b)
  · rintro ⟨e, π, rfl, stab⟩
    constructor
    · simpa [labels, tableOf, List.map_ofFn, Function.comp_def] using names_labels e
    constructor
    · simpa [labels, tableOf, List.map_ofFn, Function.comp_def] using names_labels (π.trans e)
    · intro p hp q hq
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
      obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hq
      exact perm_fixes_iff.mp stab a b


open MulAction MathlibExt.Complexity.AffineHash
open scoped Pointwise

/-- A choice of input graph and a two-column label table. -/
abbrev Component := Bool × Edges

/-- Select the input edge list named by the certificate bit. -/
def side (es fs : Edges) (b : Bool) := if b then fs else es

/-- Concatenate the adjacency and permutation bitmaps determined by a table. -/
def blockWord (es t : Edges) : List Bool :=
  t.flatMap (fun a => t.map fun b => decide ((a.1, b.1) ∈ es)) ++
    t.flatMap (fun a => t.map fun b => decide (a.2 = b.1))

/-- Concatenate the adjacency and permutation matrices of one labeled object. -/
noncomputable def expanded {m : ℕ} (p : Object m) : List Bool :=
  (List.ofFn fun a : Fin m => List.ofFn fun b : Fin m => bitEquiv (objectBit p 0 a b)).flatten ++
    (List.ofFn fun a : Fin m => List.ofFn fun b : Fin m => bitEquiv (objectBit p 1 a b)).flatten

private theorem flatMap_ofFn {α β : Type*} {m : ℕ} (f : Fin m → α) (g : α → List β) :
    (List.ofFn f).flatMap g = (List.ofFn fun i => g (f i)).flatten := by
  simp [List.flatMap_def, List.map_ofFn, Function.comp_def]

private theorem blockWord_tableOf {n m : ℕ} {es : Edges} (e : Fin m ≃ ↥(active n es)) (π :
    Equiv.Perm (Fin m)) :
    blockWord es (tableOf e π) = expanded (labelledGraph e, π) := by
  classical
  simp only [blockWord, tableOf, flatMap_ofFn, List.map_ofFn, expanded, Function.comp_def]
  congr 1 <;> apply congrArg List.flatten <;> apply congrArg List.ofFn <;> funext a <;>
    apply congrArg List.ofFn <;> funext b
  · by_cases h : ((e a).val.val, (e b).val.val) ∈ es <;>
      simp [objectBit, labelledGraph, h, bitEquiv, finTwoEquiv] <;> rfl
  · by_cases h : π a = b
    · simp [objectBit, h, bitEquiv, finTwoEquiv]; rfl
    · have h' : (e (π a)).val.val ≠ (e b).val.val := fun he =>
        h (e.injective (Subtype.ext (Fin.ext he)))
      simp [objectBit, h, h', bitEquiv, finTwoEquiv]; rfl

private theorem ofFn_product {α : Type*} {m n : ℕ} (f : Fin (m * n) → α) :
    List.ofFn f = (List.ofFn fun i : Fin m => List.ofFn fun j :
        Fin n => f (finProdFinEquiv (i, j))).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext a
  apply congrArg List.ofFn
  funext b
  apply congrArg f
  apply Fin.ext
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private theorem shift_coords {m : ℕ} (z : Fin 4 → Object m) (i : Fin 4) (t : Fin 2) (a b : Fin m) :
    bitEquiv (wire z (finProdFinEquiv (i, finProdFinEquiv (t, finProdFinEquiv (a, b)))).succ) =
      bitEquiv (objectBit (z i) t a b) := congrArg bitEquiv (wire_at z i t a b)

private theorem wire_layout {m : ℕ} (z : Fin 4 → Object m) :
    bools (wire z) = false :: (List.ofFn (fun i => expanded (z i))).flatten := by
  unfold bools
  rw [List.ofFn_succ, ofFn_product]
  congr 1
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  rw [ofFn_product, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [ofFn_product, ofFn_product]
  simp only [expanded, shift_coords, Fin.succ_zero_eq_one]

/-- The reply has exactly four valid constituent tables. -/
def goodComponents (n : ℕ) (es fs : Edges) (cs : List Component) :=
  cs.length = 4 ∧ ∀ c ∈ cs, blockOK n (side es fs c.1) c.2

/-- Hash payload reconstructed from the four tables. -/
def tupleWord (es fs : Edges) (cs : List Component) :=
  false :: cs.flatMap (fun c => blockWord (side es fs c.1) c.2)


open MulAction MathlibExt.Complexity.AffineHash
open scoped Pointwise

/-- The union of the two rigidified orbits on the common compressed vertex set. -/
def pools {n m : ℕ} (es fs : Edges) (a : (active n es).card = m) (b : (active n fs).card = m) :=
  rigidOrbit (Equiv.Perm (Fin m)) (compGraph es a) ∪ rigidOrbit (Equiv.Perm (Fin m)) (compGraph fs
      b)

private theorem one_sound {n m : ℕ} {es t : Edges} (a : (active n es).card = m) (h :
    blockOK n es t) :
    ∃ p ∈ rigidOrbit (Equiv.Perm (Fin m)) (compGraph es a), blockWord es t = expanded p := by
  obtain ⟨e, π, rfl, fix⟩ := (blockOK_iff a).mp h
  exact ⟨(labelledGraph e, π), ⟨(in_orbit_iff_labels a).mpr ⟨e, rfl⟩, fix⟩,
      blockWord_tableOf e π⟩

private theorem one_complete {n m : ℕ} {es : Edges} (a : (active n es).card = m) {p : Object m}
    (h : p ∈ rigidOrbit (Equiv.Perm (Fin m)) (compGraph es a)) :
    ∃ t, blockOK n es t ∧ blockWord es t = expanded p := by
  obtain ⟨H, π⟩ := p
  obtain ⟨e, rfl⟩ := (in_orbit_iff_labels a (H := H)).mp h.1
  exact ⟨tableOf e π, (blockOK_iff a).mpr ⟨e, π, rfl, h.2⟩, blockWord_tableOf e π⟩

private theorem tuple_sound {n m : ℕ} {es fs : Edges} (a : (active n es).card = m) (b :
    (active n fs).card = m)
    {cs : List Component} (hc : goodComponents n es fs cs) :
    ∃ u ∈ wireSet (pools es fs a b), tupleWord es fs cs = bools u := by
  classical
  obtain ⟨len, ok⟩ := hc
  let v (i : Fin 4) := cs.get (Fin.cast len.symm i)
  have hv : List.ofFn v = cs := (List.ofFn_congr len.symm v).trans (by simp [v])
  have each (i : Fin 4) : ∃ p ∈ pools es fs a b,
      blockWord (side es fs (v i).1) (v i).2 = expanded p := by
    have good := ok (v i) (List.get_mem ..)
    cases h : (v i).1
    · simp only [h, side, Bool.false_eq_true, ↓reduceIte] at good ⊢
      obtain ⟨p, h₁, h₂⟩ := one_sound a good
      exact ⟨p, Or.inl h₁, h₂⟩
    · simp only [h, side, ↓reduceIte] at good ⊢
      obtain ⟨p, h₁, h₂⟩ := one_sound b good
      exact ⟨p, Or.inr h₁, h₂⟩
  choose z hz he using each
  refine ⟨wire z, Finset.mem_image.mpr ⟨z, Fintype.mem_piFinset.mpr (fun i => Set.mem_toFinset.mpr
      (hz i)), rfl⟩, ?_⟩
  rw [tupleWord, ← hv, List.flatMap_def, List.map_ofFn, wire_layout]
  simp only [Function.comp_def, he]

private theorem tuple_complete {n m : ℕ} {es fs : Edges} (a : (active n es).card = m) (b :
    (active n fs).card = m)
    {u : Bits (Domain m)} (hu : u ∈ wireSet (pools es fs a b)) :
    ∃ cs, goodComponents n es fs cs ∧ tupleWord es fs cs = bools u := by
  classical
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
  have each (i : Fin 4) : ∃ c : Component, blockOK n (side es fs c.1) c.2 ∧
      blockWord (side es fs c.1) c.2 = expanded (z i) := by
    obtain h₁ | h₂ := Set.mem_toFinset.mp (Fintype.mem_piFinset.mp hz i)
    · obtain ⟨t, ht, he⟩ := one_complete a h₁
      exact ⟨(false, t), ht, he⟩
    · obtain ⟨t, ht, he⟩ := one_complete b h₂
      exact ⟨(true, t), ht, he⟩
  choose v hv he using each
  refine ⟨List.ofFn v, ⟨List.length_ofFn, fun c h => ?_⟩, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact hv i
  · simp only [tupleWord, List.flatMap_def, List.map_ofFn, Function.comp_def, he, wire_layout]


open MathlibExt.Complexity.AffineHash

/-- Starting bit of a trial in the public tape. -/
def rowOffset (d w j : ℕ) := (w * d + w + w) * j

/-- Read a selected trial into the rows consumed by the hash verifier. -/
def readRows (r : List Bool) (j d w : ℕ) : List Row :=
  let o := rowOffset d w j
  (List.range w).map fun i =>
    ((List.range d).map (fun k => r.getD ((k + d * i) + o) false),
      r.getD ((w * d + i) + o) false, r.getD ((w * d + w + i) + o) false)

/-- Index a bit of a selected trial within the padded public tape. -/
def slot {d w L : ℕ} (h : coinCount d w ≤ L) (j : Fin 8) (s : Fin (w * d + w + w)) : Fin L :=
  Fin.castLE h (finProdFinEquiv (j, s))

private theorem getRaw {L : ℕ} (r : Fin L → Bool) (i : Fin L) :
    (List.ofFn r).getD i.val false = r i := by simp [i.isLt]

private theorem range_ofFn (m : ℕ) : List.range m = List.ofFn (fun i : Fin m => i.val) := by
  apply List.ext_getElem <;> simp

private theorem readRows_correct {d w L : ℕ} (h : coinCount d w ≤ L) (j : Fin 8) (r :
    Fin L → Bool) :
    readRows (List.ofFn r) j.val d w =
        hashRows ((paddedCoins h r).1 j).1 ((paddedCoins h r).1 j).2 := by
  let seed := ((paddedCoins h r).1 j).1
  let y := ((paddedCoins h r).1 j).2
  have coeff (i : Fin w) (k : Fin d) :
      (List.ofFn r).getD ((k.val + d * i.val) + rowOffset d w j) false =
      bitEquiv (seed.1 i k) := by
    let p := slot h j (((finProdFinEquiv (i, k)).castAdd w).castAdd w)
    change (List.ofFn r).getD p.val false = bitEquiv (bitEquiv.symm (r p))
    rw [getRaw, Equiv.apply_symm_apply]
  have shift (i : Fin w) : (List.ofFn r).getD ((w * d + i.val) + rowOffset d w j) false =
      bitEquiv (seed.2 i) := by
    let p := slot h j ((Fin.natAdd (w * d) i).castAdd w)
    change (List.ofFn r).getD p.val false = bitEquiv (bitEquiv.symm (r p))
    rw [getRaw, Equiv.apply_symm_apply]
  have target (i : Fin w) : (List.ofFn r).getD ((w * d + w + i.val) + rowOffset d w j) false =
      bitEquiv (y i) := by
    let p := slot h j (Fin.natAdd (w * d + w) i)
    change (List.ofFn r).getD p.val false = bitEquiv (bitEquiv.symm (r p))
    rw [getRaw, Equiv.apply_symm_apply]
  simp only [readRows, range_ofFn, List.map_ofFn, Function.comp_def, coeff, shift, target]
  rfl


open MulAction MathlibExt.Complexity.AffineHash MetaMathlibExt.BitstringEncoding
open scoped Pointwise

/-- Two active-label lists, a trial index, and four tables for equal counts or none otherwise. -/
abbrev Reply := List ℕ × List ℕ × ℕ × List Component

/-- Validity of a typed Merlin reply for an instance and public tape. -/
def replyOK (i : Instance) (r : List Bool) (c : Reply) : Prop :=
  Names i.1 i.2.1 c.1 ∧ Names i.1 i.2.2 c.2.1 ∧ c.2.2.1 < 8 ∧
  (if c.1.length = c.2.1.length then
    goodComponents i.1 i.2.1 i.2.2 c.2.2.2 ∧
    checkAffine (readRows r c.2.2.1 (Domain c.1.length) (outputWidth c.1.length.factorial))
      (tupleWord i.2.1 i.2.2 c.2.2.2) = true
  else c.2.2.2 = [])

private theorem member_iff_hit {n m L : ℕ} {es fs : Edges} {a : (active n es).card = m} {b :
    (active n fs).card = m}
    {h : coinCount (Domain m) (outputWidth m.factorial) ≤ L} {r : Fin L → Bool} :
    r ∈ paddedSet (compGraph es a) (compGraph fs b) h ↔
      ∃ (j : Fin 8) (u : Bits (Domain m)), u ∈ wireSet (pools es fs a b) ∧
        eval (((paddedCoins h r).1 j).1) u = ((paddedCoins h r).1 j).2 := by
  change (paddedCoins h r).1 ∈ eightTrials _ ↔ _
  rw [mem_eightTrials]
  simp only [success, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, pools]

private theorem balanced_reply {n m L : ℕ} {es fs : Edges} (a : (active n es).card = m) (b :
    (active n fs).card = m)
    (h : coinCount (Domain m) (outputWidth m.factorial) ≤ L) {r : Fin L → Bool} :
    r ∈ paddedSet (compGraph es a) (compGraph fs b) h ↔
      ∃ j : Fin 8, ∃ cs, goodComponents n es fs cs ∧
        checkAffine (readRows (List.ofFn r) j.val (Domain m) (outputWidth m.factorial)) (tupleWord
            es fs cs) = true := by
  rw [member_iff_hit (a := a) (b := b) (h := h)]
  constructor
  · rintro ⟨j, u, hu, hit⟩
    obtain ⟨cs, ok, he⟩ := tuple_complete a b hu
    exact ⟨j, cs, ok, by rw [he, readRows_correct h, checkAffine_correct]; exact hit⟩
  · rintro ⟨j, cs, ok, hit⟩
    obtain ⟨u, hu, he⟩ := tuple_sound a b ok
    rw [he, readRows_correct h, checkAffine_correct] at hit
    exact ⟨j, u, hu, hit⟩

/-- For a decodable input, a public tape is favorable exactly when some typed reply is valid. -/
theorem event_iff_reply {x : List Bool} {n : ℕ} {es fs : Edges}
    (hx : bitDecode x = some (n, es, fs)) {r : Fin (coinPoly.eval x.length) → Bool} :
    r ∈ coinEvent x ↔ ∃ c, replyOK (n, es, fs) (List.ofFn r) c := by
  classical
  let m := (active n es).card
  let vs := labels ((active n es).orderIsoOfFin rfl).toEquiv
  let ws := labels ((active n fs).orderIsoOfFin rfl).toEquiv
  have hs : Names n es vs := names_labels _
  have ht : Names n fs ws := names_labels _
  have h : coinCount (Domain m) (outputWidth m.factorial) ≤ coinPoly.eval x.length :=
    coinPoly_le ((active_card_le n es).trans (Nat.mul_le_mul_left _
      (Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx)))
  by_cases b : (active n fs).card = (active n es).card
  · have hd : coinCount (Domain (active n es).card) (outputWidth (active n es).card.factorial) ≤
      coinPoly.eval x.length := h
    have hb := balanced_reply (es := es) (fs := fs) rfl b h (r := r)
    simp only [coinEvent, hx, dite_eq_left b, dite_eq_left hd]
    rw [hb]
    constructor
    · rintro ⟨j, cs, ok, hit⟩
      refine ⟨(vs, ws, j.val, cs), hs, ht, j.isLt, ?_⟩
      simp only [names_length hs, names_length ht, b, ite_true]
      exact ⟨ok, hit⟩
    · rintro ⟨⟨v, w, j, cs⟩, hv, hw, hj, check⟩
      refine ⟨⟨j, hj⟩, cs, ?_⟩
      dsimp only at check
      simp only [names_length hv, names_length hw, b, ite_true] at check
      exact check
  · have neq : vs.length ≠ ws.length := by rw [names_length hs, names_length ht]; exact Ne.symm b
    have univ : coinEvent x = Set.univ := by simp only [coinEvent, hx, dite_eq_right b]
    rw [univ]
    exact ⟨fun _ => ⟨(vs, ws, 0, []), hs, ht, Nat.zero_lt_succ _, by simp only [ite_eq_right neq]⟩,
        fun _ => Set.mem_univ _⟩

end MetaMathlibExt.Complexity.KeyTheorems.GIInNPCoAM.Internal
