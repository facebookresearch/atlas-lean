/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.AffineHashGF2
import Mathlib.Tactic

/-!
# Hashes read from random bits, and lists of distinct bucket elements

A bit list $r$ gives an affine hash on bit vectors of length $m$: the matrix entry $A_{ij}$ is the
bit of $r$ at position $i m + j$ and the offset $b_i$ is the bit at position $m^2 + i$ (missing
bits read as false). Bit lists of length $N \ge m^2 + m$ give every hash equally often.

A bucket has at least $j$ elements exactly when there is a list of $j$ distinct bit lists of
length $m$, each of them a bucket element; the oracle of the approximate counter checks such
lists.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.Stockmeyer

open MetaMathlibExt.AffineHashGF2

/-- **Affine hash read from random bits.** For a bit list $r$, the hash $(A, b)$ on bit vectors of
length $m$ with $A_{ij} = r_{im + j}$ and $b_i = r_{m^2 + i}$, missing bits read as false. -/
def hashOfBits (m : ℕ) (rl : List Bool) : (Fin m → Fin m → Bool) × (Fin m → Bool) :=
  (fun i j => rl.getD (i.val * m + j.val) false, fun i => rl.getD (m * m + i.val) false)

/-- **Hash bits on bit lists.** The hash bit $a$ of the bit list $w$ for the hash read from $r$:
$r_{m^2 + a} \oplus \bigoplus_{j < m} (r_{am + j} \wedge w_j)$. -/
def hashBitL (m : ℕ) (rl w : List Bool) (a : ℕ) : Bool :=
  (List.range m).foldl (fun acc j => xor acc (rl.getD (a * m + j) false && w.getD j false))
    (rl.getD (m * m + a) false)

/-- **Vanishing of the first hash bits.** The test that the hash bits $a < \min(k, m)$ of $w$
vanish. -/
def rowsOk (m k : ℕ) (rl w : List Bool) : Bool :=
  (List.range m).all fun a => !decide (a < k) || !hashBitL m rl w a

/-- **Admissible entry of a witness list.** The test that $w$ has length $m$, satisfies
$R(x, w)$, has vanishing first $k$ hash bits and occurs exactly once in the list $ws$. -/
def witnessOk (R : List Bool × List Bool → Bool) (x rl : List Bool) (m k : ℕ)
    (ws : List (List Bool)) (w : List Bool) : Bool :=
  decide (w.length = m) && R (x, w) && rowsOk m k rl w &&
    decide ((ws.filter fun v => decide (v = w)).length = 1)

/-- **Witness lists of bucket size at least $j$.** The test that $ws$ has length $j$ and all its
entries are admissible. -/
def listOk (R : List Bool × List Bool → Bool) (x rl : List Bool) (m k j : ℕ)
    (ws : List (List Bool)) : Bool :=
  decide (ws.length = j) && ws.all (witnessOk R x rl m k ws)

-- Reading a bit of a list built from a vector.
private theorem getD_ofFn {N : ℕ} (r : Fin N → Bool) (n : ℕ) (h : n < N) :
    (List.ofFn r).getD n false = r ⟨n, h⟩ := by
  simp [h]

-- Split a bit vector into its hash and the remaining bits.
private def splitBits (m N : ℕ) (r : Fin N → Bool) :
    ((Fin m → Fin m → Bool) × (Fin m → Bool)) × (Fin (N - (m * m + m)) → Bool) :=
  (hashOfBits m (List.ofFn r), fun t => (List.ofFn r).getD (m * m + m + t.val) false)

private theorem splitBits_injective {m N : ℕ} (hN : m * m + m ≤ N) :
    Function.Injective (splitBits m N) := by
  intro r s hrs
  funext i
  suffices h : (List.ofFn r).getD i.val false = (List.ofFn s).getD i.val false by
    rwa [getD_ofFn r _ i.isLt, getD_ofFn s _ i.isLt] at h
  by_cases hi1 : i.val < m * m
  · have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hi1
    have ha : i.val / m < m := (Nat.div_lt_iff_lt_mul hm).2 hi1
    have hb : i.val % m < m := Nat.mod_lt _ hm
    have h := congrArg (fun p => p.1.1 ⟨i.val / m, ha⟩ ⟨i.val % m, hb⟩) hrs
    simp only [splitBits, hashOfBits, Nat.div_add_mod'] at h
    exact h
  by_cases hi2 : i.val < m * m + m
  · have h := congrArg (fun p => p.1.2 ⟨i.val - m * m, by omega⟩) hrs
    have e : m * m + (i.val - m * m) = i.val := by omega
    simp only [splitBits, hashOfBits, e] at h
    exact h
  · have h := congrArg (fun p => p.2 ⟨i.val - (m * m + m), by omega⟩) hrs
    have e : m * m + m + (i.val - (m * m + m)) = i.val := by omega
    simp only [splitBits, e] at h
    exact h

/-- **Random bits give uniform hashes.** For $N \ge m^2 + m$ and every property $P$ of affine
hashes, the number of bit strings $r$ of length $N$ whose hash satisfies $P$ is
$2^{N - (m^2 + m)}$ times the number of hashes satisfying $P$. -/
theorem card_filter_hashOfBits {m N : ℕ} (hN : m * m + m ≤ N)
    (P : (Fin m → Fin m → Bool) × (Fin m → Bool) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun r : Fin N → Bool => P (hashOfBits m (List.ofFn r))).card =
      (Finset.univ.filter P).card * 2 ^ (N - (m * m + m)) := by
  have hcard : Fintype.card (Fin N → Bool) =
      Fintype.card (((Fin m → Fin m → Bool) × (Fin m → Bool)) ×
        (Fin (N - (m * m + m)) → Bool)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨splitBits_injective hN, hcard⟩
  have key : (Finset.univ.filter fun r : Fin N → Bool => P (hashOfBits m (List.ofFn r))).card =
      (Finset.univ.filter fun p : ((Fin m → Fin m → Bool) × (Fin m → Bool)) ×
        (Fin (N - (m * m + m)) → Bool) => P p.1).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr ((Equiv.ofBijective _ hbij).subtypeEquiv fun _ => Iff.rfl)
  have hprod : (Finset.univ.filter fun p : ((Fin m → Fin m → Bool) × (Fin m → Bool)) ×
        (Fin (N - (m * m + m)) → Bool) => P p.1) = (Finset.univ.filter P) ×ˢ Finset.univ := by
    ext p
    simp
  rw [key, hprod, Finset.card_product, Finset.card_univ]
  simp

/-- **Hash bits on bit lists agree with hash bits on vectors.** -/
theorem hashBit_hashOfBits (m : ℕ) (rl w : List Bool) (a : Fin m) :
    hashBit (hashOfBits m rl).1 (hashOfBits m rl).2 (fun j => w.getD j.val false) a =
      hashBitL m rl w a.val := by
  have hr : (List.finRange m).map Fin.val = List.range m :=
    List.ext_getElem (by simp) (by simp)
  simp only [hashBit, hashOfBits, hashBitL, ← hr, List.foldl_map]

-- A bit list of length $m$ is recovered from its vector.
private theorem ofFn_getD {m : ℕ} (w : List Bool) (hw : w.length = m) :
    List.ofFn (fun j : Fin m => w.getD j.val false) = w := by
  apply List.ext_getElem (by simp [hw])
  intro i _ h2
  simp [h2]

private theorem rowsOk_iff (m k : ℕ) (rl w : List Bool) :
    rowsOk m k rl w = true ↔
      ∀ a : Fin m, a.val < k → hashBit (hashOfBits m rl).1 (hashOfBits m rl).2
        (fun j => w.getD j.val false) a = false := by
  simp only [rowsOk, List.all_eq_true, List.mem_range, hashBit_hashOfBits]
  constructor
  · intro h a ha
    simpa [ha] using h a.val a.isLt
  · intro h a ha
    by_cases hk : a < k
    · simpa [hk] using h ⟨a, ha⟩ hk
    · simp [hk]

private theorem nodup_of_filter_length {l : List (List Bool)}
    (h : ∀ w ∈ l, (l.filter fun v => decide (v = w)).length = 1) : l.Nodup := by
  rw [List.nodup_iff_sublist]
  intro a ha
  have h2 := (ha.filter fun v => decide (v = a)).length_le
  rw [h a (ha.subset (by simp))] at h2
  simp at h2

private theorem filter_length_of_nodup {l : List (List Bool)} (hl : l.Nodup) {a : List Bool}
    (ha : a ∈ l) : (l.filter fun v => decide (v = a)).length = 1 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    by_cases hb : b = a
    · subst hb
      rw [List.filter_cons_of_pos (by simp), List.length_cons, List.filter_eq_nil_iff.2]
      · rfl
      · intro v hv
        simp only [decide_eq_true_eq]
        rintro rfl
        exact hl.1 hv
    · rw [List.filter_cons_of_neg (by simpa using hb)]
      exact ih hl.2 ((List.mem_cons.1 ha).resolve_left (Ne.symm hb))

/-- **Witness lists count bucket elements.** For a relation $R$, an input $x$ and random bits $r$,
there is an accepted witness list of length $j$ exactly when the bucket of level $k$ of the set
$\{w : R(x, w)\}$ of bit vectors of length $m$, for the hash read from $r$, has at least $j$
elements. -/
theorem exists_listOk_iff (R : List Bool × List Bool → Bool) (x rl : List Bool) (m k j : ℕ) :
    (∃ ws, listOk R x rl m k j ws = true) ↔
      j ≤ (bucket (Finset.univ.filter fun w : Fin m → Bool => R (x, List.ofFn w) = true)
        (hashOfBits m rl).1 (hashOfBits m rl).2 k).card := by
  constructor
  · rintro ⟨ws, hws⟩
    simp only [listOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hws
    obtain ⟨hlen, hall⟩ := hws
    have hw : ∀ w ∈ ws, w.length = m ∧ R (x, w) = true ∧ rowsOk m k rl w = true ∧
        (ws.filter fun v => decide (v = w)).length = 1 := by
      intro w hw
      have h := hall w hw
      simp only [witnessOk, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    have hnd : ws.Nodup := nodup_of_filter_length fun w h => (hw w h).2.2.2
    have hmap : (ws.map fun w (j : Fin m) => w.getD j.val false).Nodup :=
      hnd.map_on fun u hu v hv huv =>
        (ofFn_getD u (hw u hu).1).symm.trans
          ((congrArg List.ofFn huv).trans (ofFn_getD v (hw v hv).1))
    have hcard : (ws.map fun w (j : Fin m) => w.getD j.val false).toFinset.card = j := by
      rw [List.toFinset_card_of_nodup hmap, List.length_map, hlen]
    rw [← hcard]
    apply Finset.card_le_card
    intro v hv
    simp only [List.mem_toFinset, List.mem_map] at hv
    obtain ⟨w, hwm, rfl⟩ := hv
    obtain ⟨h1, h2, h3, -⟩ := hw w hwm
    simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, (rowsOk_iff m k rl w).1 h3⟩
    rw [ofFn_getD w h1]
    exact h2
  · intro hj
    set B := bucket (Finset.univ.filter fun w : Fin m → Bool => R (x, List.ofFn w) = true)
      (hashOfBits m rl).1 (hashOfBits m rl).2 k with hB
    have hnd : ((B.toList.take j).map List.ofFn).Nodup :=
      (B.nodup_toList.sublist (List.take_sublist _ _)).map List.ofFn_injective
    refine ⟨(B.toList.take j).map List.ofFn, ?_⟩
    simp only [listOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨by simp only [List.length_map, List.length_take, Finset.length_toList]; omega, ?_⟩
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    have hvB : v ∈ B := Finset.mem_toList.1 (List.mem_of_mem_take hv)
    rw [hB] at hvB
    simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and] at hvB
    obtain ⟨hR, hrows⟩ := hvB
    have hvec : (fun j : Fin m => (List.ofFn v).getD j.val false) = v :=
      funext fun i => getD_ofFn v i.val i.isLt
    simp only [witnessOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨by simp, hR⟩, (rowsOk_iff m k rl _).2 ?_⟩, filter_length_of_nodup hnd hw⟩
    rw [hvec]
    exact hrows

end MetaMathlibExt.Complexity.Stockmeyer
