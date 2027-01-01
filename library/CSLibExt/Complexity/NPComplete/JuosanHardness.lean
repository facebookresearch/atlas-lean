/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.JuosanDefs
import Mathlib.Data.List.GetD
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.Basic
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to Juosan

A room contains four cells. Its sixteen possible fillings form the alphabet of a grid with
nearest-neighbour constraints. We use the same grid formalism for Boolean gates: the four bits
now label north, east, south, and west, and adjacent gates must agree on their shared bit.

We reuse the padded incidence matrix of the dense SAT reduction for partial grid domination.
Each slot of that matrix becomes a crossing or a crossing that also tests a literal. The two
applications of `tile_iff` replace a slot by a ten-by-ten array of gates and then each gate by
an eight-by-eight array of rooms. Both replacements preserve feasibility in both directions.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Juosan

private abbrev Plane := ℕ → ℕ → ℕ
private abbrev Link := Bool → ℕ → ℕ → Bool

-- `true` is the vertical direction. Clues are masks of allowed letters.
private def Fits (R : Link) (m n : ℕ) (g a : Plane) : Prop :=
  ∀ i < m, ∀ j < n, a i j < 16 ∧ (g i j).testBit (a i j) = true ∧
    (i + 1 < m → R true (a i j) (a (i + 1) j) = true) ∧
    (j + 1 < n → R false (a i j) (a i (j + 1)) = true)

private def wire : Link := fun v p q =>
  if v then p.testBit 2 == q.testBit 0 else p.testBit 1 == q.testBit 3

private def bits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bits f n ||| (if f n then 2 ^ n else 0)

private theorem bits_get (f : ℕ → Bool) {n i : ℕ} (hi : i < n) :
    (bits f n).testBit i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bits, Nat.testBit_or]
    by_cases e : i = n
    · subst i
      have aux (k : ℕ) (h : k ≤ n) : (bits f k).testBit n = false := by
        induction k with
        | zero => simp [bits]
        | succ k hk =>
          rw [bits, Nat.testBit_or, hk (by omega)]
          split <;> simp [show k ≠ n by omega]
      rw [aux n le_rfl]
      split <;> simp_all
    · rw [ih (by omega)]
      split <;> simp [Ne.symm e]

private def allLt (n : ℕ) (f : ℕ → Bool) := (List.range n).all f

private theorem checked {f : ℕ → Bool} {n : ℕ} (h : allLt n f = true) (i : ℕ) (hi : i < n) :
    f i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

-- Four directions, starting at north. One propagation step intersects a domain with the
-- letters supported by its neighbour. Only the order of the steps is supplied, not the result.
private def nextRow (i d : ℕ) := if d = 0 then i - 1 else if d = 2 then i + 1 else i
private def nextCol (j d : ℕ) := if d = 3 then j - 1 else if d = 1 then j + 1 else j
private def toward (R : Link) (d p q : ℕ) :=
  if d = 0 then R true q p else if d = 1 then R false p q else
  if d = 2 then R true p q else R false q p

private def trim (R : Link) (d b : ℕ) :=
  bits (fun p => (bits (toward R d p) 16 &&& b) != 0) 16

private theorem trim_ok {R : Link} {d p q b : ℕ} (hp : p < 16) (hq : q < 16)
    (h : toward R d p q = true) (hb : b.testBit q = true) : (trim R d b).testBit p = true := by
  rw [trim, bits_get _ hp, bne_iff_ne]
  intro he
  have t := congrArg (fun z : ℕ => z.testBit q) he
  simp [Nat.testBit_and, bits_get _ hq, h, hb] at t

private def update (R : Link) (k cmd : ℕ) (a : Plane) : Plane := fun i j =>
  let d := cmd % 4
  let y := nextRow i d
  let x := nextCol j d
  if cmd / 4 = i * k + j ∧ y < k ∧ x < k ∧ (d = 0 → i ≠ 0) ∧ (d = 3 → j ≠ 0) then
    a i j &&& trim R d (a y x)
  else a i j

private def Covers (k : ℕ) (a f : Plane) := ∀ i < k, ∀ j < k, (a i j).testBit (f i j) = true

private theorem update_ok {R : Link} {k : ℕ} {g f a : Plane} (hf : Fits R k k g f)
    (ha : Covers k a f) (cmd : ℕ) : Covers k (update R k cmd a) f := by
  intro i hi j hj
  unfold update
  dsimp only
  split
  · rename_i h
    obtain ⟨_, hy, hx, h0, h3⟩ := h
    rw [Nat.testBit_and, ha i hi j hj, Bool.true_and]
    refine trim_ok (hf i hi j hj).1 (hf _ hy _ hx).1 ?_ (ha _ hy _ hx)
    have hd : cmd % 4 < 4 := Nat.mod_lt _ (by decide)
    rcases (show cmd % 4 = 0 ∨ cmd % 4 = 1 ∨ cmd % 4 = 2 ∨ cmd % 4 = 3 by omega) with e | e | e | e
    · have h := (hf (i - 1) (by omega) j hj).2.2.1 (by omega)
      simpa [toward, nextRow, nextCol, e, Nat.sub_add_cancel (show 1 ≤ i by omega)] using h
    · simpa [toward, nextRow, nextCol, e] using
        (hf i hi j hj).2.2.2 (by simpa [nextCol, e] using hx)
    · simpa [toward, nextRow, nextCol, e] using
        (hf i hi j hj).2.2.1 (by simpa [nextRow, e] using hy)
    · have h := (hf i hi (j - 1) (by omega)).2.2.2 (by omega)
      simpa [toward, nextRow, nextCol, e, Nat.sub_add_cancel (show 1 ≤ j by omega)] using h
  · exact ha i hi j hj

-- Each ten-bit instruction selects one of at most 100 sites and a neighbour. The last
-- instruction may also just point to a site whose initial domain was empty.
private def run (R : Link) (k : ℕ) (a : Plane) : ℕ → ℕ → Plane
  | 0, _ => a
  | n + 1, c => update R k (c % 1024) (run R k a n (c / 1024))

private def reject (R : Link) (k : ℕ) (a : Plane) (c : ℕ) :=
  let i := (c / 4 % 256) / k
  let j := (c / 4 % 256) % k
  decide (i < k ∧ j < k) && run R k a 64 c i j == 0

private theorem reject_ok {R : Link} {k c : ℕ} {g f a : Plane} (hf : Fits R k k g f)
    (ha : Covers k a f) (h : reject R k a c = true) : False := by
  have aux (n x : ℕ) : Covers k (run R k a n x) f := by
    induction n generalizing x with
    | zero => exact ha
    | succ n ih => exact update_ok hf (ih _) _
  obtain ⟨hij, he⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hi, hj⟩ := of_decide_eq_true hij
  have t := aux 64 c _ hi _ hj
  rw [eq_of_beq he] at t
  simp at t

private def dir (v t : Bool) : ℕ := if v then if t then 2 else 0 else if t then 1 else 3
private def side (k : ℕ) (a : Plane) (v t : Bool) (u : ℕ) : ℕ :=
  let i := if t then k - 1 else 0
  if v then a i u else a u i

-- A block has side length k and a port at offset u on each side. Soundness reads the bit
-- from that site alone. Completeness asks more of the chosen filling: every boundary letter
-- must satisfy `rim`, so that choices made independently on adjacent blocks fit together.
private structure Kit where
  k : ℕ
  u : ℕ
  R : Link
  load : ℕ → Plane
  read : ℕ → ℕ → Bool
  port : ℕ
  rim : ℕ → Bool → ℕ → ℕ → Bool

private def unpack (k w z : ℕ) : Plane := fun i j => (z >>> (w * (i * k + j))) % 2 ^ w

private def extract (K : Kit) (a : Plane) :=
  bits (fun d => K.read d (side K.k a (d % 2 == 0) (d == 1 || d == 2) K.u)) 4

private def impose (K : Kit) (x : ℕ) (a : Plane) : Plane := fun i j =>
  let f := fun d => bits (fun p => K.read d p == x.testBit d) 16
  if i = 0 ∧ j = K.u then a i j &&& f 0
  else if i = K.u ∧ j + 1 = K.k then a i j &&& f 1
  else if i + 1 = K.k ∧ j = K.u then a i j &&& f 2
  else if i = K.u ∧ j = 0 then a i j &&& f 3
  else a i j

private def testFit (K : Kit) (g a : Plane) :=
  allLt K.k fun i => allLt K.k fun j =>
    decide (a i j < 16) && (g i j).testBit (a i j) &&
    (decide (i + 1 ≥ K.k) || K.R true (a i j) (a (i + 1) j)) &&
    (decide (j + 1 ≥ K.k) || K.R false (a i j) (a i (j + 1)))

private def both (p : Bool → Bool) := p false && p true

private def testRim (K : Kit) (x : ℕ) (a : Plane) := both fun v => both fun t =>
  allLt K.k fun j => K.rim (dir v t) (x.testBit (dir v t)) j (side K.k a v t j)

private abbrev Entry := ℕ × ℕ × List ℕ

private def cert (K : Kit) (e : Entry) :=
  let g := K.load e.2.1
  (both fun v => both fun t => both fun b =>
    let z := side K.k g v t (K.u + b.toNat)
    z &&& K.port == z) &&
  allLt 16 fun x =>
    let c := e.2.2.getD x 0
    let a := unpack K.k 4 c
    if e.1.testBit x then testFit K g a && testRim K x a
    else reject K.R K.k (impose K x g) c

private def lineOk (p q : ℕ) (a : ℕ) (v : Bool) :=
  let i := if v then 2 else 1
  !((p.testBit (a + i) == v) && (q.testBit a == v) &&
    ((p.testBit a == v) || (q.testBit (a + i) == v)))

private def roomLink : Link := fun v p q =>
  lineOk p q 0 v && (if v then lineOk p q 1 v else lineOk p q 2 v)

private def roomMask (q : ℕ) : ℕ :=
  if q = 0 then 65535 else if q = 2 then 5736 else if q = 3 then 27030 else 32769

-- A port consists of two adjacent rooms numbered four. Across a seam these form a square
-- of four uniform rooms. Horizontal pairs cannot both be false and vertical pairs cannot
-- both be true, so the square alternates. Complementing the north and west readings turns
-- this into bit agreement. At offsets 5 and 10 the cells beside the port continue the
-- alternation. Elsewhere on the rim the two cells normal to the edge cannot by themselves
-- start a forbidden run. The finite checks in `small_safe` prove both implications.
private def roomRim (d : ℕ) (b : Bool) (j p : ℕ) :=
  let s := b ^^ (d == 0 || d == 3)
  if j == 3 || j == 4 then p == 15 * (s ^^ (j == 4)).toNat
  else both fun t =>
    let v := d % 2 == 0
    let c := 2 * j + t.toNat
    let a := if v then t.toNat else 2 * t.toNat
    let u := p.testBit a
    let w := p.testBit (a + if v then 2 else 1)
    if c == 5 || c == 10 then u == (s ^^ (j == 2)) && w == u
    else !(u == v && w == v)

private def small : Kit where
  k := 8
  u := 3
  R := roomLink
  load z i j := roomMask (unpack 8 4 z i j)
  read d p := p.testBit 0 ^^ (d == 0 || d == 3)
  port := 32769
  rim := roomRim

private def large : Kit where
  k := 10
  u := 2
  R := wire
  load := unpack 10 16
  read d p := p.testBit d
  port := 65535
  rim d b j p := p.testBit d == (j == 2 && b)

private theorem both_ok {f : Bool → Bool} (h : both f = true) (b : Bool) : f b = true := by
  cases b
  · exact (Bool.and_eq_true_iff.mp h).1
  · exact (Bool.and_eq_true_iff.mp h).2

private theorem testFit_ok {K : Kit} {g a : Plane} (h : testFit K g a = true) :
    Fits K.R K.k K.k g a := by
  intro i hi j hj
  have t := checked (checked h i hi) j hj
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t
  exact ⟨t.1.1.1, t.1.1.2, fun l => t.1.2.resolve_left (not_le.mpr l),
    fun l => t.2.resolve_left (not_le.mpr l)⟩

private theorem bits_lt (f : ℕ → Bool) (n : ℕ) : bits f n < 2 ^ n := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits, pow_succ]
    apply lt_of_le_of_lt (Nat.or_le_add ..)
    split <;> omega

private theorem extract_get (K : Kit) (a : Plane) (v t : Bool) :
    (extract K a).testBit (dir v t) = K.read (dir v t) (side K.k a v t K.u) := by
  cases v <;> cases t <;> rw [extract, bits_get _ (by decide)] <;> rfl

private theorem impose_ok {K : Kit} {g a : Plane} (ha : Fits K.R K.k K.k g a) :
    Covers K.k (impose K (extract K a) g) a := by
  intro i hi j hj
  have h := ha i hi j hj
  unfold impose
  dsimp only
  split_ifs with hn he hs hw
  · obtain ⟨rfl, rfl⟩ := hn
    rw [Nat.testBit_and, h.2.1, Bool.true_and, bits_get _ h.1]
    exact beq_iff_eq.mpr (extract_get K a true false).symm
  · rw [Nat.testBit_and, h.2.1, Bool.true_and, bits_get _ h.1]
    apply beq_iff_eq.mpr
    have e := extract_get K a false true
    simpa [side, dir, he.1, ← he.2] using e.symm
  · rw [Nat.testBit_and, h.2.1, Bool.true_and, bits_get _ h.1]
    apply beq_iff_eq.mpr
    have e := extract_get K a true true
    simpa [side, dir, hs.2, ← hs.1] using e.symm
  · rw [Nat.testBit_and, h.2.1, Bool.true_and, bits_get _ h.1]
    apply beq_iff_eq.mpr
    simpa [side, dir, hw.1, hw.2] using (extract_get K a false false).symm
  · exact h.2.1

private theorem extract_ok {K : Kit} {e : Entry} {a : Plane} (h : cert K e = true)
    (ha : Fits K.R K.k K.k (K.load e.2.1) a) :
    (extract K a) < 16 ∧ e.1.testBit (extract K a) = true := by
  have hl : extract K a < 16 := bits_lt _ 4
  refine ⟨hl, ?_⟩
  have t := checked (Bool.and_eq_true_iff.mp h).2 _ hl
  dsimp only at t
  split at t
  · assumption
  · exact (reject_ok ha (impose_ok ha) t).elim

private def fill (K : Kit) (e : Entry) (x : ℕ) := unpack K.k 4 (e.2.2.getD x 0)

private theorem fill_ok {K : Kit} {e : Entry} {x : ℕ} (h : cert K e = true)
    (hx : x < 16) (he : e.1.testBit x = true) :
    Fits K.R K.k K.k (K.load e.2.1) (fill K e x) ∧ testRim K x (fill K e x) = true := by
  have t := checked (Bool.and_eq_true_iff.mp h).2 x hx
  dsimp only at t
  rw [ite_eq_left he] at t
  exact ⟨testFit_ok (Bool.and_eq_true_iff.mp t).1, (Bool.and_eq_true_iff.mp t).2⟩

private structure Safe (K : Kit) : Prop where
  pos : K.u + 1 < K.k
  back : ∀ (v : Bool) (a b c d : Fin 16),
    K.port.testBit a → K.port.testBit b → K.port.testBit c → K.port.testBit d →
    K.R v a b → K.R v c d → K.R (!v) a c → K.R (!v) b d →
    K.read (dir v true) a = K.read (dir v false) b
  join : ∀ (v b : Bool) (j : Fin K.k) (p q : Fin 16),
    K.rim (dir v true) b j p → K.rim (dir v false) b j q → K.R v p q

set_option Elab.async false in
set_option maxHeartbeats 2000000 in
-- Check every joint assignment to the four rooms straddling a port.
private theorem small_safe : Safe small := by
  constructor <;> decide +kernel

set_option Elab.async false in
set_option maxHeartbeats 2000000 in
-- Check all boundary offsets, gate letters, and signal values for the two seam directions.
private theorem large_safe : Safe large := by
  constructor
  · decide
  · intro v a b c d _ _ _ _ h _ _ _
    cases v <;> exact beq_iff_eq.mp h
  · decide +kernel

/-! ## Replacing the sites of a rectangular grid by square blocks -/

private abbrev Blocks := ℕ → ℕ → Plane
private def paste (k : ℕ) (A : Blocks) : Plane :=
  fun i j => A (i / k) (j / k) (i % k) (j % k)
private def cut (k : ℕ) (a : Plane) : Blocks :=
  fun i j u v => a (k * i + u) (k * j + v)
private def seam (R : Link) (k : ℕ) (v : Bool) (a b : Plane) :=
  ∀ u < k, R v (side k a v true u) (side k b v false u) = true

private def Joined (R : Link) (k m n : ℕ) (g A : Blocks) :=
  ∀ i < m, ∀ j < n, Fits R k k (g i j) (A i j) ∧
    (i + 1 < m → seam R k true (A i j) (A (i + 1) j)) ∧
    (j + 1 < n → seam R k false (A i j) (A i (j + 1)))

private theorem paste_at {k u v : ℕ} (hu : u < k) (hv : v < k) (A : Blocks) (i j : ℕ) :
    paste k A (k * i + u) (k * j + v) = A i j u v := by
  have hk : 0 < k := by omega
  simp [paste, Nat.mul_add_div hk, Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv,
    Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]

private theorem inside {i m u k : ℕ} (hi : i < m) (hu : u < k) : k * i + u < m * k := by
  rw [Nat.mul_comm m]
  exact lt_of_lt_of_le (show k * i + u < k * (i + 1) by rw [Nat.mul_succ]; omega)
    (Nat.mul_le_mul_left k hi)

private theorem cut_ok {R : Link} {k m n : ℕ} {A : Blocks} {a : Plane} (hk : 0 < k)
    (h : Fits R (m * k) (n * k) (paste k A) a) : Joined R k m n A (cut k a) := by
  intro i hi j hj
  constructor
  · intro u hu v hv
    have t := h _ (inside hi hu) _ (inside hj hv)
    rw [paste_at hu hv] at t
    exact ⟨t.1, t.2.1, fun l => t.2.2.1 (inside hi l), fun l => t.2.2.2 (inside hj l)⟩
  have hl : k - 1 < k := by omega
  constructor
  · intro hi' v hv
    have e : k * i + (k - 1) + 1 = k * (i + 1) := by rw [Nat.mul_succ]; omega
    have t := (h _ (inside hi hl) _ (inside hj hv)).2.2.1
      (by rw [e]; exact inside (i := i + 1) (u := 0) hi' hk)
    simpa [cut, side, e] using t
  · intro hj' u hu
    have e : k * j + (k - 1) + 1 = k * (j + 1) := by rw [Nat.mul_succ]; omega
    have t := (h _ (inside hi hu) _ (inside hj hl)).2.2.2
      (by rw [e]; exact inside (i := j + 1) (u := 0) hj' hk)
    simpa [cut, side, e] using t

private theorem paste_ok {R : Link} {k m n : ℕ} {A B : Blocks} (hk : 0 < k)
    (h : Joined R k m n A B) : Fits R (m * k) (n * k) (paste k A) (paste k B) := by
  intro r hr c hc
  obtain ⟨i, hi, u, hu, rfl⟩ : ∃ i < m, ∃ u < k, r = k * i + u :=
    ⟨_, (Nat.div_lt_iff_lt_mul hk).mpr hr, _, Nat.mod_lt r hk, (Nat.div_add_mod r k).symm⟩
  obtain ⟨j, hj, v, hv, rfl⟩ : ∃ j < n, ∃ v < k, c = k * j + v :=
    ⟨_, (Nat.div_lt_iff_lt_mul hk).mpr hc, _, Nat.mod_lt c hk, (Nat.div_add_mod c k).symm⟩
  have t := (h i hi j hj).1 u hu v hv
  rw [paste_at hu hv, paste_at hu hv]
  refine ⟨t.1, t.2.1, ?_, ?_⟩
  · intro hr'
    by_cases l : u + 1 < k
    · rw [Nat.add_assoc, paste_at l hv]
      exact t.2.2.1 l
    · have e : k * i + u + 1 = k * (i + 1) + 0 := by rw [Nat.mul_succ]; omega
      rw [e, paste_at hk hv]
      rw [e, Nat.add_zero, Nat.mul_comm m] at hr'
      have p := (h i hi j hj).2.1 (Nat.lt_of_mul_lt_mul_left hr') v hv
      simpa [side, show k - 1 = u by omega] using p
  · intro hc'
    by_cases l : v + 1 < k
    · rw [Nat.add_assoc (k * j), paste_at hu l]
      exact t.2.2.2 l
    · have e : k * j + v + 1 = k * (j + 1) + 0 := by rw [Nat.mul_succ]; omega
      rw [e, paste_at hu hk]
      rw [e, Nat.add_zero, Nat.mul_comm n] at hc'
      have p := (h i hi j hj).2.2 (Nat.lt_of_mul_lt_mul_left hc') u hu
      simpa [side, show k - 1 = v by omega] using p

private theorem port_ok {K : Kit} {e : Entry} {a : Plane} (hk : Safe K) (h : cert K e = true)
    (ha : Fits K.R K.k K.k (K.load e.2.1) a) (v t : Bool) :
    let p := side K.k a v t K.u
    let q := side K.k a v t (K.u + 1)
    p < 16 ∧ q < 16 ∧ K.port.testBit p ∧ K.port.testBit q ∧ K.R (!v) p q := by
  have hu := hk.pos
  have hi : (if t then K.k - 1 else 0) < K.k := by split <;> omega
  have sub (b : Bool) :
      let u := K.u + b.toNat
      side K.k a v t u < 16 ∧ K.port.testBit (side K.k a v t u) := by
    have l : K.u + b.toNat < K.k := by cases b <;> simp <;> omega
    have c := eq_of_beq (both_ok (both_ok (both_ok (Bool.and_eq_true_iff.mp h).1 v) t) b)
    have g : side K.k a v t (K.u + b.toNat) < 16 ∧
        (side K.k (K.load e.2.1) v t (K.u + b.toNat)).testBit (side K.k a v t (K.u + b.toNat)) := by
      cases v
      · exact ⟨(ha _ l _ hi).1, (ha _ l _ hi).2.1⟩
      · exact ⟨(ha _ hi _ l).1, (ha _ hi _ l).2.1⟩
    have u := g.2
    rw [← c, Nat.testBit_and, Bool.and_eq_true] at u
    exact ⟨g.1, u.2⟩
  refine ⟨(sub false).1, (sub true).1, (sub false).2, (sub true).2, ?_⟩
  cases v
  · exact (ha K.u (by omega) _ hi).2.2.1 hu
  · exact (ha _ hi K.u (by omega)).2.2.2 hu

private theorem read_seam {K : Kit} {e f : Entry} {a b : Plane} (hk : Safe K)
    (h : cert K e = true) (h' : cert K f = true) (ha : Fits K.R K.k K.k (K.load e.2.1) a)
    (hb : Fits K.R K.k K.k (K.load f.2.1) b) {v : Bool} (hs : seam K.R K.k v a b) :
    wire v (extract K a) (extract K b) = true := by
  have l := port_ok hk h ha v true
  have r := port_ok hk h' hb v false
  have hh := hk.back v ⟨_, l.1⟩ ⟨_, r.1⟩ ⟨_, l.2.1⟩ ⟨_, r.2.1⟩ l.2.2.1 r.2.2.1 l.2.2.2.1
    r.2.2.2.1 (hs _ (Nat.lt_of_succ_lt hk.pos)) (hs _ hk.pos) l.2.2.2.2 r.2.2.2.2
  have eq := (extract_get K a v true).trans (hh.trans (extract_get K b v false).symm)
  cases v <;> exact beq_iff_eq.mpr eq

private theorem fill_seam {K : Kit} {a b : Plane} {x y : ℕ} (hk : Safe K)
    (ha : ∀ i < K.k, ∀ j < K.k, a i j < 16)
    (hb : ∀ i < K.k, ∀ j < K.k, b i j < 16)
    (h : testRim K x a = true) (h' : testRim K y b = true) {v : Bool} (hw : wire v x y) :
    seam K.R K.k v a b := by
  have eq : x.testBit (dir v true) = y.testBit (dir v false) := by
    cases v <;> exact beq_iff_eq.mp hw
  intro j hj
  have hu := hk.pos
  have p := checked (both_ok (both_ok h v) true) j hj
  have q := checked (both_ok (both_ok h' v) false) j hj
  rw [eq] at p
  refine hk.join v _ ⟨j, hj⟩ ⟨_, ?_⟩ ⟨_, ?_⟩ p q
  · cases v <;> simp only [↓reduceIte] <;> apply ha <;> omega
  · cases v <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply hb <;> omega

private theorem tile_iff {K : Kit} (hk : Safe K) {m n : ℕ} {g : Plane} (E : ℕ → ℕ → Entry)
    (hg : ∀ i < m, ∀ j < n, cert K (E i j) = true ∧ (E i j).1 = g i j) :
    (∃ a, Fits K.R (m * K.k) (n * K.k) (paste K.k (fun i j => K.load (E i j).2.1)) a) ↔
    ∃ a, Fits wire m n g a := by
  have hp : 0 < K.k := lt_trans (Nat.succ_pos _) hk.pos
  constructor
  · rintro ⟨a, ha⟩
    have h := cut_ok hp ha
    refine ⟨fun i j => extract K (cut K.k a i j), ?_⟩
    intro i hi j hj
    have p := h i hi j hj
    have c := hg i hi j hj
    have q := extract_ok c.1 p.1
    rw [c.2] at q
    exact ⟨q.1, q.2, fun l => read_seam hk c.1 (hg _ l j hj).1 p.1 (h _ l j hj).1 (p.2.1 l),
      fun l => read_seam hk c.1 (hg i hi _ l).1 p.1 (h i hi _ l).1 (p.2.2 l)⟩
  · rintro ⟨a, ha⟩
    let B := fun i j => fill K (E i j) (a i j)
    have ok (i) (hi : i < m) (j) (hj : j < n) := fill_ok (hg i hi j hj).1 (ha i hi j hj).1
      (by rw [(hg i hi j hj).2]; exact (ha i hi j hj).2.1)
    have l (i) (hi : i < m) (j) (hj : j < n) (y) (hy : y < K.k) (x) (hx : x < K.k) :=
      ((ok i hi j hj).1 y hy x hx).1
    refine ⟨paste K.k B, paste_ok hp ?_⟩
    intro i hi j hj
    have p := ok i hi j hj
    exact ⟨p.1, fun u => fill_seam hk (l i hi j hj) (l _ u j hj) p.2 (ok _ u j hj).2
      ((ha i hi j hj).2.2.1 u), fun u => fill_seam hk (l i hi j hj) (l i hi _ u) p.2
      (ok i hi _ u).2 ((ha i hi j hj).2.2.2 u)⟩

/-! ## The partition into two-by-two rooms -/

open MetaMathlibExt.Complexity.NPComplete.Heyawake (HeyawakeInstance rows cols roomOf WellFormed)

private def record (q : ℕ) : Bool × ℕ :=
  (decide (q ≠ 0), if q = 2 then 2 else if q = 3 then 3 else 4)

private def board (m n : ℕ) (g : Plane) : HeyawakeInstance :=
  ((List.range (m * 2)).map fun r => (List.range (n * 2)).map fun c => r / 2 * n + c / 2,
    (List.range (m * n)).map fun k => record (g (k / n) (k%n)))

private theorem rows_board (m n : ℕ) (g : Plane) : rows (board m n g) = m * 2 := by
  simp [rows, board]
private theorem cols_board {m : ℕ} (hm : 0 < m) (n : ℕ) (g : Plane) :
    cols (board m n g) = n * 2 := by
  simp [cols, board, List.headD_eq_head?_getD, List.head?_eq_getElem?,
    List.getElem?_range (show 0 < m * 2 by omega)]

private theorem room_board {m n r c : ℕ} {g : Plane} (hr : r < m * 2) (hc : c < n * 2) :
    roomOf (board m n g) r c = r / 2 * n + c / 2 := by
  simp [roomOf, board, List.getD_eq_getElem?_getD, List.getElem?_range hr, List.getElem?_range hc]

private theorem index_inj {i j k l n : ℕ} (hj : j < n) (hl : l < n) :
    i * n + j = k * n + l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    have t := congrArg (· % n) h
    have ej : j = l := by simpa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hl] using t
    subst l
    exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h), rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem board_wf {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (g : Plane) :
    WellFormed (board m n g) := by
  have hl : (board m n g).2.length = m * n := by simp [board]
  rw [WellFormed, rows_board, cols_board hm, hl]
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro row h
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
    simp
  · intro row h k hk
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
    rw [List.mem_range] at hr hc
    rw [Nat.mul_comm (r / 2)]
    exact inside (by omega) (by omega)
  · intro k hk
    have h := (Nat.div_lt_iff_lt_mul hn).mpr hk
    have l := Nat.mod_lt k hn
    refine ⟨k / n * 2, by omega, k%n * 2, by omega, ?_⟩
    rw [room_board (by omega) (by omega)]
    simp [Nat.div_add_mod, Nat.mul_comm (k / n)]
  · intro r hr c hc s hs d hd h y hy x hx h₁ h₂ h₃ h₄
    rw [room_board hr hc, room_board hs hd, index_inj (by omega) (by omega)] at h
    rw [room_board hy hx, room_board hr hc, index_inj (by omega) (by omega)]
    omega

private def letter (a b c d : Bool) := a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat
private abbrev Marks := ℕ → ℕ → Bool
private def pack (f : Marks) : Plane := fun i j =>
  letter (f (2 * i) (2 * j)) (f (2 * i) (2 * j + 1))
    (f (2 * i + 1) (2 * j)) (f (2 * i + 1) (2 * j + 1))

private theorem letter_ok (a b c d : Bool) :
    let x := letter a b c d
    x < 16 ∧ x.testBit 0 = a ∧ x.testBit 1 = b ∧ x.testBit 2 = c ∧ x.testBit 3 = d := by
  decide +revert

private theorem unpack_pack (a : Plane) : ∃ f, ∀ i j, a i j < 16 → pack f i j = a i j := by
  refine ⟨fun r c => (a (r / 2) (c / 2)).testBit (r%2 * 2 + c%2), ?_⟩
  have aux : ∀ p : Fin 16, letter (p.val.testBit 0) (p.val.testBit 1) (p.val.testBit 2)
      (p.val.testBit 3) = p.val := by decide
  intro i j h
  simpa [pack, Nat.mul_add_div (show 0 < 2 by decide)] using aux ⟨a i j, h⟩

private def tally (b x y z t : Bool) :=
  (if x = b then 1 else 0) + (if y = b then 1 else 0) +
    (if z = b then 1 else 0) + (if t = b then 1 else 0)

private theorem four_cells {m n : ℕ} (hm : 0 < m) (g : Plane) (f : Marks) (b : Bool)
    {i j : ℕ} (hi : i < m) (hj : j < n) :
    markCount (board m n g) f (i * n + j) b =
      tally b (f (2 * i) (2 * j)) (f (2 * i) (2 * j + 1))
        (f (2 * i + 1) (2 * j)) (f (2 * i + 1) (2 * j + 1)) := by
  let s : Finset (ℕ × ℕ) :=
    {(2 * i, 2 * j), (2 * i, 2 * j + 1), (2 * i + 1, 2 * j), (2 * i + 1, 2 * j + 1)}
  have eq : ((Finset.range (m * 2) ×ˢ Finset.range (n * 2)).filter
      fun x => roomOf (board m n g) x.1 x.2 = i * n + j) = s := by
    ext ⟨r, c⟩
    simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    by_cases h : r < m * 2 ∧ c < n * 2
    · rw [room_board h.1 h.2, index_inj (by omega) hj]; omega
    · omega
  unfold markCount
  rw [rows_board, cols_board hm, ← Finset.filter_filter, eq]
  have h := (Finset.sum_boole (R := ℕ) (fun x : ℕ × ℕ => f x.1 x.2 = b) s).symm
  simpa [-Finset.sum_boole, s, tally, Nat.add_assoc] using h

private theorem record_ok (q : ℕ) (x y z t : Bool) :
    (roomMask q).testBit (letter x y z t) = true ↔
      ((record q).1 = true → (record q).2 = max (tally true x y z t) (tally false x y z t)) := by
  by_cases h0 : q = 0
  · subst q; decide +revert
  by_cases h2 : q = 2
  · subst q; clear h0; decide +revert
  by_cases h3 : q = 3
  · subst q; clear h0 h2; decide +revert
  rw [show roomMask q = 32769 by simp [roomMask, h0, h2, h3],
    show record q = (true, 4) by simp [record, h0, h2, h3]]
  clear h0 h2 h3 q
  decide +revert

private abbrev triple (v x y z : Bool) := ¬(x = v ∧ y = v ∧ z = v)
private abbrev two (v x y z t : Bool) := triple v x y z ∧ triple v y z t

private theorem split_runs (m n : ℕ) (v : Bool) (f : Marks) :
    (∀ r c, r + 2 < m * 2 → c < n * 2 → triple v (f r c) (f (r + 1) c) (f (r + 2) c)) ↔
    ∀ i j, i + 1 < m → j < n → ∀ k < 2,
      two v (f (2 * i) (2 * j + k)) (f (2 * i + 1) (2 * j + k))
        (f (2 * (i + 1)) (2 * j + k)) (f (2 * (i + 1) + 1) (2 * j + k)) := by
  constructor
  · intro h i j hi hj k hk
    rw [Nat.mul_succ]
    exact ⟨h _ _ (by omega) (by omega), h _ _ (by omega) (by omega)⟩
  · intro h r c hr hc
    have hh := h (r / 2) (c / 2) (by omega) (by omega) (c%2) (by omega)
    rw [Nat.div_add_mod] at hh
    rcases (show 2 * (r / 2) = r ∨ 2 * (r / 2) + 1 = r by omega) with he|he
    · rw [show r + 2 = 2 * (r / 2 + 1) by omega]
      simpa [he] using hh.1
    · rw [show r + 2 = 2 * (r / 2 + 1) + 1 by omega, show r + 1 = 2 * (r / 2 + 1) by omega]
      simpa [he] using hh.2

private theorem vlink (f : Marks) (i j : ℕ) :
    roomLink true (pack f i j) (pack f (i + 1) j) = true ↔
    ∀ k < 2, two true (f (2 * i) (2 * j + k)) (f (2 * i + 1) (2 * j + k))
      (f (2 * (i + 1)) (2 * j + k)) (f (2 * (i + 1) + 1) (2 * j + k)) := by
  have eq : ∀ a b c d e g h l : Bool,
      roomLink true (letter a b c d) (letter e g h l) = true ↔
      two true a c e h ∧ two true b d g l := by decide +kernel
  rw [pack, pack, eq]
  refine ⟨?_, fun h => ⟨h 0 (by decide), h 1 (by decide)⟩⟩
  intro h k hk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact h.1
  · exact h.2

private theorem hlink (f : Marks) (i j : ℕ) :
    roomLink false (pack f i j) (pack f i (j + 1)) = true ↔
    ∀ k < 2, two false (f (2 * i + k) (2 * j)) (f (2 * i + k) (2 * j + 1))
      (f (2 * i + k) (2 * (j + 1))) (f (2 * i + k) (2 * (j + 1) + 1)) := by
  have eq : ∀ a b c d e g h l : Bool,
      roomLink false (letter a b c d) (letter e g h l) = true ↔
      two false a b e g ∧ two false c d h l := by decide +kernel
  rw [pack, pack, eq]
  refine ⟨?_, fun h => ⟨h 0 (by decide), h 1 (by decide)⟩⟩
  intro h k hk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact h.1
  · exact h.2

private theorem board_solves {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (g : Plane) (f : Marks) :
    Solves (board m n g) f ↔ Fits roomLink m n (fun i j => roomMask (g i j)) (pack f) := by
  have hr (i j : ℕ) (hi : i < m) (hj : j < n) :
      (board m n g).2.getD (i * n + j) (false, 0) = record (g i j) := by
    have l : n * i + j < m * n := inside hi hj
    simp [board, List.getD_eq_getElem?_getD, List.getElem?_range l, Nat.mul_comm i n,
      Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
  have len : (board m n g).2.length = m * n := by simp [board]
  rw [Solves, rows_board, cols_board hm, len]
  constructor
  · rintro ⟨h, hv, hh⟩ i hi j hj
    have c := h (i * n + j) (by rw [Nat.mul_comm i]; exact inside hi hj)
    rw [hr i j hi hj, four_cells hm g f true hi hj, four_cells hm g f false hi hj] at c
    refine ⟨(letter_ok _ _ _ _).1, (record_ok _ _ _ _ _).mpr c, ?_, ?_⟩
    · intro l
      exact (vlink f i j).mpr ((split_runs m n true f).mp hv i j l hj)
    · intro l
      exact (hlink f i j).mpr ((split_runs n m false (fun c r => f r c)).mp
        (fun c r hc hr => hh r c hr hc) j i l hi)
  · intro h
    refine ⟨?_, (split_runs m n true f).mpr (fun i j l hj =>
      (vlink f i j).mp ((h i (by omega) j hj).2.2.1 l)), ?_⟩
    · intro k hk
      have hi := (Nat.div_lt_iff_lt_mul hn).mpr hk
      have hj := Nat.mod_lt k hn
      have t := (record_ok _ _ _ _ _).mp (h _ hi _ hj).2.1
      rw [← hr _ _ hi hj, ← four_cells hm g f true hi hj, ← four_cells hm g f false hi hj,
        Nat.mul_comm (k / n), Nat.div_add_mod] at t
      exact t
    · intro r c hr hc
      exact (split_runs n m false (fun c r => f r c)).mpr
        (fun j i l hi => (hlink f i j).mp ((h i hi j (by omega)).2.2.2 l)) c r hc hr

private theorem board_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (g : Plane) :
    JuosanFeasible (board m n g) ↔ ∃ a, Fits roomLink m n (fun i j => roomMask (g i j)) a := by
  constructor
  · rintro ⟨f, h⟩; exact ⟨_, (board_solves hm hn g f).mp h⟩
  · rintro ⟨a, h⟩
    obtain ⟨f, hf⟩ := unpack_pack a
    have e (i) (hi : i < m) (j) (hj : j < n) := hf i j (h i hi j hj).1
    refine ⟨f, (board_solves hm hn g f).mpr ?_⟩
    intro i hi j hj
    rw [e i hi j hj]
    exact ⟨(h i hi j hj).1, (h i hi j hj).2.1,
      fun l => by rw [e _ l j hj]; exact (h i hi j hj).2.2.1 l,
      fun l => by rw [e i hi _ l]; exact (h i hi j hj).2.2.2 l⟩

/-! ## The clause array

A column carries one variable from north to south. In each row, the bit arriving from the
west records whether an earlier literal was true. The first site supplies false, the last
requires true. One unconstrained row of crossings keeps the rectangle nonempty even on the
empty formula.
-/

private abbrev Slots := ℕ → ℕ → Bool × Bool
private def hit (p : Bool × Bool) (x : Bool) : Bool :=
  if p.1 then x else if p.2 then !x else false
private def gate (p : Bool × Bool) : ℕ := if p.1 then 0x8481 else if p.2 then 0x8424 else 0x8421
private def arrayCode (m n : ℕ) (p : Slots) : Plane := fun i j =>
  if i < m then if j = 0 then 1 else if j = n + 1 then 256 else gate (p i (j - 1))
  else 0x8421

private def Boundary (n : ℕ) (p : Slots) (a : ℕ → Bool) (i t : ℕ) :=
  ∃ j < t, j < n ∧ hit (p i j) (a j) = true

private theorem gate_spec (p : Bool × Bool) (x : ℕ) (h : x < 16) :
    (gate p).testBit x = true ↔ x.testBit 2 = x.testBit 0 ∧
      x.testBit 1 = (x.testBit 3 || hit p (x.testBit 0)) := by
  have aux : ∀ a b : Bool, ∀ x : Fin 16,
      (gate (a, b)).testBit x.val = true ↔ x.val.testBit 2 = x.val.testBit 0 ∧
        x.val.testBit 1 = (x.val.testBit 3 || hit (a, b) (x.val.testBit 0)) := by decide +kernel
  exact aux p.1 p.2 ⟨x, h⟩

private theorem array_iff (m n : ℕ) (p : Slots) :
    (∃ a, Fits wire (m + 1) (n + 2) (arrayCode m n p) a) ↔
      ∃ f : ℕ → Bool, ∀ i < m, ∃ j < n, hit (p i j) (f j) = true := by
  classical
  constructor
  · rintro ⟨a, h⟩
    let f := fun j => (a 0 (j + 1)).testBit 0
    have step (i) (hi : i < m) (j) (hj : j < n) := by
      have t := h i (by omega) (j + 1) (by omega)
      have e : arrayCode m n p i (j + 1) = gate (p i j) := by
        simp [arrayCode, hi, show j ≠ n by omega]
      rw [e] at t
      exact (gate_spec _ _ t.1).mp t.2.1
    have vert (j) (hj : j < n) (i) (hi : i < m) : (a i (j + 1)).testBit 0 = f j := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have v : (a i (j + 1)).testBit 2 = (a (i + 1) (j + 1)).testBit 0 :=
          beq_iff_eq.mp ((h i (by omega) (j + 1) (by omega)).2.2.1 (by omega))
        exact v.symm.trans ((step i (by omega) j hj).1.trans (ih (by omega)))
    refine ⟨f, ?_⟩
    intro i hi
    have hor (j) (hj : j ≤ n) : (a i j).testBit 1 = (a i (j + 1)).testBit 3 :=
      beq_iff_eq.mp ((h i (by omega) j (by omega)).2.2.2 (by omega))
    by_contra! no
    have hz (j) (hj : j ≤ n) : (a i j).testBit 1 = false := by
      induction j with
      | zero =>
        have t := (h i (by omega) 0 (by omega)).2.1
        have aux : ∀ x : Fin 16, (1 : ℕ).testBit x.val → x.val.testBit 1 = false := by decide
        apply aux ⟨_, (h i (by omega) 0 (by omega)).1⟩
        simpa [arrayCode, hi] using t
      | succ j ih =>
        rw [(step i hi j hj).2, ← hor j (by omega), ih (by omega), vert j hj i hi]
        simp [no j hj]
    have t := (h i (by omega) (n + 1) (by omega)).2.1
    have h₂ : (a i (n + 1)).testBit 3 = true := by
      have aux : ∀ x : Fin 16, (256 : ℕ).testBit x.val → x.val.testBit 3 := by decide
      apply aux ⟨_, (h i (by omega) (n + 1) (by omega)).1⟩
      simpa [arrayCode, hi] using t
    rw [← hor n le_rfl, hz n le_rfl] at h₂
    contradiction
  · rintro ⟨f, h⟩
    let V := fun j => if 0 < j ∧ j ≤ n then f (j - 1) else false
    let H := fun i j => decide (i < m ∧ j ≤ n ∧ Boundary n p f i j)
    let a := fun i j => letter (V j) (H i j) (V j) (if j = 0 then false else H i (j - 1))
    have prop (i j) := letter_ok (V j) (H i j) (V j) (if j = 0 then false else H i (j - 1))
    refine ⟨a, ?_⟩
    intro i hi j hj
    have q := prop i j
    refine ⟨q.1, ?_, ?_, ?_⟩
    · dsimp only [a]
      unfold arrayCode
      split
      next l =>
        split
        next e => subst j; simp [H, V, Boundary, letter]
        next e =>
          split
          next he =>
            subst j
            have r : H i n = true := by
              obtain ⟨k, hk, u⟩ := h i l
              exact decide_eq_true ⟨l, le_rfl, k, hk, hk, u⟩
            have z : H i (n + 1) = false := by simp [H]
            rw [z]
            -- Nothing leaves the test site.
            simpa [V, r, letter] using (show (256 : ℕ).testBit 8 = true by decide)
          next ne =>
            have s := letter_ok (V j) (H i j) (V j) (H i (j - 1))
            rw [gate_spec _ _ s.1, s.2.2.2.1, s.2.1, s.2.2.1, s.2.2.2.2]
            refine ⟨rfl, ?_⟩
            apply Bool.eq_iff_iff.mpr
            simp only [H, decide_eq_true_eq, l, show j ≤ n by omega, show j - 1 ≤ n by omega,
              true_and, Bool.or_eq_true, V,
              ite_eq_left (show 0 < j ∧ j ≤ n by omega)]
            constructor
            · rintro ⟨k, hk, u, w⟩
              by_cases t : k = j - 1
              · subst k; exact Or.inr w
              · exact Or.inl ⟨k, by omega, u, w⟩
            · rintro (⟨k, hk, u, w⟩ | w)
              · exact ⟨k, by omega, u, w⟩
              · exact ⟨j - 1, by omega, by omega, w⟩
      next l =>
        have aux : ∀ v : Bool, (0x8421 : ℕ).testBit (letter v false v false) := by decide
        simpa [H, l] using aux (V j)
    · intro _
      exact beq_iff_eq.mpr (q.2.2.2.1.trans (prop (i + 1) j).2.1.symm)
    · intro _
      apply beq_iff_eq.mpr
      simpa [a] using q.2.2.1.trans (show H i j = (a i (j + 1)).testBit 3 by
        simpa [a] using (prop i (j + 1)).2.2.2.2.symm)

open Cslib.Complexity Cslib.Complexity.DenseSAT
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.PadDense
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

private def incidence (n : ℕ) (s : List Bool) : Slots := fun i j =>
  (s.getD (i * (2 * n) + 2 * j) false, s.getD (i * (2 * n) + (2 * j + 1)) false)

private theorem incidence_ok {n : ℕ} {φ : CNF} (hφ : ∀ c ∈ φ, c.length ≤ n)
    {i j : ℕ} (hi : i < φ.length) (hj : j < n) (b : Bool) :
    hit (incidence n (paddedBits n φ) i j) b = true ↔ φ[i][j]? = some (some b) := by
  have p := getD_paddedBits hφ hi (k := 2 * j) (by omega)
  have q := getD_paddedBits hφ hi (k := 2 * j + 1) (by omega)
  simp [Nat.mul_add_div (show 0 < 2 by decide)] at p q
  cases b <;> simp [hit, incidence, p, q]
  grind

private theorem incidence_iff {n : ℕ} {φ : CNF} (hφ : ∀ c ∈ φ, c.length ≤ n) :
    (∃ f : ℕ → Bool, ∀ i < φ.length, ∃ j < n,
      hit (incidence n (paddedBits n φ) i j) (f j) = true) ↔ ∃ a, cnfSat φ a := by
  constructor
  · rintro ⟨f, h⟩
    refine ⟨(List.range n).map f, ?_⟩
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj, t⟩ := h i hi
    exact ⟨j, f j, (incidence_ok hφ hi hj _).mp t, by simp [List.getElem?_range hj]⟩
  · rintro ⟨a, h⟩
    refine ⟨fun j => a.getD j false, ?_⟩
    intro i hi
    obtain ⟨j, b, hj, hb⟩ := h φ[i] (List.getElem_mem hi)
    have l := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).choose (hφ _ (List.getElem_mem hi))
    exact ⟨j, l, (incidence_ok hφ hi l _).mpr (by simp [List.getD_eq_getElem?_getD, hb, hj])⟩

-- Read either the leading unary field or everything after its delimiter.
private def field (front : Bool) :=
  scan (fun (first : Bool) b => (first && b,
    if first then (if front && b then [b] else []) else (if front then [] else [b])))
    (fun _ => []) true

private theorem field_eq (front : Bool) (n : ℕ) (s : List Bool) :
    field front (List.replicate n true ++ false :: s) =
      if front then List.replicate n true else s := by
  unfold field
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, scan, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte]
    cases front <;> induction s <;> simp_all [scan]
  | succ n ih => cases front <;> simp_all [List.replicate_succ, scan]

private def width (s : List Bool) := (field true s).length
private def height (s : List Bool) := width (field false s)
private def body (s : List Bool) := field false (field false s)
private def planGrid (s : List Bool) :=
  arrayCode (height s) (width s) (incidence (width s) (body s))

private theorem plan_iff (w : List Bool) :
    let s := padDense w
    (∃ a, Fits wire (height s + 1) (width s + 2) (planGrid s) a) ↔ SAT w := by
  dsimp only [planGrid]
  rw [array_iff]
  by_cases e : decodeCNF w = []
  · have h : padDense w = [] := by simp [padDense, e]
    rw [h]
    exact iff_of_true ⟨fun _ => false, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
      ⟨[], fun c hc => by simp [e] at hc⟩
  · simpa [width, height, body, padDense, e, field_eq, SAT] using
      incidence_iff (decodeCNF_clause_length_le w)

/-! ## Finite certificates

An entry consists of its sixteen-bit relation, its layout and sixteen certificates in order of
port pattern (least significant bit north, then east, south and west). Layouts and successful
fillings are in row-major order with the first site in the least significant bits. The eight by
eight layouts give one clue per hex digit. At the next scale each row consists of ten four-digit
masks. Rejected patterns instead carry a propagation schedule, starting at the high end. Leading
zero instructions have no effect: instruction zero would point north from the top left corner.
-/

-- Check the finite tables sequentially: each simultaneous kernel reduction needs its own stack.
section

set_option Elab.async false

private def chunks (xs : List ℕ) := xs.foldr (fun a b => a + (b <<< 256)) 0
private def rows10 (xs : List ℕ) := xs.foldr (fun a b => a + (b <<< 160)) 0

private def blank : Entry :=
  (0x1, 0x4400000044000003432004444234444433344004344000004400000044000,
    [0x662f0a666550f546438f1947f0f0aef00f0b470fd0f4f0e1950f0a566950f186,
    0x24130a02f0c0371305315057,
    0x2c0cc5015c741ec982709f,
    0x24130a02f0c0371305315057,
    0x1e498338d3254b22d0b7,
    0x24130a02f0c0371305315057,
    0x2c0cc5015c741ec982709f,
    0x24130a02f0c0371305315057,
    0xb0670a4461204b,
    0x24130a02f0c0371305315057,
    0x2c0cc5015c741ec982709f,
    0x24130a02f0c0371305315057,
    0xb0670a4461204b,
    0x24130a02f0c0371305315057,
    0x2c0cc5015c741ec982709f,
    0x24130a02f0c0371305315057])

private def stopNorth : Entry :=
  (0x3, 0x4400000044000003444004443444444333344002333000004400000044000,
    [0x662f0a966550f0a6438f0f47f0f1f0f00f1e2d0fd19471d1942f0a966650f186,
    0x662f0a966550f0a6438f0f47f0f1f0f00f1e1d0fd0a742d19650f186662f0a66,
    chunks [0x40641ac8823c9c2b0b3340d70a4481284d13c6c1b8732409225c992d0b62e0bb,
      0xb033108471],
    0x4211c641ac8823c9c2b0b3340d71b8732409225c992d0b62e0bb,
    0x8021ca42acc8338cf,
    0x8021ca42acc8338cf,
    0x8021ca42acc8338cf,
    0x8021ca42acc8338cf,
    0x672108b2a0af330d33c0f3,
    0x672108b2a0af330d33c0f3,
    0x672108b2a0af330d33c0f3,
    0x672108b2a0af330d33c0f3,
    0x2c19c792108b260291184812c681a86f23093254b02d0b7,
    0x90a02f130671e48422c981184912c681a86f23093254b02d0b7,
    0x2c19c8422c291184812c681a86f2309325cb02d0b7,
    0x90a02f130672108b1184912c681a86f2309325cb02d0b7])

private def turnNE : Entry :=
  (0x9, 0x4400000044000002343004433344444334444004333000004400000044000,
    [0x662f0a666550f18642970b47f0b870f00f470f0fd0f871d1950f0a966950f186,
    0x130c0371505b1e079,
    0x2c0cc5015c741ec982709f,
    0x662f0a666550f18670a70b470f1870f0f0bd0f0f1d0b42d16950f186662f0a66,
    0x4211c641ac8823cac2ccce340d3,
    0x130c0371505b1e079,
    0x2c0cc5015c741ec982709f,
    0x4211c641ac8823cac2ccce340d3,
    0x672108b2a0af330d33c0f3,
    0x130c0371505b1e079,
    0x2c0cc5015c741ec982709f,
    0x672108b2a0af330d33c0f3,
    0xb0672108b2a0af0a4461204b1a06f2308e,
    0x130c0371505b1e079,
    0x2c0cc5015c741ec982709f,
    0x90a02f130671b0461244b1a069])

private def invertV : Entry :=
  (0x12, 0x4400000044000002443004433234444343444003433000004400000044000,
    [0x2c0cc4211c5015c641ac741e48823c93260f31c490254972c0b42dcd2350d7,
    0x662f0a666550f186429f0b47f0e194f00f70bf0fd18f42d19650f186662f0a66,
    0xb03310847140571906b1d08823c932707124097264b02d0b72e0bb,
    0x90a02f130531c0771ec982709f,
    0x6650f186650f0a564a50f187f0b438f00f2f1f0fd1d0e1d1942f0a966650f186,
    0x90a02f10847130531906b1c08823cce34c491284f1b06d230ac2c8b3,
    0xb03310847140571906b1d08823c932707124097264b02d0b72e0bb,
    0x90a02f130531c0771ec982709f,
    0xb0331405719c740a4461204b134681b06f1c48c240ac2c0b3,
    0x90a02f1305319c701184912c681b46f,
    0xb0331405719c740a4461204b134681b06f1c48c240ac2c0b3,
    0x90a02f130531c0771ec982709f,
    0xb0331405719c740a4461204b134681b06f1c48c240ac2c0b3,
    0x90a02f1305319c701184912c681b46f,
    0xb0331405719c740a4461204b134681b06f1c48c240ac2c0b3,
    0x90a02f130531c0771ec982709f])

private def passV : Entry :=
  (0x21, 0x4400000044000003222004443434444322344002342000004400000044000,
    [0x662f0a666550f54643863947f0f70ef00f19c70fd194f961942f0a566650f186,
    0x24280bc4211c4c1906b220e9124682208f2b0ca330cf,
    0x2c0cc502704d1b08c24c97264b42e0bb,
    0x24280bc4211c4c1906b220e9124682208f2b0ca330cf,
    0x2c0cc50338d31346c230932c0b2,
    0x6650f186629f0a564743c387f0f1f2f00f1c3d0fd0a70a519650f0a6662f0a66,
    0x2c0cc50338d31346c230932c0b2,
    chunks [0x4c54178641ac701d088240ce34c49164681b4782208f2c86e1cc752409225097,
      0x904c280bc300dc4211c4c1],
    0x672108b23cac330d33c0f3,
    0x672108b23cac330d33c0f3,
    0x672108b23cac330d33c0f3,
    0x672108b23cac330d33c0f3,
    0xb033140672108b23c4d1b06e,
    0x24280bc4c19c461244b,
    0xb033140672108b23c4d1b06e,
    0x24280bc4c19c461244b])

private def turnES : Entry :=
  (0x41, 0x4400000044000004323004443334444332244003334000004400000044000,
    [0x662f0a6662d0f186470e3b47f0f742f00f18650fd0b470e1942f0a566650f186,
    0x24280bc4211c4c1906b1244a,
    0x270f3264b8348d72d4b6,
    0x24280bc4211c4c1906b1244a,
    0x1e498338d3254b22d0b7,
    0x24280bc4211c4c1906b1244a,
    0x62d0f186650f0a6670f197470f0b42f0f0e1a50f187470e1942f0a566650f186,
    0x24280bc4211c4c1906b1244a,
    0xb0670a4461204b,
    0x24280bc4c19c8422c491a06a,
    0xb0670a4461204b,
    0x24280bc4c19c8422c491a06a,
    0xb0670a4461204b,
    0x24280bc4c19c8422c491a06a,
    0xb0670a4461204b,
    0x24280bc4c19c8422c491a06a])

private def forkNorth : Entry :=
  (0x81, 0x4400000044000003433004433344444242344003223000004400000044000,
    [0x662f0a666650f186461f2b47f0e1d0f00f50a70fd0bc61d1942f0a966650f186,
    0x24280bc4211c4c1906b1b0732208f240ac2c0e92b4ca330cf,
    0x2c0cc501c0771ec982709f,
    0x24280bc4211c4c1906b1b0732208f240ac2c0e92b4ca330cf,
    0xb03310847140641ac702208f2b0ce34c6d230ac2c8b3,
    0x24130a02f0c03713053150571b0731e49025c981485716874254551d076,
    0x2c0cc501c0771ec982709f,
    0x6650f186662f0a567470e1870f1870f0f0af970f1943c2d16650f186662f0a66,
    0x2c0cc5019c702108b0a4461204b1a06a1b46f,
    0x90a02f130671b0732108b240a82bcb0320e92b4ca330cf,
    0x2c0cc501c0771ec982709f,
    0x90a02f130671b0732108b240a82bcb0320e92b4ca330cf,
    0x2c0cc5019c702108b0a4461204b1a06a1b46f,
    0x24130a02f0c03713053150571b0731e49025c981485716874254551d076,
    0x2c0cc501c0771ec982709f,
    chunks [0x40972a0af2c0b71184912c5215c591a06a1bc741e08c234962b4752389325097,
      0x24130a02f0c0371305315057178671b0732108b2]])

private def requireWest : Entry :=
  (0x100, 0x4400000044000004442004444224444444344004433000004400000044000,
    [0x108471906b1bc8021c8c290ab2b0af,
    0x24280bc4211c4c1906b1b06f,
    0x2c0cc5015c741ec982709f,
    0x24280bc4211c4c1906b1b06f,
    0x108471906b1bc8021c8c290ab2b0af,
    0x24280bc4211c4c1906b1b06f,
    0x2c0cc5015c741ec982709f,
    0x24280bc4211c4c1906b1b06f,
    0x662f0a6662d0f186470f0a54f0f0a50f0f0f0bf0d0f0b42d950f0a596950f186,
    0x24280bc4c14c6c1c073,
    0x2c0cc5015c741ec982709f,
    0x24280bc4c14c6c1c073,
    0x672108b23cac2ccce340d3,
    0x24280bc4c14c6c1c073,
    0x2c0cc5015c741ec982709f,
    0x24280bc4c14c6c1c073])

private def stopWest : Entry :=
  (0x101, 0x4400000044000004322004443234444342344003432000004400000044000,
    [0x662f0a6662d0f546470e3947f0f438f00f2f970fd1d0b961942f0a566650f186,
    0x90a02f130531c0771e4942609b,
    0x2c0cc5015c742707124097264b42e0bb,
    0x90a02f130531c0771ec942609b,
    0x1e498338d3254b22d0b7,
    0x90a02f130531c0771e4942609b,
    0x2c0cc5015c74338d31c49025cb22d0b7,
    0x90a02f130531c0771ec942609b,
    0x662f0a6662d0f186470e3a54f0f4670f0f2f52f0d1d0b51d942f0a696650f186,
    0x90a02f130531c0771e4942609b,
    0x2c0cc5015c742707124097264b42e0bb,
    0x90a02f130531c0771ec942609b,
    0x1e498338d3254b22d0b7,
    0x90a02f130531c0771e4942609b,
    0x2c0cc5015c74338d31c49025cb22d0b7,
    0x90a02f130531c0771ec942609b])

private def invertH : Entry :=
  (0x104, 0x4400000044000003232004444344444332444003433000004400000044000,
    [0x2c0cc4211c5015c641ac741e48823c93260711c87725095,
    0x24280bc4211c4c14c641ac702208f24093,
    0x662f0a666550f54670bc29470f0f70f0f0e19f0f1870e1d1942f0a966650f186,
    0x24280bc4211c4c14c641ac702208f24093,
    0x4211c641ac8823c932c0ce340d3,
    0x24280bc4211c4c14c641ac702208f24093,
    0x4211c641ac8823c932c0ce340d3,
    0x24280bc4211c4c14c641ac702208f24093,
    0x662f0a666550f46643861c74f0f0ef0f0f2b50f0d1d0b42d942f0a596650f186,
    0x90a02f1305319c701184912c681b46f,
    0x2c0cc5015c671d09c0a4461204b134681b06f1c47324097264b42e0bb,
    0x90a02f1305319c701184912c681b46f,
    0x672108b2a0c8338cf,
    0x672108b2a0c8338cf,
    0x672108b2a0c8338cf,
    0x672108b2a0c8338cf])

private def turnNW : Entry :=
  (0x201, 0x4400000044000004333004432324444433344003334000004400000044000,
    [0x662f0a6662d0f186470e1b47f0b546f00f0b470fd0b470e1942f0a566650f186,
    0x24280bc4211c4c1906b1244a,
    0x1789c16478264b81d4942d0b5,
    0x24280bc4211c4c1906b1244a,
    0x1e498338d3254b22d0b7,
    0x24280bc4211c4c1906b1244a,
    0x178ce34c591e0b22dc7525096,
    0x24280bc4211c4c1906b1244a,
    0xb0670a4461204b,
    0x662f0a6662d0f546470e1874f0b5e50f0f0b78f0d0e18f1d9650f0a9662f0b46,
    0xb0670a4461204b,
    0x1789c16478264b81d4942d0b5,
    0xb0670a4461204b,
    0x1e498338d3254b22d0b7,
    0xb0670a4461204b,
    0x178ce34c591e0b22dc7525096])

private def passH : Entry :=
  (0x401, 0x4400000044000002232004424344444223444002323000004400000044000,
    [0x662f0a666550f546429c2947f0af70f00f538f0fd19461d1942f0a966650f186,
    0x24130a02f0c0371084713053150641ac6c1cc792208f24c5a1c85215457,
    0xb033108471405716c5e1906b2208f24c591c8771e07b,
    0x90a02f108471305e1906b1b0732208f24c591c8771e07b,
    0x4211c641ac8823c932c0ce340d3,
    0x4211c641ac8823c932c0ce340d3,
    0x4211c641ac8823c932c0ce340d3,
    0x4211c641ac8823c932c0ce340d3,
    0x19c792108b260a82bcc833c952b8b324492,
    0x90a02f130671b0461244b1a069,
    0x662f0a666550f46670a51c740f50ef0ff0a670f019543d1d942f0a696650f186,
    0x90a02f130671b0461244b1a069,
    0x672108b2a0c8338cf,
    0x672108b2a0c8338cf,
    0x672108b2a0c8338cf,
    0x672108b2a0c8338cf])

private def turnSW : Entry :=
  (0x1001, 0x4400000044000003334004443334444343344003433000004400000044000,
    [0x662f0a966550f0a6438e1f47f0f4e2f00f2f470fd1d0e1d1942f0a966650f186,
    0x90a02f130531c0771e4942609b,
    0x2c0cc5015c742707124097264b42e0bb,
    0x90a02f130531c0771ec942609b,
    0x8021ca42acc8338cf,
    0x90a02f130531c0771e4942609b,
    0x8021ca42acc8338cf,
    0x90a02f130531c0771ec942609b,
    0x672108b2a0af330d33c0f3,
    0x90a02f130531c0771e4942609b,
    0x672108b2a0af330d33c0f3,
    0x90a02f130531c0771ec942609b,
    0x6650f186629f0a564742d0b4f0f4b70f0f2f42f0d1d0b42d942f0a596650f186,
    0x90a02f130531c0771e4942609b,
    0xb0331405719c742108b270a82bccc34c7124097264b22d0b72e0bb,
    0x90a02f130531c0771ec942609b])

private def forkWest : Entry :=
  (0x4001, 0x4400000044000004444004444444444333344003433000004400000044000,
    [0x662f0a9662d0f0a6470f0f47f0f0f0f00f2d1d0fd1d0e1d1942f0a966650f186,
    0x24280bc4211c4c14c641ac701dc8823c9025c6d1b8731d877,
    0x2c0cc4211c5015c641ac742208f2704d1b06e1c47324097264b42e0bb,
    0x24280bc4211c4c14c641ac701dc8823c9025c6d1b8731d877,
    0x8021ca42acc8338cf,
    0x8021ca42acc8338cf,
    0x8021ca42acc8338cf,
    0x8021ca42acc8338cf,
    0x672108b2a0af330d33c0f3,
    0x672108b2a0af330d33c0f3,
    0x672108b2a0af330d33c0f3,
    0x672108b2a0af330d33c0f3,
    0x2c0cc5019c792108b260291184812c4d1a06a1b06f23093254b02d0b7,
    0x90a02f1305319c702108b240461244b1a06a1b46f2308d,
    0x62d0f186650f0a5670f0f0b40f0f0f0ff0e1d1f01870b42d942f0a596650f186,
    0x24280bc4c14c5e1c07724097164761e07b])

private def nandBoth : Entry :=
  (0x42c0, 0x4400000044000004442004443234444333344002443000004400000044000,
    [0x2c0cc5015c5b1e079,
    0x8021ca42acaf330d33c0f3,
    0x8021ca42acaf330d33c0f3,
    0x8021ca42acaf330d33c0f3,
    0x2c0cc5015c5b1e079,
    0x7920087260a42acaf23893254b02d0b7,
    0x62d0f186650f0a5670f0f3870f0e38f0f0e7470f1950f1d1942f0a966650f186,
    0x62d0f186650f0a5670f0f3870f0e38f0f0b42d0f186f0b516650f0a6662f0a66,
    0x2c0cc5015c5b1e079,
    0x662f0a6662d0f186470f0a54f0f1a70f0f1871f0d0af0e1d9650f0a9662f0a66,
    0x2c0cc5015c5b19c741e08422ca8320e91d494328cf244ae2c0b3,
    chunks [0x30531505e19c701d0772108b1184912c591a06a1b46f1e08c2b0b31d49225097,
      0x24130a02f0c0371],
    0x2c0cc5015c5b1e079,
    0x24280bc4c14c671c08422cce34c461244b1a06a1b46f230ac2c8b3,
    0x62d0f186650f0a6670f0f6540f0e3d0ff0e742f01950f42d942f0a596650f186,
    0x24280bc4c14c671c08422cce34c461244b1a06a1b46f230ac2c8b3])

private def cells :=
  [blank, stopNorth, turnNE, invertV, passV, turnES, forkNorth, requireWest, stopWest,
    invertH, turnNW, passH, turnSW, forkWest, nandBoth]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
-- Check all sixteen patterns of the fifteen room layouts, including propagation schedules.
private theorem cells_ok : cells.all (cert small) = true := by
  simp only [cells, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

-- The central NAND sends its result both east and south. A square of four NANDs computes
-- exclusive OR. In the crossing the first square forms x XOR y, the next two recover x and y.
-- The two literal tiles replace the eastern square by OR or NAND applied to x and x XOR y.

private def crossing : Entry :=
  (0x8421, rows10 [
    0x0001000100011001040104010401008100010001,
    0x0001000100010021000100011001008100010001,
    0x00410001100100810001010142c042c040014001,
    0x0021010142c042c04001040142c042c000090021,
    0x0201040142c042c0000900010021000300010021,
    0x0001000100030003000110010081000100010021,
    0x0001000100010001010142c042c0400104010009,
    0x0001000100010001010142c042c0000900010001,
    0x0001000100010001000100210003000100010001,
    0x0001000100010001000102010401004100010001],
    [chunks [0x60000001000000009700010008e6009700000008e60000000000000000000000,
      0x1000000009700000008e],
    chunks [0xf08020c8421ca02b0c8350db3c0f73ecfc3fd0040d20491274a12b541775e17b,
      0xc03715c5816c5c17c781],
    chunks [0x605b1705f1a06f1f08020c8421c8b23c9024c9425c9c2d0b82ecbc2fcc3310c7,
      0x3c1305c1b0c037100571],
    chunks [0x605b1705f1a06f1f08020c8421c8b23c9024c9425c9c2d0b82ecbc2fcc3310c7,
      0x3c1305c1b0c037100571],
    chunks [0xf08020c8421ca02b0c8350db3c0f73ecfc3fd0040d20491274a12b541775e17b,
      0xc03715c5816c5c17c781],
    chunks [0x700000010c7000009e3051000879eae70000c7009700000500c700000caaa700,
      0x9a600000005100000008e7000000009],
    chunks [0x605b1705f1a06f1f08020c8421c8b23c9024c9425c9c2d0b82ecbc2fcc3310c7,
      0x3c1305c1b0c037100571],
    chunks [0x605b1705f1a06f1f08020c8421c8b23c9024c9425c9c2d0b82ecbc2fcc3310c7,
      0x3c1305c1b0c037100571],
    chunks [0x605b1705f1a06f1f08020c8421c8b23c9024c9425c9c2d0b82ecbc2fcc3310c7,
      0x3c1305c1b0c037100571],
    chunks [0x605b1705f1a06f1f08020c8421c8b23c9024c9425c9c2d0b82ecbc2fcc3310c7,
      0x3c1305c1b0c037100571],
    chunks [0x9ea300100c70059a7930500558eeea7935600008eeee00000000000000000000,
      0x1000000009e300000087],
    chunks [0xf08020c8421ca02b0c8350db3c0f73ecfc3fd0040d20491274a12b541775e17b,
      0xc03715c5816c5c17c781],
    chunks [0x605b1705f1a06f1f08020c8421c8b23c9024c9425c9c2d0b82ecbc2fcc3310c7,
      0x3c1305c1b0c037100571],
    chunks [0x605b1705f1a06f1f08020c8421c8b23c9024c9425c9c2d0b82ecbc2fcc3310c7,
      0x3c1305c1b0c037100571],
    chunks [0xf08020c8421ca02b0c8350db3c0f73ecfc3fd0040d20491274a12b541775e17b,
      0xc03715c5816c5c17c781],
    chunks [0xeea300110000059ae70001055097009e3560c70879ee000500c700000caaa700,
      0x9a6000000050000000087930000008e]])

private def positive : Entry :=
  (0x8481, rows10 [
    0x0001000100011001040104010401008100010001,
    0x0001000100010021000100011001008100010001,
    0x04010041000100120001010142c042c040014001,
    0x00010201040142c00104040142c042c000090021,
    0x0001000100010003000100010021000300010021,
    0x0001000100010001000110010081000100010021,
    0x0001000100010001010142c042c0400104010009,
    0x0001000100010001010142c042c0000900010001,
    0x0001000100010001000100210003000100010001,
    0x0001000100010001000102010401004100010001],
    [chunks [0x6000000000000000000001000009209700000408e60000000000000000000000,
      0x1000000009700000008e],
    0x3c1305c1b0c037100571605b1705f1a0711f08020c8421c8b23c9024c972609b,
    0x3c1305c1b0c037100571605b1705f1a0711f08020c8421c8b23c9024c972609b,
    chunks [0xf08020c8421ca02b0c8350db3c0f73ecfc3fd0040d20491274a12b541775e17b,
      0xc03715c5816c5c17c781],
    chunks [0xf08020c8421ca02b0c8350db3c0f73ecfc3fd0040d20491274a12b541775e17b,
      0xc03715c5816c5c17c781],
    0x3c1305c1b0c037100571605b1705f1a0711f08020c8421c8b23c9024c972609b,
    0x3c1305c1b0c037100571605b1705f1a0711f08020c8421c8b23c9024c972609b,
    chunks [0x700000000c7000000100510009a68ae700a601009700000500c700000caaa700,
      0x9a600000005100000008e7000000009],
    0x3c1305c1b0c037100571605b1705f1a0711f08020c8421c8b23c9024c972609b,
    0x3c1305c1b0c037100571605b1705f1a0711f08020c8421c8b23c9024c972609b,
    chunks [0x9ea300000c7005000100500509a78a7935a60408eeee00000000000000000000,
      0x1000000009e300000087],
    chunks [0xf08020c8421ca02b0c8350db3c0f73ecfc3fd0040d20491274a12b541775e17b,
      0xc03715c5816c5c17c781],
    0x3c1305c1b0c037100571605b1705f1a0711f08020c8421c8b23c9024c972609b,
    0x3c1305c1b0c037100571605b1705f1a0711f08020c8421c8b23c9024c972609b,
    chunks [0xf08020c8421ca02b0c8350db3c0f73ecfc3fd0040d20491274a12b541775e17b,
      0xc03715c5816c5c17c781],
    chunks [0xeea30000000005000100010509ae209e35a6010879ee000500c700000caaa700,
      0x9a6000000050000000087930000008e]])

private def negative : Entry :=
  (0x8424, rows10 [
    0x0001000100011001040104010401008100010001,
    0x0001000100010021000100011001008100010001,
    0x04010041000100210001010142c042c040014001,
    0x00010201040142c00401040142c042c000090021,
    0x0001000100010003000100010021000300010021,
    0x0001000100010001000110010081000100010021,
    0x0001000100010001010142c042c0400104010009,
    0x0001000100010001010142c042c0000900010001,
    0x0001000100010001000100210003000100010001,
    0x0001000100010001000102010401004100010001],
    [0x3c1305c1b0c037100571605b1705f1a0711f08020c8421c8b23c9024c972609b,
    chunks [0xf08020c8421ca02b0c8350db3c0f73ecfc3fd0040d20491274a12b541775e17b,
      0xc03715c5816c5c17c781],
    chunks [0x60000000000000000100010009a6009700a60008e60000000000000000000000,
      0x1000000009700000008e],
    0x3c1305c1b0c037100571605b1705f1a0711f08020c8421c8b23c9024c972609b,
    0x3c1305c1b0c037100571605b1705f1a0711f08020c8421c8b23c9024c972609b,
    chunks [0x700000000c700000000051000009aae7000005009700000500c700000caaa700,
      0x9a600000005100000008e7000000009],
    chunks [0xf08020c8421ca02b0c8350db3c0f73ecfc3fd0040d20491274a12b541775e17b,
      0xc03715c5816c5c17c781],
    0x3c1305c1b0c037100571605b1705f1a0711f08020c8421c8b23c9024c972609b,
    0x3c1305c1b0c037100571605b1705f1a0711f08020c8421c8b23c9024c972609b,
    0x3c1305c1b0c037100571605b1705f1a0711f08020c8421c8b23c9024c972609b,
    chunks [0x9ea300000c7005000100500509aeaa7935a60008eeee00000000000000000000,
      0x1000000009e300000087],
    chunks [0xf08020c8421ca02b0c8350db3c0f73ecfc3fd0040d20491274a12b541775e17b,
      0xc03715c5816c5c17c781],
    0x3c1305c1b0c037100571605b1705f1a0711f08020c8421c8b23c9024c972609b,
    0x3c1305c1b0c037100571605b1705f1a0711f08020c8421c8b23c9024c972609b,
    chunks [0xf08020c8421ca02b0c8350db3c0f73ecfc3fd0040d20491274a12b541775e17b,
      0xc03715c5816c5c17c781],
    chunks [0xeea30000000005000100010509a7009e35a6050879ee000500c700000caaa700,
      0x9a6000000050000000087930000008e]])

private def leftEnd : Entry :=
  (0x1, rows10 [
    0x0001000100010001000100010001000100010001,
    0x0001000100010001000100010001000100010001,
    0x0001000100010001000100010001000100010001,
    0x0001000100010001000100010001000100010001,
    0x0001000100010001000100010001000100010001,
    0x0001000100010001000100010001000100010001,
    0x0001000100010001000100010001000100010001,
    0x0001000100010001000100010001000100010001,
    0x0001000100010001000100010001000100010001,
    0x0001000100010001000100010001000100010001],
    [0x0,
    0x5,
    0x4e,
    0x5,
    0x14a,
    0x5,
    0x4e,
    0x5,
    0x2a,
    0x5,
    0x2a,
    0x5,
    0x2a,
    0x5,
    0x2a,
    0x5])

private def rightEnd : Entry :=
  (0x100, rows10 [
    0x0001000100010001000100010001000100010001,
    0x0001000100010001000100010001000100010001,
    0x0001000100010001000100010001000100010100,
    0x0001000100010001000100010001000100010001,
    0x0001000100010001000100010001000100010001,
    0x0001000100010001000100010001000100010001,
    0x0001000100010001000100010001000100010001,
    0x0001000100010001000100010001000100010001,
    0x0001000100010001000100010001000100010001,
    0x0001000100010001000100010001000100010001],
    [0x2a,
    0x5,
    0x2a,
    0x5,
    0x2a,
    0x5,
    0x2a,
    0x5,
    0x800000000000000000000,
    0x5,
    0x4e,
    0x5,
    0x14a,
    0x5,
    0x4e,
    0x5])

private def tiles :=
  [crossing, positive, negative, leftEnd, rightEnd]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
-- Check all sixteen patterns of the five gate arrays, including propagation schedules.
private theorem tiles_ok : tiles.all (cert large) = true := by
  simp only [tiles, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

end

private def choose (entries : List Entry) (x : ℕ) : Entry :=
  (entries.find? fun e => e.1 == x).getD (0, 0, [])

private def has (entries : List Entry) (x : ℕ) :=
  (choose entries x).1 == x && entries.any (fun e => e.1 == x)

private theorem choose_mem {entries : List Entry} {x : ℕ} (hx : has entries x) :
    choose entries x ∈ entries := by
  obtain ⟨e, he, he'⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hx).2
  unfold choose
  cases t : entries.find? (fun e => e.1 == x) with
  | none => exact False.elim ((List.find?_eq_none.mp t e he) he')
  | some e => exact List.mem_of_find?_eq_some t

private theorem choose_ok {entries : List Entry} {K : Kit} (h : entries.all (cert K))
    {x : ℕ} (hx : has entries x) : cert K (choose entries x) = true ∧ (choose entries x).1 = x :=
  ⟨List.all_eq_true.mp h _ (choose_mem hx), eq_of_beq (Bool.and_eq_true_iff.mp hx).1⟩

private def compatible (e : Entry) :=
  allLt 10 fun i => allLt 10 fun j => has cells (large.load e.2.1 i j)

private theorem layers_fit : tiles.all compatible = true := by decide +kernel

private theorem in_tiles (m n : ℕ) (p : Slots) (i j : ℕ) : has tiles (arrayCode m n p i j) := by
  unfold arrayCode gate
  split_ifs <;> decide +kernel

private def mid (g : Plane) := paste 10 (fun i j => large.load (choose tiles (g i j)).2.1)
private def roomsFor (g : Plane) := paste 8 (fun i j => unpack 8 4 (choose cells (mid g i j)).2.1)
private def render (s : List Bool) :=
  board ((height s + 1) * 10 * 8) ((width s + 2) * 10 * 8) (roomsFor (planGrid s))

private theorem render_iff (s : List Bool) : JuosanFeasible (render s) ↔
    ∃ a, Fits wire (height s + 1) (width s + 2) (planGrid s) a := by
  have t (i j : ℕ) : has tiles (planGrid s i j) := in_tiles _ _ _ _ _
  have l (i j : ℕ) : has cells (mid (planGrid s) i j) := by
    have mem := choose_mem (t (i / 10) (j / 10))
    exact checked (checked (List.all_eq_true.mp layers_fit _ mem) _ (Nat.mod_lt i (by decide)))
      _ (Nat.mod_lt j (by decide))
  have x := tile_iff (m := height s + 1) (n := width s + 2) (g := planGrid s) large_safe
    (fun i j => choose tiles (planGrid s i j)) (fun i _ j _ => choose_ok tiles_ok (t i j))
  have y := tile_iff (m := (height s + 1) * 10) (n := (width s + 2) * 10)
    (g := mid (planGrid s)) small_safe
    (fun i j => choose cells (mid (planGrid s) i j)) (fun i _ j _ => choose_ok cells_ok (l i j))
  exact (board_iff (m := (height s + 1) * 10 * 8) (n := (width s + 2) * 10 * 8)
    (by omega) (by omega)
    (roomsFor (planGrid s))).trans (y.trans x)

/-! ## Polynomial time on the canonical encoding

Only the dimensions, the bit addressing and the room numbering depend on the size of the
input. All the other case distinctions use fixed finite tables. In particular the reduction
does not search for fillings or run the certificate checker.
-/

open Cslib.Complexity.PolynomialEncoding.FrameLoop

private theorem readBit : PolyRaw (fun p : List Bool × ℕ => p.1.getD p.2 false) := by
  have hh := PolyRaw.of_bits (polyHead polyId)
  refine (PolyRaw.dropTakeOne.comp hh).congr fun ⟨l, i⟩ => ?_
  induction l generalizing i with
  | nil => simp
  | cons b l ih => cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem rawField (b : Bool) : PolyRaw (field b) := PolyRaw.of_bits (polyScan _ _ _)
private theorem rawWidth : PolyRaw width := (rawField true).comp PolyRaw.length
private theorem rawHeight : PolyRaw height := (rawField false).comp rawWidth
private theorem rawBody : PolyRaw body := (rawField false).comp (rawField false)

section
variable {α : Type} [BitstringEncoding α]

private theorem rawMod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a % g a :=
  (hf.pair hg).comp (show PolyRaw (fun p : ℕ × ℕ => p.1 % p.2) from BinaryNatArith.natMod_raw)

private theorem rawIf {β : Type} [BitstringEncoding β] {p : α → Prop} [DecidablePred p]
    {f g : α → β} (hp : PolyRaw (fun a => decide (p a))) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => if p a then f a else g a) := by
  simpa using PolyRaw.ite hp hf hg

private theorem rawFinite {i : α → ℕ} (hi : PolyRaw i) (n : ℕ)
    (f : ℕ → α → Bool × ℕ) (hf : ∀ j, PolyRaw (f j)) (h : ∀ a, i a < n) :
    PolyRaw (fun a => f (i a) a) := by
  have aux (k : ℕ) : PolyRaw (fun a => if i a < k then f (i a) a else f 0 a) := by
    induction k with
    | zero => simpa using hf 0
    | succ k ih =>
      refine (rawIf (p := fun a => i a = k) ((hi.pair (PolyRaw.const k)).comp PolyRaw.natEq)
        (hf k) ih).congr fun a => ?_
      split_ifs <;> first | rfl | omega | (congr 2; omega)
  exact (aux n).congr fun a => by simp [h a]

private def LocalTable (f : α → ℕ) := ∀ t : ℕ → Bool × ℕ, PolyRaw (fun a => t (f a))

private theorem rawBlock {i j : α → ℕ} {g : α → Plane} (k : ℕ) (hk : 0 < k)
    (f : ℕ → Plane) (hi : PolyRaw i) (hj : PolyRaw j)
    (h : LocalTable (fun a => g a (i a / k) (j a / k))) :
    LocalTable (fun a => paste k (fun r c => f (g a r c)) (i a) (j a)) := by
  intro t
  let u := fun a => g a (i a / k) (j a / k)
  refine rawFinite (rawMod hi (PolyRaw.const k)) k
    (fun r a => t (f (u a) r (j a % k))) ?_ (fun _ => Nat.mod_lt _ hk)
  intro r
  exact rawFinite (rawMod hj (PolyRaw.const k)) k (fun c a => t (f (u a) r c))
    (fun c => h (fun z => t (f z r c))) (fun _ => Nat.mod_lt _ hk)

private theorem rawPlan {s : α → List Bool} {i j : α → ℕ}
    (hs : PolyRaw s) (hi : PolyRaw i) (hj : PolyRaw j) :
    LocalTable (fun a => planGrid (s a) (i a) (j a)) := by
  intro t
  have hn := hs.comp rawWidth
  have hm := hs.comp rawHeight
  have hk := hj.natSub (PolyRaw.const 1)
  have hr := hi.natMul ((PolyRaw.const 2).natMul hn)
  have hc := (PolyRaw.const 2).natMul hk
  have hb := hs.comp rawBody
  simp only [planGrid, arrayCode, gate, incidence, apply_ite t]
  refine rawIf ((hi.pair hm).comp PolyRaw.natLt) ?_ (PolyRaw.const _)
  refine rawIf ((hj.pair (PolyRaw.const 0)).comp PolyRaw.natEq) (PolyRaw.const _) ?_
  refine rawIf ((hj.pair (hn.natAdd (PolyRaw.const 1))).comp PolyRaw.natEq) (PolyRaw.const _) ?_
  refine (PolyRaw.ite ((hb.pair (hr.natAdd hc)).comp readBit) (PolyRaw.const (t 0x8481))
    (PolyRaw.ite ((hb.pair (hr.natAdd (hc.natAdd (PolyRaw.const 1)))).comp readBit)
      (PolyRaw.const (t 0x8424)) (PolyRaw.const (t 0x8421)))).congr fun a => ?_
  dsimp only
  split_ifs <;> simp_all

private theorem rawRecord {s : α → List Bool} {i j : α → ℕ}
    (hs : PolyRaw s) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun a => record (roomsFor (planGrid (s a)) (i a) (j a))) := by
  have h := rawPlan hs ((hi.natDiv (PolyRaw.const 8)).natDiv (PolyRaw.const 10))
    ((hj.natDiv (PolyRaw.const 8)).natDiv (PolyRaw.const 10))
  have h' := rawBlock (g := fun a => planGrid (s a)) 10 (by decide)
    (fun z => large.load (choose tiles z).2.1) (hi.natDiv (PolyRaw.const 8))
    (hj.natDiv (PolyRaw.const 8)) h
  exact rawBlock (g := fun a => mid (planGrid (s a))) 8 (by decide)
    (fun z => unpack 8 4 (choose cells z).2.1) hi hj h' record

end

private theorem field_le (b : Bool) (s : List Bool) : (field b s).length ≤ s.length := by
  let step := fun (first x : Bool) => (first && x,
    if first then (if b && x then [x] else []) else (if b then [] else [x]))
  change (scan step (fun _ => []) true s).length ≤ s.length
  generalize true = q
  induction s generalizing q with
  | nil => simp [scan]
  | cons x s ih =>
    have h := ih (q && x)
    have u : (step q x).2.length ≤ 1 := by
      dsimp only [step]
      split_ifs <;> simp
    rw [scan, List.length_append, List.length_cons]
    exact (Nat.add_le_add u h).trans (by omega)

private theorem render_poly : PolyRaw render := by
  let M := fun s => (height s + 1) * 10 * 8
  let N := fun s => (width s + 2) * 10 * 8
  have hm : PolyRaw M :=
    ((rawHeight.natAdd (PolyRaw.const 1)).natMul (PolyRaw.const 10)).natMul (PolyRaw.const 8)
  have hn : PolyRaw N :=
    ((rawWidth.natAdd (PolyRaw.const 2)).natMul (PolyRaw.const 10)).natMul (PolyRaw.const 8)
  have bound (s : List Bool) : M s ≤ ((bitEncode s).length + 2) * 80 ∧
      N s ≤ ((bitEncode s).length + 2) * 80 := by
    have a := field_le true s
    have b := field_le true (field false s)
    have c := field_le false s
    have d := PolyRaw.length_le_encode_list s
    unfold M N height width
    omega
  let r : Polynomial ℕ := (Polynomial.X + Polynomial.C 2) * Polynomial.C 80
  have mr := (hm.natMul (PolyRaw.const 2)).range (r * Polynomial.C 2) (fun s => by
    simpa [r] using Nat.mul_le_mul_right 2 (bound s).1)
  have nr := (hn.natMul (PolyRaw.const 2)).range (r * Polynomial.C 2) (fun s => by
    simpa [r] using Nat.mul_le_mul_right 2 (bound s).2)
  have kr := (hm.natMul hn).range (r * r) (fun s => by
    simpa [r] using Nat.mul_le_mul (bound s).1 (bound s).2)
  unfold render board
  apply PolyRaw.pair
  · refine PolyRaw.listMap (f := fun s i => (List.range (N s * 2)).map
      fun j => i / 2 * N s + j / 2) mr ?_
    refine PolyRaw.listMap (f := fun p j => p.2 / 2 * N p.1 + j / 2) (PolyRaw.fst.comp nr) ?_
    exact (((PolyRaw.fst.comp PolyRaw.snd).natDiv (PolyRaw.const 2)).natMul
      (PolyRaw.fst.comp (PolyRaw.fst.comp hn))).natAdd (PolyRaw.snd.natDiv (PolyRaw.const 2))
  · refine PolyRaw.listMap (f := fun s k => record (roomsFor (planGrid s) (k / N s) (k%N s))) kr ?_
    exact rawRecord PolyRaw.fst (PolyRaw.snd.natDiv (PolyRaw.fst.comp hn))
      (rawMod PolyRaw.snd (PolyRaw.fst.comp hn))

private def reduction (w : List Bool) := bitEncode (render (padDense w))

private theorem reduction_correct (w : List Bool) : denseSatDec w = juosanDec (reduction w) := by
  classical
  have wf : WellFormed (render (padDense w)) := board_wf (by omega) (by omega) _
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, juosanDec, reduction, bitDecode_bitEncode, decide_eq_true_eq,
    wf, true_and,
    render_iff, plan_iff]

/-- **SAT reduces to JUOSAN.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Iwamoto and Ibusuki (2020), Theorem 1. -/
public theorem satDec_polyManyOneRed_juosan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec juosanDec := by
  refine (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    SatVerifier.Machine.satDec_mem_NP).trans ?_
  exact ⟨reduction, (isPolyTime_padDense.comp render_poly.isPolyTime).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, reduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.Juosan
