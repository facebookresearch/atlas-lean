/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BinaryTreePartialGridRecognitionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality
import MathlibExt.Data.List.SplitLengths
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SAT reduces to BINARY TREE ∩ PARTIAL GRID RECOGNITION

This module proves `satDec_polyManyOneRed_binaryTreePartialGridRecognition`: a polynomial-time
many-one reduction from SAT (`Cslib.CookLevin.satDec`) to deciding whether a graph is a tree in
which every vertex has degree at most `3` and which is isomorphic to a subgraph of the infinite
square grid (`binaryTreePartialGridRecognitionDec`). The reduction and its proof are derived here.

For the underlying NP-hardness result in the literature:
A. Gregori, *Unit-length embedding of binary trees on a square grid*, Information Processing
Letters 31 (1989), 167-173, doi:10.1016/0020-0190(89)90118-X (not read; unverified);
for trees with no bound on the degrees, S. N. Bhatt and S. S. Cosmadakis, *The complexity of
minimizing wire lengths in VLSI layouts*, Information Processing Letters 25 (1987), 263-267,
doi:10.1016/0020-0190(87)90173-6 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.BinaryTreePartialGridRecognition

-- Vocabulary. A *unit* is a copy of one tree with 38 vertices, given by `parentList`; the vertex
-- `r` of the unit `q` has the number `38 * q + r`. Every unit but the unit `0` hangs with its
-- vertex `0` on a *port*, which is the vertex `15`, `24` or `36`, of an earlier unit. The
-- *attachment list* gives, for `q = 0, 1, …`, the unit and the port on which the unit `q + 1`
-- hangs. In `layout`, the units form a *spine*, two *bars* in every column and *flags* on the bars.

/-! ### Grid cells -/

private abbrev Cell := ℤ × ℤ

-- Two cells are neighbors in the square grid.
private def Nbr (a b : Cell) : Prop :=
  (a.2 = b.2 ∧ (a.1 = b.1 + 1 ∨ b.1 = a.1 + 1)) ∨ (a.1 = b.1 ∧ (a.2 = b.2 + 1 ∨ b.2 = a.2 + 1))

private instance instDecidableNbr (a b : Cell) : Decidable (Nbr a b) := by
  unfold Nbr; infer_instance

private theorem Nbr.symm {a b : Cell} (h : Nbr a b) : Nbr b a := by unfold Nbr at *; omega

/-! ### An exhaustive search written for the kernel -/

-- The kernel runs this search (`search_shape`), so it uses recursors and the operations on `ℕ` that
-- the kernel evaluates on binary numerals. A set of cells is a number whose binary digit at the
-- code of a cell says whether the cell is in the set, and a list of cells is a number whose digits
-- in base `1024` are their codes.

-- Evaluate a numeral before passing it on.
private noncomputable abbrev force (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f Nat.zero) (fun k _ => f (Nat.succ k)) n

-- A conditional that evaluates only the chosen branch.
private noncomputable abbrev pick (b t f : Bool) : Bool := Bool.rec (motive := fun _ => Bool) f t b

private theorem force_eq (n : ℕ) (f : ℕ → Bool) : force n f = f n := by cases n <;> rfl

private theorem pick_eq (b t f : Bool) : pick b t f = if b then t else f := by cases b <;> rfl

-- The cell with code `c = 32 (y + 16) + (x + 16)`.
private def cellOf (c : ℕ) : Cell := (((c % 32 : ℕ) : ℤ) - 16, ((c / 32 : ℕ) : ℤ) - 16)

-- The cell with code `d` is in the set `occ`.
private def occupied (occ d : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight occ d) 1) 1

-- At least two of the four neighbors of `c` are free.
private noncomputable def twoFree (occ c : ℕ) : Bool :=
  force (Nat.land (Nat.shiftRight occ (Nat.sub c 32)) 18446744084446969857) fun w =>
    pick (Nat.beq w 10737418241) false (pick (Nat.beq w 18446744075857035265) false
      (pick (Nat.beq w 18446744082299486209) false (pick (Nat.beq w 18446744084446969856) false
        (pick (Nat.beq w 18446744084446969857) false true))))

-- The code at the position `i` of the list `ps`.
private def codeAt (ps i : ℕ) : ℕ := Nat.mod (Nat.div ps (Nat.pow 1024 i)) 1024

-- The code `c` is not on the border of the coded region.
private noncomputable def inside (c : ℕ) : Bool :=
  pick (Nat.ble 32 c) (pick (Nat.ble c 990) (force (Nat.mod c 32) fun r =>
    pick (Nat.beq r 0) false (pick (Nat.beq r 31) false true)) false) false

-- Every vertex of the list `l` still has room for two children, unless it is at the border.
private noncomputable def pendingOk (occ ps : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun i _ ih =>
    pick (force (codeAt ps i) fun c => pick (inside c) (twoFree occ c) true) ih false) l

-- One step of the search: the vertex `i` receives its two children, numbered `len` and `len + 1`;
-- `ord` says whether they are told apart later. The vertices `pend` still wait for two children
-- afterwards.
private structure Task where
  i : ℕ
  ord : Bool
  len : ℕ
  pend : List ℕ

-- Put the two new children on the cells `d₁` and `d₂` if both are free. Go on with `k` if the
-- waiting vertices still have room, and then go on with `next`.
private noncomputable def tryPair (occ ps len : ℕ) (pend : List ℕ) (k : ℕ → ℕ → Bool)
    (d₁ d₂ : ℕ) (next : Bool) : Bool :=
  pick (occupied occ d₁) next (pick (occupied occ d₂) next (pick
    (force (Nat.lor occ (Nat.lor (Nat.shiftLeft 1 d₁) (Nat.shiftLeft 1 d₂))) fun occ' =>
      force (Nat.add ps (Nat.mul (Nat.add d₁ (Nat.mul 1024 d₂)) (Nat.pow 1024 len))) fun ps' =>
        pick (pendingOk occ' ps' pend) (k ps' occ') true) next false))

-- Place the two children of one task in every way, and go on with `k`.
private noncomputable def placePair (t : Task) (k : ℕ → ℕ → Bool) (ps occ : ℕ) : Bool :=
  force (codeAt ps t.i) fun c => pick (inside c) (
    force (Nat.add c 1) fun a => force (Nat.sub c 1) fun b => force (Nat.add c 32) fun n =>
      force (Nat.sub c 32) fun s =>
        let T := tryPair occ ps t.len t.pend k
        T a b (T a n (T a s (T b n (T b s (T n s (pick t.ord
          (T b a (T n a (T s a (T n b (T s b (T s n true)))))) true))))))) false

-- Do the tasks `ts` in every way. Every way that is not cut off has to end with `ok`.
private noncomputable def search (ok : ℕ → ℕ → Bool) (ts : List Task) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) ok (fun t _ ih => placePair t ih) ts

private theorem search_cons (ok : ℕ → ℕ → Bool) (t : Task) (ts : List Task) (ps occ : ℕ) :
    search ok (t :: ts) ps occ = placePair t (search ok ts) ps occ := rfl

private theorem occupied_iff (occ d : ℕ) : occupied occ d = true ↔ occ.testBit d = true := by
  have h : Nat.land (Nat.shiftRight occ d) 1 = (occ >>> d) &&& 1 := rfl
  rw [occupied, h, Nat.testBit, Nat.and_comm, Nat.one_and_eq_mod_two]
  have := Nat.mod_two_eq_zero_or_one (occ >>> d)
  rcases this with h | h <;> rw [h] <;> simp [Nat.beq]

private theorem twoFree_of {occ c d₁ d₂ : ℕ} (hc : 32 ≤ c)
    (h₁ : d₁ = c + 1 ∨ d₁ = c - 1 ∨ d₁ = c + 32 ∨ d₁ = c - 32)
    (h₂ : d₂ = c + 1 ∨ d₂ = c - 1 ∨ d₂ = c + 32 ∨ d₂ = c - 32) (hne : d₁ ≠ d₂)
    (f₁ : occupied occ d₁ = false) (f₂ : occupied occ d₂ = false) : twoFree occ c = true := by
  have key : ∀ d, occupied occ d = occ.testBit d := fun d => by
    rw [Bool.eq_iff_iff, occupied_iff]
  rw [key] at f₁ f₂
  obtain ⟨w, hw⟩ : ∃ w, w = Nat.land (Nat.shiftRight occ (Nat.sub c 32)) 18446744084446969857 :=
    ⟨_, rfl⟩
  have bit (i : ℕ) : w.testBit i =
      (occ.testBit (c - 32 + i) && (18446744084446969857 : ℕ).testBit i) := by
    rw [hw]
    change ((occ >>> (c - 32)) &&& 18446744084446969857).testBit i = _
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have b0 := bit 0
  have b31 := bit 31
  have b33 := bit 33
  have b64 := bit 64
  rw [show (18446744084446969857 : ℕ).testBit 0 = true by decide, Bool.and_true] at b0
  rw [show (18446744084446969857 : ℕ).testBit 31 = true by decide, Bool.and_true] at b31
  rw [show (18446744084446969857 : ℕ).testBit 33 = true by decide, Bool.and_true] at b33
  rw [show (18446744084446969857 : ℕ).testBit 64 = true by decide, Bool.and_true] at b64
  rw [show c - 32 + 0 = c - 32 by omega] at b0
  rw [show c - 32 + 31 = c - 1 by omega] at b31
  rw [show c - 32 + 33 = c + 1 by omega] at b33
  rw [show c - 32 + 64 = c + 32 by omega] at b64
  have hz (k : ℕ) (hk : w = k) : (k.testBit 0 = occ.testBit (c - 32)) ∧
      (k.testBit 31 = occ.testBit (c - 1)) ∧ (k.testBit 33 = occ.testBit (c + 1)) ∧
      (k.testBit 64 = occ.testBit (c + 32)) := by subst hk; exact ⟨b0, b31, b33, b64⟩
  have no (k : ℕ) (hk : (k.testBit 0).toNat + (k.testBit 31).toNat + (k.testBit 33).toNat +
      (k.testBit 64).toNat ≥ 3) : Nat.beq w k = false := by
    rw [← Bool.not_eq_true, Nat.beq_eq]
    intro hwk
    obtain ⟨e0, e31, e33, e64⟩ := hz k hwk
    rw [e0, e31, e33, e64] at hk
    rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
      first
        | exact hne rfl
        | (rw [f₁, f₂] at hk
           revert hk
           generalize occ.testBit _ = p
           generalize occ.testBit _ = q
           cases p <;> cases q <;> decide)
  rw [twoFree, force_eq, ← hw]
  simp only [pick_eq]
  rw [no 10737418241 (by decide), no 18446744075857035265 (by decide),
    no 18446744082299486209 (by decide), no 18446744084446969856 (by decide),
    no 18446744084446969857 (by decide)]
  rfl

private theorem inside_iff (c : ℕ) : inside c = true ↔ 32 ≤ c ∧ c ≤ 990 ∧ c % 32 ≠ 0 ∧
    c % 32 ≠ 31 := by
  have e1 : Nat.ble 32 c = decide (32 ≤ c) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]
  have e2 : Nat.ble c 990 = decide (c ≤ 990) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]
  have e3 (r k : ℕ) : Nat.beq r k = decide (r = k) := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]
  have e4 : Nat.mod c 32 = c % 32 := rfl
  rw [inside, force_eq]
  simp only [pick_eq, e1, e2, e3, e4]
  by_cases h1 : 32 ≤ c <;> by_cases h2 : c ≤ 990 <;> by_cases h3 : c % 32 = 0 <;>
    by_cases h4 : c % 32 = 31 <;> simp [h1, h2, h3, h4]

-- The four neighbors of a coded cell.
private theorem nbr_cellOf {c : ℕ} {z : Cell} (hc : inside c = true) (h : Nbr (cellOf c) z) :
    ∃ d, (d = c + 1 ∨ d = c - 1 ∨ d = c + 32 ∨ d = c - 32) ∧ z = cellOf d := by
  obtain ⟨h1, h2, h3, h4⟩ := (inside_iff c).mp hc
  obtain ⟨x, y⟩ := z
  unfold Nbr cellOf at h
  simp only at h
  rcases h with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩
  · exact ⟨c - 1, by omega, Prod.ext (by simp only [cellOf]; omega) (by simp only [cellOf]; omega)⟩
  · exact ⟨c + 1, by omega, Prod.ext (by simp only [cellOf]; omega) (by simp only [cellOf]; omega)⟩
  · exact ⟨c - 32, by omega, Prod.ext (by simp only [cellOf]; omega) (by simp only [cellOf]; omega)⟩
  · exact ⟨c + 32, by omega, Prod.ext (by simp only [cellOf]; omega) (by simp only [cellOf]; omega)⟩

private theorem codeAt_eq (ps i : ℕ) : codeAt ps i = ps / 1024 ^ i % 1024 := rfl

private theorem codeAt_old {ps x len i : ℕ} (hi : i < len) :
    codeAt (ps + x * 1024 ^ len) i = codeAt ps i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [codeAt_eq, codeAt_eq, show x * 1024 ^ (i + k + 1) = 1024 ^ i * (x * 1024 ^ k * 1024) by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_right]

private theorem codeAt_new₁ {ps len d₁ d₂ : ℕ} (hp : ps < 1024 ^ len) (h₁ : d₁ < 1024) :
    codeAt (ps + (d₁ + 1024 * d₂) * 1024 ^ len) len = d₁ := by
  rw [codeAt_eq, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hp, zero_add]
  omega

private theorem codeAt_new₂ {ps len d₁ d₂ : ℕ} (hp : ps < 1024 ^ len) (h₁ : d₁ < 1024)
    (h₂ : d₂ < 1024) : codeAt (ps + (d₁ + 1024 * d₂) * 1024 ^ len) (len + 1) = d₂ := by
  rw [codeAt_eq, pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hp, zero_add]
  omega

private theorem codes_lt {ps len d₁ d₂ : ℕ} (hp : ps < 1024 ^ len) (h₁ : d₁ < 1024)
    (h₂ : d₂ < 1024) : ps + (d₁ + 1024 * d₂) * 1024 ^ len < 1024 ^ (len + 2) := by
  have : (d₁ + 1024 * d₂) + 1 ≤ 1024 * 1024 := by omega
  calc ps + (d₁ + 1024 * d₂) * 1024 ^ len < 1024 ^ len + (d₁ + 1024 * d₂) * 1024 ^ len := by omega
    _ = (d₁ + 1024 * d₂ + 1) * 1024 ^ len := by ring
    _ ≤ (1024 * 1024) * 1024 ^ len := Nat.mul_le_mul_right _ this
    _ = 1024 ^ (len + 2) := by ring

private theorem occupied_new (occ d₁ d₂ d : ℕ) :
    occupied (Nat.lor occ (Nat.lor (Nat.shiftLeft 1 d₁) (Nat.shiftLeft 1 d₂))) d = true ↔
      occupied occ d = true ∨ d = d₁ ∨ d = d₂ := by
  have one (k : ℕ) : (1 <<< k).testBit d = true ↔ d = k := by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
  rw [occupied_iff, occupied_iff]
  change (occ ||| (1 <<< d₁ ||| 1 <<< d₂)).testBit d = true ↔ _
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, one, one]

-- The state `(ps, occ)` of the search describes the vertices with numbers below `len` in the
-- placement `h`. Positions are recorded for the vertices with `nm` only.
private def Track (h : ℕ → Cell) (nm : ℕ → Prop) (len ps occ : ℕ) : Prop :=
  ps < 1024 ^ len ∧ (∀ i < len, nm i → h i = cellOf (codeAt ps i)) ∧
    ∀ d, occupied occ d = true → ∃ i < len, h i = cellOf d

-- The tasks `ts` place the vertices with the numbers `len, len + 1, …`, all of them below `N`, and
-- the placement `h` respects them.
private def Fits (h : ℕ → Cell) (nm : ℕ → Prop) (N : ℕ) : List Task → ℕ → Prop
  | [], _ => True
  | t :: ts, len => t.len = len ∧ t.i < len ∧ nm t.i ∧ len + 1 < N ∧
      (t.ord = false → ¬ nm len ∧ ¬ nm (len + 1)) ∧
      Nbr (h t.i) (h len) ∧ Nbr (h t.i) (h (len + 1)) ∧
      (∀ i ∈ t.pend, i < len + 2 ∧ nm i ∧ ∃ a b, len + 2 ≤ a ∧ a < b ∧ b < N ∧
        Nbr (h i) (h a) ∧ Nbr (h i) (h b)) ∧ Fits h nm N ts (len + 2)

private theorem pendingOk_true {h : ℕ → Cell} {nm : ℕ → Prop} {N len ps occ : ℕ}
    (hinj : ∀ i < N, ∀ j < N, h i = h j → i = j) (hT : Track h nm len ps occ) :
    ∀ l : List ℕ, (∀ i ∈ l, i < len ∧ nm i ∧ ∃ a b, len ≤ a ∧ a < b ∧ b < N ∧
      Nbr (h i) (h a) ∧ Nbr (h i) (h b)) → pendingOk occ ps l = true
  | [], _ => rfl
  | i :: l, hl => by
    have ih := pendingOk_true hinj hT l fun j hj => hl j (List.mem_cons_of_mem _ hj)
    obtain ⟨hi, hn, a, b, ha, hab, hb, na, nb⟩ := hl i List.mem_cons_self
    change pick (force (codeAt ps i) fun c => pick (inside c) (twoFree occ c) true)
      (pendingOk occ ps l) false = true
    rw [force_eq, pick_eq, pick_eq, ih]
    suffices H : inside (codeAt ps i) = true → twoFree occ (codeAt ps i) = true by
      split_ifs <;> simp_all
    intro hin
    rw [hT.2.1 i hi hn] at na nb
    obtain ⟨d₁, hd₁, e₁⟩ := nbr_cellOf hin na
    obtain ⟨d₂, hd₂, e₂⟩ := nbr_cellOf hin nb
    have free (j : ℕ) (hj : len ≤ j) (hjN : j < N) (d : ℕ) (e : h j = cellOf d) :
        occupied occ d = false := by
      rw [← Bool.not_eq_true]
      intro hd
      obtain ⟨k, hk, e'⟩ := hT.2.2 d hd
      have := hinj k (by omega) j hjN (e'.trans e.symm)
      omega
    refine twoFree_of ((inside_iff _).mp hin).1 hd₁ hd₂ ?_ (free a ha (by omega) d₁ e₁)
      (free b (by omega) hb d₂ e₂)
    rintro rfl
    have := hinj a (by omega) b hb (e₁.trans e₂.symm)
    omega

private theorem tryPair_true {occ ps len : ℕ} {pend : List ℕ} {k : ℕ → ℕ → Bool} {d₁ d₂ : ℕ}
    {next : Bool} (ht : tryPair occ ps len pend k d₁ d₂ next = true) : next = true ∧
      (occupied occ d₁ = false → occupied occ d₂ = false →
        pendingOk (Nat.lor occ (Nat.lor (Nat.shiftLeft 1 d₁) (Nat.shiftLeft 1 d₂)))
          (ps + (d₁ + 1024 * d₂) * 1024 ^ len) pend = true →
        k (ps + (d₁ + 1024 * d₂) * 1024 ^ len)
          (Nat.lor occ (Nat.lor (Nat.shiftLeft 1 d₁) (Nat.shiftLeft 1 d₂))) = true) := by
  have e : Nat.add ps (Nat.mul (Nat.add d₁ (Nat.mul 1024 d₂)) (Nat.pow 1024 len)) =
    ps + (d₁ + 1024 * d₂) * 1024 ^ len := rfl
  rw [tryPair] at ht
  simp only [force_eq, pick_eq, e] at ht
  split_ifs at ht with h1 h2 h3 <;> simp_all

-- **The search is exhaustive.** If it succeeds, then every injective placement that respects the
-- tasks passes the test `ok`.
private theorem search_sound {h : ℕ → Cell} {nm : ℕ → Prop} {N : ℕ} {ok : ℕ → ℕ → Bool}
    (hinj : ∀ i < N, ∀ j < N, h i = h j → i = j) : ∀ (ts : List Task) (len ps occ : ℕ),
    Fits h nm N ts len → Track h nm len ps occ → search ok ts ps occ = true →
      ∃ ps' occ', ok ps' occ' = true ∧ Track h nm (len + 2 * ts.length) ps' occ'
  | [], len, ps, occ, _, hT, hs => ⟨ps, occ, hs, hT⟩
  | t :: ts, len, ps, occ, hF, hT, hs => by
    obtain ⟨rfl, hi, hni, hN, hord, n₁, n₂, hpend, hF'⟩ := hF
    have e : search ok (t :: ts) ps occ = pick (inside (codeAt ps t.i)) (
      let c := codeAt ps t.i
      let T := tryPair occ ps t.len t.pend (search ok ts)
      T (c + 1) (c - 1) (T (c + 1) (c + 32) (T (c + 1) (c - 32) (T (c - 1) (c + 32)
        (T (c - 1) (c - 32) (T (c + 32) (c - 32) (pick t.ord (T (c - 1) (c + 1)
          (T (c + 32) (c + 1) (T (c - 32) (c + 1) (T (c + 32) (c - 1) (T (c - 32) (c - 1)
            (T (c - 32) (c + 32) true)))))) true))))))) false := by
      rw [search_cons, placePair]
      simp only [force_eq]
      rfl
    rw [e, pick_eq] at hs
    split_ifs at hs with hin
    have hs' := hs
    clear hs e
    rw [hT.2.1 _ hi hni] at n₁ n₂
    obtain ⟨d₁, hd₁, e₁⟩ := nbr_cellOf hin n₁
    obtain ⟨d₂, hd₂, e₂⟩ := nbr_cellOf hin n₂
    obtain ⟨c1, c2, c3, c4⟩ := (inside_iff _).mp hin
    have hne : d₁ ≠ d₂ := by
      rintro rfl
      have := hinj t.len (by omega) (t.len + 1) hN (e₁.trans e₂.symm)
      omega
    have free (j : ℕ) (hj : t.len ≤ j) (hjN : j < N) (d : ℕ) (e : h j = cellOf d) :
        occupied occ d = false := by
      rw [← Bool.not_eq_true]
      intro hd
      obtain ⟨k, hk, e'⟩ := hT.2.2 d hd
      have := hinj k (by omega) j hjN (e'.trans e.symm)
      omega
    have f₁ := free _ le_rfl (by omega) d₁ e₁
    have f₂ := free _ (by omega) hN d₂ e₂
    -- whichever of the two orders the search tried, it went on from a state that fits
    have go (x y : ℕ) (hxy : (x = d₁ ∧ y = d₂) ∨ (t.ord = false ∧ x = d₂ ∧ y = d₁)) {next : Bool}
        (ht : tryPair occ ps t.len t.pend (search ok ts) x y next = true) :
        ∃ ps' occ', ok ps' occ' = true ∧
          Track h nm (t.len + 2 * (t :: ts).length) ps' occ' := by
      have hx : x < 1024 := by omega
      have hy : y < 1024 := by omega
      have hT' : Track h nm (t.len + 2) (ps + (x + 1024 * y) * 1024 ^ t.len)
          (Nat.lor occ (Nat.lor (Nat.shiftLeft 1 x) (Nat.shiftLeft 1 y))) := by
        refine ⟨codes_lt hT.1 hx hy, fun i hi' hni' => ?_, fun d hd => ?_⟩
        · by_cases hil : i < t.len
          · rw [codeAt_old hil]
            exact hT.2.1 i hil hni'
          · rcases hxy with ⟨rfl, rfl⟩ | ⟨ho, -, -⟩
            · obtain rfl | rfl : i = t.len ∨ i = t.len + 1 := by omega
              · rw [codeAt_new₁ hT.1 hx, e₁]
              · rw [codeAt_new₂ hT.1 hx hy, e₂]
            · obtain rfl | rfl : i = t.len ∨ i = t.len + 1 := by omega
              · exact absurd hni' (hord ho).1
              · exact absurd hni' (hord ho).2
        · rcases (occupied_new _ _ _ _).mp hd with hd | hd | hd
          · obtain ⟨i, hi', e⟩ := hT.2.2 d hd
            exact ⟨i, by omega, e⟩
          · rcases hxy with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
            · exact ⟨t.len, by omega, by rw [e₁, hd]⟩
            · exact ⟨t.len + 1, by omega, by rw [e₂, hd]⟩
          · rcases hxy with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
            · exact ⟨t.len + 1, by omega, by rw [e₂, hd]⟩
            · exact ⟨t.len, by omega, by rw [e₁, hd]⟩
      have hc := pendingOk_true hinj hT' t.pend hpend
      have hk := (tryPair_true ht).2
        (by rcases hxy with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> assumption)
        (by rcases hxy with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> assumption) hc
      have := search_sound hinj ts (t.len + 2) _ _ hF' hT' hk
      rwa [show t.len + 2 + 2 * ts.length = t.len + 2 * (t :: ts).length by
        rw [List.length_cons]; ring] at this
    simp only at hs'
    generalize codeAt ps t.i + 1 = a at *
    generalize codeAt ps t.i - 1 = b at *
    generalize codeAt ps t.i + 32 = n at *
    generalize codeAt ps t.i - 32 = s at *
    have s1 := (tryPair_true hs').1
    have s2 := (tryPair_true s1).1
    have s3 := (tryPair_true s2).1
    have s4 := (tryPair_true s3).1
    have s5 := (tryPair_true s4).1
    have s6 := (tryPair_true s5).1
    rw [pick_eq] at s6
    cases ho : t.ord with
    | false =>
      rcases hd₁ with rfl | rfl | rfl | rfl <;> rcases hd₂ with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hne
          | exact go _ _ (.inl ⟨rfl, rfl⟩) hs'
          | exact go _ _ (.inl ⟨rfl, rfl⟩) s1
          | exact go _ _ (.inl ⟨rfl, rfl⟩) s2
          | exact go _ _ (.inl ⟨rfl, rfl⟩) s3
          | exact go _ _ (.inl ⟨rfl, rfl⟩) s4
          | exact go _ _ (.inl ⟨rfl, rfl⟩) s5
          | exact go _ _ (.inr ⟨ho, rfl, rfl⟩) hs'
          | exact go _ _ (.inr ⟨ho, rfl, rfl⟩) s1
          | exact go _ _ (.inr ⟨ho, rfl, rfl⟩) s2
          | exact go _ _ (.inr ⟨ho, rfl, rfl⟩) s3
          | exact go _ _ (.inr ⟨ho, rfl, rfl⟩) s4
          | exact go _ _ (.inr ⟨ho, rfl, rfl⟩) s5
    | true =>
      rw [ite_eq_left ho] at s6
      have s7 := (tryPair_true s6).1
      have s8 := (tryPair_true s7).1
      have s9 := (tryPair_true s8).1
      have s10 := (tryPair_true s9).1
      have s11 := (tryPair_true s10).1
      rcases hd₁ with rfl | rfl | rfl | rfl <;> rcases hd₂ with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hne
          | exact go _ _ (.inl ⟨rfl, rfl⟩) hs'
          | exact go _ _ (.inl ⟨rfl, rfl⟩) s1
          | exact go _ _ (.inl ⟨rfl, rfl⟩) s2
          | exact go _ _ (.inl ⟨rfl, rfl⟩) s3
          | exact go _ _ (.inl ⟨rfl, rfl⟩) s4
          | exact go _ _ (.inl ⟨rfl, rfl⟩) s5
          | exact go _ _ (.inl ⟨rfl, rfl⟩) s6
          | exact go _ _ (.inl ⟨rfl, rfl⟩) s7
          | exact go _ _ (.inl ⟨rfl, rfl⟩) s8
          | exact go _ _ (.inl ⟨rfl, rfl⟩) s9
          | exact go _ _ (.inl ⟨rfl, rfl⟩) s10
          | exact go _ _ (.inl ⟨rfl, rfl⟩) s11

/-! ### The unit -/

-- Parents of the vertices `0, …, 37` of a unit (`0` is the root).
private def parentList : List ℕ :=
  [0, 0, 1, 1, 0, 4, 5, 5, 4, 8, 9, 10, 10, 9, 13, 13, 15, 8, 17, 18, 19, 19, 18, 22, 22, 24, 17,
    26, 27, 27, 26, 30, 31, 31, 30, 34, 34, 36]

private def parent (r : ℕ) : ℕ := parentList.getD r 0

-- `g` places the tree of units with the attachment list `L` in the grid.
private structure Emb (L : List (ℕ × ℕ)) (g : ℕ → Cell) : Prop where
  inj : ∀ a < 38 * (L.length + 1), ∀ b < 38 * (L.length + 1), g a = g b → a = b
  unit : ∀ q ≤ L.length, ∀ r < 38, r ≠ 0 → Nbr (g (38 * q + parent r)) (g (38 * q + r))
  link : ∀ (q p t : ℕ), L[q]? = some (p, t) → Nbr (g (38 * p + t)) (g (38 * (q + 1)))

-- An attachment list: every unit after the first hangs on a port of an earlier unit, and no port
-- is used twice.
private def Valid (L : List (ℕ × ℕ)) : Prop :=
  L.Nodup ∧ ∀ (q p t : ℕ), L[q]? = some (p, t) → p ≤ q ∧ (t = 15 ∨ t = 24 ∨ t = 36)

-- Search numbering of the vertices around one unit. `(true, r)` is the vertex `r` of the unit and
-- `(false, r)` the vertex `r` of the unit that carries its port `t`; the port has the number `26`,
-- and `36` and `37` are its other two neighbors.
private def around (t : ℕ) : List (Bool × ℕ) :=
  [(true, 8), (true, 17), (true, 4), (true, 9), (true, 0), (true, 5), (true, 6), (true, 7),
    (true, 13), (true, 10), (true, 11), (true, 12), (true, 14), (true, 15), (true, 18), (true, 26),
    (true, 22), (true, 19), (true, 30), (true, 27), (true, 20), (true, 21), (true, 23), (true, 24),
    (true, 28), (true, 29), (false, t), (true, 1), (true, 2), (true, 3), (true, 34), (true, 31),
    (true, 35), (true, 36), (true, 32), (true, 33), (false, parent t), (false, t + 1)]

-- The vertex with the given description.
private def vertex (q p : ℕ) (x : Bool × ℕ) : ℕ := 38 * (if x.1 then q else p) + x.2

-- A static test for adjacency of two described vertices.
private def joined (t : ℕ) (x y : Bool × ℕ) : Bool :=
  (x.1 == y.1 && (parent y.2 == x.2 && y.2 != 0 || parent x.2 == y.2 && x.2 != 0)) ||
    (x == (true, 0) && y == (false, t))

-- First child of a vertex with two children in the search numbering; the other is next.
private def firstChild (i : ℕ) : ℕ :=
  [2, 14, 4, 8, 26, 6, 0, 0, 12, 10, 0, 0, 0, 0, 16, 18, 22, 20, 30, 24, 0, 0, 0, 0, 0, 0, 36, 28,
    0, 0, 32, 34].getD i 0

-- The order in which the search places the children around one unit.
private def tasks : List Task :=
  [⟨0, true, 2, [1, 2, 3]⟩, ⟨2, true, 4, [1, 3, 4, 5]⟩, ⟨5, false, 6, [1, 3, 4]⟩,
    ⟨3, true, 8, [1, 4, 8, 9]⟩, ⟨9, false, 10, [1, 4, 8]⟩, ⟨8, false, 12, [1, 4]⟩,
    ⟨1, true, 14, [4, 14, 15]⟩, ⟨14, true, 16, [4, 15, 16, 17]⟩,
    ⟨15, true, 18, [4, 16, 17, 18, 19]⟩,
    ⟨17, false, 20, [4, 16, 18, 19]⟩, ⟨16, false, 22, [4, 18, 19]⟩, ⟨19, false, 24, [4, 18]⟩,
    ⟨4, true, 26, [18, 26, 27]⟩, ⟨27, false, 28, [18, 26]⟩, ⟨18, true, 30, [26, 30, 31]⟩,
    ⟨30, false, 32, [26, 31]⟩, ⟨31, false, 34, [26]⟩]

-- A static check that the tasks place the vertices in the search numbering.
private def plan : List Task → ℕ → Bool
  | [], _ => true
  | t :: ts, len => decide (t.len = len ∧ t.i < len ∧ firstChild t.i = len ∧ len + 1 < 38 ∧
      (t.ord = true ∨ firstChild len = 0 ∧ firstChild (len + 1) = 0) ∧
      ∀ i ∈ t.pend, i < len + 2 ∧ len + 2 ≤ firstChild i ∧ firstChild i + 1 < 38) &&
        plan ts (len + 2)

private theorem plan_tasks : plan tasks 2 = true := by decide

private theorem fits_of_plan {h : ℕ → Cell} (hk : ∀ i, 0 < firstChild i →
    Nbr (h i) (h (firstChild i)) ∧ Nbr (h i) (h (firstChild i + 1))) :
    ∀ (ts : List Task) (len : ℕ), 0 < len → plan ts len = true →
      Fits h (fun i => 0 < firstChild i) 38 ts len
  | [], _, _, _ => trivial
  | t :: ts, len, h0, hp => by
    rw [plan, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := hp
    have := hk t.i (by omega)
    rw [h3] at this
    refine ⟨h1, h2, by omega, h4, fun ho => ?_, this.1, this.2, fun i hi => ?_,
      fits_of_plan hk ts _ (by omega) h7⟩
    · rcases h5 with h5 | h5
      · rw [ho] at h5
        exact absurd h5 (by decide)
      · omega
    · obtain ⟨e1, e2, e3⟩ := h6 i hi
      exact ⟨e1, by omega, _, _, e2, Nat.lt_succ_self _, e3, hk i (by omega)⟩

private theorem around_ok : ∀ t ∈ [15, 24, 36], (around t).Nodup ∧ (∀ x ∈ around t, x.2 < 38) ∧
    ∀ i < 32, 0 < firstChild i →
      joined t ((around t).getD i (true, 0)) ((around t).getD (firstChild i) (true, 0)) ∧
      joined t ((around t).getD i (true, 0)) ((around t).getD (firstChild i + 1) (true, 0)) := by
  decide

private theorem firstChild_eq_zero {i : ℕ} (hi : 32 ≤ i) : firstChild i = 0 := by
  rw [firstChild, List.getD_eq_default]
  exact hi

private theorem nbr_of_joined {L : List (ℕ × ℕ)} {g : ℕ → Cell} (hg : Emb L g) {q p t : ℕ}
    (hq : L[q]? = some (p, t)) (hp : p ≤ q) {x y : Bool × ℕ} (hx : x.2 < 38) (hy : y.2 < 38)
    (h : joined t x y = true) : Nbr (g (vertex (q + 1) p x)) (g (vertex (q + 1) p y)) := by
  have hlt : q < L.length := (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨bx, rx⟩ := x
  obtain ⟨by', ry⟩ := y
  simp only [joined, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    Prod.mk.injEq] at h
  have hu : (if bx then q + 1 else p) ≤ L.length := by split_ifs <;> omega
  rcases h with ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  · have := hg.unit _ hu ry hy h2
    rwa [h1] at this
  · have := hg.unit _ hu rx hx h2
    rw [h1] at this
    exact this.symm
  · have := hg.link q p ry hq
    simpa [vertex] using this.symm

/-! ### The shape of one unit -/

-- The reflection at the first axis for `s = -1`, and the identity for `s = 1`.
private def mirror (s : ℤ) (c : Cell) : Cell := (c.1, s * c.2)

-- Cells that a unit covers, in its frame. The two variants `j` belong to the two cells `portCell j`
-- of the port on which the unit hangs.
private def ownCells (j : Bool) : List Cell :=
  [(0, 0), (1, 0), (-1, 0), (-2, 0), (-1, -1), (0, -1), (-1, -2), (0, 1), (0, 2), (-1, 1), (-2, 1),
    (-1, 2), (0, 3), (1, 2), (1, -1), (1, -2), (2, -1), (3, -1), (2, -2), (1, -3), (0, -2), (2, 0),
    (3, 0), (2, 1), (1, 1), (2, 2), (4, 0), (3, 1), (5, 0), (4, -1), (4, 1), (3, 2)] ++
    if j then [(-3, 0), (-4, 0), (-3, 1)] else [(-2, -1), (-3, -1), (-2, -2)]

-- The cell of the port on which a unit hangs, in the frame of the unit.
private def portCell (j : Bool) : Cell := if j then (-2, -1) else (-3, 0)

-- Where the ports of a unit may lie, in its frame.
private def portCells (t : ℕ) : List Cell :=
  if t = 15 then [(0, 3), (1, 2), (-1, 2), (-2, 1)]
  else if t = 24 then [(1, -3), (0, -2), (2, -2), (3, -1)]
  else [(5, 0), (4, 1), (4, -1), (3, 2)]

-- The code of a cell, as in `cellOf`.
private def codeOf (c : Cell) : ℕ := (32 * (c.2 + 16) + (c.1 + 16)).toNat

-- The named vertices with the cells they may have in a finished search.
private def shape (j : Bool) : List (ℕ × List Cell) :=
  [(2, [(-1, 0)]), (3, [(0, 1)]), (8, [(0, 2), (-1, 1)]), (14, [(1, -1)]),
    (16, [(1, -2), (2, -1)]), (18, [(3, 0)]), (19, [(2, 1)]), (30, [(4, 0), (3, 1)]),
    (15, [(2, 0)]), (26, [portCell j])]

-- The test at the end of the search: the placement shows the shape `j` or its mirror image.
private def shapeCheck (ps occ : ℕ) : Bool :=
  [(1 : ℤ), -1].any fun s => [false, true].any fun j =>
    ((shape j).all fun x => x.2.any fun c => Nat.beq (codeAt ps x.1) (codeOf (mirror s c))) &&
      (ownCells j).all fun c => occupied occ (codeOf (mirror s c))

private theorem search_shape : search shapeCheck tasks 542224 (Nat.shiftLeft 3 528) = true := by
  decide +kernel

private theorem cellOf_codeOf {c : Cell} (h1 : -16 ≤ c.1 ∧ c.1 ≤ 15) (h2 : -16 ≤ c.2) :
    cellOf (codeOf c) = c := by
  obtain ⟨x, y⟩ := c
  simp only at h1 h2
  exact Prod.ext (by simp only [cellOf, codeOf]; omega) (by simp only [cellOf, codeOf]; omega)

private theorem around_true : ∀ t ∈ [15, 24, 36], ∀ i < 36, i ≠ 26 →
    ((around t).getD i (true, 0)).1 = true ∧ ((around t).getD i (true, 0)).2 ∉ [16, 25, 37] := by
  decide

private theorem ownCells_small : ∀ j : Bool,
    (∀ c ∈ ownCells j, -6 ≤ c.1 ∧ c.1 ≤ 6 ∧ -6 ≤ c.2 ∧ c.2 ≤ 6) ∧
    (∀ x ∈ shape j, x.1 < 36 ∧ 0 < firstChild x.1 ∧
      ∀ c ∈ x.2, -6 ≤ c.1 ∧ c.1 ≤ 6 ∧ -6 ≤ c.2 ∧ c.2 ≤ 6) ∧ portCell j ∉ ownCells j := by
  decide

private theorem near₁ {s : ℤ} (hs : s = 1 ∨ s = -1) {c z : Cell} (hc : c = (0, 2) ∨ c = (-1, 1))
    (h : Nbr (mirror s c) z) (h₁ : z ≠ mirror s (0, 1)) (h₂ : z ≠ mirror s (-1, 0)) :
    ∃ c ∈ portCells 15, z = mirror s c := by
  obtain ⟨x, y⟩ := z
  suffices (x, y) = mirror s (0, 3) ∨ (x, y) = mirror s (1, 2) ∨ (x, y) = mirror s (-1, 2) ∨
      (x, y) = mirror s (-2, 1) by
    rcases this with h | h | h | h <;> exact ⟨_, by decide, h⟩
  unfold mirror Nbr at *
  simp only [ne_eq, Prod.mk.injEq] at *
  rcases hs with rfl | rfl <;> rcases hc with rfl | rfl <;> simp only at * <;> omega

private theorem near₂ {s : ℤ} (hs : s = 1 ∨ s = -1) {c z : Cell} (hc : c = (1, -2) ∨ c = (2, -1))
    (h : Nbr (mirror s c) z) (h₁ : z ≠ mirror s (1, -1)) (h₂ : z ≠ mirror s (2, 0)) :
    ∃ c ∈ portCells 24, z = mirror s c := by
  obtain ⟨x, y⟩ := z
  suffices (x, y) = mirror s (1, -3) ∨ (x, y) = mirror s (0, -2) ∨ (x, y) = mirror s (2, -2) ∨
      (x, y) = mirror s (3, -1) by
    rcases this with h | h | h | h <;> exact ⟨_, by decide, h⟩
  unfold mirror Nbr at *
  simp only [ne_eq, Prod.mk.injEq] at *
  rcases hs with rfl | rfl <;> rcases hc with rfl | rfl <;> simp only at * <;> omega

private theorem near₃ {s : ℤ} (hs : s = 1 ∨ s = -1) {c z : Cell} (hc : c = (4, 0) ∨ c = (3, 1))
    (h : Nbr (mirror s c) z) (h₁ : z ≠ mirror s (3, 0)) (h₂ : z ≠ mirror s (2, 1)) :
    ∃ c ∈ portCells 36, z = mirror s c := by
  obtain ⟨x, y⟩ := z
  suffices (x, y) = mirror s (5, 0) ∨ (x, y) = mirror s (4, 1) ∨ (x, y) = mirror s (4, -1) ∨
      (x, y) = mirror s (3, 2) by
    rcases this with h | h | h | h <;> exact ⟨_, by decide, h⟩
  unfold mirror Nbr at *
  simp only [ne_eq, Prod.mk.injEq] at *
  rcases hs with rfl | rfl <;> rcases hc with rfl | rfl <;> simp only at * <;> omega

-- **The shape of one unit.** Let a unit hang on a port, with its vertices `8` and `17` at `(0, 0)`
-- and `(1, 0)`. Up to a reflection, the unit then covers the cells `ownCells j` for one of the two
-- variants `j`, the port on which it hangs is at `portCell j`, and its own ports lie on the cells
-- `portCells`.
private theorem unit_shape {L : List (ℕ × ℕ)} {g : ℕ → Cell} (hL : Valid L) (hg : Emb L g)
    {q p t : ℕ} (hq : L[q]? = some (p, t)) (h0 : g (38 * (q + 1) + 8) = (0, 0))
    (h1 : g (38 * (q + 1) + 17) = (1, 0)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ j : Bool, g (38 * p + t) = mirror s (portCell j) ∧
      (∀ t' ∈ [15, 24, 36], ∃ c ∈ portCells t', g (38 * (q + 1) + t') = mirror s c) ∧
      ∀ c ∈ ownCells j, ∃ r < 38, r ∉ [16, 25, 37] ∧ g (38 * (q + 1) + r) = mirror s c := by
  obtain ⟨hp, ht⟩ := hL.2 q p t hq
  have hlt : q < L.length := (List.getElem?_eq_some_iff.mp hq).1
  have ht' : t ∈ [15, 24, 36] := by simpa using ht
  obtain ⟨nd, h38, hadj⟩ := around_ok t ht'
  have hlen : (around t).length = 38 := rfl
  have hmem (i : ℕ) (hi : i < 38) : (around t).getD i (true, 0) ∈ around t := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  obtain ⟨h, hh⟩ : ∃ h : ℕ → Cell, h = fun i =>
      g (vertex (q + 1) p ((around t).getD i (true, 0))) := ⟨_, rfl⟩
  have hinj : ∀ i < 38, ∀ j < 38, h i = h j → i = j := by
    intro i hi j hj e
    rw [hh] at e
    have r1 := h38 _ (hmem i hi)
    have r2 := h38 _ (hmem j hj)
    have e' := hg.inj _ (by unfold vertex; split_ifs <;> omega) _
      (by unfold vertex; split_ifs <;> omega) e
    have e'' : (around t).getD i (true, 0) = (around t).getD j (true, 0) := by
      generalize (around t).getD i (true, 0) = x at *
      generalize (around t).getD j (true, 0) = y at *
      obtain ⟨b, r⟩ := x
      obtain ⟨b', r'⟩ := y
      unfold vertex at e'
      simp only at e' r1 r2
      cases b <;> cases b' <;> simp at e' ⊢ <;> omega
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e''
    exact (nd.getElem_inj_iff).mp e''
  have hk : ∀ i, 0 < firstChild i → Nbr (h i) (h (firstChild i)) ∧
      Nbr (h i) (h (firstChild i + 1)) := by
    intro i hi
    have hi' : i < 32 := by
      by_contra hc
      rw [firstChild_eq_zero (by omega)] at hi
      omega
    have hk' : ∀ i < 32, firstChild i + 1 < 38 := by decide
    have := hk' i hi'
    rw [hh]
    exact ⟨nbr_of_joined hg hq hp (h38 _ (hmem _ (by omega))) (h38 _ (hmem _ (by omega)))
      (hadj i hi' hi).1, nbr_of_joined hg hq hp (h38 _ (hmem _ (by omega)))
      (h38 _ (hmem _ (by omega))) (hadj i hi' hi).2⟩
  have hT : Track h (fun i => 0 < firstChild i) 2 542224 (Nat.shiftLeft 3 528) := by
    refine ⟨by norm_num, fun i hi _ => ?_, fun d hd => ?_⟩
    · rw [hh]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact h0.trans (by decide)
      · exact h1.trans (by decide)
    · rw [occupied_iff] at hd
      change (3 <<< 528).testBit d = true at hd
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hd
      obtain ⟨hd1, hd2⟩ := hd
      have h3 : d - 528 < 2 := by
        by_contra hc
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 3 < 2 ^ 2)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hd2
        exact absurd hd2 (by decide)
      rw [hh]
      obtain rfl | rfl : d = 528 ∨ d = 529 := by omega
      · exact ⟨0, by omega, h0.trans (by decide)⟩
      · exact ⟨1, by omega, h1.trans (by decide)⟩
  obtain ⟨ps, occ, hok, hTr⟩ := search_sound hinj tasks 2 _ _
    (fits_of_plan hk tasks 2 (by norm_num) plan_tasks) hT search_shape
  rw [show 2 + 2 * tasks.length = 36 from rfl] at hTr
  simp only [shapeCheck, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at hok
  obtain ⟨s, hs, j, -, hsh, hoc⟩ := hok
  have hs' : s = 1 ∨ s = -1 := by simpa using hs
  obtain ⟨small, small', hport⟩ := ownCells_small j
  have dc (c : Cell) (hc : -6 ≤ c.1 ∧ c.1 ≤ 6 ∧ -6 ≤ c.2 ∧ c.2 ≤ 6) :
      cellOf (codeOf (mirror s c)) = mirror s c := by
    apply cellOf_codeOf <;> unfold mirror <;> rcases hs' with rfl | rfl <;> simp only <;> omega
  have nm (x : ℕ × List Cell) (hx : x ∈ shape j) : ∃ c ∈ x.2, h x.1 = mirror s c := by
    obtain ⟨c, hc, e⟩ := hsh x hx
    obtain ⟨a1, a2, a3⟩ := small' x hx
    refine ⟨c, hc, ?_⟩
    rw [hTr.2.1 x.1 a1 a2, e, dc c (a3 c hc)]
  refine ⟨s, hs', j, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, e⟩ := nm (26, [portCell j]) (by simp [shape])
    rw [List.mem_singleton] at hc
    rw [← hc, ← e, hh]
    rfl
  · have loc (r r' : ℕ) (hr : r < 38) (hr' : r' < 38) (hne : r ≠ r') :
        g (38 * (q + 1) + r) ≠ g (38 * (q + 1) + r') := fun e => by
      have := hg.inj _ (by omega) _ (by omega) e
      omega
    have par (r : ℕ) (hr : r < 38) (h0 : r ≠ 0) :
        Nbr (g (38 * (q + 1) + parent r)) (g (38 * (q + 1) + r)) := hg.unit _ (by omega) r hr h0
    rw [hh] at nm
    intro t' ht''
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht''
    rcases ht'' with rfl | rfl | rfl
    · obtain ⟨c, hc, e⟩ := nm (8, [(0, 2), (-1, 1)]) (by simp [shape])
      obtain ⟨c₁, hc₁, e₁⟩ := nm (3, [(0, 1)]) (by simp [shape])
      obtain ⟨c₂, hc₂, e₂⟩ := nm (2, [(-1, 0)]) (by simp [shape])
      have a : Nbr (g (38 * (q + 1) + 13)) _ := par 15 (by norm_num) (by norm_num)
      rw [show g (38 * (q + 1) + 13) = _ from e] at a
      rw [List.mem_singleton] at hc₁ hc₂
      exact near₁ hs' (by simpa using hc) a
        (by rw [← hc₁, ← e₁]; exact loc 15 9 (by norm_num) (by norm_num) (by norm_num))
        (by rw [← hc₂, ← e₂]; exact loc 15 4 (by norm_num) (by norm_num) (by norm_num))
    · obtain ⟨c, hc, e⟩ := nm (16, [(1, -2), (2, -1)]) (by simp [shape])
      obtain ⟨c₁, hc₁, e₁⟩ := nm (14, [(1, -1)]) (by simp [shape])
      obtain ⟨c₂, hc₂, e₂⟩ := nm (15, [(2, 0)]) (by simp [shape])
      have a : Nbr (g (38 * (q + 1) + 22)) _ := par 24 (by norm_num) (by norm_num)
      rw [show g (38 * (q + 1) + 22) = _ from e] at a
      rw [List.mem_singleton] at hc₁ hc₂
      exact near₂ hs' (by simpa using hc) a
        (by rw [← hc₁, ← e₁]; exact loc 24 18 (by norm_num) (by norm_num) (by norm_num))
        (by rw [← hc₂, ← e₂]; exact loc 24 26 (by norm_num) (by norm_num) (by norm_num))
    · obtain ⟨c, hc, e⟩ := nm (30, [(4, 0), (3, 1)]) (by simp [shape])
      obtain ⟨c₁, hc₁, e₁⟩ := nm (18, [(3, 0)]) (by simp [shape])
      obtain ⟨c₂, hc₂, e₂⟩ := nm (19, [(2, 1)]) (by simp [shape])
      have a : Nbr (g (38 * (q + 1) + 34)) _ := par 36 (by norm_num) (by norm_num)
      rw [show g (38 * (q + 1) + 34) = _ from e] at a
      rw [List.mem_singleton] at hc₁ hc₂
      exact near₃ hs' (by simpa using hc) a
        (by rw [← hc₁, ← e₁]; exact loc 36 30 (by norm_num) (by norm_num) (by norm_num))
        (by rw [← hc₂, ← e₂]; exact loc 36 27 (by norm_num) (by norm_num) (by norm_num))
  · intro c hc
    obtain ⟨i, hi, e⟩ := hTr.2.2 _ (hoc c hc)
    rw [dc c (small c hc)] at e
    have hi26 : i ≠ 26 := by
      rintro rfl
      obtain ⟨c', hc', e'⟩ := nm (26, [portCell j]) (by simp [shape])
      rw [List.mem_singleton] at hc'
      have : c = portCell j := by
        rw [← hc']
        have e2 := e.symm.trans e'
        unfold mirror at e2
        simp only [Prod.mk.injEq] at e2
        exact Prod.ext e2.1 (by rcases hs' with rfl | rfl <;> omega)
      exact hport (this ▸ hc)
    obtain ⟨b1, b2⟩ := around_true t ht' i hi hi26
    refine ⟨_, h38 _ (hmem i (by omega)), b2, ?_⟩
    rw [← e, hh]
    simp only [vertex, b1, ite_true]

/-! ### Frames -/

-- `e` is one of the four unit steps of the grid.
private def IsDir (e : Cell) : Prop := e ∈ [(1, 0), (-1, 0), (0, 1), (0, -1)]

private theorem isDir_iff {e : Cell} : IsDir e ↔ e = (1, 0) ∨ e = (-1, 0) ∨ e = (0, 1) ∨
    e = (0, -1) := by
  simp [IsDir]

-- The frame with origin `p`, first axis `e` and second axis `s` times the left normal of `e`.
private def frame (p e : Cell) (s : ℤ) (c : Cell) : Cell :=
  (p.1 + c.1 * e.1 - s * c.2 * e.2, p.2 + c.1 * e.2 + s * c.2 * e.1)

-- Coordinates in the frame `frame p e s`.
private def unframe (p e : Cell) (s : ℤ) (z : Cell) : Cell :=
  ((z.1 - p.1) * e.1 + (z.2 - p.2) * e.2, s * ((z.2 - p.2) * e.1 - (z.1 - p.1) * e.2))

private theorem unframe_frame {p e : Cell} {s : ℤ} (he : IsDir e) (hs : s = 1 ∨ s = -1) (c : Cell) :
    unframe p e s (frame p e s c) = c := by
  obtain ⟨x, y⟩ := c
  rcases isDir_iff.mp he with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl <;>
    simp [unframe, frame]

private theorem frame_unframe {p e : Cell} {s : ℤ} (he : IsDir e) (hs : s = 1 ∨ s = -1) (z : Cell) :
    frame p e s (unframe p e s z) = z := by
  obtain ⟨x, y⟩ := z
  rcases isDir_iff.mp he with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl <;>
    simp [unframe, frame]

private theorem nbr_unframe {p e : Cell} {s : ℤ} (he : IsDir e) (hs : s = 1 ∨ s = -1) {a b : Cell}
    (h : Nbr a b) : Nbr (unframe p e s a) (unframe p e s b) := by
  unfold Nbr unframe at *
  rcases isDir_iff.mp he with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl <;>
    simp only <;> omega

private theorem nbr_frame {p e : Cell} {s : ℤ} (he : IsDir e) (hs : s = 1 ∨ s = -1) {a b : Cell}
    (h : Nbr a b) : Nbr (frame p e s a) (frame p e s b) := by
  unfold Nbr frame at *
  rcases isDir_iff.mp he with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl <;>
    simp only <;> omega

private theorem emb_unframe {L : List (ℕ × ℕ)} {g : ℕ → Cell} (hg : Emb L g) {p e : Cell} {s : ℤ}
    (he : IsDir e) (hs : s = 1 ∨ s = -1) : Emb L fun v => unframe p e s (g v) where
  inj a ha b hb h := hg.inj a ha b hb (by
    have := congrArg (frame p e s) h
    simpa only [frame_unframe he hs] using this)
  unit q hq r hr h0 := nbr_unframe he hs (hg.unit q hq r hr h0)
  link q p t h := nbr_unframe he hs (hg.link q p t h)

/-! ### Poses -/

-- The unit `u` of the embedding `g` lies in the frame `frame p e s`.
private structure Posed (g : ℕ → Cell) (u : ℕ) (p e : Cell) (s : ℤ) : Prop where
  dir : IsDir e
  sgn : s = 1 ∨ s = -1
  tips : ∀ t ∈ [15, 24, 36], ∃ c ∈ portCells t, g (38 * u + t) = frame p e s c
  own : ∃ j : Bool, ∀ c ∈ ownCells j, ∃ r < 38, r ∉ [16, 25, 37] ∧ g (38 * u + r) = frame p e s c

private theorem frame_mirror (p e : Cell) (s : ℤ) (c : Cell) :
    frame p e 1 (mirror s c) = frame p e s c := by
  simp only [frame, mirror, one_mul]

-- Every unit that hangs on a port has a pose.
private theorem exists_pose {L : List (ℕ × ℕ)} {g : ℕ → Cell} (hL : Valid L) (hg : Emb L g)
    {q p t : ℕ} (hq : L[q]? = some (p, t)) : ∃ c e s j, IsDir e ∧ (s = 1 ∨ s = -1) ∧
      g (38 * p + t) = frame c e s (portCell j) ∧
      (∀ t' ∈ [15, 24, 36], ∃ x ∈ portCells t', g (38 * (q + 1) + t') = frame c e s x) ∧
      ∀ x ∈ ownCells j, ∃ r < 38, r ∉ [16, 25, 37] ∧ g (38 * (q + 1) + r) = frame c e s x := by
  have hlt : q < L.length := (List.getElem?_eq_some_iff.mp hq).1
  have huv : Nbr (g (38 * (q + 1) + 8)) (g (38 * (q + 1) + 17)) :=
    hg.unit (q + 1) (by omega) 17 (by norm_num) (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c, c = g (38 * (q + 1) + 8) := ⟨_, rfl⟩
  obtain ⟨e, hv⟩ : ∃ e : Cell, e = ((g (38 * (q + 1) + 17)).1 - c.1,
    (g (38 * (q + 1) + 17)).2 - c.2) := ⟨_, rfl⟩
  have he : IsDir e := by
    rw [isDir_iff, hv]
    rw [← hc] at huv
    unfold Nbr at huv
    simp only [Prod.mk.injEq]
    omega
  have h1 : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := .inl rfl
  have e0 : unframe c e 1 (g (38 * (q + 1) + 8)) = (0, 0) := by
    rw [← hc]
    simp [unframe]
  have e1 : unframe c e 1 (g (38 * (q + 1) + 17)) = (1, 0) := by
    have : g (38 * (q + 1) + 17) = frame c e 1 (1, 0) := by
      rw [hv]
      exact Prod.ext (by simp [frame]) (by simp [frame])
    rw [this, unframe_frame he h1]
  obtain ⟨s, hs, j, hp, ht, ho⟩ := unit_shape hL (emb_unframe hg (p := c) he h1) hq e0 e1
  have back {v : ℕ} {x : Cell} (h : unframe c e 1 (g v) = mirror s x) : g v = frame c e s x := by
    rw [← frame_mirror, ← h, frame_unframe he h1]
  refine ⟨c, e, s, j, he, hs, back hp, fun t' ht' => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx, h⟩ := ht t' ht'
    exact ⟨x, hx, back h⟩
  · obtain ⟨r, hr, hr', h⟩ := ho x hx
    exact ⟨r, hr, hr', back h⟩

/-! ### Attached units -/

-- Origin and direction, in the frame of a unit, of a unit that hangs on its port `t`.
private def hang (t : ℕ) : Cell × Cell :=
  if t = 15 then ((0, 6), (0, 1)) else if t = 24 then ((1, -6), (0, -1)) else ((8, 0), (1, 0))

-- Cells of the unit in the frame `frame d e s`, as codes.
private def codes (d e : Cell) (s : ℤ) (j : Bool) : List ℕ :=
  (ownCells j).map fun c => codeOf (frame d e s c)

-- The test for a unit in the standard frame and a second one that hangs on its port `t`, which lies
-- at `c`, with the direction `e` and the reflection `s`: the second unit is at the expected place,
-- or the two units overlap, or the port has no free neighbor left.
private def hangCheck (t : ℕ) (j : Bool) (c e : Cell) (s : ℤ) (j' : Bool) : Bool :=
  let o := frame (0, 0) e s (portCell j')
  let d : Cell := (c.1 - o.1, c.2 - o.2)
  let A := codes (0, 0) (1, 0) 1 j
  let B := codes d e s j'
  (d == (hang t).1 && e == (hang t).2) || B.any (fun x => A.any fun y => Nat.beq x y) ||
    [(1, 0), (-1, 0), (0, 1), (0, -1)].all fun (z : Cell) =>
      let k := codeOf (c.1 + z.1, c.2 + z.2)
      A.any (fun y => Nat.beq k y) || B.any fun y => Nat.beq k y

private theorem hangCheck_all : ([15, 24, 36].all fun t => [false, true].all fun j =>
    (portCells t).all fun c => [(1, 0), (-1, 0), (0, 1), (0, -1)].all fun e =>
      [(1 : ℤ), -1].all fun s => [false, true].all fun j' => hangCheck t j c e s j') = true := by
  decide +kernel

-- The cell lies in the coded region or above it, so its code determines it.
private def Small (c : Cell) : Prop := -16 ≤ c.1 ∧ c.1 ≤ 15 ∧ -16 ≤ c.2

private theorem codeOf_inj {a b : Cell} (ha : Small a) (hb : Small b) (h : codeOf a = codeOf b) :
    a = b := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  unfold Small at ha hb
  unfold codeOf at h
  simp only at ha hb h
  exact Prod.ext (by simp only; omega) (by simp only; omega)

private theorem portCells_small : ∀ t ∈ [15, 24, 36], ∀ c ∈ portCells t, -5 ≤ c.1 ∧ c.1 ≤ 5 ∧
    -5 ≤ c.2 ∧ c.2 ≤ 5 := by
  decide

private theorem portCell_small : ∀ j, -3 ≤ (portCell j).1 ∧ (portCell j).1 ≤ 3 ∧
    -3 ≤ (portCell j).2 ∧ (portCell j).2 ≤ 3 := by
  decide

private theorem frame_small {d e c : Cell} {s : ℤ} (he : IsDir e) (hs : s = 1 ∨ s = -1)
    (hd : -8 ≤ d.1 ∧ d.1 ≤ 8 ∧ -8 ≤ d.2 ∧ d.2 ≤ 8) (hc : -6 ≤ c.1 ∧ c.1 ≤ 6 ∧ -6 ≤ c.2 ∧ c.2 ≤ 6) :
    Small (frame d e s c) := by
  unfold Small frame
  rcases isDir_iff.mp he with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl <;>
    simp only <;> omega

-- Composition of frames.
private theorem frame_frame {p e d e' : Cell} {s s' : ℤ} (hs : s = 1 ∨ s = -1) (c : Cell) :
    frame p e s (frame d e' s' c) = frame (frame p e s d) (frame (0, 0) e s e') (s * s') c := by
  rcases hs with rfl | rfl <;>
    exact Prod.ext (by simp only [frame]; ring) (by simp only [frame]; ring)

private theorem isDir_frame {e e' : Cell} {s : ℤ} (he : IsDir e) (he' : IsDir e')
    (hs : s = 1 ∨ s = -1) : IsDir (frame (0, 0) e s e') := by
  rw [isDir_iff] at *
  rcases he with rfl | rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl | rfl <;>
    rcases hs with rfl | rfl <;> simp [frame]

private theorem frame_id (c : Cell) : frame (0, 0) (1, 0) 1 c = c := by simp [frame]

-- **Units are attached in a rigid way.** A unit that hangs on the port `t` of a unit in the frame
-- `frame p e s` lies at the place `hang t` of that frame, up to its own reflection.
private theorem posed_child {L : List (ℕ × ℕ)} {g : ℕ → Cell} (hL : Valid L) (hg : Emb L g)
    {q u t : ℕ} (hq : L[q]? = some (u, t)) {p e : Cell} {s : ℤ} (hP : Posed g u p e s) :
    ∃ s', Posed g (q + 1) (frame p e s (hang t).1) (frame (0, 0) e s (hang t).2) s' := by
  obtain ⟨hu, ht⟩ := hL.2 q u t hq
  have hlt : q < L.length := (List.getElem?_eq_some_iff.mp hq).1
  have ht' : t ∈ [15, 24, 36] := by simpa using ht
  obtain ⟨he, hs, tips, j, own⟩ := hP
  have hh := emb_unframe hg (p := p) he hs
  obtain ⟨d, e', s', j', he', hs', hport, tips', own'⟩ := exists_pose hL hh hq
  -- the parent in its own frame
  obtain ⟨c, hc, htip⟩ := tips t ht'
  have htip' : unframe p e s (g (38 * u + t)) = c := by rw [htip, unframe_frame he hs]
  have hown (x : Cell) (hx : x ∈ ownCells j) :
      ∃ r < 38, r ∉ [16, 25, 37] ∧ unframe p e s (g (38 * u + r)) = x := by
    obtain ⟨r, hr, hr', h⟩ := own x hx
    exact ⟨r, hr, hr', by rw [h, unframe_frame he hs]⟩
  rw [htip'] at hport
  have hd : d = (c.1 - (frame (0, 0) e' s' (portCell j')).1,
      c.2 - (frame (0, 0) e' s' (portCell j')).2) := by
    rw [hport]
    exact Prod.ext (by simp only [frame]; ring) (by simp only [frame]; ring)
  have key := hangCheck_all
  simp only [List.all_eq_true] at key
  have key := key t ht' j (by cases j <;> simp) c hc e' he' s' (by simpa using hs') j'
    (by cases j' <;> simp)
  simp only [hangCheck, ← hd, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
    List.all_eq_true, Nat.beq_eq, codes, List.mem_map, exists_exists_and_eq_and, frame_id] at key
  have hcs := portCells_small t ht' c hc
  have hds : -8 ≤ d.1 ∧ d.1 ≤ 8 ∧ -8 ≤ d.2 ∧ d.2 ≤ 8 := by
    have := portCell_small j'
    rw [hd]
    unfold frame
    rcases isDir_iff.mp he' with rfl | rfl | rfl | rfl <;> rcases hs' with rfl | rfl <;>
      simp only <;> omega
  have sm (x : Cell) (hx : x ∈ ownCells j) : Small x := by
    have := (ownCells_small j).1 x hx
    unfold Small
    omega
  have sm' (x : Cell) (hx : x ∈ ownCells j') : Small (frame d e' s' x) :=
    frame_small he' hs' hds ((ownCells_small j').1 x hx)
  -- vertices in different places
  have clash (a b : ℕ) (ha : a < 38 * (L.length + 1)) (hb : b < 38 * (L.length + 1)) (hab : a ≠ b)
      (h : unframe p e s (g a) = unframe p e s (g b)) : False := hab (hh.inj a ha b hb h)
  rcases key with (⟨e1, e2⟩ | ⟨x, hx, y, hy, h⟩) | hblock
  · refine ⟨s * s', isDir_frame he (e2 ▸ he') hs, ?_, fun t' ht'' => ?_, j', fun x hx => ?_⟩
    · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp
    · obtain ⟨x, hx, h⟩ := tips' t' ht''
      refine ⟨x, hx, ?_⟩
      rw [← e1, ← e2, ← frame_frame hs, ← h, frame_unframe he hs]
    · obtain ⟨r, hr, hr', h⟩ := own' x hx
      refine ⟨r, hr, hr', ?_⟩
      rw [← e1, ← e2, ← frame_frame hs, ← h, frame_unframe he hs]
  · exfalso
    obtain ⟨r, hr, -, h1⟩ := own' x hx
    obtain ⟨r', hr', -, h2⟩ := hown y hy
    have := codeOf_inj (sm' x hx) (sm y hy) h
    exact clash (38 * (q + 1) + r) (38 * u + r') (by omega) (by omega) (by omega)
      (h1.trans (this.trans h2.symm))
  · exfalso
    have hleaf : Nbr (unframe p e s (g (38 * u + t))) (unframe p e s (g (38 * u + (t + 1)))) := by
      have := hh.unit u (by omega) (t + 1) (by omega) (by omega)
      rwa [show parent (t + 1) = t by rcases ht with rfl | rfl | rfl <;> rfl] at this
    rw [htip'] at hleaf
    obtain ⟨z, hz, hz'⟩ : ∃ z ∈ [((1 : ℤ), (0 : ℤ)), (-1, 0), (0, 1), (0, -1)],
        unframe p e s (g (38 * u + (t + 1))) = (c.1 + z.1, c.2 + z.2) := by
      generalize unframe p e s (g (38 * u + (t + 1))) = z at hleaf
      obtain ⟨x, y⟩ := z
      unfold Nbr at hleaf
      simp only at hleaf
      rcases hleaf with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · exact ⟨(-1, 0), by simp, Prod.ext (by simp only; omega) (by simp only; omega)⟩
      · exact ⟨(1, 0), by simp, Prod.ext (by simp only; omega) (by simp only; omega)⟩
      · exact ⟨(0, -1), by simp, Prod.ext (by simp only; omega) (by simp only; omega)⟩
      · exact ⟨(0, 1), by simp, Prod.ext (by simp only; omega) (by simp only; omega)⟩
    have hzs : Small (c.1 + z.1, c.2 + z.2) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      unfold Small
      rcases hz with rfl | rfl | rfl | rfl <;> simp only <;> omega
    have ht37 : t + 1 < 38 ∧ t + 1 ∈ [16, 25, 37] := by
      rcases ht with rfl | rfl | rfl <;> decide
    rcases hblock z hz with ⟨y, hy, h⟩ | ⟨x, hx, h⟩
    · obtain ⟨r, hr, hr', h2⟩ := hown y hy
      refine clash (38 * u + (t + 1)) (38 * u + r) (by omega) (by omega) ?_
        (hz'.trans ((codeOf_inj hzs (sm y hy) h).trans h2.symm))
      intro h3
      exact hr' ((by omega : t + 1 = r) ▸ ht37.2)
    · obtain ⟨r, hr, -, h1⟩ := own' x hx
      exact clash (38 * u + (t + 1)) (38 * (q + 1) + r) (by omega) (by omega) (by omega)
        (hz'.trans ((codeOf_inj hzs (sm' x hx) h).trans h1.symm))

/-! ### Facing flags -/

private theorem facing_check : ([15, 16, 17].all fun D => [(-1 : ℤ), 0, 1].all fun y =>
    [(1 : ℤ), -1].all fun s => [(1 : ℤ), -1].all fun s' => [false, true].all fun j =>
      [false, true].all fun j' =>
      let A := codes (0, 0) (1, 0) s j
      (codes (D - 12, y) (-1, 0) s' j').any fun x => A.any fun z => Nat.beq x z) = true := by
  decide +kernel

-- Two units that hang on parallel lines at a distance of `15`, `16` or `17` and point at each other
-- overlap, if their heights differ by at most `1`.
private theorem facing {L : List (ℕ × ℕ)} {g : ℕ → Cell} (hg : Emb L g) {u u' : ℕ}
    (hu : u ≤ L.length) (hu' : u' ≤ L.length) (hne : u ≠ u') {x y x' y' s s' : ℤ}
    (h : Posed g u (x + 6, y) (1, 0) s) (h' : Posed g u' (x' - 6, y') (-1, 0) s')
    (hx : 15 ≤ x' - x ∧ x' - x ≤ 17) (hy : -1 ≤ y' - y ∧ y' - y ≤ 1) : False := by
  obtain ⟨he, hs, -, j, own⟩ := h
  obtain ⟨he', hs', -, j', own'⟩ := h'
  have key := facing_check
  simp only [List.all_eq_true] at key
  have key := key (x' - x) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (y' - y) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) s
    (by simpa using hs) s' (by simpa using hs') j (by cases j <;> simp) j' (by cases j' <;> simp)
  simp only [List.any_eq_true, Nat.beq_eq, codes, List.mem_map, exists_exists_and_eq_and] at key
  obtain ⟨c', hc', c, hc, e⟩ := key
  have small := (ownCells_small j).1 c hc
  have small' := (ownCells_small j').1 c' hc'
  have := codeOf_inj (frame_small he' hs' (d := (x' - x - 12, y' - y))
    (by simp only; omega) small') (frame_small he hs (d := (0, 0)) (by simp) small) e
  obtain ⟨r, hr, -, h1⟩ := own c hc
  obtain ⟨r', hr', -, h2⟩ := own' c' hc'
  have h3 : g (38 * u + r) = g (38 * u' + r') := by
    rw [h1, h2]
    unfold frame at this ⊢
    simp only [Prod.mk.injEq] at this ⊢
    omega
  have := hg.inj _ (by omega) _ (by omega) h3
  omega

/-! ### The layout -/

-- The unit at height `j` of the bar for the literal `(c, b)`.
private def bar (K m c : ℕ) (b : Bool) (j : ℕ) : ℕ :=
  2 * K + (2 * c + if b then 0 else 1) * (m + 1) + j

-- The port of a spine unit that carries the bar for the literal `(c, b)`.
private def portOf (b : Bool) : ℕ := if b then 15 else 24

-- The units of one bar: the first one hangs on the spine.
private def barList (K m c : ℕ) (b : Bool) : List (ℕ × ℕ) :=
  (2 * c + 1, portOf b) :: (List.range m).map fun j => (bar K m c b j, 36)

-- The first and the last column.
private def isEnd (K c : ℕ) : Bool := decide (c = 0) || decide (c + 1 = K)

-- The flags at the bar for the literal `(c, b)` in the row `j`: two in the first and in the last
-- column, and elsewhere one if the literal is absent from the row (`lit j c b = false`).
private def flagList (K m : ℕ) (lit : ℕ → ℕ → Bool → Bool) (j c : ℕ) (b : Bool) : List (ℕ × ℕ) :=
  (if isEnd K c || !lit j c b then [(bar K m c b (j + 1), 15)] else []) ++
    if isEnd K c then [(bar K m c b (j + 1), 24)] else []

-- The attachment list with `K` columns and `m` rows: the spine, the bars and the flags.
private def layout (K m : ℕ) (lit : ℕ → ℕ → Bool → Bool) : List (ℕ × ℕ) :=
  (List.range (2 * K - 1)).map (fun k => (k, 36)) ++
    ((List.range K).flatMap fun c => barList K m c true ++ barList K m c false) ++
    (List.range m).flatMap fun j => (List.range K).flatMap fun c =>
      flagList K m lit j c true ++ flagList K m lit j c false

private theorem getElem?_flatMap_range {α : Type} (f : ℕ → List α) (n : ℕ)
    (hf : ∀ i, (f i).length = n) :
    ∀ (K c j : ℕ), c < K → j < n → ((List.range K).flatMap f)[c * n + j]? = (f c)[j]?
  | 0, c, j, hc, _ => absurd hc (by omega)
  | K + 1, c, j, hc, hj => by
    have hlen := List.length_flatMap_range K n f fun i _ => hf i
    rw [List.range_succ, List.flatMap_append]
    by_cases h : c < K
    · rw [List.getElem?_append_left, getElem?_flatMap_range f n hf K c j h hj]
      rw [hlen]
      calc c * n + j < (c + 1) * n := by rw [Nat.add_mul]; omega
        _ ≤ K * n := Nat.mul_le_mul_right _ h
    · obtain rfl : c = K := by omega
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
      simp

section Layout

variable {K m : ℕ} {lit : ℕ → ℕ → Bool → Bool}

private theorem layout_spine {k : ℕ} (hk : k < 2 * K - 1) :
    (layout K m lit)[k]? = some (k, 36) := by
  rw [layout, List.append_assoc, List.getElem?_append_left (by simpa using hk)]
  simp [hk]

private theorem barList_length (c : ℕ) (b : Bool) : (barList K m c b).length = m + 1 := by
  simp [barList]

private theorem column_length (c : ℕ) :
    (barList K m c true ++ barList K m c false).length = 2 * (m + 1) := by
  rw [List.length_append, barList_length, barList_length, two_mul]

private theorem bars_length : ((List.range K).flatMap fun c => barList K m c true ++
    barList K m c false).length = K * (2 * (m + 1)) :=
  List.length_flatMap_range K _ _ fun c _ => column_length c

private theorem layout_bar {c j : ℕ} {b : Bool} (hc : c < K) (hj : j ≤ m) :
    (layout K m lit)[bar K m c b j - 1]? = (barList K m c b)[j]? := by
  have hi : bar K m c b j - 1 = (2 * K - 1) + (c * (2 * (m + 1)) +
      ((if b then 0 else m + 1) + j)) := by
    unfold bar
    cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> ring_nf <;> omega
  have hlt : c * (2 * (m + 1)) + ((if b then 0 else m + 1) + j) < K * (2 * (m + 1)) := by
    calc c * (2 * (m + 1)) + ((if b then 0 else m + 1) + j) < (c + 1) * (2 * (m + 1)) := by
          rw [Nat.add_mul]; split_ifs <;> omega
      _ ≤ K * (2 * (m + 1)) := Nat.mul_le_mul_right _ hc
  rw [layout, List.getElem?_append_left (by
    rw [List.length_append, List.length_map, List.length_range, bars_length, hi]; omega),
    List.getElem?_append_right (by rw [List.length_map, List.length_range, hi]; omega),
    List.length_map, List.length_range, hi, Nat.add_sub_cancel_left,
    getElem?_flatMap_range _ _ column_length K c _ hc (by split_ifs <;> omega)]
  cases b
  · rw [List.getElem?_append_right (by rw [barList_length]; simp)]
    congr 1
    rw [barList_length]; simp
  · rw [List.getElem?_append_left (by rw [barList_length]; simp; omega)]
    simp

private theorem layout_bar_zero {c : ℕ} {b : Bool} (hc : c < K) :
    (layout K m lit)[bar K m c b 0 - 1]? = some (2 * c + 1, portOf b) := by
  rw [layout_bar hc (Nat.zero_le _)]; rfl

private theorem layout_bar_succ {c j : ℕ} {b : Bool} (hc : c < K) (hj : j < m) :
    (layout K m lit)[bar K m c b (j + 1) - 1]? = some (bar K m c b j, 36) := by
  rw [layout_bar hc hj]; simp [barList, hj]

private theorem layout_flag {j c : ℕ} {b : Bool} (hj : j < m) (hc : c < K) {x : ℕ × ℕ}
    (hx : x ∈ flagList K m lit j c b) : ∃ q : ℕ, (layout K m lit)[q]? = some x := by
  rw [← List.mem_iff_getElem?, layout, List.mem_append]
  right
  rw [List.mem_flatMap]
  refine ⟨j, List.mem_range.mpr hj, List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, ?_⟩⟩
  cases b
  · exact List.mem_append_right _ hx
  · exact List.mem_append_left _ hx

variable {g : ℕ → Cell}

private theorem length_le {L : List (ℕ × ℕ)} {q : ℕ} {x : ℕ × ℕ} (h : L[q]? = some x) :
    q + 1 ≤ L.length :=
  (List.getElem?_eq_some_iff.mp h).1

-- `posed_child` with the new frame computed.
private theorem posed_child' {L : List (ℕ × ℕ)} (hL : Valid L) (hg : Emb L g) {q u t : ℕ}
    (hq : L[q]? = some (u, t)) {p e p' e' : Cell} {s : ℤ} (hP : Posed g u p e s)
    (h1 : frame p e s (hang t).1 = p') (h2 : frame (0, 0) e s (hang t).2 = e') :
    ∃ s', Posed g (q + 1) p' e' s' := by
  subst h1 h2
  exact posed_child hL hg hq hP

private theorem hang₁ : hang 15 = ((0, 6), (0, 1)) := rfl

private theorem hang₂ : hang 24 = ((1, -6), (0, -1)) := rfl

private theorem posed_spine (hL : Valid (layout K m lit)) (hg : Emb (layout K m lit) g)
    (h1 : ∃ s, Posed g 1 (0, 0) (1, 0) s) :
    ∀ k < 2 * K - 1, ∃ s, Posed g (k + 1) (8 * k, 0) (1, 0) s
  | 0, _ => by simpa using h1
  | k + 1, hk => by
    obtain ⟨s, h⟩ := posed_spine hL hg h1 k (by omega)
    refine posed_child' hL hg (layout_spine hk) h ?_ ?_
    · simp only [hang, frame]
      norm_num
      ring
    · simp [hang, frame]

-- The first coordinate of the bar for the literal `(c, b)`, if the unit `1` has its origin at
-- `(0, 0)` and the spine runs to the right.
private def col (c : ℕ) (b : Bool) : ℤ := 16 * c + if b then 0 else 1

private theorem posed_bar (hL : Valid (layout K m lit)) (hg : Emb (layout K m lit) g) {c : ℕ}
    (hc : c < K) {s : ℤ} (h : Posed g (2 * c + 1) (16 * c, 0) (1, 0) s) (b : Bool) {τ : ℤ}
    (hτ : τ = if b then s else -s) : ∀ j ≤ m,
      ∃ s', Posed g (bar K m c b j) (col c b, τ * (6 + 8 * j)) (0, τ) s'
  | 0, _ => by
    have := posed_child' hL hg (layout_bar_zero (m := m) (lit := lit) (b := b) hc) h
      (p' := (col c b, τ * (6 + 8 * (0 : ℕ)))) (e' := (0, τ))
      (by cases b <;> simp [hang, portOf, frame, hτ, col])
      (by cases b <;> simp [hang, portOf, frame, hτ])
    rwa [Nat.sub_add_cancel (by unfold bar; omega)] at this
  | j + 1, hj => by
    obtain ⟨s', h'⟩ := posed_bar hL hg hc h b hτ j (by omega)
    have := posed_child' hL hg (layout_bar_succ (m := m) (lit := lit) (b := b) hc hj) h'
      (p' := (col c b, τ * (6 + 8 * ((j + 1 : ℕ) : ℤ)))) (e' := (0, τ))
      (by simp [hang, frame]; ring) (by simp [hang, frame])
    rwa [Nat.sub_add_cancel (by unfold bar; omega)] at this

-- A flag at the bar for `(c, b)` in the row `j`, on the side `τ` of the spine, that points to the
-- right if `d = 1` and to the left if `d = -1`.
private def Flag (K m : ℕ) (lit : ℕ → ℕ → Bool → Bool) (g : ℕ → Cell) (j c : ℕ) (b : Bool)
    (τ d : ℤ) : Prop :=
  ∃ (q t : ℕ) (y s : ℤ), (layout K m lit)[q]? = some (bar K m c b (j + 1), t) ∧
    (y = τ * (14 + 8 * j) ∨ y = τ * (14 + 8 * j) + τ) ∧
    Posed g (q + 1) (col c b + 6 * d, y) (d, 0) s

private theorem flags (hL : Valid (layout K m lit)) (hg : Emb (layout K m lit) g) {c j : ℕ}
    (hc : c < K) (hj : j < m) {b : Bool} {τ s : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (h : Posed g (bar K m c b (j + 1)) (col c b, τ * (6 + 8 * ((j + 1 : ℕ) : ℤ))) (0, τ) s) :
    ((isEnd K c || !lit j c b) = true → Flag K m lit g j c b τ 1 ∨ Flag K m lit g j c b τ (-1)) ∧
      (isEnd K c = true → Flag K m lit g j c b τ 1 ∧ Flag K m lit g j c b τ (-1)) := by
  have A (hf : (isEnd K c || !lit j c b) = true) : Flag K m lit g j c b τ (-(s * τ)) := by
    obtain ⟨q, hq⟩ := layout_flag (lit := lit) hj hc (x := (bar K m c b (j + 1), 15)) (b := b)
      (by simp [flagList, hf])
    obtain ⟨s', h'⟩ := posed_child' hL hg hq h
      (p' := (col c b + 6 * -(s * τ), τ * (14 + 8 * j))) (e' := (-(s * τ), 0))
      (Prod.ext (by simp only [hang₁, frame]; ring) (by simp only [hang₁, frame]; push_cast; ring))
      (by simp [hang, frame])
    exact ⟨q, 15, _, s', hq, .inl rfl, h'⟩
  have B (hf : isEnd K c = true) : Flag K m lit g j c b τ (s * τ) := by
    obtain ⟨q, hq⟩ := layout_flag (lit := lit) hj hc (x := (bar K m c b (j + 1), 24)) (b := b)
      (by simp [flagList, hf])
    obtain ⟨s', h'⟩ := posed_child' hL hg hq h
      (p' := (col c b + 6 * (s * τ), τ * (14 + 8 * j) + τ)) (e' := (s * τ, 0))
      (Prod.ext (by simp only [hang₂, frame]; ring) (by simp only [hang₂, frame]; push_cast; ring))
      (by simp [hang, frame])
    exact ⟨q, 24, _, s', hq, .inr rfl, h'⟩
  have hs := h.sgn
  constructor
  · intro hf
    have := A hf
    rcases hs with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num at this <;> tauto
  · intro hf
    have h1 := A (by simp [hf])
    have h2 := B hf
    rcases hs with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num at h1 h2 <;> tauto

-- Neighboring bars cannot have flags that point at each other.
private theorem flags_clash (hg : Emb (layout K m lit) g) {c j : ℕ} {b b' : Bool} {τ : ℤ}
    (hτ : τ = 1 ∨ τ = -1) (h : Flag K m lit g j c b τ 1) (h' : Flag K m lit g j (c + 1) b' τ (-1)) :
    False := by
  obtain ⟨q, t, y, s, hq, hy, h⟩ := h
  obtain ⟨q', t', y', s', hq', hy', h'⟩ := h'
  refine facing hg (length_le hq) (length_le hq') ?_ (x := col c b) (y := y) (x' := col (c + 1) b')
    (y' := y') (by simpa using h) (by simpa [sub_eq_add_neg] using h') ?_ ?_
  · intro e
    obtain rfl : q = q' := by omega
    rw [hq] at hq'
    have := (Prod.mk.inj (Option.some.inj hq')).1
    unfold bar at this
    have h1 : (2 * c + if b then 0 else 1) * (m + 1) =
        (2 * (c + 1) + if b' then 0 else 1) * (m + 1) := by
      omega
    have h2 := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) h1
    split_ifs at h2 <;> omega
  · unfold col
    push_cast
    split_ifs <;> omega
  · rcases hτ with rfl | rfl <;> omega

-- `exists_signs` for an embedding with the unit `1` in the standard frame.
private theorem exists_signs_aux (hK : 2 ≤ K) (hL : Valid (layout K m lit))
    (hg : Emb (layout K m lit) g) (h1 : ∃ s, Posed g 1 (0, 0) (1, 0) s) :
    ∃ σ : ℕ → Bool, ∀ j < m, ∀ up : Bool, ∃ c, 0 < c ∧ c + 1 < K ∧ lit j c (σ c == up) = true := by
  have hS : ∀ c, ∃ s : ℤ, c < K → Posed g (2 * c + 1) (16 * c, 0) (1, 0) s := by
    intro c
    by_cases hc : c < K
    · obtain ⟨s, hs⟩ := posed_spine hL hg h1 (2 * c) (by omega)
      refine ⟨s, fun _ => ?_⟩
      rwa [show (8 * ((2 * c : ℕ) : ℤ)) = 16 * c by push_cast; ring] at hs
    · exact ⟨0, fun h => absurd h hc⟩
  choose S hS using hS
  refine ⟨fun c => decide (S c = 1), fun j hj up => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤ, τ = if up then 1 else -1 := ⟨_, rfl⟩
  have hτ' : τ = 1 ∨ τ = -1 := by cases up <;> simp [hτ]
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → Bool, β = fun c => decide (S c = 1) == up := ⟨_, rfl⟩
  have hbar (c : ℕ) (hc : c < K) : ((isEnd K c || !lit j c (β c)) = true →
      Flag K m lit g j c (β c) τ 1 ∨ Flag K m lit g j c (β c) τ (-1)) ∧
        (isEnd K c = true → Flag K m lit g j c (β c) τ 1 ∧ Flag K m lit g j c (β c) τ (-1)) := by
    have hs := (hS c hc).sgn
    obtain ⟨s', h'⟩ := posed_bar hL hg hc (hS c hc) (β c) (τ := τ) (by
      rw [hβ, hτ]
      rcases hs with h | h <;> cases up <;> simp [h]) (j + 1) hj
    exact flags hL hg hc hj hτ' h'
  have hR : ∀ c, c + 1 < K → Flag K m lit g j c (β c) τ 1 := by
    intro c
    induction c with
    | zero => exact fun hc => ((hbar 0 (by omega)).2 (by simp [isEnd])).1
    | succ c ih =>
      intro hc
      have hf : (isEnd K (c + 1) || !lit j (c + 1) (β (c + 1))) = true := by
        have := hno (c + 1) (by omega) hc
        rw [hβ]
        simp only [Bool.not_eq_true] at this
        simp [this]
      rcases (hbar (c + 1) (by omega)).1 hf with h | h
      · exact h
      · exact (flags_clash hg hτ' (ih (by omega)) h).elim
  obtain ⟨c, rfl⟩ : ∃ c, K = c + 2 := ⟨K - 2, by omega⟩
  exact flags_clash hg hτ' (hR c (by omega)) ((hbar (c + 1) (by omega)).2 (by simp [isEnd])).2

-- **From the grid to signs.** An embedding of the layout gives every column a sign, and in every
-- row both sides of the spine have an inner column whose literal on that side is present.
private theorem exists_signs (hK : 2 ≤ K) (hL : Valid (layout K m lit))
    (hg : Emb (layout K m lit) g) :
    ∃ σ : ℕ → Bool, ∀ j < m, ∀ up : Bool, ∃ c, 0 < c ∧ c + 1 < K ∧ lit j c (σ c == up) = true := by
  obtain ⟨p, e, s, j, he, hs, -, ht, ho⟩ := exists_pose hL hg (layout_spine (k := 0) (by omega))
  refine exists_signs_aux hK hL (emb_unframe hg (p := p) he hs) ⟨1, isDir_iff.mpr (.inl rfl),
    .inl rfl, ?_, j, ?_⟩
  · intro t ht'
    obtain ⟨c, hc, h⟩ := ht t ht'
    exact ⟨c, hc, by rw [show 38 * 1 + t = 38 * (0 + 1) + t from rfl, h, unframe_frame he hs,
      frame_id]⟩
  · intro c hc
    obtain ⟨r, hr, hr', h⟩ := ho c hc
    exact ⟨r, hr, hr', by
      rw [show 38 * 1 + r = 38 * (0 + 1) + r from rfl, h, unframe_frame he hs, frame_id]⟩

/-! ### Placing a tree of units -/

-- The standard shape of a unit. The leaves at its ports lie away from the units that hang there;
-- `k₁`, `k₂`, `k₃` are the relative reflections of those units. The last three cells are the places
-- of the vertices `2` of those units.
private def stdCells (k₁ k₂ k₃ : ℤ) : List Cell :=
  [(-2, 0), (-2, -1), (-3, -1), (-2, -2), (-1, 0), (-1, -1), (0, -1), (-1, -2), (0, 0), (0, 1),
    (-1, 1), (-2, 1), (-1, 2), (0, 2), (1, 2), (0, 3), (-k₁, 3), (1, 0), (1, -1), (2, -1), (3, -1),
    (2, -2), (1, -2), (0, -2), (1, -3), (1 + k₂, -3), (2, 0), (2, 1), (1, 1), (2, 2), (3, 0),
    (3, 1), (4, 1), (3, 2), (4, 0), (4, -1), (5, 0), (5, k₃), (k₁, 3), (1 - k₂, -3), (5, -k₃)]

private def stdCell (k₁ k₂ k₃ : ℤ) (i : ℕ) : Cell := (stdCells k₁ k₂ k₃).getD i (0, 0)

private theorem stdCells_ok : ∀ k₁ ∈ [(1 : ℤ), -1], ∀ k₂ ∈ [(1 : ℤ), -1], ∀ k₃ ∈ [(1 : ℤ), -1],
    (stdCells k₁ k₂ k₃).Nodup ∧
      (∀ r < 38, r ≠ 0 → Nbr (stdCell k₁ k₂ k₃ (parent r)) (stdCell k₁ k₂ k₃ r)) ∧
      ∀ i < 41, -3 ≤ (stdCell k₁ k₂ k₃ i).1 ∧ (i ≠ 2 → -2 ≤ (stdCell k₁ k₂ k₃ i).1) ∧
        (stdCell k₁ k₂ k₃ i).1 ≤ 5 ∧ -3 ≤ (stdCell k₁ k₂ k₃ i).2 ∧ (stdCell k₁ k₂ k₃ i).2 ≤ 3 := by
  decide

-- The box of the unit `q`, in its frame. The box of the unit `0` is one column larger.
private def Box (q : ℕ) (c : Cell) : Prop :=
  -3 ≤ c.1 ∧ (q ≠ 0 → -2 ≤ c.1) ∧ c.1 ≤ 5 ∧ -3 ≤ c.2 ∧ c.2 ≤ 3

-- **Placing the units.** Frames that fit the attachment list and in which the boxes of different
-- units are disjoint give an embedding.
private theorem exists_emb {L : List (ℕ × ℕ)} (hL : Valid L) {P E : ℕ → Cell} {S : ℕ → ℤ}
    (hE : ∀ q ≤ L.length, IsDir (E q)) (hS : ∀ q, S q = 1 ∨ S q = -1)
    (hstep : ∀ (q u t : ℕ), L[q]? = some (u, t) → P (q + 1) = frame (P u) (E u) (S u) (hang t).1 ∧
      E (q + 1) = frame (0, 0) (E u) (S u) (hang t).2)
    (hbox : ∀ q ≤ L.length, ∀ q' ≤ L.length, ∀ c c', Box q c → Box q' c' →
      frame (P q) (E q) (S q) c = frame (P q') (E q') (S q') c' → q = q') : ∃ g, Emb L g := by
  -- the reflection of the unit at a port, relative to the unit that carries the port
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℕ → ℤ, κ = fun u t => S u * S (L.idxOf (u, t) + 1) := ⟨_, rfl⟩
  have hk (u t : ℕ) : κ u t = 1 ∨ κ u t = -1 := by
    rw [hκ]
    rcases hS u with h | h <;> rcases hS (L.idxOf (u, t) + 1) with h' | h' <;> simp [h, h']
  have hk' (u t : ℕ) : κ u t ∈ [(1 : ℤ), -1] := by simpa using hk u t
  have ok (u : ℕ) := stdCells_ok _ (hk' u 15) _ (hk' u 24) _ (hk' u 36)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ → Cell, f = fun u i =>
    frame (P u) (E u) (S u) (stdCell (κ u 15) (κ u 24) (κ u 36) i) := ⟨_, rfl⟩
  -- the unit at a port, in the frame of its parent
  have child (q u t : ℕ) (h : L[q]? = some (u, t)) (c : Cell) :
      frame (P (q + 1)) (E (q + 1)) (S (q + 1)) c =
        frame (P u) (E u) (S u) (frame (hang t).1 (hang t).2 (κ u t) c) := by
    have hi : L.idxOf (u, t) = q := by
      obtain ⟨hq, hq'⟩ := List.getElem?_eq_some_iff.mp h
      rw [← hq', hL.1.idxOf_getElem]
    obtain ⟨h1, h2⟩ := hstep q u t h
    rw [frame_frame (hS u), ← h1, ← h2, hκ]
    simp only [hi]
    congr 1
    rcases hS u with h | h <;> simp [h]
  refine ⟨fun v => f (v / 38) (v % 38), ?_, ?_, ?_⟩
  · -- every vertex lies in the box of one unit, on a cell that determines the vertex
    have key : ∀ v < 38 * (L.length + 1), ∃ u ≤ L.length, ∃ i < 41, Box u (stdCell (κ u 15) (κ u 24)
        (κ u 36) i) ∧ f (v / 38) (v % 38) = f u i ∧ v = if i < 38 then 38 * u + i else
          38 * (L.idxOf (u, [15, 24, 36].getD (i - 38) 0) + 1) + 2 := by
      intro v hv
      by_cases h : v % 38 = 2 ∧ v / 38 ≠ 0
      · obtain ⟨h1, h2⟩ := h
        obtain ⟨q, hq⟩ : ∃ q, v / 38 = q + 1 := ⟨v / 38 - 1, by omega⟩
        have hql : q < L.length := by omega
        obtain ⟨⟨u, t⟩, hut⟩ : ∃ x, L[q]? = some x := ⟨_, List.getElem?_eq_getElem hql⟩
        obtain ⟨hu, ht⟩ := hL.2 q u t hut
        have hi : L.idxOf (u, t) = q := by
          obtain ⟨hq, hq'⟩ := List.getElem?_eq_some_iff.mp hut
          rw [← hq', hL.1.idxOf_getElem]
        refine ⟨u, by omega, if t = 15 then 38 else if t = 24 then 39 else 40, ?_, ?_, ?_, ?_⟩
        · split_ifs <;> omega
        · have := (ok u).2.2 (if t = 15 then 38 else if t = 24 then 39 else 40)
            (by split_ifs <;> omega)
          exact ⟨this.1, fun _ => this.2.1 (by split_ifs <;> omega), this.2.2⟩
        · rw [h1, hq, hf]
          simp only
          rw [child q u t hut]
          congr 1
          rcases ht with rfl | rfl | rfl
          · rcases hk u 15 with h | h <;> simp [stdCell, stdCells, hang, frame, h]
          · rcases hk u 24 with h | h <;> simp [stdCell, stdCells, hang, frame, h]
          · rcases hk u 36 with h | h <;> simp [stdCell, stdCells, hang, frame, h]
        · rcases ht with rfl | rfl | rfl <;> simp [hi] <;> omega
      · refine ⟨v / 38, by omega, v % 38, by omega, ?_, rfl, ?_⟩
        · have := (ok (v / 38)).2.2 (v % 38) (by omega)
          exact ⟨this.1, fun h0 => this.2.1 fun h2 => h ⟨h2, h0⟩, this.2.2⟩
        · rw [ite_eq_left (by omega)]
          omega
    intro a ha b hb hab
    obtain ⟨u, hu, i, hi, hbx, h1, h2⟩ := key a ha
    obtain ⟨u', hu', i', hi', hbx', h1', h2'⟩ := key b hb
    rw [h1, h1', hf] at hab
    obtain rfl := hbox u hu u' hu' _ _ hbx hbx' hab
    have hc : stdCell (κ u 15) (κ u 24) (κ u 36) i = stdCell (κ u 15) (κ u 24) (κ u 36) i' := by
      have := congrArg (unframe (P u) (E u) (S u)) hab
      simpa only [unframe_frame (hE u hu) (hS u)] using this
    have hii : i = i' := by
      have hl : (stdCells (κ u 15) (κ u 24) (κ u 36)).length = 41 := rfl
      unfold stdCell at hc
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hc
      exact ((ok u).1.getElem_inj_iff).mp hc
    rw [h2, h2', hii]
  · intro q hq r hr h0
    have hlp : parent r < 38 := by
      have : ∀ r < 38, parent r < 38 := by decide
      exact this r hr
    rw [show (38 * q + parent r) / 38 = q by omega,
      show (38 * q + parent r) % 38 = parent r by omega,
      show (38 * q + r) / 38 = q by omega, show (38 * q + r) % 38 = r by omega, hf]
    exact nbr_frame (hE q hq) (hS q) ((ok q).2.1 r hr h0)
  · intro q u t h
    obtain ⟨hu, ht⟩ := hL.2 q u t h
    have hql : q < L.length := (List.getElem?_eq_some_iff.mp h).1
    rw [show (38 * u + t) / 38 = u by omega, show (38 * u + t) % 38 = t by omega,
      show 38 * (q + 1) / 38 = q + 1 by omega, show 38 * (q + 1) % 38 = 0 by omega, hf]
    simp only
    rw [child q u t h]
    refine nbr_frame (hE u (by omega)) (hS u) ?_
    rcases ht with rfl | rfl | rfl
    · rcases hk u 15 with h | h <;> simp [stdCell, stdCells, hang, frame, Nbr]
    · rcases hk u 24 with h | h <;> simp [stdCell, stdCells, hang, frame, Nbr]
    · rcases hk u 36 with h | h <;> simp [stdCell, stdCells, hang, frame, Nbr]

-- Frames for all units, given their reflections.
private theorem exists_frames {L : List (ℕ × ℕ)} (hL : Valid L) (S : ℕ → ℤ) (p e : Cell) :
    ∃ P E : ℕ → Cell, P 0 = p ∧ E 0 = e ∧ ∀ (q u t : ℕ), L[q]? = some (u, t) →
      P (q + 1) = frame (P u) (E u) (S u) (hang t).1 ∧
        E (q + 1) = frame (0, 0) (E u) (S u) (hang t).2 := by
  have H : ∀ n : ℕ, ∃ P E : ℕ → Cell, P 0 = p ∧ E 0 = e ∧ ∀ (q u t : ℕ), q < n →
      L[q]? = some (u, t) → P (q + 1) = frame (P u) (E u) (S u) (hang t).1 ∧
        E (q + 1) = frame (0, 0) (E u) (S u) (hang t).2 := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => p, fun _ => e, rfl, rfl, fun q u t h => absurd h (by omega)⟩
    | succ n ih =>
      obtain ⟨P, E, h0, h0', h⟩ := ih
      by_cases hn : ∃ u t, L[n]? = some (u, t)
      · obtain ⟨u, t, hut⟩ := hn
        have hu := (hL.2 n u t hut).1
        refine ⟨Function.update P (n + 1) (frame (P u) (E u) (S u) (hang t).1),
          Function.update E (n + 1) (frame (0, 0) (E u) (S u) (hang t).2), ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), h0]
        · rw [Function.update_of_ne (by omega), h0']
        · intro q u' t' hq hq'
          have hu' := (hL.2 q u' t' hq').1
          rw [Function.update_of_ne (show u' ≠ n + 1 by omega),
            Function.update_of_ne (show u' ≠ n + 1 by omega)]
          by_cases hqn : q = n
          · subst hqn
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hut.symm.trans hq'))
            rw [Function.update_self, Function.update_self]
            exact ⟨rfl, rfl⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact h q u' t' (by omega) hq'
      · refine ⟨P, E, h0, h0', fun q u t hq hq' => ?_⟩
        by_cases hqn : q = n
        · exact absurd ⟨u, t, hqn ▸ hq'⟩ hn
        · exact h q u t (by omega) hq'
  obtain ⟨P, E, h0, h0', h⟩ := H L.length
  exact ⟨P, E, h0, h0', fun q u t hq =>
    h q u t (List.getElem?_eq_some_iff.mp hq).1 hq⟩

/-! ### The entries of the layout -/

private theorem bar_inj {c c' j j' : ℕ} {b b' : Bool} (hj : j ≤ m) (hj' : j' ≤ m)
    (h : bar K m c b j = bar K m c' b' j') : c = c' ∧ b = b' ∧ j = j' := by
  unfold bar at h
  have h1 : (2 * c + if b then 0 else 1) * (m + 1) + j =
      (2 * c' + if b' then 0 else 1) * (m + 1) + j' := by omega
  have h2 : ((2 * c + if b then 0 else 1) * (m + 1) + j) / (m + 1) =
      ((2 * c' + if b' then 0 else 1) * (m + 1) + j') / (m + 1) := by rw [h1]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos m), Nat.div_eq_of_lt (by omega),
    Nat.add_comm ((2 * c' + _) * _), Nat.add_mul_div_right _ _ (Nat.succ_pos m),
    Nat.div_eq_of_lt (by omega), zero_add, zero_add] at h2
  rw [h2] at h1
  refine ⟨?_, ?_, by omega⟩
  · split_ifs at h2 <;> omega
  · cases b <;> cases b' <;> simp at h2 ⊢ <;> omega

private theorem bar_ge (c : ℕ) (b : Bool) (j : ℕ) : 2 * K ≤ bar K m c b j := by unfold bar; omega

private theorem bar_lt {c j : ℕ} {b : Bool} (hc : c < K) (hj : j ≤ m) :
    bar K m c b j < 2 * K + K * (2 * (m + 1)) := by
  unfold bar
  have : (2 * c + if b then 0 else 1) * (m + 1) + j < (2 * c + 2) * (m + 1) := by
    calc (2 * c + if b then 0 else 1) * (m + 1) + j < (2 * c + if b then 0 else 1) * (m + 1) +
          (m + 1) := by omega
      _ = ((2 * c + if b then 0 else 1) + 1) * (m + 1) := by ring
      _ ≤ (2 * c + 2) * (m + 1) := Nat.mul_le_mul_right _ (by split_ifs <;> omega)
  have h2 : (2 * c + 2) * (m + 1) ≤ (2 * K) * (m + 1) := Nat.mul_le_mul_right _ (by omega)
  have h3 : (2 * K) * (m + 1) = K * (2 * (m + 1)) := by ring
  omega

private theorem barList_getElem? {c j : ℕ} {b : Bool} {x : ℕ × ℕ}
    (h : (barList K m c b)[j]? = some x) :
    (j = 0 ∧ x = (2 * c + 1, portOf b)) ∨ ∃ i < m, j = i + 1 ∧ x = (bar K m c b i, 36) := by
  cases j with
  | zero => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | succ i =>
    right
    simp only [barList, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff,
      List.getElem?_eq_some_iff, List.length_range, List.getElem_range, exists_prop] at h
    obtain ⟨_, ⟨hi, rfl⟩, rfl⟩ := h
    exact ⟨_, hi, rfl, rfl⟩

private theorem mem_flagList {j c : ℕ} {b : Bool} {x : ℕ × ℕ} : x ∈ flagList K m lit j c b ↔
    (x = (bar K m c b (j + 1), 15) ∧ (isEnd K c || !lit j c b) = true) ∨
      (x = (bar K m c b (j + 1), 24) ∧ isEnd K c = true) := by
  unfold flagList
  rw [List.mem_append]
  refine or_congr ?_ ?_
  · split_ifs with h
    · simp [h]
    · simp only [List.not_mem_nil, false_iff]
      tauto
  · split_ifs with h
    · simp [h]
    · simp only [List.not_mem_nil, false_iff]
      tauto

-- The three kinds of entries of the layout.
private theorem layout_cases {q : ℕ} {x : ℕ × ℕ} (h : (layout K m lit)[q]? = some x) :
    (q < 2 * K - 1 ∧ x = (q, 36)) ∨
      (∃ c < K, ∃ b, ∃ j ≤ m, q + 1 = bar K m c b j ∧ (barList K m c b)[j]? = some x) ∨
        2 * K - 1 + K * (2 * (m + 1)) ≤ q ∧ ∃ j < m, ∃ c < K, ∃ b, x ∈ flagList K m lit j c b := by
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | h'
    · simp [layout] at h
    · exact h'
  by_cases h1 : q < 2 * K - 1
  · rw [layout_spine h1] at h
    exact .inl ⟨h1, (Option.some.inj h).symm⟩
  right
  by_cases h2 : q < 2 * K - 1 + K * (2 * (m + 1))
  · left
    obtain ⟨i, rfl⟩ : ∃ i, q = 2 * K - 1 + i := ⟨q - (2 * K - 1), by omega⟩
    have hi : i < K * (2 * (m + 1)) := by omega
    have hc : i / (2 * (m + 1)) < K := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      exact hi
    have hr : i % (2 * (m + 1)) < 2 * (m + 1) := Nat.mod_lt _ (by omega)
    have e := Nat.div_add_mod i (2 * (m + 1))
    generalize i / (2 * (m + 1)) = c at *
    generalize i % (2 * (m + 1)) = r at *
    by_cases hb : r < m + 1
    · have hq : 2 * K - 1 + i = bar K m c true r - 1 := by
        rw [← e]
        unfold bar
        simp only [ite_true]
        ring_nf
        omega
      have hge := bar_ge (K := K) (m := m) c true r
      refine ⟨c, hc, true, r, by omega, by omega, ?_⟩
      rw [hq, layout_bar hc (by omega)] at h
      exact h
    · obtain ⟨r, rfl⟩ : ∃ r', r = m + 1 + r' := ⟨r - (m + 1), by omega⟩
      have hq : 2 * K - 1 + i = bar K m c false r - 1 := by
        rw [← e]
        unfold bar
        simp only [Bool.false_eq_true, ite_false]
        ring_nf
        omega
      have hge := bar_ge (K := K) (m := m) c false r
      refine ⟨c, hc, false, r, by omega, by omega, ?_⟩
      rw [hq, layout_bar hc (by omega)] at h
      exact h
  · right
    refine ⟨by omega, ?_⟩
    rw [layout, List.getElem?_append_right (by
      rw [List.length_append, bars_length, List.length_map, List.length_range]; omega)] at h
    have := List.mem_of_getElem? h
    simp only [List.mem_flatMap, List.mem_range, List.mem_append] at this
    obtain ⟨j, hj, c, hc, hx | hx⟩ := this
    · exact ⟨j, hj, c, hc, true, hx⟩
    · exact ⟨j, hj, c, hc, false, hx⟩

private theorem flagList_nodup (j c : ℕ) (b : Bool) : (flagList K m lit j c b).Nodup := by
  unfold flagList
  split_ifs <;> simp

private theorem layout_nodup : (layout K m lit).Nodup := by
  have hspine : (List.map (fun k => (k, 36)) (List.range (2 * K - 1)) : List (ℕ × ℕ)).Nodup :=
    List.nodup_range.map fun a b h => (Prod.mk.inj h).1
  have hbar (c : ℕ) (b : Bool) : (barList K m c b).Nodup := by
    unfold barList
    rw [List.nodup_cons]
    constructor
    · intro h
      obtain ⟨i, -, h⟩ := List.mem_map.mp h
      have := (Prod.mk.inj h).2
      cases b <;> simp [portOf] at this
    · refine (List.nodup_range).map fun a b h => ?_
      have := (Prod.mk.inj h).1
      unfold bar at this
      omega
  have mem_bar {c : ℕ} {b : Bool} {x : ℕ × ℕ} (h : x ∈ barList K m c b) :
      x = (2 * c + 1, portOf b) ∨ ∃ i < m, x = (bar K m c b i, 36) := by
    simp only [barList, List.mem_cons, List.mem_map, List.mem_range] at h
    rcases h with h | ⟨i, hi, h⟩
    · exact .inl h
    · exact .inr ⟨i, hi, h.symm⟩
  have port36 (b : Bool) : portOf b ≠ 36 := by cases b <;> decide
  have sep {c c' : ℕ} {b b' : Bool} (hne : ¬ (c = c' ∧ b = b')) {x : ℕ × ℕ}
      (h : x ∈ barList K m c b) (h' : x ∈ barList K m c' b') : False := by
    rcases mem_bar h with rfl | ⟨i, hi, rfl⟩ <;> rcases mem_bar h' with e | ⟨i', hi', e⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine hne ⟨by omega, ?_⟩
      cases b <;> cases b' <;> simp_all [portOf]
    · exact port36 _ (Prod.mk.inj e).2
    · exact port36 _ (Prod.mk.inj e).2.symm
    · obtain ⟨e1, e2, -⟩ := bar_inj (by omega) (by omega) (Prod.mk.inj e).1
      exact hne ⟨e1, e2⟩
  have sepf {j c j' c' : ℕ} {b b' : Bool} (hj : j < m) (hj' : j' < m)
      (hne : ¬ (c = c' ∧ b = b' ∧ j = j')) {x : ℕ × ℕ} (h : x ∈ flagList K m lit j c b)
      (h' : x ∈ flagList K m lit j' c' b') : False := by
    have e : bar K m c b (j + 1) = bar K m c' b' (j' + 1) := by
      rcases mem_flagList.mp h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases mem_flagList.mp h' with ⟨e, -⟩ | ⟨e, -⟩ <;> exact (Prod.mk.inj e).1
    obtain ⟨e1, e2, e3⟩ := bar_inj (by omega) (by omega) e
    exact hne ⟨e1, e2, by omega⟩
  unfold layout
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hspine, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun c _ => ?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hbar c true, hbar c false, fun x hx y hy e => sep (by simp) hx (e ▸ hy)⟩
    · refine List.nodup_range.imp fun {c c'} hcc => ?_
      rw [Function.onFun, List.disjoint_left]
      intro x hx hy
      rw [List.mem_append] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy <;>
        exact sep (fun h => hcc h.1) hx hy
  · intro x hx y hy e
    subst e
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hk
    simp only [List.mem_flatMap, List.mem_append, List.mem_range] at hy
    obtain ⟨c, hc, hy | hy⟩ := hy <;> rcases mem_bar hy with e | ⟨i, hi, e⟩
    · exact port36 _ (Prod.mk.inj e).2.symm
    · have := bar_ge (K := K) (m := m) c true i
      have := (Prod.mk.inj e).1
      omega
    · exact port36 _ (Prod.mk.inj e).2.symm
    · have := bar_ge (K := K) (m := m) c false i
      have := (Prod.mk.inj e).1
      omega
  · rw [List.nodup_flatMap]
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [List.mem_range] at hj
      rw [List.nodup_flatMap]
      refine ⟨fun c _ => ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨flagList_nodup j c true, flagList_nodup j c false,
          fun x hx y hy e => sepf hj hj (by simp) hx (e ▸ hy)⟩
      · refine List.nodup_range.imp fun {c c'} hcc => ?_
        rw [Function.onFun, List.disjoint_left]
        intro x hx hy
        rw [List.mem_append] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy <;>
          exact sepf hj hj (fun h => hcc h.1) hx hy
    · refine List.nodup_range.imp_of_mem fun {j j'} hj hj' hjj => ?_
      rw [List.mem_range] at hj hj'
      rw [Function.onFun, List.disjoint_left]
      intro x hx hy
      simp only [List.mem_flatMap, List.mem_append, List.mem_range] at hx hy
      obtain ⟨c, hc, hx⟩ := hx
      obtain ⟨c', hc', hy⟩ := hy
      rcases hx with hx | hx <;> rcases hy with hy | hy <;>
        exact sepf hj hj' (fun h => hjj h.2.2) hx hy
  · intro x hx y hy e
    subst e
    simp only [List.mem_flatMap, List.mem_append, List.mem_range, List.mem_map] at hx hy
    obtain ⟨j, hj, c, hc, hy⟩ := hy
    have hy' : ∃ b, x = (bar K m c b (j + 1), 15) ∨ x = (bar K m c b (j + 1), 24) := by
      rcases hy with hy | hy <;> rcases mem_flagList.mp hy with ⟨h, -⟩ | ⟨h, -⟩ <;>
        exact ⟨_, by tauto⟩
    obtain ⟨b, hy'⟩ := hy'
    have hge := bar_ge (K := K) (m := m) c b (j + 1)
    rcases hx with ⟨k, hk, rfl⟩ | ⟨c', hc', hx⟩
    · rcases hy' with e | e <;> simp at e
    · rcases hx with hx | hx <;> rcases mem_bar hx with rfl | ⟨i, hi, rfl⟩ <;>
        rcases hy' with e | e <;> simp only [Prod.mk.injEq] at e <;> omega

private theorem layout_valid : Valid (layout K m lit) := by
  refine ⟨layout_nodup, fun q p t h => ?_⟩
  rcases layout_cases h with ⟨h1, h2⟩ | ⟨c, hc, b, j, hj, hq, hx⟩ | ⟨hq, j, hj, c, hc, b, hx⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact ⟨le_rfl, by tauto⟩
  · have := bar_ge (K := K) (m := m) c b j
    rcases barList_getElem? hx with ⟨rfl, h⟩ | ⟨i, hi, rfl, h⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨by omega, by cases b <;> simp [portOf]⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨?_, by tauto⟩
      unfold bar at *
      omega
  · have := bar_lt (K := K) (m := m) (b := b) hc (show j + 1 ≤ m by omega)
    rcases mem_flagList.mp hx with ⟨h, -⟩ | ⟨h, -⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact ⟨by omega, by tauto⟩
    · exact ⟨by omega, by tauto⟩

-- `z` lies in the part of the grid that belongs to the unit `q` of the layout, which is on the
-- spine, on a bar or a flag. In the row `j`, the column `cs j up` is an inner column with a present
-- literal on the side `up`; the flags to its left point to the right, and conversely.
private def Region (K m : ℕ) (lit : ℕ → ℕ → Bool → Bool) (σ : ℕ → Bool) (cs : ℕ → Bool → ℕ) (q : ℕ)
    (z : Cell) : Prop :=
  (q < 2 * K ∧ 8 * (q : ℤ) - 11 ≤ z.1 ∧ (q ≠ 0 → 8 * (q : ℤ) - 10 ≤ z.1) ∧ z.1 ≤ 8 * q - 3 ∧
    -3 ≤ z.2 ∧ z.2 ≤ 3) ∨
  (∃ c < K, ∃ b, ∃ j ≤ m, ∃ τ : ℤ, q = bar K m c b j ∧ τ = (if σ c == b then 1 else -1) ∧
    col c b - 3 ≤ z.1 ∧ z.1 ≤ col c b + 3 ∧ 4 + 8 * (j : ℤ) ≤ τ * z.2 ∧ τ * z.2 ≤ 11 + 8 * j) ∨
  ∃ c < K, ∃ b, ∃ j < m, ∃ q₀ t : ℕ, ∃ τ d : ℤ, q = q₀ + 1 ∧
    (layout K m lit)[q₀]? = some (bar K m c b (j + 1), t) ∧ (t = 15 ∨ t = 24) ∧
    τ = (if σ c == b then 1 else -1) ∧
    d = (if t = 15 then 1 else -1) * (if c < cs j (σ c == b) then 1 else -1) ∧
    (d = 1 → c < cs j (σ c == b) ∨ c + 1 = K) ∧ (d = -1 → cs j (σ c == b) < c ∨ c = 0) ∧
    4 ≤ d * (z.1 - col c b) ∧ d * (z.1 - col c b) ≤ 11 ∧ 11 + 8 * (j : ℤ) ≤ τ * z.2 ∧
    τ * z.2 ≤ 18 + 8 * j

variable {σ : ℕ → Bool} {cs : ℕ → Bool → ℕ}

private theorem col_bound (c : ℕ) (b : Bool) : 16 * (c : ℤ) ≤ col c b ∧ col c b ≤ 16 * c + 1 := by
  unfold col
  split_ifs <;> omega

private theorem side_eq {c : ℕ} {b b' : Bool} {τ : ℤ} (h : τ = if σ c == b then 1 else -1)
    (h' : τ = if σ c == b' then 1 else -1) : b = b' := by
  rw [h] at h'
  clear h
  revert h'
  generalize σ c = a
  revert a b b'
  decide

private theorem region_unique {q q' : ℕ} {z : Cell} (h : Region K m lit σ cs q z)
    (h' : Region K m lit σ cs q' z) : q = q' := by
  have sgn {a : Bool} {τ : ℤ} (h : τ = if a then 1 else -1) : τ = 1 ∨ τ = -1 := by
    cases a <;> simp [h]
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨c, hc, b, j, hj, τ, rfl, hτ, h1, h2, h3, h4⟩ |
      ⟨c, hc, b, j, hj, q₀, t, τ, d, rfl, hq, ht, hτ, hd, hd1, hd2, h1, h2, h3, h4⟩ <;>
    rcases h' with ⟨h1', h2', h3', h4', h5', h6'⟩ |
      ⟨c', hc', b', j', hj', τ', rfl, hτ', h1', h2', h3', h4'⟩ |
      ⟨c', hc', b', j', hj', q₀', t', τ', d', rfl, hq', ht', hτ', hd', hd1', hd2', h1', h2',
        h3', h4'⟩
  · omega
  · rcases sgn hτ' with rfl | rfl <;> omega
  · rcases sgn hτ' with rfl | rfl <;> omega
  · rcases sgn hτ with rfl | rfl <;> omega
  · have hττ : τ = τ' := by rcases sgn hτ with rfl | rfl <;> rcases sgn hτ' with rfl | rfl <;> omega
    subst hττ
    have hcc : c = c' := by
      have := col_bound c b
      have := col_bound c' b'
      omega
    subst hcc
    obtain rfl := side_eq hτ hτ'
    have hjj : j = j' := by omega
    rw [hjj]
  · have hττ : τ = τ' := by rcases sgn hτ with rfl | rfl <;> rcases sgn hτ' with rfl | rfl <;> omega
    subst hττ
    exfalso
    by_cases hcc : c = c'
    · subst hcc
      obtain rfl := side_eq hτ hτ'
      have : d' = 1 ∨ d' = -1 := by rw [hd']; split_ifs <;> simp
      rcases this with h | h <;> rw [h] at h1' h2' <;> omega
    · have := col_bound c b
      have := col_bound c' b'
      have : d' = 1 ∨ d' = -1 := by rw [hd']; split_ifs <;> simp
      rcases this with h | h <;> rw [h] at h1' h2' <;> omega
  · rcases sgn hτ with rfl | rfl <;> omega
  · have hττ : τ = τ' := by rcases sgn hτ with rfl | rfl <;> rcases sgn hτ' with rfl | rfl <;> omega
    subst hττ
    exfalso
    by_cases hcc : c = c'
    · subst hcc
      obtain rfl := side_eq hτ hτ'
      have : d = 1 ∨ d = -1 := by rw [hd]; split_ifs <;> simp
      rcases this with h | h <;> rw [h] at h1 h2 <;> omega
    · have := col_bound c b
      have := col_bound c' b'
      have : d = 1 ∨ d = -1 := by rw [hd]; split_ifs <;> simp
      rcases this with h | h <;> rw [h] at h1 h2 <;> omega
  · have hττ : τ = τ' := by rcases sgn hτ with rfl | rfl <;> rcases sgn hτ' with rfl | rfl <;> omega
    subst hττ
    have hjj : j = j' := by omega
    subst hjj
    have hdd : d = 1 ∨ d = -1 := by rw [hd]; split_ifs <;> simp
    have hdd' : d' = 1 ∨ d' = -1 := by rw [hd']; split_ifs <;> simp
    by_cases hcc : c = c'
    · subst hcc
      obtain rfl := side_eq hτ hτ'
      have htt : t = t' := by
        by_contra hne
        have : d' = -d := by
          rw [hd, hd']
          rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
          · exact absurd rfl hne
          · split_ifs <;> simp_all
          · split_ifs <;> simp_all
          · exact absurd rfl hne
        rw [this] at h1'
        rcases hdd with h | h <;> rw [h] at h1 h1' <;> omega
      subst htt
      have hl := (List.getElem?_eq_some_iff.mp hq).1
      have hl' := (List.getElem?_eq_some_iff.mp hq').1
      have := (List.Nodup.getElem?_inj hl layout_nodup).mp (hq.trans hq'.symm)
      rw [this]
    · exfalso
      have := col_bound c b
      have := col_bound c' b'
      have hup : (σ c == b) = (σ c' == b') := by
        rw [hτ] at hτ'
        cases h : (σ c == b) <;> cases h' : (σ c' == b') <;> simp [h, h'] at hτ' ⊢
      rw [← hup] at hd1' hd2'
      rcases hdd with rfl | rfl <;> rcases hdd' with rfl | rfl <;>
        simp only [forall_const, neg_eq_iff_eq_neg, reduceCtorEq] at hd1 hd2 hd1' hd2' <;> omega

-- Reflections of the units with given values on the spine and on the bars.
private theorem exists_reflections (σ : ℕ → Bool) (dl : ℕ → Bool → ℕ → ℤ)
    (hdl : ∀ c b j, dl c b j = 1 ∨ dl c b j = -1) : ∃ S : ℕ → ℤ, (∀ q, S q = 1 ∨ S q = -1) ∧
      (∀ c < K, S (2 * c + 1) = if σ c then 1 else -1) ∧
      ∀ c b j, j ≤ m → S (bar K m c b j) = dl c b j := by
  classical
  refine ⟨fun q => if q < 2 * K then (if σ (q / 2) then 1 else -1) else
    if h : ∃ x : ℕ × Bool × ℕ, x.2.2 ≤ m ∧ q = bar K m x.1 x.2.1 x.2.2 then
      dl h.choose.1 h.choose.2.1 h.choose.2.2 else 1,
    fun q => ?_, fun c hc => ?_, fun c b j hj => ?_⟩
  · simp only
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
    · exact hdl _ _ _
    · exact .inl rfl
  · simp only
    rw [ite_eq_left (by omega), show (2 * c + 1) / 2 = c by omega]
  · have h : ∃ x : ℕ × Bool × ℕ, x.2.2 ≤ m ∧ bar K m c b j = bar K m x.1 x.2.1 x.2.2 :=
      ⟨(c, b, j), hj, rfl⟩
    have := bar_ge (K := K) (m := m) c b j
    simp only
    rw [ite_eq_right (by omega), dite_eq_left h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    obtain ⟨e1, e2, e3⟩ := bar_inj hj h1 h2
    rw [← e1, ← e2, ← e3]

-- **From signs to the grid.** If every row has on both sides of the spine an inner column whose
-- literal on that side is present, then the layout embeds in the grid.
private theorem exists_layout_emb (hK : 2 ≤ K) (hσ : ∀ j < m, ∀ up : Bool, ∃ c, 0 < c ∧ c + 1 < K ∧
    lit j c (σ c == up) = true) : ∃ g, Emb (layout K m lit) g := by
  have hcs : ∀ j, ∀ up : Bool, ∃ c, j < m → 0 < c ∧ c + 1 < K ∧ lit j c (σ c == up) = true := by
    intro j up
    by_cases hj : j < m
    · obtain ⟨c, hc⟩ := hσ j hj up
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose cs hcs using hcs
  -- the side of a bar, and the direction of the flag at its first port
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → Bool → ℤ, τ = fun c b => if σ c == b then 1 else -1 := ⟨_, rfl⟩
  have hτ' (c : ℕ) (b : Bool) : τ c b = 1 ∨ τ c b = -1 := by
    rw [hτ]; simp only; split_ifs <;> simp
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → Bool → ℕ → ℤ, δ = fun c b j =>
    if c < cs j (σ c == b) then 1 else -1 := ⟨_, rfl⟩
  have hδ' (c : ℕ) (b : Bool) (j : ℕ) : δ c b j = 1 ∨ δ c b j = -1 := by
    rw [hδ]; simp only; split_ifs <;> simp
  obtain ⟨S, hS, hS₁, hS₂⟩ := exists_reflections (K := K) (m := m) σ
    (fun c b j => -(τ c b * δ c b (j - 1))) (fun c b j => by
      rcases hτ' c b with h | h <;> rcases hδ' c b (j - 1) with h' | h' <;> simp [h, h'])
  have hL := layout_valid (K := K) (m := m) (lit := lit)
  obtain ⟨P, E, hP0, hE0, hstep⟩ := exists_frames hL S (-8, 0) (1, 0)
  have spine : ∀ k < 2 * K, P k = (8 * (k : ℤ) - 8, 0) ∧ E k = (1, 0) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨by simpa using hP0, hE0⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := hstep k k 36 (layout_spine (by omega))
      rw [h1, h2] at h3
      rw [h2] at h4
      refine ⟨h3.trans ?_, h4.trans (by simp [hang, frame])⟩
      exact Prod.ext (by simp only [hang, frame]; push_cast; norm_num; ring) (by simp [hang, frame])
  have bars : ∀ c < K, ∀ b, ∀ j ≤ m, P (bar K m c b j) = (col c b, τ c b * (6 + 8 * j)) ∧
      E (bar K m c b j) = (0, τ c b) := by
    intro c hc b j
    induction j with
    | zero =>
      intro _
      obtain ⟨h1, h2⟩ := spine (2 * c + 1) (by omega)
      obtain ⟨h3, h4⟩ := hstep _ _ _ (layout_bar_zero (m := m) (lit := lit) (b := b) hc)
      rw [Nat.sub_add_cancel (by unfold bar; omega), h1, h2, hS₁ c hc] at h3
      rw [Nat.sub_add_cancel (by unfold bar; omega), h2, hS₁ c hc] at h4
      constructor
      · rw [h3, hτ]
        rcases Bool.eq_false_or_eq_true (σ c) with h | h <;> cases b <;>
          exact Prod.ext (by simp [h, hang, portOf, frame, col]; ring)
            (by simp [h, hang, portOf, frame])
      · rw [h4, hτ]
        rcases Bool.eq_false_or_eq_true (σ c) with h | h <;> cases b <;>
          simp [h, hang, portOf, frame]
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := hstep _ _ _ (layout_bar_succ (m := m) (lit := lit) (b := b) hc hj)
      rw [Nat.sub_add_cancel (by unfold bar; omega), h1, h2] at h3
      rw [Nat.sub_add_cancel (by unfold bar; omega), h2] at h4
      constructor
      · rw [h3]
        exact Prod.ext (by simp [hang, frame])
          (by simp only [hang, frame]; push_cast; norm_num; ring)
      · rw [h4]
        simp [hang, frame]
  have flag : ∀ q₀ c, c < K → ∀ b, ∀ j < m, ∀ t, t = 15 ∨ t = 24 →
      (layout K m lit)[q₀]? = some (bar K m c b (j + 1), t) →
      P (q₀ + 1) = (col c b + 6 * ((if t = 15 then 1 else -1) * δ c b j),
        τ c b * (14 + 8 * j) + if t = 15 then 0 else τ c b) ∧
      E (q₀ + 1) = ((if t = 15 then 1 else -1) * δ c b j, 0) := by
    intro q₀ c hc b j hj t ht hq
    obtain ⟨h1, h2⟩ := bars c hc b (j + 1) hj
    obtain ⟨h3, h4⟩ := hstep _ _ _ hq
    rw [h1, h2, hS₂ c b (j + 1) hj, Nat.add_sub_cancel] at h3
    rw [h2, hS₂ c b (j + 1) hj, Nat.add_sub_cancel] at h4
    rw [h3, h4]
    have h24 : ¬ (24 = 15) := by decide
    rcases ht with rfl | rfl
    · rw [hang₁]
      rcases hτ' c b with h | h <;> rw [h] <;>
        exact ⟨Prod.ext (by simp only [frame, ite_true]; ring)
          (by simp only [frame, ite_true]; push_cast; ring),
          Prod.ext (by simp only [frame, ite_true]; ring) (by simp only [frame]; ring)⟩
    · rw [hang₂]
      rcases hτ' c b with h | h <;> rw [h] <;>
        exact ⟨Prod.ext (by simp only [frame, h24, ite_false]; ring)
          (by simp only [frame, h24, ite_false]; push_cast; ring),
          Prod.ext (by simp only [frame, h24, ite_false]; ring) (by simp only [frame]; ring)⟩
  have hu : ∀ {u : ℤ}, u = 1 ∨ u = -1 → IsDir (u, 0) ∧ IsDir (0, u) := by
    rintro u (rfl | rfl) <;> simp [isDir_iff]
  have hbox : ∀ q ≤ (layout K m lit).length, IsDir (E q) ∧
      ∀ c, Box q c → Region K m lit σ cs q (frame (P q) (E q) (S q) c) := by
    intro q hq
    by_cases hq2 : q < 2 * K
    · obtain ⟨h1, h2⟩ := spine q hq2
      rw [h1, h2]
      refine ⟨by simp [isDir_iff], fun c hc => .inl ?_⟩
      obtain ⟨c1, c2, c3, c4, c5⟩ := hc
      unfold frame
      rcases hS q with h | h <;> rw [h] <;> simp only <;> refine ⟨hq2, ?_, ?_, ?_, ?_, ?_⟩ <;>
        omega
    obtain ⟨q₀, rfl⟩ : ∃ q₀, q = q₀ + 1 := ⟨q - 1, by omega⟩
    obtain ⟨x, hx⟩ : ∃ x, (layout K m lit)[q₀]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rcases layout_cases hx with ⟨h, -⟩ | ⟨c, hc, b, j, hj, hqb, -⟩ | ⟨-, j, hj, c, hc, b, hxf⟩
    · omega
    · rw [hqb]
      obtain ⟨h1, h2⟩ := bars c hc b j hj
      rw [h1, h2]
      refine ⟨(hu (hτ' c b)).2, fun z hz =>
        .inr (.inl ⟨c, hc, b, j, hj, τ c b, rfl, by rw [hτ], ?_⟩)⟩
      have h0 : bar K m c b j ≠ 0 := by omega
      obtain ⟨c1, c2, c3, c4, c5⟩ := hz
      have c2 := c2 h0
      unfold frame
      rcases hS (bar K m c b j) with h | h <;> rcases hτ' c b with h' | h' <;> rw [h, h'] <;>
        simp only <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    · obtain ⟨t, ht, rfl, hfl⟩ : ∃ t, (t = 15 ∨ t = 24) ∧ x = (bar K m c b (j + 1), t) ∧
          (isEnd K c = true ∨ t = 15 ∧ lit j c b = false) := by
        rcases mem_flagList.mp hxf with ⟨h, h'⟩ | ⟨h, h'⟩
        · refine ⟨15, .inl rfl, h, ?_⟩
          simpa using h'
        · exact ⟨24, .inr rfl, h, .inl h'⟩
      obtain ⟨h1, h2⟩ := flag q₀ c hc b j hj t ht hx
      rw [h1, h2]
      have hd : (if t = 15 then 1 else -1) * δ c b j = 1 ∨
          (if t = 15 then 1 else -1) * δ c b j = -1 := by
        rcases ht with rfl | rfl <;> rcases hδ' c b j with h | h <;> simp [h]
      obtain ⟨d, hd'⟩ : ∃ d, d = (if t = 15 then 1 else -1) * δ c b j := ⟨_, rfl⟩
      rw [← hd'] at hd ⊢
      obtain ⟨a1, a2, a3⟩ := hcs j (σ c == b) hj
      refine ⟨(hu hd).1, fun z hz => .inr (.inr ⟨c, hc, b, j, hj, q₀, t, τ c b, d, rfl, hx, ht,
        by rw [hτ], by rw [hd', hδ], ?_, ?_, ?_⟩)⟩
      · intro h
        rw [hd', hδ] at h
        simp only at h
        rcases hfl with hfl | ⟨rfl, -⟩
        · simp only [isEnd, Bool.or_eq_true, decide_eq_true_eq] at hfl
          rcases hfl with rfl | hfl
          · exact .inl a1
          · exact .inr hfl
        · left
          by_contra h'
          rw [ite_eq_left rfl, ite_eq_right h'] at h
          omega
      · intro h
        rw [hd', hδ] at h
        simp only at h
        rcases hfl with hfl | ⟨rfl, hlit⟩
        · simp only [isEnd, Bool.or_eq_true, decide_eq_true_eq] at hfl
          rcases hfl with rfl | hfl
          · exact .inr rfl
          · exact .inl (by omega)
        · left
          have h' : ¬ c < cs j (σ c == b) := fun h' => by
            rw [ite_eq_left rfl, ite_eq_left h'] at h
            omega
          have h'' : c ≠ cs j (σ c == b) := by
            intro e
            have hb : (σ c == (σ c == b)) = b := by cases σ c <;> cases b <;> rfl
            rw [← e, hb, hlit] at a3
            exact absurd a3 (by decide)
          omega
      · obtain ⟨c1, c2, c3, c4, c5⟩ := hz
        have c2 := c2 (by omega)
        unfold frame
        rcases ht with rfl | rfl <;> rcases hS (q₀ + 1) with h | h <;>
          rcases hτ' c b with h' | h' <;>
          rcases hd with h'' | h'' <;> rw [h, h', h''] <;>
          simp only [ite_true, ite_false, Nat.reduceEqDiff] <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  exact exists_emb hL (fun q hq => (hbox q hq).1) hS hstep fun q hq q' hq' c c' hc hc' h =>
    region_unique ((hbox q hq).2 c hc) (h ▸ (hbox q' hq').2 c' hc')

end Layout

open Cslib.Complexity.Karp (edgeGraph)
open StatMech.Lattice (hypercubicLattice hypercubicLattice_adj)

/-! ### Trees from edge lists -/

private theorem edgeGraph_adj {n : ℕ} {es : List (ℕ × ℕ)} (hlt : ∀ a b, (a, b) ∈ es → a < b ∧ b < n)
    {u v : Fin n} : (edgeGraph n es).Adj u v ↔ (u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es := by
  rw [edgeGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with h | h <;> exact absurd (hlt _ _ h).1 (lt_irrefl _)

-- If the edges list, for every vertex but the first, one edge from an earlier vertex, then the
-- graph is a tree.
private theorem isTree_of_parents {n : ℕ} (hn : 0 < n) {es : List (ℕ × ℕ)}
    (hlt : ∀ a b, (a, b) ∈ es → a < b ∧ b < n)
    (huniq : ∀ a a' b, (a, b) ∈ es → (a', b) ∈ es → a = a')
    (hex : ∀ b, 0 < b → b < n → ∃ a, (a, b) ∈ es) : (edgeGraph n es).IsTree := by
  constructor
  · have root : ∀ v : ℕ, ∀ hv : v < n, (edgeGraph n es).Reachable ⟨v, hv⟩ ⟨0, hn⟩ := by
      intro v
      induction v using Nat.strong_induction_on with
      | _ v ih =>
        intro hv
        rcases Nat.eq_zero_or_pos v with rfl | h0
        · exact SimpleGraph.Reachable.refl _
        · obtain ⟨a, ha⟩ := hex v h0 hv
          have hav := (hlt a v ha).1
          exact ((edgeGraph_adj hlt).mpr (.inr ha) : (edgeGraph n es).Adj ⟨v, hv⟩
            ⟨a, by omega⟩).reachable.trans (ih a hav (by omega))
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ⟨fun u v => (root u u.isLt).trans (root v v.isLt).symm⟩
  · choose! par hpar using hex
    have hp (v : Fin n) (h0 : v.val ≠ 0) : (par v, v.val) ∈ es :=
      hpar v (Nat.pos_of_ne_zero h0) v.isLt
    let F : MetaMathlibExt.TreewidthDuality.ParentTree :=
      { Node := Fin n
        root := ⟨0, hn⟩
        parent := fun v => if h0 : v.val = 0 then v else
          ⟨par v, (hlt _ _ (hp v h0)).1.trans v.isLt⟩
        depth := Fin.val
        fixed := by simp
        down := fun v hv => by
          have h0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
          simpa [h0] using (hlt _ _ (hp v h0)).1 }
    have hF {u v : Fin n} (h : (u.val, v.val) ∈ es) : F.graph.Adj v u := by
      have h0 : v.val ≠ 0 := by have := (hlt _ _ h).1; omega
      have hu : F.parent v = u := by
        simpa [F, h0, Fin.ext_iff] using huniq _ _ _ (hp v h0) h
      exact hu ▸ F.adj_parent fun hv => h0 (congrArg Fin.val hv)
    exact F.isTree.isAcyclic.anti fun u v huv =>
      ((edgeGraph_adj hlt).mp huv).elim (fun h => (hF h).symm) hF

/-! ### The instance of an attachment list -/

-- The edges `(parent, child)` inside a unit.
private def unitTable : List (ℕ × ℕ) := (List.range 37).map fun r => (parent (r + 1), r + 1)

-- The edges inside the unit `q`.
private def unitEdges (q : ℕ) : List (ℕ × ℕ) := unitTable.map fun e => (38 * q + e.1, 38 * q + e.2)

-- The edges of the tree of units.
private def edges (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  unitEdges 0 ++ L.zipIdx.flatMap fun x =>
    (38 * x.1.1 + x.1.2, 38 * (x.2 + 1)) :: unitEdges (x.2 + 1)

-- The tree of units as an instance.
private def treeInst (L : List (ℕ × ℕ)) :
    UnitLengthTreeGridEmbedding.UnitLengthTreeGridEmbeddingInstance :=
  (38 * (L.length + 1), edges L)

private theorem mem_unitEdges {q a b : ℕ} : (a, b) ∈ unitEdges q ↔
    ∃ r < 38, r ≠ 0 ∧ a = 38 * q + parent r ∧ b = 38 * q + r := by
  simp only [unitEdges, unitTable, List.mem_map, List.mem_range, exists_exists_and_eq_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨r + 1, by omega, by omega, h1.symm, h2.symm⟩
  · rintro ⟨r, hr, h0, h1, h2⟩
    exact ⟨r - 1, by omega, by rw [h1, Nat.sub_add_cancel (by omega)], by omega⟩

private theorem mem_edges {L : List (ℕ × ℕ)} {a b : ℕ} : (a, b) ∈ edges L ↔
    (∃ q ≤ L.length, ∃ r < 38, r ≠ 0 ∧ a = 38 * q + parent r ∧ b = 38 * q + r) ∨
      ∃ q u t : ℕ, L[q]? = some (u, t) ∧ a = 38 * u + t ∧ b = 38 * (q + 1) := by
  simp only [edges, List.mem_append, List.mem_flatMap, List.mem_cons, Prod.mk.injEq, Prod.exists,
    List.mem_zipIdx_iff_getElem?, mem_unitEdges]
  constructor
  · rintro (⟨r, hr, h⟩ | ⟨u, t, q, hq, ⟨h1, h2⟩ | ⟨r, hr, h⟩⟩)
    · exact .inl ⟨0, Nat.zero_le _, r, hr, h⟩
    · exact .inr ⟨q, u, t, hq, h1, h2⟩
    · exact .inl ⟨q + 1, (List.getElem?_eq_some_iff.mp hq).1, r, hr, h⟩
  · rintro (⟨q, hq, r, hr, h⟩ | ⟨q, u, t, hq, h1, h2⟩)
    · rcases Nat.eq_zero_or_pos q with rfl | h0
      · exact .inl ⟨r, hr, h⟩
      · obtain ⟨⟨u, t⟩, hut⟩ : ∃ x, L[q - 1]? = some x :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        exact .inr ⟨u, t, q - 1, hut, .inr ⟨r, hr, by rwa [Nat.sub_add_cancel h0]⟩⟩
    · exact .inr ⟨u, t, q, hq, .inl ⟨h1, h2⟩⟩

private theorem edges_nodup (L : List (ℕ × ℕ)) : (edges L).Nodup := by
  have unit (q : ℕ) : (unitEdges q).Pairwise fun e f => e.2 < f.2 := by
    rw [unitEdges, List.pairwise_map]
    have : unitTable.Pairwise fun e f => e.2 < f.2 := by decide
    exact this.imp fun h => by simpa using h
  suffices H : (edges L).Pairwise fun e f => e.2 < f.2 from
    H.imp fun h e => absurd (congrArg Prod.snd e) (Nat.ne_of_lt h)
  rw [edges, List.pairwise_append]
  refine ⟨unit 0, ?_, ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun x _ => ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun e he => ?_, unit _⟩
      obtain ⟨r, hr, h0, -, h⟩ := mem_unitEdges.mp (show (e.1, e.2) ∈ _ from he)
      simp only [h]
      omega
    · have hz : (L.zipIdx.map Prod.snd).Pairwise (· < ·) := by
        rw [List.zipIdx_map_snd]
        exact List.pairwise_lt_range'
      rw [List.pairwise_map] at hz
      refine hz.imp fun {x y} hxy e he f hf => ?_
      have h1 : e.2 < 38 * (x.2 + 1) + 38 := by
        rcases List.mem_cons.mp he with rfl | he
        · simp only; omega
        · obtain ⟨r, hr, -, -, h⟩ := mem_unitEdges.mp (show (e.1, e.2) ∈ _ from he)
          omega
      have h2 : 38 * (y.2 + 1) ≤ f.2 := by
        rcases List.mem_cons.mp hf with rfl | hf
        · exact le_rfl
        · obtain ⟨r, hr, -, -, h⟩ := mem_unitEdges.mp (show (f.1, f.2) ∈ _ from hf)
          omega
      omega
  · intro e he f hf
    obtain ⟨r, hr, -, -, h1⟩ := mem_unitEdges.mp (show (e.1, e.2) ∈ _ from he)
    obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hf
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only; omega
    · obtain ⟨r', hr', -, -, h2⟩ := mem_unitEdges.mp (show (f.1, f.2) ∈ _ from hx)
      omega

private theorem parent_lt : ∀ r < 38, r ≠ 0 → parent r < r := by decide

section Instance

variable {L : List (ℕ × ℕ)}

private theorem edges_lt (hL : Valid L) (a b : ℕ) (h : (a, b) ∈ edges L) :
    a < b ∧ b < 38 * (L.length + 1) := by
  rcases mem_edges.mp h with ⟨q, hq, r, hr, h0, rfl, rfl⟩ | ⟨q, u, t, hq, rfl, rfl⟩
  · have := parent_lt r hr h0
    omega
  · have := (List.getElem?_eq_some_iff.mp hq).1
    obtain ⟨h1, h2⟩ := hL.2 q u t hq
    omega

private theorem edges_unique (a a' b : ℕ) (h : (a, b) ∈ edges L) (h' : (a', b) ∈ edges L) :
    a = a' := by
  rcases mem_edges.mp h with ⟨q, hq, r, hr, h0, rfl, rfl⟩ | ⟨q, u, t, hq, rfl, rfl⟩ <;>
    rcases mem_edges.mp h' with ⟨q', hq', r', hr', h0', rfl, h1⟩ | ⟨q', u', t', hq', rfl, h1⟩
  · obtain ⟨rfl, rfl⟩ : q = q' ∧ r = r' := by omega
    rfl
  · omega
  · omega
  · obtain rfl : q = q' := by omega
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hq.symm.trans hq'))
    rfl

private theorem edges_exists (b : ℕ) (h0 : 0 < b) (hb : b < 38 * (L.length + 1)) :
    ∃ a, (a, b) ∈ edges L := by
  by_cases h : b % 38 = 0
  · obtain ⟨⟨u, t⟩, hut⟩ : ∃ x, L[b / 38 - 1]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact ⟨_, mem_edges.mpr (.inr ⟨_, u, t, hut, rfl, by omega⟩)⟩
  · exact ⟨_, mem_edges.mpr (.inl ⟨b / 38, by omega, b % 38, by omega, h, rfl, by omega⟩)⟩

-- The children of a vertex in its unit.
private def childTable : List (ℕ × ℕ) :=
  [(1, 4), (2, 3), (0, 0), (0, 0), (5, 8), (6, 7), (0, 0), (0, 0), (9, 17), (10, 13), (11, 12),
    (0, 0), (0, 0), (14, 15), (0, 0), (16, 0), (0, 0), (18, 26), (19, 22), (20, 21), (0, 0),
    (0, 0), (23, 24), (0, 0), (25, 0), (0, 0), (27, 30), (28, 29), (0, 0), (0, 0), (31, 34),
    (32, 33), (0, 0), (0, 0), (35, 36), (0, 0), (37, 0), (0, 0)]

-- Every vertex of a unit has at most two children in the unit, and a port has only one.
private theorem children (r : ℕ) (hr : r < 38) (r' : ℕ) (hr' : r' < 38) (h0 : r' ≠ 0)
    (h : parent r' = r) :
    r' = (childTable.getD r (0, 0)).1 ∨
      (r' = (childTable.getD r (0, 0)).2 ∧ r ≠ 15 ∧ r ≠ 24 ∧ r ≠ 36) := by
  have key : ∀ r < 38, ∀ r' < 38, ¬ (r' ≠ 0 ∧ parent r' = r) ∨ r' = (childTable.getD r (0, 0)).1 ∨
      (r' = (childTable.getD r (0, 0)).2 ∧ r ≠ 15 ∧ r ≠ 24 ∧ r ≠ 36) := by
    decide
  exact (key r hr r' hr').resolve_left (not_not.mpr ⟨h0, h⟩)

private theorem degree_le (hL : Valid L) (v : Fin (38 * (L.length + 1))) :
    ((edgeGraph (38 * (L.length + 1)) (edges L)).neighborSet v).ncard ≤ 3 := by
  have hxy := children (v.val % 38) (by omega)
  generalize childTable.getD (v.val % 38) (0, 0) = c at hxy
  obtain ⟨x, y⟩ := c
  obtain ⟨a, ha⟩ : ∃ a, ∀ a', (a', v.val) ∈ edges L → a' = a := by
    by_cases h : ∃ a, (a, v.val) ∈ edges L
    · obtain ⟨a, ha⟩ := h
      exact ⟨a, fun a' ha' => edges_unique _ _ _ ha' ha⟩
    · exact ⟨0, fun a' ha' => absurd ⟨a', ha'⟩ h⟩
  have hsub : Fin.val '' (edgeGraph (38 * (L.length + 1)) (edges L)).neighborSet v ⊆
      {a, 38 * (v.val / 38) + x, if v.val % 38 = 15 ∨ v.val % 38 = 24 ∨ v.val % 38 = 36 then
        38 * (L.idxOf (v.val / 38, v.val % 38) + 1) else 38 * (v.val / 38) + y} := by
    rintro _ ⟨w, hw, rfl⟩
    rw [SimpleGraph.mem_neighborSet, edgeGraph_adj (edges_lt hL)] at hw
    rcases hw with hw | hw
    · rcases mem_edges.mp hw with ⟨q, hq, r, hr, h0, h1, h2⟩ | ⟨q, u, t, hq, h1, h2⟩
      · have hlr := parent_lt r hr h0
        have hq : v.val / 38 = q := by omega
        have hr' : v.val % 38 = parent r := by omega
        rw [h2]
        rcases hxy r hr h0 hr'.symm with h | ⟨h, h3, h4, h5⟩
        · right; left
          rw [hq, h]
        · right; right
          rw [ite_eq_right (by tauto), hq, h]
          rfl
      · obtain ⟨-, ht⟩ := hL.2 q u t hq
        have hu : v.val / 38 = u := by omega
        have ht' : v.val % 38 = t := by omega
        right; right
        have hi : L.idxOf (u, t) = q := by
          obtain ⟨hq, hq'⟩ := List.getElem?_eq_some_iff.mp hq
          rw [← hq', hL.1.idxOf_getElem]
        rw [ite_eq_left (by rw [ht']; exact ht), hu, ht', hi, h2]
        rfl
    · left
      exact ha _ hw
  calc _ = (Fin.val '' (edgeGraph (38 * (L.length + 1)) (edges L)).neighborSet v).ncard :=
        (Set.ncard_image_of_injective _ Fin.val_injective).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ 3 := by
      refine (Set.ncard_insert_le _ _).trans ?_
      have := Set.ncard_insert_le (38 * (v.val / 38) + x) {if v.val % 38 = 15 ∨ v.val % 38 = 24 ∨
        v.val % 38 = 36 then 38 * (L.idxOf (v.val / 38, v.val % 38) + 1) else 38 * (v.val / 38) + y}
      rw [Set.ncard_singleton] at this
      omega

-- The instance of a valid attachment list is a well-formed binary tree.
private theorem wellFormed_treeInst (hL : Valid L) :
    WellFormed (treeInst L) := by
  have hlt := edges_lt hL
  refine ⟨⟨⟨edges_nodup L, ?_⟩, ?_⟩, degree_le hL⟩
  · rintro ⟨a, b⟩ h
    obtain ⟨h1, h2⟩ := hlt a b h
    refine ⟨(by omega : a < 38 * (L.length + 1)), h2, (by omega : a ≠ b), fun h' => ?_⟩
    have := (hlt b a h').1
    omega
  · exact isTree_of_parents (n := 38 * (L.length + 1)) (by omega) hlt edges_unique edges_exists

private theorem nbr_iff (z z' : StatMech.Lattice.Site 2) :
    (hypercubicLattice 2).Adj z z' ↔ Nbr (z 0, z 1) (z' 0, z' 1) := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two]
  unfold Nbr
  simp only
  omega

-- The instance embeds in the grid if and only if its units can be placed.
private theorem feasible_treeInst (hL : Valid L) :
    UnitLengthTreeGridEmbedding.UnitLengthTreeGridEmbeddingFeasible (treeInst L) ↔
      ∃ g, Emb L g := by
  have hlt := edges_lt hL
  constructor
  · rintro ⟨f⟩
    have hf (v : ℕ) (hv : v < 38 * (L.length + 1)) := f ⟨v, hv⟩
    obtain ⟨g, hg⟩ : ∃ g : ℕ → Cell, ∀ v (hv : v < 38 * (L.length + 1)),
        g v = (f ⟨v, hv⟩ 0, f ⟨v, hv⟩ 1) :=
      ⟨fun v => if hv : v < 38 * (L.length + 1) then (f ⟨v, hv⟩ 0, f ⟨v, hv⟩ 1) else (0, 0),
        fun v hv => by simp [hv]⟩
    have adj (a b : ℕ) (h : (a, b) ∈ edges L) : Nbr (g a) (g b) := by
      obtain ⟨h1, h2⟩ := hlt a b h
      rw [hg a (by omega), hg b h2, ← nbr_iff]
      exact f.toHom.map_adj ((edgeGraph_adj hlt).mpr (.inl h))
    refine ⟨g, fun a ha b hb h => ?_, fun q hq r hr h0 => ?_, fun q p t h => ?_⟩
    · rw [hg a ha, hg b hb] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have : f ⟨a, ha⟩ = f ⟨b, hb⟩ := by
        funext i
        fin_cases i
        · exact h1
        · exact h2
      exact congrArg Fin.val (f.injective this)
    · exact adj _ _ (mem_edges.mpr (.inl ⟨q, hq, r, hr, h0, rfl, rfl⟩))
    · exact adj _ _ (mem_edges.mpr (.inr ⟨q, p, t, h, rfl, rfl⟩))
  · rintro ⟨g, hg⟩
    have adj (a b : ℕ) (h : (a, b) ∈ edges L) : Nbr (g a) (g b) := by
      rcases mem_edges.mp h with ⟨q, hq, r, hr, h0, rfl, rfl⟩ | ⟨q, u, t, hq, rfl, rfl⟩
      · exact hg.unit q hq r hr h0
      · exact hg.link q u t hq
    refine ⟨⟨⟨fun v => ![(g v).1, (g v).2], fun {u v} huv => ?_⟩, fun u v h => ?_⟩⟩
    · rw [nbr_iff]
      rcases (edgeGraph_adj hlt).mp huv with h | h
      · exact adj _ _ h
      · exact (adj _ _ h).symm
    · have h1 : (g u).1 = (g v).1 := congrFun h 0
      have h2 : (g u).2 = (g v).2 := congrFun h 1
      exact Fin.ext (hg.inj u u.isLt v v.isLt (Prod.ext h1 h2))

end Instance

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding

/-! ### Reading a dense formula -/

-- The state of the reader: is the first bit of a pair pending, that bit, the slots of the current
-- clause and the finished clauses.
private abbrev Reader := Bool × Bool × List (Bool × Bool) × List (List (Bool × Bool))

-- One bit of the formula. Two zeros end a clause, and every other pair is a slot.
private def read (x : Reader × Bool) : Reader :=
  if x.1.1 then
    if !x.1.2.1 && !x.2 then (false, false, [], x.1.2.2.2 ++ [x.1.2.2.1])
    else (false, false, x.1.2.2.1 ++ [(x.1.2.1, x.2)], x.1.2.2.2)
  else (true, x.2, x.1.2.2)

-- The clauses of the formula `w`, as lists of pairs of bits.
private def clausesOf (w : List Bool) : List (List (Bool × Bool)) :=
  (w.foldl (fun s b => read (s, b)) (false, false, [], [])).2.2.2

-- The slot that a pair of bits stands for.
private def slot (x : Bool × Bool) : Option Bool := if x.1 then some (!x.2) else none

private theorem foldl_read : ∀ (r : List Bool) (cur : List (Bool × Bool))
    (done : List (List (Bool × Bool))),
    ((r.foldl (fun s b => read (s, b)) (false, false, cur, done)).2.2.2).map (List.map slot) =
      done.map (List.map slot) ++ decodeAux r (cur.map slot).reverse
  | [], cur, done => by simp [decodeAux]
  | [a], cur, done => by cases a <;> simp [decodeAux, read]
  | a :: b :: r, cur, done => by
    have h : read (read ((false, false, cur, done), a), b) =
        if !a && !b then (false, false, [], done ++ [cur]) else
          (false, false, cur ++ [(a, b)], done) := by
      cases a <;> cases b <;> rfl
    rw [List.foldl_cons, List.foldl_cons, h]
    cases a <;> cases b
    · simp only [Bool.not_false, Bool.and_self, ite_true]
      rw [foldl_read]
      simp [decodeAux]
    · simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
      rw [foldl_read]
      simp [decodeAux, slot]
    · simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
      rw [foldl_read]
      simp [decodeAux, slot]
    · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
      rw [foldl_read]
      simp [decodeAux, slot]

private theorem clausesOf_map (w : List Bool) :
    (clausesOf w).map (List.map slot) = decodeCNF w := by
  rw [clausesOf, foldl_read]
  rfl

/-! ### The layout of a formula -/

-- Is the literal `(c, b)` present in the row? The column `i + 1` belongs to the variable `i`, and
-- the column `N + 1` to one more variable, whose positive literal is present in every row.
private def present (N : ℕ) (row : List (Bool × Bool)) (c : ℕ) (b : Bool) : Bool :=
  (decide (c = N + 1) && b) ||
    decide (0 < (row.zipIdx.flatMap fun x =>
      if decide (x.2 + 1 = c) && (x.1.1 && (x.1.2 != b)) then [0] else []).length)

private theorem present_iff {N : ℕ} {row : List (Bool × Bool)} {c : ℕ} {b : Bool} :
    present N row c b = true ↔
      (c = N + 1 ∧ b = true) ∨ 0 < c ∧ (row.map slot)[c - 1]? = some (some b) := by
  rw [present, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  refine or_congr Iff.rfl ?_
  rw [List.length_pos_iff_exists_mem]
  simp only [List.mem_flatMap, Prod.exists, List.mem_zipIdx_iff_getElem?, List.getElem?_map,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨z, x, y, i, hi, hz⟩
    split_ifs at hz with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨by omega, x, y, by rw [← h1]; simpa using hi, ?_⟩
      rw [slot, h2]
      cases y <;> cases b <;> simp at h3 ⊢
    · simp at hz
  · rintro ⟨h0, x, y, hi, hs⟩
    refine ⟨0, x, y, c - 1, hi, ?_⟩
    obtain ⟨rfl, rfl⟩ : x = true ∧ y = !b := by
      revert hs
      cases x <;> cases y <;> cases b <;> decide
    rw [ite_eq_left (by simp; omega)]
    exact List.mem_singleton_self 0

-- The literals that are present in the row of the clause `j`.
private def litOf (w : List Bool) (j c : ℕ) (b : Bool) : Bool :=
  present w.length ((clausesOf w).getD j []) c b

-- The attachment list of a formula. Its inner columns are `1, …, w.length + 1`.
private def listOf (w : List Bool) : List (ℕ × ℕ) :=
  layout (w.length + 3) (clausesOf w).length (litOf w)

private theorem signs_iff (w : List Bool) :
    (∃ σ : ℕ → Bool, ∀ j < (clausesOf w).length, ∀ up : Bool,
      ∃ c, 0 < c ∧ c + 1 < w.length + 3 ∧ litOf w j c (σ c == up) = true) ↔ SAT w := by
  have hget (j : ℕ) : (decodeCNF w)[j]? = ((clausesOf w)[j]?).map (List.map slot) := by
    rw [← clausesOf_map, List.getElem?_map]
  constructor
  · rintro ⟨σ, hσ⟩
    let up := !σ (w.length + 1)
    refine ⟨(List.range w.length).map fun i => σ (i + 1) == up, fun d hd => ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
    rw [hget, Option.map_eq_some_iff] at hj
    obtain ⟨r, hr, rfl⟩ := hj
    obtain ⟨c, h0, hc, h⟩ := hσ j (List.getElem?_eq_some_iff.mp hr).1 up
    rw [litOf, List.getD_eq_getElem?_getD, hr, Option.getD_some, present_iff] at h
    rcases h with ⟨rfl, h⟩ | ⟨-, h⟩
    · exact absurd h (by simp only [up]; cases σ (w.length + 1) <;> decide)
    · have hcl : c - 1 < w.length := by
        have h1 := (List.getElem?_eq_some_iff.mp h).1
        by_contra hc'
        have hl := length_le_of_mem_decodeAux w [] _ hd
        simp only [List.length_nil, zero_add] at hl
        obtain rfl : c = w.length + 1 := by omega
        omega
      refine ⟨c - 1, _, h, ?_⟩
      rw [List.getElem?_map, List.getElem?_range hcl, Option.map_some, Nat.sub_add_cancel h0]
  · rintro ⟨a, ha⟩
    refine ⟨fun c => if c = w.length + 1 then false else a.getD (c - 1) false, fun j hj up => ?_⟩
    cases up
    · refine ⟨w.length + 1, by omega, by omega, ?_⟩
      rw [litOf, present_iff]
      exact .inl ⟨rfl, by simp⟩
    · obtain ⟨r, hr⟩ : ∃ r, (clausesOf w)[j]? = some r := ⟨_, List.getElem?_eq_getElem hj⟩
      have hd : r.map slot ∈ decodeCNF w := by
        refine List.mem_of_getElem? (i := j) ?_
        rw [hget, hr, Option.map_some]
      obtain ⟨i, b, h1, h2⟩ := ha _ hd
      have hl := length_le_of_mem_decodeAux w [] _ hd
      simp only [List.length_nil, zero_add] at hl
      have hi := (List.getElem?_eq_some_iff.mp h1).1
      refine ⟨i + 1, by omega, by omega, ?_⟩
      rw [litOf, List.getD_eq_getElem?_getD, hr, Option.getD_some, present_iff]
      refine .inr ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel, h1]
      dsimp only
      rw [ite_eq_right (by omega), Nat.add_sub_cancel, List.getD_eq_getElem?_getD, h2]
      simp

-- **The reduction is correct.** The tree of a formula embeds in the grid if and only if the
-- formula is satisfiable.
private theorem feasible_iff (w : List Bool) :
    UnitLengthTreeGridEmbedding.UnitLengthTreeGridEmbeddingFeasible (treeInst (listOf w)) ↔
      SAT w := by
  rw [listOf, feasible_treeInst layout_valid, ← signs_iff]
  exact ⟨fun ⟨_, hg⟩ => exists_signs (by omega) layout_valid hg,
    fun ⟨_, hσ⟩ => exists_layout_emb (by omega) hσ⟩

/-! ### Polynomial time -/

private theorem length_encode_one {α : Type} [BitstringEncoding α] (x : α) :
    (bitEncode [x]).length = 2 * (bitEncode x).length + 1 := by
  rw [PolyRaw.encode_cons, PolyRaw.encode_nil, List.append_nil, length_delimit]

private theorem length_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α)
    (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  rw [PolyRaw.encode_pair, List.length_append, length_delimit]

private theorem length_bool (b : Bool) : (bitEncode b).length = 1 := rfl

-- A size of the state of the reader that grows by at most `27` with every bit.
private def weight (s : Reader) : ℕ := (bitEncode s.2.2.2).length + 3 * (bitEncode s.2.2.1).length

private theorem weight_read (s : Reader) (b : Bool) : weight (read (s, b)) ≤ weight s + 27 := by
  obtain ⟨p, a, cur, done⟩ := s
  have h0 : (bitEncode ([] : List (Bool × Bool))).length = 0 := rfl
  cases p
  · exact Nat.le_add_right _ _
  · have e : read ((true, a, cur, done), b) = if !a && !b then (false, false, [], done ++ [cur])
        else (false, false, cur ++ [(a, b)], done) := rfl
    rw [e]
    unfold weight
    split_ifs
    · simp only [PolyRaw.encode_append, List.length_append, length_encode_one, h0]
      omega
    · simp only [PolyRaw.encode_append, List.length_append, length_encode_one, length_pair,
        length_bool]
      omega

private theorem weight_foldl : ∀ (l : List Bool) (s : Reader),
    weight (l.foldl (fun s b => read (s, b)) s) ≤ weight s + 27 * l.length
  | [], s => by simp
  | b :: l, s => by
    have h1 := weight_read s b
    have h2 := weight_foldl l (read (s, b))
    rw [List.foldl_cons, List.length_cons]
    omega

private theorem length_reader (s : Reader) : (bitEncode s).length =
    7 + 2 * (bitEncode s.2.2.1).length + (bitEncode s.2.2.2).length := by
  obtain ⟨p, a, cur, done⟩ := s
  simp only [length_pair, length_bool]
  omega

private theorem foldl_bound (s : Reader) (l : List Bool) :
    (bitEncode (l.foldl (fun s b => read (s, b)) s)).length ≤
      (Polynomial.C 34 * Polynomial.X : Polynomial ℕ).eval (bitEncode (s, l)).length := by
  have h1 := weight_foldl l s
  have h2 := PolyRaw.length_le_encode_list l
  rw [length_reader, length_pair, length_reader]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  unfold weight at h1
  omega

open PolyRaw (pair fst snd const singleton cons nil append ite boolOp natAdd natMul listMap
  listFlatMap listFlatMapIdx snd_fst snd_snd)

private theorem polyRead : PolyRaw read := by
  have h1 : PolyRaw fun x : Reader × Bool => x.1.2 := fst.comp snd
  have h2 : PolyRaw fun x : Reader × Bool => x.1.2.2 := h1.comp snd
  have hcur : PolyRaw fun x : Reader × Bool => x.1.2.2.1 := h2.comp fst
  have hdone : PolyRaw fun x : Reader × Bool => x.1.2.2.2 := h2.comp snd
  have hb : PolyRaw fun x : Reader × Bool => x.2 := snd
  refine ite (fst.comp fst) (ite (boolOp (fun a b => !a && !b) (h1.comp fst) hb) ?_ ?_) ?_
  · exact pair (const false) (pair (const false) (pair nil (append hdone (singleton hcur))))
  · exact pair (const false) (pair (const false) (pair (append hcur (singleton
      (pair (h1.comp fst) hb))) hdone))
  · exact pair (const true) (pair hb h2)

private theorem polyClausesOf : PolyRaw clausesOf := by
  have h := (pair (const ((false, false, [], []) : Reader)) PolyRaw.id).comp
    (PolyRaw.foldl polyRead _ foldl_bound)
  exact ((h.comp snd).comp snd).comp snd

-- What the flags and bars depend on: the number of columns, of rows and of variables, the lists of
-- the columns and of the rows, and the clauses.
private abbrev Context := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × List (List (Bool × Bool))

private def contextOf (w : List Bool) : Context :=
  ((w.length + 3, (clausesOf w).length, w.length),
    (List.range (w.length + 3), List.range (clausesOf w).length), clausesOf w)

private theorem polyContextOf : PolyRaw contextOf := by
  have hK : PolyRaw fun w : List Bool => w.length + 3 := natAdd PolyRaw.length (const 3)
  have hm : PolyRaw fun w : List Bool => (clausesOf w).length := polyClausesOf.comp PolyRaw.length
  refine pair (pair hK (pair hm PolyRaw.length)) (pair (pair ?_ ?_) polyClausesOf)
  · refine PolyRaw.range hK (Polynomial.X + Polynomial.C 3) fun w => ?_
    have := PolyRaw.length_le_encode_list w
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  · exact polyClausesOf.comp PolyRaw.rangeLength

private theorem polyPresent (b : Bool) :
    PolyRaw fun p : ℕ × List (Bool × Bool) × ℕ => present p.1 p.2.1 p.2.2 b := by
  refine boolOp (· || ·) (boolOp (· && ·) ((pair snd_snd (natAdd fst (const 1))).comp PolyRaw.natEq)
    (const b)) ?_
  refine (pair (const 0) (PolyRaw.comp ?_ PolyRaw.length)).comp PolyRaw.natLt
  refine listFlatMapIdx (h := fun p : ℕ × List (Bool × Bool) × ℕ => p.2.1)
    (f := fun p x => if decide (x.2 + 1 = p.2.2) && (x.1.1 && (x.1.2 != b)) then [0] else [])
    snd_fst ?_
  have h1 : PolyRaw fun q : (ℕ × List (Bool × Bool) × ℕ) × (Bool × Bool) × ℕ => q.2.1 := snd_fst
  exact ite (boolOp (· && ·) ((pair (natAdd snd_snd (const 1)) (fst.comp snd_snd)).comp
    PolyRaw.natEq) (boolOp (fun u v => u && (v != b)) (h1.comp fst) (h1.comp snd)))
      (const [0]) nil

-- `bar` on a context, a column and a height.
private theorem polyBar (b : Bool) : PolyRaw fun p : (Context × ℕ) × ℕ =>
    bar p.1.1.1.1 p.1.1.1.2.1 p.1.2 b p.2 := by
  have hγ : PolyRaw fun p : (Context × ℕ) × ℕ => p.1.1.1 := (fst.comp fst).comp fst
  have hc : PolyRaw fun p : (Context × ℕ) × ℕ => p.1.2 := fst.comp snd
  exact natAdd (natAdd (natMul (const 2) (hγ.comp fst)) (natMul (natAdd (natMul (const 2) hc)
    (const (if b then 0 else 1))) (natAdd (hγ.comp snd_fst) (const 1)))) snd

-- The bars of the layout.
private def barsOf (γ : Context) : List (ℕ × ℕ) := γ.2.1.1.flatMap fun c =>
  ((2 * c + 1, portOf true) :: γ.2.1.2.map fun j => (bar γ.1.1 γ.1.2.1 c true j, 36)) ++
    (2 * c + 1, portOf false) :: γ.2.1.2.map fun j => (bar γ.1.1 γ.1.2.1 c false j, 36)

private theorem polyBarsOf : PolyRaw barsOf := by
  have one (b : Bool) : PolyRaw fun p : Context × ℕ => (2 * p.2 + 1, portOf b) ::
      p.1.2.1.2.map fun j => (bar p.1.1.1 p.1.1.2.1 p.2 b j, 36) := by
    refine cons (pair (natAdd (natMul (const 2) snd) (const 1)) (const _)) ?_
    exact listMap (h := fun p : Context × ℕ => p.1.2.1.2)
      (f := fun p j => (bar p.1.1.1 p.1.1.2.1 p.2 b j, 36)) ((fst.comp snd_fst).comp snd)
      (pair (polyBar b) (const 36))
  exact listFlatMap (h := fun γ : Context => γ.2.1.1) (f := fun γ c =>
    ((2 * c + 1, portOf true) :: γ.2.1.2.map fun j => (bar γ.1.1 γ.1.2.1 c true j, 36)) ++
      (2 * c + 1, portOf false) :: γ.2.1.2.map fun j => (bar γ.1.1 γ.1.2.1 c false j, 36))
    (snd_fst.comp fst) (append (one true) (one false))

-- The flags of one bar in one row.
private def flagOf (b : Bool) (p : (Context × List (Bool × Bool) × ℕ) × ℕ) : List (ℕ × ℕ) :=
  (if isEnd p.1.1.1.1 p.2 || !present p.1.1.1.2.2 p.1.2.1 p.2 b then
      [(bar p.1.1.1.1 p.1.1.1.2.1 p.2 b (p.1.2.2 + 1), 15)] else []) ++
    if isEnd p.1.1.1.1 p.2 then [(bar p.1.1.1.1 p.1.1.1.2.1 p.2 b (p.1.2.2 + 1), 24)] else []

private theorem polyFlagOf (b : Bool) : PolyRaw (flagOf b) := by
  have hγ : PolyRaw fun p : (Context × List (Bool × Bool) × ℕ) × ℕ => p.1.1 := fst.comp fst
  have hx : PolyRaw fun p : (Context × List (Bool × Bool) × ℕ) × ℕ => p.1.2 := fst.comp snd
  have hc : PolyRaw fun p : (Context × List (Bool × Bool) × ℕ) × ℕ => p.2 := snd
  have hn := hγ.comp fst
  have hend : PolyRaw fun p : (Context × List (Bool × Bool) × ℕ) × ℕ => isEnd p.1.1.1.1 p.2 :=
    boolOp (· || ·) ((pair hc (const 0)).comp PolyRaw.natEq)
      ((pair (natAdd hc (const 1)) (hn.comp fst)).comp PolyRaw.natEq)
  have hhas : PolyRaw fun p : (Context × List (Bool × Bool) × ℕ) × ℕ =>
      present p.1.1.1.2.2 p.1.2.1 p.2 b := (pair (hn.comp snd_snd) (pair (hx.comp fst) hc)).comp
        (polyPresent b)
  have hbar : PolyRaw fun p : (Context × List (Bool × Bool) × ℕ) × ℕ =>
      bar p.1.1.1.1 p.1.1.1.2.1 p.2 b (p.1.2.2 + 1) :=
    (pair (pair hγ hc) (natAdd (hx.comp snd) (const 1))).comp (polyBar b)
  exact append (ite (boolOp (fun u v => u || !v) hend hhas) (singleton (pair hbar (const 15))) nil)
    (ite hend (singleton (pair hbar (const 24))) nil)

-- The flags of the layout.
private def flagsOf (γ : Context) : List (ℕ × ℕ) :=
  γ.2.2.zipIdx.flatMap fun x => γ.2.1.1.flatMap fun c =>
    flagOf true ((γ, x), c) ++ flagOf false ((γ, x), c)

private theorem polyFlagsOf : PolyRaw flagsOf := by
  refine listFlatMapIdx (h := fun γ : Context => γ.2.2) (f := fun γ x => γ.2.1.1.flatMap fun c =>
    flagOf true ((γ, x), c) ++ flagOf false ((γ, x), c)) snd_snd ?_
  exact listFlatMap (h := fun p : Context × List (Bool × Bool) × ℕ => p.1.2.1.1)
    (f := fun p c => flagOf true (p, c) ++ flagOf false (p, c)) ((fst.comp snd_fst).comp fst)
    (append (polyFlagOf true) (polyFlagOf false))

private theorem flatMap_zipIdx {α β : Type} (l : List α) (d : α) (f : α × ℕ → List β) :
    l.zipIdx.flatMap f = (List.range l.length).flatMap fun j => f (l.getD j d, j) := by
  have h : l.zipIdx = (List.range l.length).map fun j => (l.getD j d, j) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_zipIdx] at h1
      simp [List.getD_eq_getElem?_getD, h1]
  rw [h, List.flatMap_map]

private theorem listOf_eq (w : List Bool) : listOf w =
    (List.range (2 * (w.length + 3) - 1)).map (fun k => (k, 36)) ++ barsOf (contextOf w) ++
      flagsOf (contextOf w) := by
  rw [listOf, layout, flagsOf, flatMap_zipIdx _ []]
  rfl

private theorem polyListOf : PolyRaw listOf := by
  have hK : PolyRaw fun w : List Bool => 2 * (w.length + 3) - 1 :=
    PolyRaw.natSub (natMul (const 2) (natAdd PolyRaw.length (const 3))) (const 1)
  have hs : PolyRaw fun w : List Bool =>
      (List.range (2 * (w.length + 3) - 1)).map fun k => (k, 36) := by
    refine listMap (h := fun w : List Bool => List.range (2 * (w.length + 3) - 1))
      (f := fun _ k => (k, 36)) (PolyRaw.range hK (Polynomial.C 2 * Polynomial.X + Polynomial.C 5)
        fun w => ?_) (pair snd (const 36))
    have := PolyRaw.length_le_encode_list w
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    omega
  exact (append (append hs (polyContextOf.comp polyBarsOf)) (polyContextOf.comp polyFlagsOf)).congr
    fun w => (listOf_eq w).symm

private theorem polyUnitEdges : PolyRaw unitEdges :=
  listMap (h := fun _ : ℕ => unitTable) (f := fun q e => (38 * q + e.1, 38 * q + e.2))
    (const unitTable) (pair (natAdd (natMul (const 38) fst) snd_fst)
      (natAdd (natMul (const 38) fst) snd_snd))

private theorem polyTreeInst : PolyRaw treeInst := by
  refine pair (natMul (const 38) (natAdd PolyRaw.length (const 1))) (append (const _) ?_)
  refine listFlatMapIdx (h := fun L : List (ℕ × ℕ) => L) (f := fun _ x =>
    (38 * x.1.1 + x.1.2, 38 * (x.2 + 1)) :: unitEdges (x.2 + 1)) PolyRaw.id ?_
  have h1 : PolyRaw fun p : List (ℕ × ℕ) × (ℕ × ℕ) × ℕ => p.2.1 := snd_fst
  have h2 : PolyRaw fun p : List (ℕ × ℕ) × (ℕ × ℕ) × ℕ => p.2.2 + 1 := natAdd snd_snd (const 1)
  exact cons (pair (natAdd (natMul (const 38) (h1.comp fst)) (h1.comp snd)) (natMul (const 38) h2))
    (h2.comp polyUnitEdges)

/-! ### The reduction -/

private theorem dec_treeInst (w : List Bool) :
    binaryTreePartialGridRecognitionDec (bitEncode (treeInst (listOf w))) = denseSatDec w := by
  simp only [binaryTreePartialGridRecognitionDec, bitDecode_bitEncode, denseSatDec]
  exact decide_eq_decide.mpr
    ((and_iff_right (wellFormed_treeInst layout_valid)).trans (feasible_iff w))

/-- **SAT reduces to BINARY TREE ∩ PARTIAL GRID RECOGNITION.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Gregori (1989); de Sá, da Fonseca, Machado and de
Figueiredo (2011). -/
public theorem satDec_polyManyOneRed_binaryTreePartialGridRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec binaryTreePartialGridRecognitionDec :=
  (CookLevin.Hardness.denseSatDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans
    ⟨fun w => bitEncode (treeInst (listOf w)), (PolyRaw.isPolyTime (polyListOf.comp
      polyTreeInst)).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
      fun w => (dec_treeInst w).symm⟩

end MetaMathlibExt.Complexity.NPComplete.BinaryTreePartialGridRecognition
