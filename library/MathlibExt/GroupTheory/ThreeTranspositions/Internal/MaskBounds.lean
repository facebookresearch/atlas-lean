/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence

/-!
# Lower bounds for commuting profiles, up to symmetry

A lower bound consists of a small list of required points and a list of third-point
deductions. Inspect a subsystem in some orientation. Each point not in the lower
bound, if present, leads after a change of coordinates to a strictly later bound.
Thus at a maximal bound the inspected profile is exact. This method does not
require a list of all the translates of the possible masks.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence

/- An interval of `n` tests, splitting to depth `d`. -/
@[expose] public def checkAll (n d : Nat) (f : Nat → Bool) : Bool :=
  decide (n ≤ 2 ^ d) && Book.every (fun i => if i < n then f i else true) d 0

/- Read a single entry of an interval check. -/
public lemma checkAll_sound {n d : Nat} {f : Nat → Bool} (h : checkAll n d f = true)
    (i : Nat) (hi : i < n) : f i = true := by
  rw [checkAll, Bool.and_eq_true, decide_eq_true_eq] at h
  have v := Book.range_sound (n := i) h.2 (by simp) (by simpa using hi.trans_le h.1)
  simpa only [ite_eq_left hi] using v

namespace Bounds

/- Agreement on the first `n` labels. -/
@[expose] public def Exact (P : Nat → Prop) (n m : Nat) :=
  ∀ i < n, P i ↔ m.testBit i = true

/- The families considered here are closed under taking inverse images, and
have members closed under taking thirds. -/
public structure Family (n : Nat) (r a : Nat → Nat → Nat) (F : (Nat → Prop) → Prop) : Prop where
  move : ∀ P, F P → ∀ i, F (P ∘ a i)
  third : ∀ P, F P → ∀ i < n, ∀ j < n, P i → P j → P (r i j)

/- A packed list of nine-bit indices, low five bits giving its length. -/
@[expose] public def word (a : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, j => j
  | d+1, w, j => a (w % 512) (word a d (w / 512) j)

/- Action of one encoded word. -/
@[expose] public def act (a : Nat → Nat → Nat) (w : Nat) := word a (w % 32) (w / 32)

/- Form the mask of the images of a list of labels. -/
@[expose] public def gather (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, w => gather f d (w / 512) ||| (1 <<< f (w % 512))

/- The specified generators in a given orientation. -/
@[expose] public def basis (f : Nat → Nat) (w : Nat) := gather f (w % 32) (w / 32)

/- A script with one pair of labels per deduction and the length in the low ten bits. -/
@[expose] public def fill (n : Nat) (r : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | d+1, script, m =>
    let x := script % 512
    let y := script / 512 % 512
    let b := if x < n && y < n && m.testBit x && m.testBit y then m ||| (1 <<< r x y) else m
    fill n r d (script / 262144) b

/- Apply a packed third-point script. -/
@[expose] public def grow (n : Nat) (r : Nat → Nat → Nat) (script m : Nat) :=
  fill n r (script % 1024) (script / 1024) m

/- A single way of improving a lower bound from one more marked label. -/
public structure Jump where
  extra : Nat
  dst : Nat
  derive : Nat
  move : Nat

/- One lower bound, its inspected subsystem and the improvements from additional labels. -/
public structure Row where
  generators : Nat
  mask : Nat
  derive : Nat
  width : Nat
  turn : Nat
  pattern : Nat
  branches : Nat
  jump : Nat → Jump
  choose : Nat → Nat
  twist : Nat → Nat

/- Fields of a row. At each jump the low 16 bits encode the extra point
and destination, followed by the script and change of coordinates. -/
@[expose] public def Row.packed (gens mask derive width turn pattern branches
    scriptBits moveBits jumps twistBits shifts : Nat) : Row where
  generators := gens
  mask := mask
  derive := derive
  width := width
  turn := turn
  pattern := pattern
  branches := branches
  jump j :=
    let x := jumps >>> (j * (16 + scriptBits + moveBits))
    ⟨x % 512, (x / 512) % 128, Book.field (x >>> 16) 0 scriptBits,
      Book.field (x >>> (16 + scriptBits)) 0 moveBits⟩
  choose i := Book.field shifts i (5 + twistBits) % 32
  twist i := Book.field shifts i (5 + twistBits) / 32

/- A sequence of lower bounds. -/
public structure Search where
  n : Nat
  r : Nat → Nat → Nat
  a : Nat → Nat → Nat
  count : Nat
  row : Nat → Row

/- Inclusion of masks. -/
@[expose] public def sub (x y : Nat) := (x &&& y) == x

namespace Search

/- Check the improvement for one representative of a class of additional marks. -/
@[expose] public def advance (s : Search) (k : Nat) (v : Jump) : Bool :=
  let m := (s.row k).mask ||| (1 <<< v.extra)
  k < v.dst && v.dst < s.count &&
    sub (basis (act s.a v.move) (s.row v.dst).generators) (grow s.n s.r v.derive m)

/- A mark outside the lower bound can be transported to one of the representatives. -/
@[expose] public def inspect (s : Search) (b : Row) (i : Nat) : Bool :=
  let x := act s.a b.turn i
  let c := b.choose i
  let u := act s.a (b.twist i)
  if b.pattern.testBit i then b.mask.testBit x else
    c < b.branches && u (b.jump c).extra == x && sub (basis u b.generators) b.mask

/- Check all transitions of a row. -/
@[expose] public def valid (s : Search) (k : Nat) : Bool :=
  let b := s.row k
  sub b.mask (grow s.n s.r b.derive (basis id b.generators)) &&
    checkAll b.branches 5 (fun c => s.advance k (b.jump c)) &&
    checkAll b.width 9 (s.inspect b)

/- Certificate that the initial generators are empty and each row passes. -/
@[expose] public def check (s : Search) : Bool :=
  0 < s.count && (s.row 0).generators == 0 && checkAll s.count 7 s.valid

end Search

variable {n : Nat} {r a : Nat → Nat → Nat} {F : (Nat → Prop) → Prop} {P : Nat → Prop}

/- All specified positive labels are present in the profile. -/
@[expose] public def Knows (P : Nat → Prop) (m : Nat) := ∀ i, m.testBit i = true → P i

private lemma empty : Knows P 0 := by simp [Knows]

/- Adding a single mark augments the lower bound by one bit. -/
public lemma add {m i : Nat} : Knows P (m ||| (1 <<< i)) ↔ Knows P m ∧ P i := by
  simp only [Knows, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.testBit_two_pow, decide_eq_true_eq]
  exact ⟨fun h => ⟨fun j hj => h _ (.inl hj), h i (.inr rfl)⟩,
    fun h j e => e.elim (h.1 j) (fun eq => eq ▸ h.2)⟩

/- A subset of a known mask is known. -/
public lemma smaller {x y : Nat} (c : sub x y = true) (p : Knows P y) : Knows P x := by
  intro i h
  have eq := congrArg (fun m : Nat => m.testBit i) (eq_of_beq c)
  simp only [Nat.testBit_and, h, Bool.true_and] at eq
  exact p i eq

/- Pull a list of marked points back along a map. -/
public lemma pulled {g : Nat → Nat} {w : Nat} (h : Knows P (basis g w)) :
    Knows (P ∘ g) (basis id w) := by
  have aux (d v : Nat) (m : Knows P (gather g d v)) : Knows (P ∘ g) (gather id d v) := by
    induction d generalizing v with
    | zero => exact empty
    | succ d ih =>
      rw [gather, add] at m ⊢
      exact ⟨ih _ m.1, m.2⟩
  exact aux _ _ h

/- A word in the generators preserves the family. -/
public lemma moved (A : Family n r a F) (p : F P) (w : Nat) : F (P ∘ act a w) := by
  have aux (d v : Nat) (Q : Nat → Prop) (q : F Q) : F (Q ∘ word a d v) := by
    induction d generalizing Q v with
    | zero => exact q
    | succ d ih => exact ih (v / 512) _ (A.move Q q (v % 512))
  exact aux _ _ P p

/- Every third-point script preserves the validity of a lower bound. -/
public lemma expanded (A : Family n r a F) (p : F P) {m : Nat} (b : Knows P m) (script : Nat) :
    Knows P (grow n r script m) := by
  have aux (d w x : Nat) (h : Knows P x) : Knows P (fill n r d w x) := by
    induction d generalizing w x with
    | zero => exact h
    | succ d ih =>
      rw [fill]
      apply ih
      split
      · rename_i l
        simp only [Bool.and_eq_true, decide_eq_true_eq] at l
        exact add.mpr ⟨h, A.third P p _ l.1.1.1 _ l.1.1.2 (h _ l.1.2) (h _ l.2)⟩
      exact h
  exact aux _ _ _ b

/- A row is reached when its generators are simultaneously marked. -/
@[expose] public def Reached (s : Search) (F : (Nat → Prop) → Prop) (k : Nat) :=
  k < s.count ∧ ∃ P, F P ∧ Knows P (basis id (s.row k).generators)

/- No strictly later row can be reached. -/
@[expose] public def Last (s : Search) (F : (Nat → Prop) → Prop) (k : Nat) :=
  ∀ j, k < j → ¬ Reached s F j

/- At a last possible row, the inspected part of every witness is exact. -/
public theorem terminal (s : Search) (A : Family s.n s.r s.a F) (cert : s.check = true)
    {k : Nat} (hk : k < s.count) (stop : Last s F k) {Q : Nat → Prop}
    (q : F Q) (u : Knows Q (basis id (s.row k).generators)) :
    Exact (Q ∘ act s.a (s.row k).turn) (s.row k).width (s.row k).pattern := by
  rw [Search.check, Bool.and_eq_true] at cert
  let b := s.row k
  have v : sub b.mask (grow s.n s.r b.derive (basis id b.generators)) = true ∧
      checkAll b.branches 5 (fun c => s.advance k (b.jump c)) = true ∧
      checkAll b.width 9 (s.inspect b) = true := by
    have l := checkAll_sound cert.2 k hk
    simpa only [Search.valid, Bool.and_eq_true, and_assoc, b] using l
  have cover {T : Nat → Prop} (p : F T) (m : Knows T (basis id b.generators)) :
      Knows T b.mask := smaller v.1 (expanded A p m _)
  intro i hi
  have l := checkAll_sound v.2.2 _ hi
  simp only [Search.inspect] at l
  split at l
  · exact ⟨fun _ => ‹_›, fun _ => cover q u _ l⟩
  rename_i neg
  refine ⟨fun m => ?_, fun h => (neg h).elim⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at l
  let z := b.jump (b.choose i)
  let T := Q ∘ act s.a (b.twist i)
  have p : F T := moved A q _
  have b₁ : Knows T b.mask := cover p (pulled (smaller l.2 (cover q u)))
  have b₂ : Knows T (b.mask ||| (1 <<< z.extra)) := by
    refine add.mpr ⟨b₁, ?_⟩
    change Q (act s.a (b.twist i) (b.jump (b.choose i)).extra)
    rw [l.1.2]; exact m
  have j := checkAll_sound v.2.1 _ l.1.1
  simp only [Search.advance, Bool.and_eq_true, decide_eq_true_eq] at j
  apply False.elim
  apply stop _ j.1.1
  exact ⟨j.1.2, T ∘ act s.a z.move, moved A p _, pulled (smaller j.2 (expanded A p b₂ _))⟩

/- Choose the last reachable row in a nonempty family. -/
public theorem maximal (s : Search) (A : Family s.n s.r s.a F) (ne : ∃ P, F P)
    (cert : s.check = true) : ∃ k < s.count, Last s F k ∧
      ∃ P, F P ∧ Exact P (s.row k).width (s.row k).pattern := by
  classical
  have start : Reached s F 0 := by
    obtain ⟨Q, q⟩ := ne
    simp only [Search.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cert
    exact ⟨cert.1.1, Q, q, by rw [cert.1.2]; exact empty⟩
  let k := Nat.findGreatest (Reached s F) s.count
  obtain ⟨hk, Q, q, u⟩ := Nat.findGreatest_spec (Nat.zero_le s.count) start
  have stop : Last s F k := fun _ h v => Nat.findGreatest_is_greatest h (le_of_lt v.1) v
  exact ⟨k, hk, stop, Q ∘ act s.a (s.row k).turn, moved A q _, terminal s A cert hk stop q u⟩

/- Some listed pattern occurs in any nonempty invariant family. -/
public theorem result (s : Search) (A : Family s.n s.r s.a F) (ne : ∃ P, F P)
    (cert : s.check = true) :
    ∃ k < s.count, ∃ P, F P ∧ Exact P (s.row k).width (s.row k).pattern := by
  obtain ⟨k, hk, _, h⟩ := maximal s A ne cert
  exact ⟨k, hk, h⟩

end Bounds

end MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence
