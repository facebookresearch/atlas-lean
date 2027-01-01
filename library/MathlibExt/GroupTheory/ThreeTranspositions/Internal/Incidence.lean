/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public meta import Lean.Elab.Term
public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.ReducedModules
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group

/-!
# Checking finite deductions in a reflection system

An entry records a commuting pair, a noncommuting pair, or a line. A deduction
uses only earlier entries, reflecting known pairs or identifying the image of
the third point on a line. A new point may be named by its defining reflection.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence

open Lean in
/- Join hexadecimal chunks from most to least significant, retaining leading zeros. -/
scoped macro "incidenceHex% " xs:num+ : term => do
  let mut digits := "0x"
  for x in xs do
    let some s := x.raw.reprint | Macro.throwErrorAt x "expected hexadecimal digits"
    let s := s.trimAscii
    unless s.startsWith "0x" do Macro.throwErrorAt x "expected a hexadecimal numeral"
    digits := digits ++ (s.drop 2).toString
  return ⟨Syntax.mkNumLit digits⟩

/- The third field is `0` for a moving pair, `1` for a fixed pair, and `z+2` for a line. -/
public structure Fact where
  a : Nat
  b : Nat
  k : Nat

public instance instDecidableEqFact : DecidableEq Fact := fun f g =>
  decidable_of_iff (f.a = g.a ∧ f.b = g.b ∧ f.k = g.k) (by cases f; cases g; simp)

namespace Fact

/- Image of the second label under the first, used only for a known action. -/
@[expose] public def out (f : Fact) := if f.k == 1 then f.b else f.k - 2

/- Interpretation of one entry for a labelling of the point set. -/
@[expose] public def Holds {G : Type} [Group G] (p : Nat → G) (f : Fact) : Prop :=
  (Commute (p f.a) (p f.b) ↔ f.k = 1) ∧
    (f.k ≠ 0 → p f.a * p f.b * (p f.a)⁻¹ = p f.out)

/- The two pair orientations and four further orderings of a known line. -/
@[expose] public def perm (f : Fact) (i : Nat) : Fact :=
  if i = 0 then f else if i = 1 then ⟨f.b, f.a, f.k⟩ else if f.k < 2 then f else
  if i = 2 then ⟨f.a, f.out, f.b + 2⟩ else if i = 3 then ⟨f.out, f.a, f.b + 2⟩ else
  if i = 4 then ⟨f.b, f.out, f.a + 2⟩ else ⟨f.out, f.b, f.a + 2⟩

end Fact

variable {G : Type} [Group G] {D : Set G} {p : Nat → G} {x y z : G}

private def R (x y : G) := x * y * x⁻¹

private lemma fixed (x y : G) : R x y = y ↔ Commute x y := by
  rw [R, mul_inv_eq_iff_eq_mul]; rfl

private lemma shift (g x y : G) : Commute (R g x) (R g y) ↔ Commute x y := by
  change Commute (MulAut.conj g x) (MulAut.conj g y) ↔ _
  simp only [Commute, SemiconjBy, ← map_mul, EmbeddingLike.apply_eq_iff_eq]

private lemma dist (g x y : G) : R g (R x y) = R (R g x) (R g y) := by
  simp [R, mul_assoc]

private lemma mkFixed {a b : Nat} (h : Commute (p a) (p b)) :
    Fact.Holds p ⟨a, b, 1⟩ := ⟨⟨fun _ => rfl, fun _ => h⟩, fun _ => (fixed _ _).mpr h⟩

private lemma mkMoved {a b : Nat} (h : ¬ Commute (p a) (p b)) :
    Fact.Holds p ⟨a, b, 0⟩ := ⟨by simpa using h, fun e => (e rfl).elim⟩

private lemma mkLine {a b c : Nat} (h : ¬ Commute (p a) (p b)) (t : R (p a) (p b) = p c) :
    Fact.Holds p ⟨a, b, c + 2⟩ := ⟨by simpa using h, fun _ => by simpa [Fact.out, R] using t⟩

private lemma lineData {f : Fact} (h : Fact.Holds p f) (l : 2 ≤ f.k) :
    ¬ Commute (p f.a) (p f.b) ∧ R (p f.a) (p f.b) = p f.out :=
  ⟨fun c => (show f.k ≠ 1 by omega) (h.1.mp c), h.2 (by omega)⟩

private structure Labels (D : Set G) (p : Nat → G) : Prop where
  space : Reduced G D
  mem : ∀ i, p i ∈ D

namespace Labels

variable (t : Labels D p)
include t

private lemma twice (a : Nat) (y : G) : R (p a) (R (p a) y) = y := by
  change MulAut.conj (p a) (MulAut.conj (p a) y) = y
  rw [← MulAut.mul_apply, ← map_mul, ← pow_two, t.space.sq _ (t.mem _), map_one]
  rfl

private lemma swap {a b : Nat} (h : ¬ Commute (p a) (p b)) : R (p a) (p b) = R (p b) (p a) :=
  t.space.cross _ (t.mem _) _ (t.mem _) h

private lemma turn {f : Fact} (h : Fact.Holds p f) (i : Nat) : Fact.Holds p (f.perm i) := by
  have rev : Fact.Holds p ⟨f.b, f.a, f.k⟩ := by
    refine ⟨(show Commute (p f.b) (p f.a) ↔ Commute (p f.a) (p f.b) from
      ⟨Commute.symm, Commute.symm⟩).trans h.1, ?_⟩
    intro ne
    by_cases e : f.k = 1
    · have c := (h.1.mpr e).symm
      simpa [Fact.out, e, R] using (fixed _ _).mpr c
    have n := mt h.1.mp e
    have a := (t.swap n).symm.trans (show R (p f.a) (p f.b) = p f.out from h.2 ne)
    simpa [Fact.out, e, R] using a
  rw [Fact.perm]
  split
  · exact h
  split
  · exact rev
  split
  · exact h
  rename_i he
  obtain ⟨n, a⟩ := lineData h (Nat.le_of_not_lt he)
  have b := (t.swap n).symm.trans a
  have back {u v w : Nat} (m : ¬ Commute (p u) (p v)) (e : R (p u) (p v) = p w) :
      ¬ Commute (p u) (p w) ∧ R (p u) (p w) = p v := by
    rw [← e]
    refine ⟨?_, t.twice _ _⟩
    have q := shift (p u) (p u) (p v)
    rw [(fixed _ _).mpr (Commute.refl _)] at q
    exact mt q.mp m
  obtain ⟨u, v⟩ := back n a
  obtain ⟨w, r⟩ := back (fun z => n z.symm) b
  split
  · exact mkLine u v
  split
  · exact mkLine (fun h => u h.symm) ((t.swap u).symm.trans v)
  split
  · exact mkLine w r
  exact mkLine (fun h => w h.symm) ((t.swap w).symm.trans r)

end Labels

/- A missing or invalid instruction produces the tautology at label zero. -/
@[expose] public def trivialFact : Fact := ⟨0, 0, 1⟩

private lemma truth : Fact.Holds p trivialFact := mkFixed (Commute.refl _)

/- Rule 0 transports the commuting flag. Rule 1 transports a line. Rule 2
recovers the image of its third using the transported line. -/
@[expose] public def reflectStep (rule : Nat) (f g h q r : Fact) : Fact :=
  if f.a = g.a ∧ f.k ≠ 0 ∧ g.k ≠ 0 ∧ h.a = f.b ∧ h.b = g.b then
    if rule = 0 then ⟨f.out, g.out, if h.k = 1 then 1 else 0⟩
    else if h.k < 2 then trivialFact
    else if rule = 1 then
      if q.a = f.a ∧ q.b = h.out ∧ q.k ≠ 0 then ⟨f.out, g.out, q.out + 2⟩ else trivialFact
    else if q.a = f.out ∧ q.b = g.out ∧ 2 ≤ q.k then
      if h.out = q.out then ⟨f.a, h.out, 1⟩
      else if r.k ≠ 1 ∧ ((r.a = f.a ∧ r.b = h.out) ∨ (r.a = h.out ∧ r.b = q.out)) then
        ⟨f.a, h.out, q.out + 2⟩
      else trivialFact
    else trivialFact
  else trivialFact

private lemma step_sound {rule : Nat} {f g h q r : Fact}
    (a : Fact.Holds p f) (b : Fact.Holds p g) (c : Fact.Holds p h)
    (d : Fact.Holds p q) (e : Fact.Holds p r) : Fact.Holds p (reflectStep rule f g h q r) := by
  rw [reflectStep]
  split
  case isFalse => exact truth
  rename_i ok
  obtain ⟨base, fx, gy, ix, jy⟩ := ok
  have ia : R (p f.a) (p f.b) = p f.out := a.2 fx
  have jb : R (p f.a) (p g.b) = p g.out := by rw [base]; exact b.2 gy
  have cp : Commute (p f.out) (p g.out) ↔ h.k = 1 := by
    rw [← ia, ← jb, shift, ← ix, ← jy, c.1]
  split
  · split
    · exact mkFixed (cp.mpr ‹_›)
    · exact mkMoved (mt cp.mp ‹_›)
  split
  · exact truth
  rename_i line
  have n : ¬ Commute (p f.out) (p g.out) := fun k => line ((cp.mp k).symm ▸ by decide)
  have eq : R (p f.a) (p h.out) = R (p f.out) (p g.out) := by
    rw [← (lineData c (Nat.le_of_not_lt line)).2, ix, jy, dist, ia, jb]
  split
  · split
    · rename_i m
      apply mkLine n
      rw [← eq, ← m.1, ← m.2.1]; exact d.2 m.2.2
    exact truth
  split
  case isFalse => exact truth
  rename_i m
  rw [← m.1, ← m.2.1, (lineData d m.2.2).2] at eq
  split
  · rename_i k
    apply mkFixed
    exact (fixed _ _).mp (eq.trans (congrArg p k.symm))
  split
  case isFalse => exact truth
  rename_i l
  refine mkLine ?_ eq
  intro comm
  apply l.1
  apply e.1.mp
  rcases l.2 with l | l
  · rw [l.1, l.2]; exact comm
  rw [l.1, l.2, ← eq, (fixed _ _).mpr comm]

/- A packed instruction has a displayed conclusion and five indices of premises.
Premise codes combine a row number with a permutation of a line. -/
public structure Book where
  fact : Nat → Fact
  rule : Nat → Nat
  ref : Nat → Nat → Nat
  left : Nat → Nat
  right : Nat → Nat
  start : Nat

namespace Book

/- Undefined premise references are replaced by reflexive commuting facts. -/
@[expose] public def get (B : Book) (i j : Nat) : Fact :=
  let k := B.ref i j
  if k % 8 = 7 then ⟨k / 8, k / 8, 1⟩ else
  if k / 8 < i then (B.fact (k / 8)).perm (k % 8) else trivialFact

/- Check one derivation. Seed facts are checked separately by `initial`. -/
@[expose] public def check (B : Book) (initial : Fact → Bool) (i : Nat) : Bool :=
  let q := B.get i
  let f := B.fact i
  if B.rule i = 0 then initial f
  else if B.rule i = 1 then
    decide (2 ≤ f.k ∧ B.start ≤ f.out ∧ B.left f.out = f.a ∧ B.right f.out = f.b ∧
      f.a < f.out ∧ f.b < f.out ∧ (q 0).a = f.a ∧ (q 0).b = f.b ∧ (q 0).k ≠ 1)
  else decide (f = reflectStep (B.rule i - 2) (q 0) (q 1) (q 2) (q 3) (q 4))

/- A labelling in which the definitions in the book hold. -/
@[expose] public def Founded (B : Book) {G : Type} [Group G] (p : Nat → G) : Prop :=
  ∀ k, B.start ≤ k → B.left k < k → B.right k < k →
    p k = p (B.left k) * p (B.right k) * (p (B.left k))⁻¹

/- An initial list of point labels always extends to a labelling of the book. -/
private theorem extend (B : Book) (s : Reduced G D) (q : Nat → G) (hq : ∀ i, q i ∈ D) :
    ∃ p : Nat → G, (∀ i, p i ∈ D) ∧ B.Founded p ∧ ∀ i < B.start, p i = q i := by
  let f (k : Nat) (rec : ∀ i, i < k → D) : D :=
    if h : B.start ≤ k ∧ B.left k < k ∧ B.right k < k then
      ⟨R (rec _ h.2.1).val (rec _ h.2.2).val, s.stable _ _ (rec _ h.2.2).property⟩
    else ⟨q k, hq k⟩
  let v : Nat → D := fun i => Nat.strongRecOn (motive := fun _ => D) i f
  have eq (i : Nat) : v i = f i (fun k _ => v k) := by
    unfold v; rw [Nat.strongRecOn_eq]
  refine ⟨fun i => (v i).val, fun i => (v i).property, ?_, ?_⟩
  · intro i hi l r
    dsimp only
    rw [eq i]; simp only [f, dite_eq_left (show B.start ≤ i ∧ B.left i < i ∧ B.right i < i
      from ⟨hi, l, r⟩), R]
  intro i hi
  dsimp only
  rw [eq i]; simp [f, Nat.not_le.mpr hi]

/- Each accepted row denotes a true incidence, by induction on earlier rows. -/
private theorem sound (B : Book) (s : Reduced G D) (hp : ∀ i, p i ∈ D) (gen : B.Founded p)
    {initial : Fact → Bool} (base : ∀ f, initial f = true → Fact.Holds p f)
    {n : Nat} (ok : ∀ i < n, B.check initial i = true) :
    ∀ i < n, Fact.Holds p (B.fact i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro lo
    have m (j : Nat) : Fact.Holds p (B.get i j) := by
      simp only [get]
      split
      · exact mkFixed (Commute.refl _)
      split
      · rename_i lt
        exact Labels.turn ⟨s, hp⟩ (ih _ lt (lt.trans lo)) _
      exact truth
    have v := ok i lo
    simp only [check] at v
    split at v
    · exact base _ v
    split at v
    · obtain ⟨l, h, a, b, u, w, c, d, z⟩ := of_decide_eq_true v
      have q := gen _ h (a.symm ▸ u) (b.symm ▸ w)
      rw [a, b] at q
      refine ⟨?_, fun _ => q.symm⟩
      have e := (m 0).1
      rw [c, d] at e
      exact e.trans ⟨fun k => (z k).elim, fun k => by omega⟩
    rw [of_decide_eq_true v]
    exact step_sound (m 0) (m 1) (m 2) (m 3) (m 4)

/- A predicate holds on each index of a binary interval. -/
@[expose] public def every (p : Nat → Bool) : Nat → Nat → Bool
  | 0, i => p i
  | k+1, i => every p k (2 * i) && every p k (2 * i + 1)

/- Extract an individual test from a checked binary interval. -/
public lemma range_sound {f : Nat → Bool} {n i k : Nat} (p : every f k i = true)
    (lo : i * 2 ^ k ≤ n) (hi : n < (i + 1) * 2 ^ k) : f n = true := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, mul_one] at lo hi
    rwa [show n = i by omega]
  | succ k ih =>
    rw [every, Bool.and_eq_true] at p
    rw [pow_succ, ← mul_assoc, mul_comm (i * _) 2, ← mul_assoc] at lo
    rw [pow_succ, ← mul_assoc, mul_comm ((i+1) * _) 2, ← mul_assoc] at hi
    by_cases h : n < (2*i+1) * 2^k
    · exact ih p.1 lo h
    · exact ih p.2 (le_of_not_gt h) (by rwa [show 2*i+1+1 = 2*(i+1) by omega])

/- Binary-interval test for the first `n` rows of a book. -/
@[expose] public def pass (B : Book) (initial : Fact → Bool) (n k : Nat) :=
  decide (n ≤ 2^k) && every (fun i => if i < n then B.check initial i else true) k 0

/- Read any proved row in the required orientation, or a diagonal fact. -/
@[expose] public def read (B : Book) (n k : Nat) : Fact :=
  if k % 8 = 7 then ⟨k / 8, k / 8, 1⟩ else
  if k / 8 < n then (B.fact (k / 8)).perm (k % 8) else trivialFact

/- Decoding is valid for a labelling satisfying the seed and the definitions. -/
private theorem checked (B : Book) (s : Reduced G D) (hp : ∀ i, p i ∈ D) (gen : B.Founded p)
    {initial : Fact → Bool} (base : ∀ f, initial f = true → Fact.Holds p f)
    {n d : Nat} (ok : B.pass initial n d = true) (k : Nat) : Fact.Holds p (B.read n k) := by
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at ok
  have h (i : Nat) (hi : i < n) : B.check initial i = true := by
    have l := range_sound (n := i) ok.2 (by simp) (by simpa using hi.trans_le ok.1)
    simpa only [ite_eq_left hi] using l
  rw [read]
  split
  · exact mkFixed (Commute.refl _)
  split
  · exact Labels.turn ⟨s, hp⟩ (B.sound s hp gen base h _ ‹_›) _
  exact truth

/- Unpack a fixed-width natural number field, starting with field zero at the low end. -/
@[expose] public def field (x i w : Nat) : Nat := (x >>> (i*w)) &&& ((1 <<< w)-1)

/- A compact book with three 9-bit fields per fact and five 15-bit premise references. -/
@[expose] public def packed (start facts steps defs : Nat) : Book where
  fact i := ⟨field facts (i*3) 9, field facts (i*3+1) 9, field facts (i*3+2) 9⟩
  rule i := (steps >>> (78*i)) &&& 7
  ref i j := (steps >>> (78*i+3+15*j)) &&& 32767
  left i := field defs (i*2) 9
  right i := field defs (i*2+1) 9
  start := start

end Book

/- The operation table `r` is realized on the initial `n` point labels,
including the fixed-point test at each entry. -/
@[expose] public def Realized {G : Type} [Group G] (D : Set G) (p : Nat → G)
    (n : Nat) (r : Nat → Nat → Nat) : Prop :=
  (∀ i, p i ∈ D) ∧ ∀ i < n, ∀ j < n, r i j < n ∧
    (Commute (p i) (p j) ↔ r i j = j) ∧ p i * p j * (p i)⁻¹ = p (r i j)

/- Short paths from the generating labels reconstruct the full operation table. -/
public structure Chart where
  size : Nat
  count : Nat
  index : Nat → Nat
  action : Nat → Nat → Nat
  word : Nat → Nat
  length : Nat → Nat

namespace Chart

/- Apply a reflected generator to an index, reading outer generators first. -/
@[expose] public def run (C : Chart) : Nat → Nat → Nat → Nat
  | 0, w, j => C.action (w % 8) j
  | d+1, w, j => C.action (w % 8) (C.run d (w / 8) (C.action (w % 8) j))

/- The label represented by a path. -/
@[expose] public def root (C : Chart) : Nat → Nat → Nat
  | 0, w => C.index (w % 8)
  | d+1, w => C.action (w % 8) (C.root d (w / 8))

/- The path uses only available generators. -/
@[expose] public def legal (C : Chart) : Nat → Nat → Bool
  | 0, w => decide (w % 8 < C.count)
  | d+1, w => decide (w % 8 < C.count) && C.legal d (w / 8)

/- Reconstructed reflection table. -/
@[expose] public def op (C : Chart) (i j : Nat) : Nat := C.run (C.length i) (C.word i) j

/- The expected fact for a generator applied to a label. -/
@[expose] public def edge (C : Chart) (i j : Nat) : Fact :=
  ⟨C.index i, j, if C.action i j = j then 1 else C.action i j + 2⟩

/- The generator rows are certified and the paths visit every requested index. -/
@[expose] public def entry (C : Chart) (src : Nat → Fact) (i j : Nat) : Bool :=
  decide (C.index i < C.size ∧ C.action i j < C.size ∧ C.action i (C.action i j) = j ∧
    C.edge i j = src (i * C.size + j))

/- Check all generator rows and all paths with a power-of-two depth bound. -/
@[expose] public def pass (C : Chart) (src : Nat → Fact) (d : Nat) : Bool :=
  decide (C.size ≤ 2 ^ d ∧ C.count ≤ 8) && Book.every (fun j =>
    if j < C.size then C.legal (C.length j) (C.word j) &&
      decide (C.root (C.length j) (C.word j) = j) &&
      Book.every (fun i => if i < C.count then C.entry src i j else true) 3 0
    else true) d 0

private def Works (C : Chart) (p : Nat → G) (i : Nat) (m : Nat → Nat) : Prop :=
  i < C.size ∧ ∀ j < C.size, m j < C.size ∧
    (Commute (p i) (p j) ↔ m j = j) ∧ R (p i) (p j) = p (m j)

private lemma reflected {C : Chart} {i k : Nat} {f g : Nat → Nat}
    (a : Works C p i f) (b : Works C p k g) (inv : ∀ j < C.size, f (f j) = j) :
    Works C p (f k) (fun j => f (g (f j))) := by
  refine ⟨(a.2 _ b.1).1, ?_⟩
  intro j hj
  obtain ⟨fj, _, q⟩ := a.2 j hj
  obtain ⟨gf, cm, r⟩ := b.2 _ fj
  obtain ⟨fg, _, l⟩ := a.2 _ gf
  have eq := (a.2 _ b.1).2.2
  have w := (a.2 _ fj).2.2
  rw [inv j hj] at w
  refine ⟨fg, ?_, ?_⟩
  · dsimp only
    rw [← eq, ← w, shift, cm]
    exact ⟨fun e => by rw [e, inv _ hj], fun e => by rw [← inv _ gf, e]⟩
  · rw [← eq, ← w, ← dist, r, l]

/- The generator certificates and the word checks suffice to realize every table entry. -/
private lemma sound (C : Chart) {src : Nat → Fact} (facts : ∀ i, Fact.Holds p (src i))
    (mem : ∀ i, p i ∈ D) {d : Nat} (pass : C.pass src d = true) :
    Realized D p C.size C.op := by
  rw [Chart.pass, Bool.and_eq_true, decide_eq_true_eq] at pass
  have valid (j : Nat) (hj : j < C.size) : C.legal (C.length j) (C.word j) = true ∧
      C.root (C.length j) (C.word j) = j ∧ ∀ i < C.count, C.entry src i j = true := by
    have h := Book.range_sound (n := j) pass.2 (by simp) (by simpa using hj.trans_le pass.1.1)
    simp only [ite_eq_left hj, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1.1, h.1.2, ?_⟩
    intro i hi
    have e := Book.range_sound (n := i) h.2 (by simp) (by simpa using hi.trans_le pass.1.2)
    simpa only [ite_eq_left hi] using e
  by_cases pos : 0 < C.size
  case neg => exact ⟨mem, fun i hi => (pos (Nat.zero_lt_of_lt hi)).elim⟩
  have base (i : Nat) (hi : i < C.count) : Works C p (C.index i) (C.action i) ∧
      ∀ j < C.size, C.action i (C.action i j) = j := by
    have test (j : Nat) (hj : j < C.size) : C.index i < C.size ∧ C.action i j < C.size ∧
        C.action i (C.action i j) = j ∧ C.edge i j = src (i * C.size + j) :=
      of_decide_eq_true ((valid j hj).2.2 i hi)
    refine ⟨⟨(test 0 pos).1, ?_⟩, fun j hj => (test j hj).2.2.1⟩
    intro j hj
    obtain ⟨_, b, _, f⟩ := test j hj
    have eq := f.symm ▸ facts (i * C.size + j)
    refine ⟨b, ?_⟩
    by_cases e : C.action i j = j
    · have c : Commute (p (C.index i)) (p j) := eq.1.mpr (by simp [edge, e])
      exact ⟨⟨fun _ => e, fun _ => c⟩, by rw [e, (fixed _ _).mpr c]⟩
    have line : 2 ≤ (C.edge i j).k := by simp [edge, e]
    have q := lineData eq line
    exact ⟨⟨fun m => (q.1 m).elim, fun m => (e m).elim⟩, by simpa [edge, Fact.out, e] using q.2⟩
  have path (k w : Nat) (h : C.legal k w = true) : Works C p (C.root k w) (C.run k w) := by
    induction k generalizing w with
    | zero =>
      rw [legal, decide_eq_true_eq] at h
      exact (base _ h).1
    | succ k ih =>
      rw [legal, Bool.and_eq_true, decide_eq_true_eq] at h
      exact reflected (base _ h.1).1 (ih _ h.2) (base _ h.1).2
  refine ⟨mem, ?_⟩
  intro i hi
  obtain ⟨m, r, _⟩ := valid i hi
  have e := path _ _ m
  rw [r] at e
  exact e.2

/- Data of generator actions on `n` labels, with paths using at most 16 positions. -/
@[expose] public def packed (n k generators rows paths lengths : Nat) : Chart where
  size := n
  count := k
  index i := Book.field generators i 9
  action i j := Book.field rows (i * n + j) 9
  word i := Book.field paths i 48
  length i := Book.field lengths i 4

end Chart

/- A commuting profile on the first `n` labels, with membership given by bits. -/
@[expose] public def Profile {G : Type} [Group G] (p : Nat → G) (n mask : Nat) (t : G) : Prop :=
  ∀ i < n, Commute (p i) t ↔ mask.testBit i = true

/- Initial entries from a named subsystem and the profile of one extra point. -/
@[expose] public def seed (r : Nat → Nat → Nat) (n mask : Nat) (f : Fact) : Bool :=
  decide (f.a < n ∧ f.b ≤ n ∧ f.k = if f.b = n then (if mask.testBit f.a then 1 else 0)
    else if r f.a f.b = f.b then 1 else r f.a f.b + 2)

variable {t : G}

private lemma seed_sound {n mask : Nat} {r : Nat → Nat → Nat} (h : Realized D p n r)
    (m : Profile p n mask t) {q : Nat → G} (eq : ∀ i < n, q i = p i) (qt : q n = t)
    (f : Fact) (ok : seed r n mask f = true) : Fact.Holds q f := by
  rcases f with ⟨a, b, k⟩
  simp only [seed, decide_eq_true_eq] at ok
  obtain ⟨ha, hb, code⟩ := ok
  rw [code]
  by_cases b0 : b = n
  · subst b
    simp only [ite_true]
    split
    · apply mkFixed
      rw [eq a ha, qt]; exact (m a ha).mpr ‹_›
    apply mkMoved
    rw [eq a ha, qt]; exact mt (m a ha).mp ‹_›
  have b1 := lt_of_le_of_ne hb b0
  obtain ⟨hi, flag, out⟩ := h.2 _ ha _ b1
  rw [ite_eq_right b0]
  split
  · apply mkFixed
    rw [eq _ ha, eq _ b1]; exact flag.mpr ‹_›
  apply mkLine
  · rw [eq _ ha, eq _ b1]; exact mt flag.mp ‹_›
  rw [eq _ ha, eq _ b1, eq _ hi]; exact out

/- Read a checked derivation over a subsystem extended by a prescribed profile. -/
private theorem readOver {n mask : Nat} {r : Nat → Nat → Nat} (s : Reduced G D)
    (h : Realized D p n r) (ht : t ∈ D) (m : Profile p n mask t)
    (B : Book) (start : B.start = n + 1) {count d : Nat}
    (proof : B.pass (seed r n mask) count d = true) :
    ∃ q : Nat → G, (∀ i, q i ∈ D) ∧ (∀ i < n, q i = p i) ∧ q n = t ∧
      ∀ k, Fact.Holds q (B.read count k) := by
  let p₀ (i : Nat) := if i < n then p i else t
  have mem (i : Nat) : p₀ i ∈ D := by
    unfold p₀; split
    · exact h.1 i
    exact ht
  obtain ⟨q, hq, gen, init⟩ := B.extend s p₀ mem
  rw [start] at init
  have eq (i : Nat) (hi : i < n) : q i = p i := (init i (by omega)).trans (ite_eq_left hi)
  have qt : q n = t := (init n (by omega)).trans (ite_eq_right (Nat.lt_irrefl _))
  exact ⟨q, hq, eq, qt, B.checked s hq gen (seed_sound h m eq qt) proof⟩

/- Extend a subsystem by one prescribed profile; the certified chart may keep
its own order on all the labels added by the deduction. -/
public theorem attach {n mask : Nat} {r : Nat → Nat → Nat} (s : Reduced G D)
    (h : Realized D p n r) (ht : t ∈ D) (m : Profile p n mask t)
    (B : Book) (C : Chart) (count refs : Nat) (start : B.start = n + 1)
    {d e : Nat} (proof : B.pass (seed r n mask) count d = true)
    (cover : C.pass (fun i => B.read count (Book.field refs i 15)) e = true) :
    ∃ q : Nat → G, Realized D q C.size C.op ∧ (∀ i < n, q i = p i) ∧ q n = t := by
  obtain ⟨q, hq, eq, qt, facts⟩ := readOver s h ht m B start proof
  exact ⟨q, C.sound (fun i => facts (Book.field refs i 15)) hq cover, eq, qt⟩

/- Two different noncommuting values for one reflection give an inconsistent book. -/
@[expose] public def conflict (x y z : Fact) : Bool :=
  decide (x.a = y.a ∧ x.b = y.b ∧ x.k ≠ 0 ∧ y.k ≠ 0 ∧
    z.a = x.out ∧ z.b = y.out ∧ z.k ≠ 1)

/- Reject a proposed commuting profile from a three-row inconsistency. -/
public theorem exclude {n mask : Nat} {r : Nat → Nat → Nat} (s : Reduced G D)
    (h : Realized D p n r) (ht : t ∈ D) (m : Profile p n mask t)
    (B : Book) (start : B.start = n + 1) {count d : Nat}
    (proof : B.pass (seed r n mask) count d = true) (a b c : Nat)
    (bad : conflict (B.read count a) (B.read count b) (B.read count c) = true) : False := by
  obtain ⟨q, _, _, _, facts⟩ := readOver s h ht m B start proof
  rw [conflict, decide_eq_true_eq] at bad
  obtain ⟨e, f, u, v, i, j, k⟩ := bad
  have eq := (facts a).2 u
  rw [e, f, (facts b).2 v] at eq
  apply k
  apply (facts c).1.mp
  rw [i, j, eq]

/- Check that one of the new labels has the specified profile over the old labels. -/
@[expose] public def shows (B : Book) (count n refs label out d : Nat) : Bool :=
  decide (n ≤ 2 ^ d) && Book.every (fun i =>
    let f := B.read count (Book.field refs i 15)
    if i < n then decide (f.a = i ∧ f.b = label ∧ (f.k = 1 ↔ out.testBit i = true))
    else true) d 0

/- A trace of one type forces another trace on the very same subsystem. -/
public theorem forceProfile {n mask : Nat} {r : Nat → Nat → Nat} (s : Reduced G D)
    (h : Realized D p n r) (ht : t ∈ D) (m : Profile p n mask t)
    (B : Book) (start : B.start = n + 1) {count d : Nat}
    (proof : B.pass (seed r n mask) count d = true) (refs label : Nat) {out depth : Nat}
    (test : shows B count n refs label out depth = true) : ∃ u ∈ D, Profile p n out u := by
  obtain ⟨q, hq, eq, _, facts⟩ := readOver s h ht m B start proof
  refine ⟨q label, hq _, ?_⟩
  intro i hi
  rw [shows, Bool.and_eq_true, decide_eq_true_eq] at test
  have e := Book.range_sound (n := i) test.2 (by simp) (by simpa using hi.trans_le test.1)
  simp only [ite_eq_left hi, decide_eq_true_eq] at e
  have v := (facts (Book.field refs i 15)).1
  rw [e.1, e.2.1, eq _ hi] at v
  exact v.trans e.2.2

end MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence
