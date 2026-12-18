/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Fair coins and local stochastic bit updates

Factor each stochastic column into conditional bit decisions, including zero-mass subtrees.
Compile these to hardwired threshold comparisons with fresh fair bits for each level.
-/

@[expose] public section

namespace Cslib.Complexity.LocalRandom

private abbrev Rate := Set.Icc (0 : ℝ) 1

/-- **Finite conditional sampling tree.**
Leaves carry outcomes in a type $A$. At a fork, the right child has probability $p\in[0,1]$;
the other child receives the remaining mass.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source uses stochastic matrices; conditional trees are the representation defined here. -/
inductive Law (A : Type) where
  | leaf (x : A)
  | fork (p : Set.Icc (0 : ℝ) 1) (lo hi : Law A)

/-- **Height of a conditional sampling tree.**
A leaf has height zero; a fork adds one to the greater height of its two children. The
probability written on a fork does not change this structural height.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The proof uses local matrix columns, not this tree-height convention. -/
def Law.height {A} : Law A → ℕ
  | .leaf _ => 0
  | .fork _ l h => 1 + max l.height h.height
/-- **Expectation in a conditional sampling tree.**
A real payoff on the outcome type gives each leaf its value. At a node with right-branch
probability $p$, average the two child values with weights $1-p$ and $p$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text samples from a stochastic matrix column; this weighted tree semantics is defined
here. -/
noncomputable def Law.mean {A} (F : A → ℝ) : Law A → ℝ
  | .leaf x => F x
  | .fork p l h => (1 - p.val) * l.mean F + p.val * h.mean F

private theorem bounded {A} {F : A → ℝ} (hf : ∀ x, F x ∈ Set.Icc 0 1) (l : Law A) :
    l.mean F ∈ Set.Icc 0 1 := by
  induction l with
  | leaf x => exact hf x
  | fork p lo hi hl hh =>
    change 0 ≤ _ ∧ _ ≤ 1
    have h0 := p.property.1; have h1 := p.property.2
    rw [Law.mean]; constructor
    · exact add_nonneg (mul_nonneg (by linarith) hl.1) (mul_nonneg h0 hh.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hl.2),
        mul_nonneg h0 (sub_nonneg.mpr hh.2)]

/-- **Fixed-length vectors of independent fair bits.**
For a natural width $b$, a word is an ordered tuple of $b$ bits. The zero-bit word is unique;
a positive-width word consists of one bit paired with the remaining bits.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text samples with fair bits; this recursive product type is defined here. -/
def Word : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Word n

/-- **Uniform expectation on a fair-bit word.**
For a natural width $b$ and a real payoff on $b$ bits, average over all fair independent bits
by taking the half-sum at each coordinate. At width zero evaluate at the sole word.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source uses uniform bits. This recursive averaging operator is defined here. -/
noncomputable def fair : (b : ℕ) → (Word b → ℝ) → ℝ
  | 0, F => F ()
  | b+1, F => (fair b (fun x => F (false,x)) + fair b (fun x => F (true,x))) / 2

-- One fresh coin and one binary gate per level; no exponentially wide lookup on the seed.
/-- **Dyadic threshold comparison on a bit bank.**
For a width $b$ and a natural cutoff $K$, return a Boolean using the most significant bit
first. A low-order half cutoff uses conjunction with that bit; a larger cutoff uses
disjunction and passes the excess over $2^{b-1}$ to the remaining bits. At width zero return
whether $K>0$. The recurrence for a positive width uses the half-bank size in ordinary integer
arithmetic.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source uses equiprobable tickets and cumulative counts. This Boolean comparator and its
bit-order convention are defined here. -/
def threshold : (b K : ℕ) → Word b → Bool
  | 0, K, _ => decide (0 < K)
  | b+1, K, (c,x) => if K ≤ 2 ^ b then c && threshold b K x
      else c || threshold b (K-2 ^ b) x
private theorem fair_const (b : ℕ) (v : ℝ) : fair b (fun _ => v) = v := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [fair, ih]; ring

private theorem threshold_mean (b K : ℕ) (hk : K ≤ 2 ^ b) (l h : ℝ) :
    fair b (fun x => if threshold b K x then h else l) =
      (1 - K / (2:ℝ)^b) * l + (K / (2:ℝ)^b) * h := by
  induction b generalizing K with
  | zero => simp only [pow_zero] at hk; interval_cases K <;> simp [threshold, fair]
  | succ b ih =>
    by_cases small : K ≤ 2 ^ b
    · simp only [fair, threshold, small, ↓reduceIte, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, fair_const, ih K small, pow_succ]; ring
    · have sub : K-2 ^ b ≤ 2 ^ b := by rw [pow_succ] at hk; omega
      simp only [fair, threshold, small, ↓reduceIte, Bool.false_or, Bool.true_or, fair_const,
        ih _ sub, Nat.cast_sub (by omega : 2 ^ b ≤ K), Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      field_simp; ring

private noncomputable def cut (b : ℕ) (p : Rate) := ⌊(2:ℝ)^b * p.val⌋₊
private theorem cut_le (b : ℕ) (p : Rate) : cut b p ≤ 2 ^ b := by
  have h : (2:ℝ)^b * p.val ≤ (2:ℝ)^b := by
    simpa using mul_le_mul_of_nonneg_left p.2.2 (show (0:ℝ) ≤ 2 ^ b by positivity)
  have hh : (2:ℝ)^b = ((2 ^ b : ℕ) : ℝ) := by push_cast; rfl
  simpa only [cut, hh, Nat.floor_natCast] using Nat.floor_mono h
private theorem cut_err (b : ℕ) (p : Rate) : |(cut b p : ℝ)/2 ^ b - p.val| ≤ 1 / 2 ^ b := by
  have pos : (0:ℝ) < 2 ^ b := by positivity
  have lo := Nat.floor_le (mul_nonneg pos.le p.2.1)
  have hi := Nat.lt_floor_add_one ((2:ℝ)^b * p.val)
  rw [abs_le]; constructor <;> unfold cut <;> field_simp <;> nlinarith

-- Nodes at one level may share coin wires: only one branch supplies the measured output.
/-- **Binary threshold sampling tree.**
For an outcome type and a bank width $b$, a sampler either returns an outcome or uses a
natural threshold to choose between two subtrees at that width. No height limit is imposed by
the tree type.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source describes dyadic sampling. This tree syntax is defined here. -/
inductive Sampler (A : Type) (b : ℕ) where
  | leaf (x : A)
  | mux (K : ℕ) (lo hi : Sampler A b)

/-- **Mean payoff of a threshold sampler.**
At each internal node use a fresh uniform bank of $b$ bits to choose a branch by its
threshold. A leaf returns its real payoff. This recursive average defines the value for every
finite tree.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source samples a local output distribution; the fair-bank tree interpretation is defined
here. -/
@[no_expose] noncomputable def Sampler.mean {A b} (F : A → ℝ) : Sampler A b → ℝ
  | .leaf x => F x
  | .mux K lo hi => fair b (fun r => if threshold b K r then hi.mean F else lo.mean F)
private def lower {A b} (key : Rate → ℕ) : Law A → Sampler A b
  | .leaf a => .leaf a
  | .fork p l h => .mux (key p) (lower key l) (lower key h)

private theorem local_error {A} (b : ℕ) (key : Rate → ℕ) (e : ℝ) (he : 0 ≤ e)
    (hk : ∀ p, key p ≤ 2 ^ b) (ha : ∀ p, |(key p : ℝ) / 2 ^ b - p.val| ≤ e)
    (F G : A → ℝ) (M : ℝ) (hf : ∀ x, F x ∈ Set.Icc 0 1) (hg : ∀ x, |G x - F x| ≤ M) (t : Law A) :
    |((lower key t : Sampler A b).mean G) - t.mean F| ≤ M + t.height * e := by
  induction t with
  | leaf a => simpa [lower, Sampler.mean, Law.mean, Law.height] using hg a
  | fork p l h il ih =>
    let q := (key p : ℝ) / 2 ^ b
    have q0 : 0 ≤ q := by dsimp [q]; positivity
    have q1 : q ≤ 1 := by apply (div_le_one (by positivity)).mpr; exact_mod_cast hk p
    have dl := le_max_left l.height h.height
    have dh := le_max_right l.height h.height
    have boundL := bounded hf l; have boundH := bounded hf h
    have diff : |h.mean F - l.mean F| ≤ 1 := abs_le.mpr ⟨by linarith [boundL.2,boundH.1],
      by linarith [boundL.1,boundL.2,boundH.1,boundH.2]⟩
    have localStep := mul_le_mul (ha p) diff (abs_nonneg _) he
    have ml := il.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr dl) he))
    have mh := ih.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr dh) he))
    rw [lower, Sampler.mean, threshold_mean b _ (hk p), Law.mean, Law.height, Nat.cast_add]
    let H := M + ((max l.height h.height : ℕ) : ℝ)*e
    change |(1-q)*_ + q*_ - ((1-p.val)*_ + p.val*_)| ≤ _
    have expand (L R L' R' : ℝ) : (1-q)*L' + q*R' - ((1-p.val)*L+p.val*R) =
        (1-q)*(L'-L) + q*(R'-R) + (q-p.val)*(R-L) := by ring
    rw [expand]; calc
      _ ≤ |(1-q)*_| + |q*_| + |(q-p.val)*_| :=
        (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
      _ ≤ (1-q)*H + q*H + e := by
        simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr q1), abs_of_nonneg q0]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ml (by linarith))
          (mul_le_mul_of_nonneg_left mh q0)) (by simpa [q] using localStep)
      _ = _ := by dsimp [H]; push_cast; ring

private abbrev Bits (m : ℕ) := Fin m → Bool
private abbrev Triple := Word 3
private def store {m} (p : Fin 3 → Fin m) (s : Bits m) (v : Triple) :=
  Function.update (Function.update (Function.update s (p 0) v.1) (p 1) v.2.1) (p 2) v.2.2.1
private def fetch {m} (p : Fin 3 → Fin m) (s : Bits m) : Triple := (s (p 0),s (p 1),s (p 2),())

/-- **Stochastic instruction on at most three register locations.**
Three addresses select the old input triple. A table indexed by that triple gives a conditional
tree of height at most three for its replacement. The three bits are written in address-list
order (the last write wins if addresses repeat). All unlisted registers keep their values.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source uses three addressed bits and stochastic matrix columns. Repeated addresses,
ordered writes and height-three conditional trees are our model. -/
structure Channel (m : ℕ) where
  ports : Fin 3 → Fin m
  table : Word 3 → Law (Word 3)
  depth : ∀ a, (table a).height ≤ 3

/-- **Expected payoff after sequential local channels.**
Given a fixed list of channels on an $m$-bit register, a real terminal payoff and an initial
bit assignment, take successive conditional expectations over the three-bit replacements. The
empty list leaves the payoff unchanged.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text applies successive stochastic matrices. This backwards expectation on the given
channel tables is defined here. -/
@[no_expose] noncomputable def expectation {m} (ops : List (Channel m)) (F : (Fin m → Bool) → ℝ) :
    (Fin m → Bool) → ℝ := ops.foldr (fun c g s =>
      (c.table (fetch c.ports s)).mean (fun v => g (store c.ports s v))) F

-- A normalized matrix column can always be supplied in conditional form. Build a weighted
-- binary trie from its eight masses; an impossible prefix can use an arbitrary continuation.
private def total : (d : ℕ) → (Word d → ℝ) → ℝ
  | 0, f => f ()
  | d+1, f => total d (fun x => f (false,x)) + total d (fun x => f (true,x))
private theorem form {A} (d : ℕ) (f : Word d → ℝ) (hn : ∀ x, 0 ≤ f x) (g : Word d → A) :
    0 ≤ total d f ∧ ∃ t : Law A, t.height ≤ d ∧ ∀ F : A → ℝ,
      total d f * t.mean F = total d (fun x => f x * F (g x)) := by
  induction d with
  | zero => exact ⟨hn (), .leaf (g ()), le_rfl, fun _ => rfl⟩
  | succ d ih =>
    obtain ⟨al,l,hl,el⟩ := ih (fun x => f (false,x)) (fun x => hn _) (fun x => g (false,x))
    obtain ⟨ah,h,hh,eh⟩ := ih (fun x => f (true,x)) (fun x => hn _) (fun x => g (true,x))
    let a := total d (fun x => f (false,x))
    let z := total d (fun x => f (true,x))
    let p : Rate := ⟨z/(a+z), div_nonneg ah (add_nonneg al ah), div_le_one_of_le₀
      (by linarith : z ≤ a+z) (add_nonneg al ah)⟩
    refine ⟨add_nonneg al ah, .fork p l h, by simp [Law.height]; omega, fun F => ?_⟩
    change (a+z)*((1-p.val)*_+p.val*_) = _+_
    rw [← el, ← eh]; change _ = a*l.mean F + z*h.mean F
    by_cases zero : a+z = 0
    · have aa : a = 0 := by linarith
      have zz : z = 0 := by linarith
      rw [aa, zz]; ring
    · dsimp only [p]; field_simp; ring

/-- **Three conditional bits suffice for every stochastic column.**
Given eight nonnegative real output masses with sum one, there is a conditional tree of height
at most three whose expectation agrees with the column on every real payoff. Thus the local
model includes dependent output bits, not only products of three independent Bernoulli laws.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text requests a sample from an eight-outcome column. Existence of a height-three
factorization for arbitrary normalized columns is proved here. -/
theorem column_representation (f : Word 3 → ℝ) (hn : ∀ x, 0 ≤ f x)
    (hs : 8 * fair 3 f = 1) : ∃ t : Law (Word 3), t.height ≤ 3 ∧
      ∀ F : Word 3 → ℝ, t.mean F = 8 * fair 3 (fun x => f x * F x) := by
  obtain ⟨_,t,ht,h⟩ := form 3 f hn id
  refine ⟨t, ht, fun F => ?_⟩
  have mass : total 3 f = 1 := by rw [← hs]; simp [total, fair]; ring
  have eq := h F; rw [mass,one_mul] at eq
  rw [eq]; change total 3 (fun x => f x * F x) = _; simp only [total, fair]; ring

/-- **Randomized straight-line register gates.**
A gate either writes a fresh unbiased bit, or applies a fixed two-input Boolean truth table
and writes the result. Input locations are read before the destination changes. Reusing a
location denotes wiring to its most recent value, so each write is one new gate of an acyclic
coin circuit. Constants and unary functions can ignore arguments.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text simulates a random-bit circuit gate by gate; the finite overwrite-allowed gate
model is defined here. -/
inductive Gate (m : ℕ) where
  | fresh (dst : Fin m)
  | binary (a b dst : Fin m) (op : Bool → Bool → Bool)

/-- **Expected payoff of a randomized gate list.**
From an initial $m$-bit register, each deterministic binary gate updates its destination and a
fresh-coin gate averages over its two updates. A real payoff is evaluated after the final
gate.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source evaluates a Boolean circuit supplied with random coins. The in-place finite-list
evaluator is defined here. -/
noncomputable def gateRun {m} (gs : List (Gate m)) (F : (Fin m → Bool) → ℝ) : (Fin m → Bool) → ℝ :=
  gs.foldr (fun gate g s => match gate with
    | .fresh d => (g (Function.update s d false) + g (Function.update s d true))/2
    | .binary a b d op => g (Function.update s d (op (s a) (s b)))) F

private def ports {m} (a b d : Fin m) (i : Fin 3) := if i = 0 then a else if i = 1 then b else d
private noncomputable def channel {m} : Gate m → Channel m
  | .binary a b d f =>
    ⟨ports a b d, fun z => .leaf (z.1,z.2.1,f z.1 z.2.1,()), by intro z; simp [Law.height]⟩
  | .fresh d => ⟨ports d d d, fun z => .fork ⟨1 / 2, by constructor <;> norm_num⟩
      (.leaf (z.1,z.2.1,false,())) (.leaf (z.1,z.2.1,true,())), by intro z; simp [Law.height]⟩

/-- **Fair-coin circuits compile exactly to local stochastic instructions.**
For a finite list of randomized binary gates on $m$ registers, one compiled channel per gate
produces exactly the same final expectation for every initial register and every real payoff.
In particular one may load input bits, zero the spare locations and measure an output bit.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source states a uniform BPP equivalence; the exact single-channel-per-gate simulation on
finite descriptions is proved here. -/
theorem gates_to_channels {m} (gs : List (Gate m)) : ∃ cs : List (Channel m),
    cs.length = gs.length ∧ ∀ F s, expectation cs F s = gateRun gs F s := by
  refine ⟨gs.map channel, by simp, fun F s => ?_⟩
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    cases g <;> simp [expectation, gateRun, channel, fetch, store, ports, Law.mean] at ih ⊢ <;>
      simp only [ih]; ring

-- A bank of b fair wires is shared *within* a level, never across levels or instructions.
private def Banks (b : ℕ) : ℕ → Type | 0 => Unit | d+1 => Word b × Banks b d
private noncomputable def bankMean (b : ℕ) : (d : ℕ) → (Banks b d → ℝ) → ℝ
  | 0, F => F ()
  | d+1, F => fair b (fun x => bankMean b d (fun r => F (x,r)))
private theorem bank_const (b d : ℕ) (v : ℝ) : bankMean b d (fun _ => v) = v := by
  induction d with
  | zero => rfl
  | succ d ih => simp [bankMean, ih, fair_const]
private def sample {b} : (d : ℕ) → Sampler Triple b → Banks b d → Triple
  | _, .leaf z, _ => z
  | 0, .mux _ _ _, _ => (false,false,false,()) -- unreachable in a depth-three directory
  | d+1, .mux K l h, (x,r) => if threshold b K x then sample d h r else sample d l r
private theorem sampled {b} (t : Law Triple) (d) (h : t.height ≤ d) (key) (F : Triple → ℝ) :
    bankMean b d (fun r => F (sample d (lower key t) r)) =
      (lower key t : Sampler Triple b).mean F := by
  induction t generalizing d with
  | leaf z => cases d <;> simp [lower, sample, bankMean, bank_const, fair_const, Sampler.mean]
  | fork p l r il ir =>
    cases d with
    | zero => simp [Law.height] at h
    | succ d =>
      simp only [Law.height, Nat.add_comm 1, Nat.succ_le_succ_iff, max_le_iff] at h
      change fair b _ = fair b _
      apply congrArg _; funext x; cases test : threshold b (key p) x <;>
        simp only [lower, sample, test, Bool.false_eq_true, ↓reduceIte] <;>
        first | exact il d h.1 | exact ir d h.2

-- A three-bit address decoder: seven two-way muxes per output bit, not an oracle call.
private def select8 (r : Triple → Triple) (x : Triple) : Triple :=
  let pair := fun a b => if x.2.2.1 then r (a,b,true,()) else r (a,b,false,())
  let quad := fun a => if x.2.1 then pair a true else pair a false
  if x.1 then quad true else quad false
private theorem select8_eq (r : Triple → Triple) (x : Triple) : select8 r x = r x := by
  rcases x with ⟨_ | _, _ | _, _ | _, ⟨⟩⟩ <;> rfl

/-- **Fair-coin circuit directory for local updates.**
An instruction has three register addresses and eight hardwired three-output mux trees. The
sampler in a row has a natural threshold at each internal node. Each level has its own bank
of $b$ fresh fair bits. A threshold
comparison uses one binary AND or OR for each bit of that bank; its leaf is a constant. A
three-bit address decoder selects the tree's output, which is latched at the listed addresses.
Untouched wires are shared rather than copied into gates.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source discusses dyadic sampling in a local matrix column. The conditional
mux-and-decoder circuit directory is defined here. -/
structure Box (m b : ℕ) where
  ports : Fin 3 → Fin m
  rows : Word 3 → Sampler (Word 3) b

/-- **Expected payoff of a finite fair-bank circuit directory.**
From an initial $m$-bit word evaluate a finite list of three-address boxes, with a fresh
collection of three independent $b$-bit banks per box. Select the row by the current addressed
bits and use its first three sampling levels to update the register. The output is the
expected real terminal payoff.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text describes fair-bit simulation of local probabilities. The bank layout, decoder and
three-level evaluator are specified here. -/
@[no_expose] noncomputable def circuitMean {m b} (bs : List (Box m b)) (F : (Fin m → Bool) → ℝ) :
    (Fin m → Bool) → ℝ := bs.foldr (fun c g s => bankMean b 3 fun r =>
      g (store c.ports s (select8 (fun old => sample 3 (c.rows old) r) (fetch c.ports s)))) F

private def assemble {m b} (key : Rate → ℕ) (c : Channel m) : Box m b :=
  ⟨c.ports, fun a => lower key (c.table a)⟩
private theorem cumulative {m} (ops : List (Channel m)) (b : ℕ) (F : Bits m → ℝ)
    (hf : ∀ s, F s ∈ Set.Icc 0 1) (s : Bits m) :
    |circuitMean (ops.map (assemble (b := b) (cut b))) F s - expectation ops F s| ≤
      3 * ops.length / 2 ^ b := by
  have good (ls : List (Channel m)) (z : Bits m) : expectation ls F z ∈ Set.Icc 0 1 := by
    induction ls generalizing z with
    | nil => exact hf z
    | cons c ls ih => exact bounded (fun _ => ih _) _
  induction ops generalizing s with
  | nil => simp [circuitMean, expectation]
  | cons c ops ih =>
    let t := c.table (fetch c.ports s)
    let next := store c.ports s
    let G := fun v => circuitMean (ops.map (assemble (b := b) (cut b))) F (next v)
    change |bankMean b 3 (fun r => G (select8 (fun old => sample 3 (lower (cut b) (c.table old)) r)
      (fetch c.ports s))) - t.mean (fun v => expectation ops F (next v))| ≤ _
    simp_rw [select8_eq]; rw [sampled (b := b) t 3 (c.depth _) (cut b) G]
    refine (local_error b _ _ (by positivity) (cut_le b) (cut_err b) _ G _
      (fun v => good _ _) (fun v => ih (next v)) t).trans ?_
    have ht : (t.height : ℝ) ≤ 3 := by exact_mod_cast c.depth (fetch c.ports s)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; field_simp; linarith

-- Three constants at a leaf; one constant and b threshold gates, then three four-gate muxes.
/-- **Gate budget for a three-output sampling row.**
For a threshold tree with $b$ bits per bank and three-bit leaves, count three constant gates
at each leaf. At an internal node charge $b+13$ plus both child budgets for the threshold and
multiplexers. Coins and the final eight-way row decoder are excluded.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source gives a polynomial simulation, not this gate convention. The explicit row budget is
defined here. -/
def Sampler.rowGates {b} : Sampler (Word 3) b → ℕ
  | .leaf _ => 3
  | .mux _ l h => b + 13 + l.rowGates + h.rowGates
private theorem row_bound (b) (t : Law Triple) :
    (lower (cut b) t : Sampler Triple b).rowGates + (b+13) ≤ (b+16) * 2 ^ t.height := by
  induction t with
  | leaf => simp [lower, Sampler.rowGates, Law.height]; omega
  | fork p l h il ih =>
    have mono (i j : ℕ) (hij : i ≤ j) := Nat.mul_le_mul_left (b+16) (Nat.pow_le_pow_right
      (by decide : 0 < 2) hij)
    have lbound := il.trans (mono _ _ (le_max_left l.height h.height))
    have hbound := ih.trans (mono _ _ (le_max_right l.height h.height))
    simp only [lower, Sampler.rowGates, Law.height, Nat.add_comm 1, pow_succ]; nlinarith

/-- **Accumulated acceptance error for local stochastic computation.**
For $T$ listed operations on $m$ bits and any initial register, round each conditional right-branch
probability $p$ down to $\lfloor2 ^ b p\rfloor/2 ^ b$. The resulting circuit uses three independent
$b$-bit fair banks per stage. Each of its eight rows costs at most $7b+115$ Boolean gates,
excluding the shared coins and final eight-way decoder. For payoffs in $[0,1]$, including verdict
indicators, the expected payoff changes by at most $3T/2^b$. For real parameters this is
existence, not an algorithm for extracting digits of unspecified reals. It does not identify
nonuniform circuits with BPP or preserve an exact success threshold without a margin.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source uses dyadic approximations for uniform polynomial-time computation. The exact
bound $3T/2^b$ and $7b+115$ gate-accounting convention per row, excluding the final decoder,
are proved here. -/
theorem channels_to_coins {m} (ops : List (Channel m)) (b : ℕ) :
    ∃ bs : List (Box m b), bs.length = ops.length ∧
      (∀ c ∈ bs, ∀ z, (c.rows z).rowGates ≤ 7 * b + 115) ∧ ∀ (F : (Fin m → Bool) → ℝ),
      (∀ s, F s ∈ Set.Icc 0 1) → ∀ s,
      |circuitMean bs F s - expectation ops F s| ≤ 3 * ops.length / 2 ^ b := by
  refine ⟨ops.map (assemble (b := b) (cut b)), List.length_map .., ?_, cumulative ops b⟩
  intro c hc z; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
  have bound := (row_bound b (a.table z)).trans (Nat.mul_le_mul_left (b+16)
    (Nat.pow_le_pow_right (by decide) (a.depth z)))
  change (lower (cut b) (a.table z) : Sampler Triple b).rowGates ≤ _; omega

/-- **Executable rational threshold directory.**
An input tree labels each decision by a natural numerator; the common positive denominator is
$d+1$. Numerators above it are clamped. The compiler keeps every branch and address-table row
in place, replacing $u$ by the integer quotient of $2^b\min(u,d+1)$ by $d+1$. The runtime
circuit therefore uses no real-number oracle. A family must supply its address and rational
parameter directory uniformly; fixed-length existence alone is not such a generator.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source describes dyadic approximation; the integer compiler from supplied numerator
trees with denominator $d+1$ is defined here. -/
def rationalRow {A} (d b : ℕ) : Sampler A 0 → Sampler A b
  | .leaf a => .leaf a
  | .mux u l h => .mux (2 ^ b * min u (d+1) / (d+1)) (rationalRow d b l) (rationalRow d b h)

private noncomputable def ratio (d u : ℕ) : Rate :=
  ⟨(min u (d+1) : ℕ) / ((d+1 : ℕ) : ℝ), div_nonneg (by positivity) (by positivity),
    (div_le_one (by positivity)).mpr (by exact_mod_cast min_le_right u (d+1))⟩
/-- **Ideal channel of a rational numerator tree.**
For a natural $d$, keep every leaf and replace each natural threshold $u$ by a right-branch
probability $\min(u,d+1)/(d+1)$ in a conditional law. This is the real reference column for
the supplied rational data.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source discusses representing probabilities for local simulation; this clamped denominator
convention is defined here. -/
@[no_expose] noncomputable def idealRow {A} (d : ℕ) : Sampler A 0 → Law A
  | .leaf a => .leaf a
  | .mux u l h => .fork (ratio d u) (idealRow d l) (idealRow d h)
private theorem rationalRow_eq {A} (d b : ℕ) (t : Sampler A 0) :
    rationalRow d b t = lower (cut b) (idealRow d t) := by
  induction t with
  | leaf => rfl
  | mux u l h il ih =>
    simp only [rationalRow, idealRow, lower, il, ih, cut, ratio, ← mul_div_assoc,
      Nat.floor_div_natCast]
    have hc : (2 : ℝ)^b * (min u (d+1) : ℕ) = ((2^b * min u (d+1) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hc, Nat.floor_natCast]

/-- **Whole-directory rounding by integer arithmetic.**
Take a list of address triples and numerator trees of height at most three, with a supplied
common denominator $d+1$. At precision $b$ the circuit directory is obtained by retaining the
addresses and applying integer rounding to each row. From any initial register the error on any
$[0,1]$ payoff is at most $3T/2^b$ for $T$ instructions. This is a uniform transformation of
given finite data, not a uniformity result for families of arbitrary real matrices.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source states uniform polynomial-time simulability. The $3T/2^b$ error estimate for the
specified integer-built rational directory is proved here. -/
theorem rational_directory {m} (d b : ℕ)
    (ops : List {c : Box m 0 // ∀ v, (idealRow d (c.rows v)).height ≤ 3})
    (F : (Fin m → Bool) → ℝ) (hf : ∀ s, F s ∈ Set.Icc 0 1) (s : Fin m → Bool) :
    |circuitMean (ops.map (fun c => ⟨c.val.ports, fun v => rationalRow d b (c.val.rows v)⟩)) F s -
      expectation (ops.map (fun c => ⟨c.val.ports, fun v => idealRow d (c.val.rows v), c.property⟩))
        F s| ≤ 3 * ops.length / 2 ^ b := by
  let cs : List (Channel m) := ops.map fun c =>
    ⟨c.val.ports, fun v => idealRow d (c.val.rows v), c.property⟩
  have eq : cs.map (assemble (b := b) (cut b)) =
      ops.map (fun c => ⟨c.val.ports, fun v => rationalRow d b (c.val.rows v)⟩) := by
    simp [cs, List.map_map, Function.comp_def, assemble, rationalRow_eq]
  rw [← eq]; simpa [cs] using cumulative cs b F hf s

/-- **A single fair-bit bank samples dyadic output intervals exactly.**
In a column with integer output counts summing to $2^b$, take consecutive cumulative counts
$L\le H\le2^b$. On the same $b$ fair bits, compare against both thresholds. The event of passing
only the larger threshold has mass $(H-L)/2^b$, with subtraction in the reals.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text samples a dyadic column using equiprobable tickets. The exact interval identity for
these two monotone Boolean threshold comparators is proved here. -/
theorem dyadic_interval (b L H : ℕ) (hl : L ≤ H) (hh : H ≤ 2 ^ b) :
    fair b (fun r => if threshold b H r && !(threshold b L r) then 1 else 0) =
      ((H : ℝ) - L) / 2 ^ b := by
  have mono (d u v : ℕ) (huv : u ≤ v) (x : Word d) :
      threshold d u x = true → threshold d v x = true := by
    induction d generalizing u v with
    | zero => simpa [threshold] using (fun hu => lt_of_lt_of_le hu huv : 0 < u → 0 < v)
    | succ d ih =>
      obtain ⟨bit,x⟩ := x
      cases bit <;> simp only [threshold] <;> split_ifs <;>
        first | omega | solve | simp_all | simp only [Bool.true_and, Bool.false_or]; apply ih; omega
  have point (r : Word b) : (if threshold b H r && !(threshold b L r) then (1 : ℝ) else 0) =
      (if threshold b H r then 1 else 0) - (if threshold b L r then 1 else 0) := by
    have h := mono b L H hl r
    cases hH : threshold b H r <;> cases hL : threshold b L r <;> simp_all
  have sub (d : ℕ) (f g : Word d → ℝ) : fair d (fun r => f r-g r) = fair d f - fair d g := by
    induction d with
    | zero => rfl
    | succ d ih => simp only [fair, ih]; ring
  simp_rw [point]; rw [sub, threshold_mean b H hh, threshold_mean b L (hl.trans hh)]; ring

end Cslib.Complexity.LocalRandom
