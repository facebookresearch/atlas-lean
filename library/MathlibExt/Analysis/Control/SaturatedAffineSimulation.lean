/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Stream.Defs

import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turing machine simulation by saturated affine maps

A separated positional code places two infinite tape words and a state in the unit square.
Reading a digit and removing its prefix are defined even for points in the gaps. This makes
one step correct on entire closed rectangles, not only on the encoded configurations.

The first layer passes the coordinates through and tests both ends of each interval. On a box,
the second layer gives the signed indicator $s_r=2\chi_r-1$ and the bounded affine outputs
$v_r=\sigma(2L_r-1)$. The third layer returns $\sigma(v_r+2s_r-2)$, which is $-1$ for
an inactive branch even when its affine formula is large off its box. The fourth layer sums
the rescaled values $(1+\sigma(v_r+2s_r-2))/2$. A terminal box copies its input.

## References

* [V. Blondel, O. Bournez, P. Koiran and J. Tsitsiklis, *The stability of saturated linear
  dynamical systems is undecidable* (§§2–4, Lemma 4.3)][blondelBournezKoiranTsitsiklis2001]
  (not read; unverified).
-/

@[expose] public section

namespace SaturatedAffine

/-- **Symmetric saturation.** The scalar activation is $\sigma(t)=\max(-1,\min(1,t))$. -/
def saturate (t : ℝ) : ℝ := max (-1) (min 1 t)

/-- **Rational saturated affine layer.** A map is one layer when its output has coordinates
$f(x)_j=\sigma(\sum_i A_{ji}x_i+b_j)$ with $A_{ji},b_j\in\mathbb Q$. -/
def IsLayer {ι κ : Type} [Fintype ι] (f : (ι → ℝ) → κ → ℝ) : Prop :=
  Finite κ ∧ ∃ (A : κ → ι → ℚ) (b : κ → ℚ),
    ∀ x j, f x j = saturate ((∑ i, (A j i : ℝ) * x i) + b j)

/-- **Compositions of saturated layers.** Depth $0$ denotes the identity, and a depth
$d+1$ map has the form $L\circ F$ with $L$ a rational saturated affine layer and $F$ of depth
$d$. A finite depth thus describes a $\sigma^*$-function; intermediate widths may vary. -/
inductive Network : {ι κ : Type} → ℕ → ((ι → ℝ) → κ → ℝ) → Prop where
  /-- **Empty composition.** $F(x)=x$ has depth zero. -/
  | nil {ι : Type} [Finite ι] : Network 0 (@id (ι → ℝ))
  /-- **Append one layer.** If $F$ has depth $d$, then $L\circ F$ has depth $d+1$. -/
  | snoc {ι κ τ : Type} [Fintype κ] {d : ℕ} {f : (ι → ℝ) → κ → ℝ}
      {g : (κ → ℝ) → τ → ℝ} : Network d f → IsLayer g → Network (d + 1) (g ∘ f)

/-- **Tape motion.** A head displacement is $-1$, $0$, or $1$, respectively. -/
inductive Motion where
  /-- **Left.** Displacement $-1$. -/
  | left
  /-- **Stationary.** Displacement $0$. -/
  | stay
  /-- **Right.** Displacement $1$. -/
  | right

/-- **Transition table.** For $n$ symbols and $m$ states, an entry
$M(q,s)=(b,h,q')$ gives the written symbol, head displacement and next state. The row $q=0$
is ignored, since state zero halts. -/
abbrev Machine (n m : ℕ) := Fin m → Fin n → Fin n × Motion × Fin m

/-- **Two-sided tape configuration.** $C=(\mathbb N\to\mathrm{Fin}(n))^2\times\mathrm{Fin}(m)$,
with the scanned symbol first in the right word and the nearest neighbor first in the left. -/
abbrev Configuration (n m : ℕ) := (ℕ → Fin n) × (ℕ → Fin n) × Fin m

/-- **One machine step.** Write $R=sU$, $L=aV$ for the right and left words. For an instruction
$(b,h,q')$, the new word pair is $(abU,V)$, $(bU,aV)$ or $(U,baV)$ according as $h=-1,0,1$;
the state becomes $q'$. A halted configuration stays fixed. -/
def step {n m : ℕ} [NeZero m] (M : Machine n m) (c : Configuration n m) : Configuration n m :=
  if c.2.2 = 0 then c else
    let (b, h, q') := M c.2.2 (c.1 0)
    let u := fun i ↦ c.1 (i + 1)
    match h with
    | .left => (Stream'.cons (c.2.1 0) (Stream'.cons b u), fun i ↦ c.2.1 (i + 1), q')
    | .stay => (Stream'.cons b u, c.2.1, q')
    | .right => (u, Stream'.cons b c.2.1, q')

private abbrev unitI := Set.Icc (0 : ℝ) 1

private def radix (n m : ℕ) := 2 * max n m + 3

private def digit {k : ℕ} (s : Fin k) : ℕ := 2 * s.val + 1

private noncomputable def push (B : ℕ) {k : ℕ} (s : Fin k) (u : ℝ) : ℝ := (digit s + u) / B

private theorem radix_pos (n m : ℕ) : 0 < (radix n m : ℝ) := by
  have hb : 0 < radix n m := by unfold radix; omega
  exact_mod_cast hb

private theorem sym_bound {n m k : ℕ} (hk : k ≤ max n m) (s : Fin k) :
    digit s + 1 ≤ radix n m := by
  unfold digit radix
  omega

private theorem push_mem {B k : ℕ} {s : Fin k} (hb : 0 < (B : ℝ)) (hs : digit s + 1 ≤ B)
    {u : ℝ} (hu : u ∈ unitI) : push B s u ∈ unitI := by
  have hd : (digit s : ℝ) + 1 ≤ B := by exact_mod_cast hs
  obtain ⟨h0, h1⟩ := hu
  constructor
  · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) h0) hb.le
  · exact (div_le_iff₀ hb).mpr (by linarith)

private theorem push_unique {B k : ℕ} (hb : 0 < (B : ℝ)) {s t : Fin k} {u v : ℝ}
    (hu : u ∈ unitI) (hv : v ∈ unitI) (h : push B s u = push B t v) : s = t := by
  have he := (div_left_inj₀ hb.ne').mp h
  simp only [digit, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at he
  have hdiff (a b : Fin k) (hab : a < b) : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  rcases lt_trichotomy s t with hst | heq | hts
  · linarith [hdiff s t hst, hu.2, hv.1]
  · exact heq
  · linarith [hdiff t s hts, hv.2, hu.1]

private noncomputable def firstDigit (B k : ℕ) [NeZero k] (x : ℝ) : Fin k := by
  classical
  exact if h : ∃ s : Fin k, ∃ u ∈ unitI, x = push B s u then h.choose else 0

private noncomputable def strip (B : ℕ) {k : ℕ} (s : Fin k) (x : ℝ) := B * x - digit s

private theorem first_push {B k : ℕ} [NeZero k] (hb : 0 < (B : ℝ)) (s : Fin k) {u : ℝ}
    (hu : u ∈ unitI) : firstDigit B k (push B s u) = s := by
  classical
  have h : ∃ t : Fin k, ∃ v ∈ unitI, push B s u = push B t v := ⟨s, u, hu, rfl⟩
  rw [firstDigit, dite_eq_left h]
  obtain ⟨v, hv, he⟩ := h.choose_spec
  exact push_unique hb hv hu he.symm

private theorem strip_push {B k : ℕ} (hb : 0 < (B : ℝ)) (s : Fin k) (u : ℝ) :
    strip B s (push B s u) = u := by
  unfold strip push
  field_simp
  ring

private noncomputable def word (B k : ℕ) [NeZero k] (x : ℝ) : ℕ → Fin k
  | 0 => firstDigit B k x
  | i + 1 => word B k (strip B (firstDigit B k x) x) i

private theorem word_push {B k : ℕ} [NeZero k] (hb : 0 < (B : ℝ)) (s : Fin k) {u : ℝ}
    (hu : u ∈ unitI) : word B k (push B s u) = Stream'.cons s (word B k u) := by
  funext i
  cases i with
  | zero => exact first_push hb s hu
  | succ i =>
    change word B k (strip B (firstDigit B k (push B s u)) (push B s u)) i = word B k u i
    rw [first_push hb s hu, strip_push hb]

private def oddDigits {n m : ℕ} (w : ℕ → Fin n) (k : ℕ) : Fin (radix n m) :=
  ⟨digit (w k), sym_bound (Nat.le_max_left n m) (w k)⟩

private noncomputable def tapeCode {n : ℕ} (m : ℕ) (w : ℕ → Fin n) :=
  Real.ofDigits (oddDigits (m := m) w)

private theorem tape_mem {n m : ℕ} (w : ℕ → Fin n) : tapeCode m w ∈ unitI :=
  ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

private theorem tape_unfold {n m : ℕ} (w : ℕ → Fin n) :
    tapeCode m w = push (radix n m) (w 0) (tapeCode m (fun i ↦ w (i + 1))) := by
  unfold tapeCode
  rw [Real.ofDigits_eq_sum_add_ofDigits (oddDigits w) 1]
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, pow_one, zero_add, oddDigits, push,
    div_eq_mul_inv, add_mul]
  rw [mul_comm ((radix n m : ℝ)⁻¹)]
  rfl

private theorem tape_read {n m : ℕ} [NeZero n] (w : ℕ → Fin n) :
    word (radix n m) n (tapeCode m w) = w := by
  funext i
  induction i generalizing w with
  | zero => rw [tape_unfold, word_push (radix_pos n m) _ (tape_mem _)]; rfl
  | succ i ih =>
    rw [tape_unfold, word_push (radix_pos n m) _ (tape_mem _)]
    exact ih (fun j ↦ w (j + 1))

private theorem tape_cons {n m : ℕ} (s : Fin n) (w : ℕ → Fin n) :
    tapeCode m (Stream'.cons s w) = push (radix n m) s (tapeCode m w) :=
  tape_unfold (Stream'.cons s w)

/-- **Planar Cantor encoding.** In base $B=2\max(n,m)+3$, set $D(s)=2s+1$ and
$E(w)=\sum_{i\ge0} D(w_i)/B^{i+1}$. The configuration $(R,L,q)$ is represented by
$((D(q)+E(R))/B,E(L))$. -/
noncomputable def encode {n m : ℕ} (c : Configuration n m) : ℝ × ℝ :=
  let B := 2 * max n m + 3
  let W (w : ℕ → Fin n) := Real.ofDigits (b := B) fun i ↦
    ⟨2 * (w i).val + 1, by dsimp [B]; have hs := (w i).isLt; omega⟩
  (((2 * c.2.2.val + 1 : ℕ) + W c.1) / B, W c.2.1)

private theorem tape_positive {n m : ℕ} (w : ℕ → Fin n) : 0 < tapeCode m w := by
  rw [tape_unfold]
  apply div_pos _ (radix_pos n m)
  have hd : 0 < (digit (w 0) : ℝ) := by unfold digit; positivity
  exact add_pos_of_pos_of_nonneg hd (tape_mem (m := m) (fun i ↦ w (i + 1))).1

/-- **Interior margin of the code.** For $B=2\max(n,m)+3$, each coordinate of an encoded
configuration lies strictly between $1/B$ and $1-1/B$. -/
theorem encode_interior {n m : ℕ} (c : Configuration n m) :
    let B : ℝ := (2 * max n m + 3 : ℕ)
    encode c ∈ Set.Ioo (1 / B) (1 - 1 / B) ×ˢ Set.Ioo (1 / B) (1 - 1 / B) := by
  let B := radix n m
  have hb : 0 < (B : ℝ) := radix_pos n m
  have hm {k : ℕ} (hk : k ≤ max n m) (s : Fin k) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
      push B s z ∈ Set.Ioo (1 / (B : ℝ)) (1 - 1 / (B : ℝ)) := by
    have hlo : (1 : ℝ) ≤ digit s := by exact_mod_cast (show 1 ≤ digit s by unfold digit; omega)
    have hhi : (digit s : ℝ) + 2 < B := by
      exact_mod_cast (show digit s + 2 < B by dsimp [digit, B, radix]; omega)
    constructor
    · exact (div_lt_div_iff_of_pos_right hb).mpr (by linarith)
    · apply (div_lt_iff₀ hb).mpr
      rw [sub_mul, div_mul_cancel₀ _ hb.ne', one_mul]
      linarith
  change push B c.2.2 (tapeCode m c.1) ∈ _ ∧ tapeCode m c.2.1 ∈ _
  refine ⟨hm (Nat.le_max_right n m) c.2.2 (tape_positive _) (tape_mem _).2, ?_⟩
  rw [tape_unfold c.2.1]
  exact hm (Nat.le_max_left n m) _ (tape_positive _) (tape_mem _).2

private noncomputable def decode (n m : ℕ) [NeZero n] [NeZero m] (p : ℝ × ℝ) : Configuration n m :=
  let B := radix n m
  let q := firstDigit B m p.1
  (word B n (strip B q p.1), word B n p.2, q)

private theorem decode_encode {n m : ℕ} [NeZero n] [NeZero m] (c : Configuration n m) :
    decode n m (encode c) = c := by
  rcases c with ⟨w, l, q⟩
  let B := radix n m
  let x := push B q (tapeCode m w)
  change (word B n (strip B (firstDigit B m x) x), word B n (tapeCode m l), firstDigit B m x) = _
  have hq : firstDigit B m x = q := first_push (radix_pos n m) q (tape_mem (m := m) w)
  rw [hq, strip_push (radix_pos n m) q (tapeCode m w), tape_read, tape_read]

private abbrev Tag (n m : ℕ) := Fin m × Fin n × Fin n

private noncomputable def cell {n m : ℕ} (r : Tag n m) (u v : ℝ) : ℝ × ℝ :=
  let B := radix n m
  (push B r.1 (push B r.2.1 u), push B r.2.2 v)

private def entry {n m : ℕ} [NeZero m] (M : Machine n m) (r : Tag n m) :=
  if r.1 = 0 then (r.2.1, Motion.stay, r.1) else M r.1 r.2.1

private def target {n m : ℕ} {A : Type} (P : ℕ → A → A) (a : Fin n)
    (e : Fin n × Motion × Fin m) (u v : A) : A × A :=
  let p (s : Fin n) := P (digit s)
  let q := P (digit e.2.2)
  match e.2.1 with
  | .left => (q (p a (p e.1 u)), v)
  | .stay => (q (p e.1 u), p a v)
  | .right => (q u, p e.1 (p a v))

private noncomputable def pushNat (B d : ℕ) (x : ℝ) := (d + x) / B

private noncomputable def dest {n m : ℕ} [NeZero m] (M : Machine n m) (r : Tag n m) :=
  target (pushNat (radix n m)) r.2.2 (entry M r)

private theorem cell_decode {n m : ℕ} [NeZero n] [NeZero m] (r : Tag n m) {u v : ℝ}
    (hu : u ∈ unitI) (hv : v ∈ unitI) : decode n m (cell r u v) =
    (Stream'.cons r.2.1 (word (radix n m) n u), Stream'.cons r.2.2 (word (radix n m) n v),
      r.1) := by
  have hb := radix_pos n m
  have hs := push_mem hb (sym_bound (Nat.le_max_left n m) r.2.1) hu
  simp only [decode, cell, first_push hb _ hs, strip_push hb, word_push hb _ hu, word_push hb _ hv]
  rfl

private theorem target_mem {n m : ℕ} (a : Fin n) (e : Fin n × Motion × Fin m) {u v : ℝ}
    (hu : u ∈ unitI) (hv : v ∈ unitI) :
    target (pushNat (radix n m)) a e u v ∈ unitI ×ˢ unitI := by
  have hs (s : Fin n) {z : ℝ} (hz : z ∈ unitI) : pushNat (radix n m) (digit s) z ∈ unitI :=
    push_mem (radix_pos n m) (sym_bound (Nat.le_max_left n m) s) hz
  have hq (q : Fin m) {z : ℝ} (hz : z ∈ unitI) : pushNat (radix n m) (digit q) z ∈ unitI :=
    push_mem (radix_pos n m) (sym_bound (Nat.le_max_right n m) q) hz
  rcases e with ⟨b, h, q⟩
  cases h with
  | left => exact ⟨hq q (hs a (hs b hu)), hv⟩
  | stay => exact ⟨hq q (hs b hu), hs a hv⟩
  | right => exact ⟨hq q hu, hs b (hs a hv)⟩

private theorem dest_decode {n m : ℕ} [NeZero n] [NeZero m] (M : Machine n m) (r : Tag n m)
    {u v : ℝ} (hu : u ∈ unitI) (hv : v ∈ unitI) :
    decode n m (dest M r u v) = step M (decode n m (cell r u v)) := by
  have hb := radix_pos n m
  have hs (s : Fin n) {z : ℝ} (hz : z ∈ unitI) :=
    push_mem hb (sym_bound (Nat.le_max_left n m) s) hz
  rw [cell_decode r hu hv]
  rcases r with ⟨q, s, a⟩
  have hd (q : Fin m) {x : ℝ} (y : ℝ) (hx : x ∈ unitI) :
      decode n m (push (radix n m) q x, y) =
        (word (radix n m) n x, word (radix n m) n y, q) := by
    simp only [decode, first_push hb q hx, strip_push hb]
  have hp {k : ℕ} (s : Fin k) (z : ℝ) : pushNat (radix n m) (digit s) z = push (radix n m) s z :=
    rfl
  have head_cons (s : Fin n) (w : ℕ → Fin n) : (Stream'.cons s w) 0 = s := rfl
  have tail_cons (s : Fin n) (w : ℕ → Fin n) (i : ℕ) : (Stream'.cons s w) (i + 1) = w i := rfl
  delta step
  by_cases hq : q = 0
  · simp only [dest, entry, hq, ite_eq_left, target, hp]
    exact cell_decode (0, s, a) hu hv
  · cases he : M q s with
    | mk b tail =>
      rcases tail with ⟨h, q'⟩
      cases h <;> simp only [dest, entry, hq, ite_false, he, target, hp, head_cons, tail_cons,
        hd _ _ hu, hd _ _ (hs _ hu), hd _ _ (hs _ (hs _ hu)), word_push hb _ hu,
        word_push hb _ hv, word_push hb _ (hs _ hu), word_push hb _ (hs _ hv)] <;> rfl

private inductive Expr (ι : Type) where
  | lit (c : ℚ)
  | coord (i : ι)
  | add (a b : Expr ι)
  | mul (c : ℚ) (a : Expr ι)

private noncomputable def eval {ι : Type} (x : ι → ℝ) : Expr ι → ℝ
  | .lit c => c
  | .coord i => x i
  | .add a b => eval x a + eval x b
  | .mul c a => c * eval x a

private theorem affine_eval {ι : Type} [Fintype ι] (e : Expr ι) :
    ∃ (a : ι → ℚ) (b : ℚ), ∀ x, eval x e = (∑ i, (a i : ℝ) * x i) + b := by
  classical
  induction e with
  | lit c => exact ⟨0, c, by simp [eval]⟩
  | coord j =>
    refine ⟨fun i ↦ if i = j then 1 else 0, 0, fun x ↦ ?_⟩
    simp [eval, apply_ite (fun t : ℚ ↦ (t : ℝ)), ite_mul]
  | add _ _ ha hb =>
    obtain ⟨a, b, he⟩ := ha
    obtain ⟨c, d, hf⟩ := hb
    refine ⟨a + c, b + d, fun x ↦ ?_⟩
    simp only [eval, he, hf, Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul r _ ha =>
    obtain ⟨a, b, he⟩ := ha
    refine ⟨fun i ↦ r * a i, r * b, fun x ↦ ?_⟩
    simp only [eval, he, Rat.cast_mul, mul_add, Finset.mul_sum, mul_assoc]

private noncomputable def layer {ι κ : Type} (f : κ → Expr ι) (x : ι → ℝ) (j : κ) :=
  saturate (eval x (f j))

private theorem layer_spec {ι κ : Type} [Fintype ι] [Finite κ] (f : κ → Expr ι) :
    IsLayer (layer f) := by
  choose a b h using fun j ↦ affine_eval (f j)
  exact ⟨inferInstance, a, b, fun x j ↦ congrArg saturate (h j x)⟩

private def xy {A : Type} (z : A × A) : Bool → A
  | false => z.1
  | true => z.2

private def lowX {n m : ℕ} (r : Tag n m) := digit r.1 * radix n m + digit r.2.1

private def height {n m : ℕ} (r : Tag n m) := xy (lowX r, digit r.2.2)

private def width (n m : ℕ) := xy (radix n m ^ 2, radix n m)

private def residual {ι : Type} {n m : ℕ} (r : Tag n m) (j : Bool) (e : Expr ι) : Expr ι :=
  .add (.mul (width n m j) e) (.lit (-(height r j : ℚ)))

private def ramp {ι : Type} (hi : Bool) (e : Expr ι) : Expr ι :=
  if hi then .add (.lit 3) (.mul (-2) e) else .add (.lit 1) (.mul 2 e)

private def firstForm (n m : ℕ) : Bool ⊕ (Tag n m × Bool × Bool) → Expr Bool
  | .inl j => .coord j
  | .inr (r, j, hi) => ramp hi (residual r j (.coord j))

private def pushE {ι : Type} (B d : ℕ) (e : Expr ι) : Expr ι :=
  .mul (B : ℚ)⁻¹ (.add (.lit d) e)

private def affineBranch {ι : Type} {n m : ℕ} [NeZero m] (M : Machine n m) (r : Tag n m)
    (x y : Expr ι) := target (pushE (radix n m)) r.2.2 (entry M r)
      (residual r false x) (residual r true y)

private def secondForm {n m : ℕ} [NeZero m] (M : Machine n m) :
    Tag n m × Option Bool → Expr (Bool ⊕ (Tag n m × Bool × Bool))
  | (r, none) =>
    let sign (j h : Bool) := Expr.coord (Sum.inr (r, j, h))
    .add (.add (.add (sign false false) (sign false true))
      (.add (sign true false) (sign true true))) (.lit (-3))
  | (r, some j) =>
    let f := affineBranch M r (.coord (.inl false)) (.coord (.inl true))
    .add (.mul 2 (xy f j)) (.lit (-1))

private def thirdForm {R : Type} (p : R × Bool) : Expr (R × Option Bool) :=
  .add (.coord (p.1, some p.2)) (.add (.mul 2 (.coord (p.1, none))) (.lit (-2)))

private noncomputable def lastLayer {R : Type} [Fintype R] (w : R × Bool → ℝ) (j : Bool) :=
  saturate (∑ r, (w (r, j) + 1) / 2)

private theorem last_spec (R : Type) [Fintype R] : IsLayer (lastLayer (R := R)) := by
  classical
  refine ⟨inferInstance, fun j p ↦ if p.2 = j then 1 / 2 else 0, fun _ ↦ Fintype.card R / 2,
    fun x j ↦ ?_⟩
  unfold lastLayer
  congr 1
  cases j <;> simp [Fintype.sum_prod_type, Finset.sum_add_distrib, div_eq_mul_inv, mul_add,
    mul_comm]

private noncomputable def net {n m : ℕ} [NeZero m] (M : Machine n m) :=
  lastLayer ∘ layer (thirdForm (R := Tag n m)) ∘ layer (secondForm M) ∘ layer (firstForm n m)

private theorem net_four {n m : ℕ} [NeZero m] (M : Machine n m) : Network 4 (net M) :=
  (((Network.nil.snoc (layer_spec (firstForm n m))).snoc (layer_spec (secondForm M))).snoc
    (layer_spec thirdForm)).snoc (last_spec (Tag n m))

private theorem separated {n m : ℕ} (r t : Tag n m) (hne : t ≠ r) :
    ∃ j, height t j + 2 ≤ height r j ∨ height r j + 2 ≤ height t j := by
  by_contra! h
  have hx := h false
  have hy := h true
  have expand (p : Tag n m) : height p false =
      2 * (p.1.val * radix n m + p.2.1.val) + (radix n m + 1) := by
    unfold height xy lowX digit
    ring
  rw [expand, expand] at hx
  simp only [height, xy, digit] at hy
  have he : t.1.val * radix n m + t.2.1.val = r.1.val * radix n m + r.2.1.val := by omega
  have hs (s : Fin n) : s.val < radix n m := by unfold radix; omega
  have hm := congrArg (· % radix n m) he
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hs _)] at hm
  have hb : 0 < radix n m := by unfold radix; omega
  have hq : t.1.val = r.1.val := Nat.eq_of_mul_eq_mul_right hb (by omega)
  exact hne (Prod.ext (Fin.ext hq) (Prod.ext (Fin.ext hm) (Fin.ext (by omega))))

private theorem sat_id {z : ℝ} (hl : -1 ≤ z) (hr : z ≤ 1) : saturate z = z := by
  delta saturate
  simp [min_eq_right hr, max_eq_right hl]

private theorem sat_hi {z : ℝ} (h : 1 ≤ z) : saturate z = 1 := by
  delta saturate
  simp [min_eq_left h]

private theorem sat_lo {z : ℝ} (h : z ≤ -1) : saturate z = -1 := by
  delta saturate
  simp [min_eq_right (h.trans (by norm_num : (-1 : ℝ) ≤ 1)), max_eq_left h]

private theorem sat_le (z : ℝ) : saturate z ≤ 1 := max_le (by norm_num) (min_le_left _ _)

private theorem scaled_cell {n m : ℕ} (r : Tag n m) (u v : ℝ) (j : Bool) :
    width n m j * xy (cell r u v) j = (height r j : ℝ) + xy (u, v) j := by
  have hb := (radix_pos n m).ne'
  cases j <;> simp only [width, xy, cell, push, height, lowX, Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow] <;> field_simp
  ring

private theorem cell_mem {n m : ℕ} (r : Tag n m) {u v : ℝ} (hu : u ∈ unitI) (hv : v ∈ unitI) :
    cell r u v ∈ unitI ×ˢ unitI := by
  have hb := radix_pos n m
  have hs (s : Fin n) {z : ℝ} (hz : z ∈ unitI) :=
    push_mem hb (sym_bound (Nat.le_max_left n m) s) hz
  exact ⟨push_mem hb (sym_bound (Nat.le_max_right n m) _) (hs _ hu), hs _ hv⟩

private noncomputable def offset {n m : ℕ} (t : Tag n m) (j : Bool) (p : ℝ × ℝ) :=
  (width n m j : ℝ) * xy p j - height t j

private theorem offset_self {n m : ℕ} (r : Tag n m) (u v : ℝ) (j : Bool) :
    offset r j (cell r u v) = xy (u, v) j := by
  rw [offset, scaled_cell]; ring

private theorem offset_other {n m : ℕ} (r t : Tag n m) (hne : t ≠ r) {u v : ℝ}
    (hu : u ∈ unitI) (hv : v ∈ unitI) : ∃ j, offset t j (cell r u v) ≤ -1 ∨
      2 ≤ offset t j (cell r u v) := by
  obtain ⟨j, hj⟩ := separated r t hne
  have hz : xy (u, v) j ∈ unitI := by cases j <;> assumption
  use j
  rw [offset, scaled_cell]
  rcases hj with h | h
  · have hc : (height t j : ℝ) + 2 ≤ height r j := by exact_mod_cast h
    exact Or.inr (by linarith [hz.1])
  · have hc : (height r j : ℝ) + 2 ≤ height t j := by exact_mod_cast h
    exact Or.inl (by linarith [hz.2])

private noncomputable def signs (z : ℝ) (hi : Bool) :=
  saturate (if hi then 3 - 2 * z else 1 + 2 * z)

private theorem signs_good {z : ℝ} (hz : z ∈ unitI) (hi : Bool) : signs z hi = 1 := by
  apply sat_hi
  cases hi <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith [hz.1, hz.2]

private theorem signs_bad {z : ℝ} (hz : z ≤ -1 ∨ 2 ≤ z) : signs z false + signs z true ≤ 0 := by
  rcases hz with h | h
  · have h0 : signs z false = -1 := sat_lo (by change 1 + 2 * z ≤ -1; linarith)
    linarith [sat_le (3 - 2 * z), show signs z true = saturate (3 - 2 * z) from rfl]
  · have h1 : signs z true = -1 := sat_lo (by change 3 - 2 * z ≤ -1; linarith)
    linarith [sat_le (1 + 2 * z), show signs z false = saturate (1 + 2 * z) from rfl]

private theorem first_sign {n m : ℕ} (p : ℝ × ℝ) (t : Tag n m) (j h : Bool) :
    layer (firstForm n m) (xy p) (.inr (t, j, h)) = signs (offset t j p) h := by
  cases h <;> simp [layer, firstForm, ramp, residual, eval, signs, offset, sub_eq_add_neg]

private theorem first_copy {n m : ℕ} {p : ℝ × ℝ} (hp : p ∈ unitI ×ˢ unitI) (j : Bool) :
    layer (firstForm n m) (xy p) (.inl j) = xy p j := by
  have hz : xy p j ∈ unitI := by
    cases j with
    | false => exact hp.1
    | true => exact hp.2
  exact sat_id (z := xy p j) (by linarith [hz.1]) hz.2

private noncomputable def secondAt {n m : ℕ} [NeZero m] (M : Machine n m) (p : ℝ × ℝ) :=
  layer (secondForm M) (layer (firstForm n m) (xy p))

private theorem second_sign {n m : ℕ} [NeZero m] (M : Machine n m) (r t : Tag n m) {u v : ℝ}
    (hu : u ∈ unitI) (hv : v ∈ unitI) :
    secondAt M (cell r u v) (t, none) = if t = r then 1 else -1 := by
  let z (j : Bool) := offset t j (cell r u v)
  change saturate (eval _ (secondForm M (t, none))) = _
  simp only [secondForm, eval, first_sign, Rat.cast_neg, Rat.cast_ofNat]
  by_cases ht : t = r
  · subst t
    simp only [offset_self, xy, signs_good hu, signs_good hv]
    exact sat_hi (by norm_num)
  · rw [ite_eq_right ht]
    apply sat_lo
    obtain ⟨j, hj⟩ := offset_other r t ht hu hv
    have hbad := signs_bad hj
    have hle (i h : Bool) : signs (z i) h ≤ 1 := sat_le _
    change signs (z false) false + signs (z false) true +
      (signs (z true) false + signs (z true) true) + -3 ≤ -1
    cases j <;> change signs (z _) false + signs (z _) true ≤ 0 at hbad <;>
      linarith [hle false false, hle false true, hle true false, hle true true]

private theorem eval_push {ι : Type} (x : ι → ℝ) (B d : ℕ) (e : Expr ι) :
    eval x (pushE B d e) = pushNat B d (eval x e) := by
  simp [eval, pushE, pushNat, div_eq_mul_inv, mul_comm]

private theorem second_val {n m : ℕ} [NeZero m] (M : Machine n m) (r : Tag n m) {u v : ℝ}
    (hu : u ∈ unitI) (hv : v ∈ unitI) (j : Bool) :
    secondAt M (cell r u v) (r, some j) = 2 * xy (dest M r u v) j - 1 := by
  let p := cell r u v
  let x := layer (firstForm n m) (xy p)
  have hp := cell_mem r hu hv
  have hres (l : Bool) : eval x (residual r l (.coord (.inl l))) = xy (u, v) l := by
    simp only [x, p, residual, eval, Rat.cast_natCast, Rat.cast_neg, first_copy hp]
    exact offset_self r u v l
  have he : eval x (xy (affineBranch M r (.coord (.inl false)) (.coord (.inl true))) j) =
      xy (dest M r u v) j := by
    unfold affineBranch dest
    generalize entry M r = e
    rcases e with ⟨b, h, q⟩
    cases h <;> cases j <;> simp only [target, xy, eval_push, hres]
  have hm := target_mem r.2.2 (entry M r) hu hv
  have hz : xy (dest M r u v) j ∈ unitI := by
    cases j with
    | false => exact hm.1
    | true => exact hm.2
  change saturate (eval x (secondForm M (r, some j))) = _
  simp only [secondForm, eval, Rat.cast_ofNat, Rat.cast_neg, Rat.cast_one, he]
  exact sat_id (by linarith [hz.1]) (by linarith [hz.2])

private theorem net_cell {n m : ℕ} [NeZero m] (M : Machine n m) (r : Tag n m) {u v : ℝ}
    (hu : u ∈ unitI) (hv : v ∈ unitI) (j : Bool) :
    net M (xy (cell r u v)) j = xy (dest M r u v) j := by
  let x := secondAt M (cell r u v)
  let d := xy (dest M r u v) j
  have hm := target_mem r.2.2 (entry M r) hu hv
  have hd : d ∈ unitI := by
    cases j with
    | false => exact hm.1
    | true => exact hm.2
  have hs (t : Tag n m) : x (t, none) = if t = r then 1 else -1 := second_sign M r t hu hv
  have hval : x (r, some j) = 2 * d - 1 := second_val M r hu hv j
  have hsum (t : Tag n m) : (layer thirdForm x (t, j) + 1) / 2 = if t = r then d else 0 := by
    simp only [layer, thirdForm, eval, Rat.cast_ofNat, Rat.cast_neg, hs]
    by_cases ht : t = r
    · subst t
      rw [ite_eq_left rfl, ite_eq_left rfl, hval, sat_id] <;> linarith [hd.1, hd.2]
    · rw [ite_eq_right ht, ite_eq_right ht, sat_lo]
      · norm_num
      · have hle : x (t, some j) ≤ 1 := sat_le _
        linarith
  change saturate (∑ t, (layer thirdForm x (t, j) + 1) / 2) = d
  simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact sat_id (by linarith [hd.1]) hd.2

private noncomputable def planeMap {n m : ℕ} [NeZero m] (M : Machine n m) (p : ℝ × ℝ) :=
  (net M (xy p) false, net M (xy p) true)

private theorem plane_cell {n m : ℕ} [NeZero m] (M : Machine n m) (r : Tag n m) {u v : ℝ}
    (hu : u ∈ unitI) (hv : v ∈ unitI) : planeMap M (cell r u v) = dest M r u v :=
  Prod.ext (net_cell M r hu hv false) (net_cell M r hu hv true)

private theorem encoded_cell {n m : ℕ} (c : Configuration n m) : encode c =
    cell (c.2.2, c.1 0, c.2.1 0) (tapeCode m (fun i ↦ c.1 (i + 1)))
      (tapeCode m (fun i ↦ c.2.1 (i + 1))) := by
  change (push (radix n m) c.2.2 (tapeCode m c.1), tapeCode m c.2.1) = _
  rw [tape_unfold c.1, tape_unfold c.2.1]
  rfl

private theorem plane_encode {n m : ℕ} [NeZero m] (M : Machine n m) (c : Configuration n m) :
    planeMap M (encode c) = encode (step M c) := by
  rcases c with ⟨w, l, q⟩
  rw [encoded_cell, plane_cell M _ (tape_mem _) (tape_mem _)]
  delta step
  by_cases hq : q = 0
  · simp only [hq, ite_eq_left, dest, entry, target]
    exact (encoded_cell (w, l, 0)).symm
  · cases he : M q (w 0) with
    | mk b tail =>
      rcases tail with ⟨h, q'⟩
      have henc (c : Configuration n m) : encode c =
          (push (radix n m) c.2.2 (tapeCode m c.1), tapeCode m c.2.1) := rfl
      cases h <;> simp only [dest, entry, hq, ite_false, he, target, henc]
      · erw [tape_cons, tape_cons]; rfl
      · erw [tape_cons, tape_unfold l]; rfl
      · erw [tape_cons, tape_unfold l]; rfl

/-- **Rectangular interval products.** A set has this form if it is $U\times V$, where each
factor is a union of finitely many closed real intervals $[a,b]$. -/
def IsIntervalProduct (S : Set (ℝ × ℝ)) : Prop :=
  ∃ A B : Finset (ℝ × ℝ), S = (⋃ p ∈ A, Set.Icc p.1 p.2) ×ˢ (⋃ p ∈ B, Set.Icc p.1 p.2)

private def boxes (n m : ℕ) (P : Fin m → Prop) : Set (ℝ × ℝ) :=
  {p | ∃ (r : Tag n m) (u v : ℝ), P r.1 ∧ u ∈ unitI ∧ v ∈ unitI ∧ p = cell r u v}

private noncomputable def band (w h : ℕ) : ℝ × ℝ := ((h : ℝ) / w, ((h : ℝ) + 1) / w)

private theorem mem_band {w h : ℕ} (hw : 0 < (w : ℝ)) {x : ℝ} :
    x ∈ Set.Icc (band w h).1 (band w h).2 ↔ ∃ u ∈ unitI, (w : ℝ) * x = h + u := by
  change (↑h / ↑w ≤ x ∧ x ≤ (↑h + 1) / ↑w) ↔ _
  rw [div_le_iff₀ hw, le_div_iff₀ hw]
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨w * x - h, ⟨by linarith, by linarith⟩, by ring⟩
  · rintro ⟨u, hu, he⟩
    constructor <;> linarith [hu.1, hu.2]

private theorem boxes_product (n m : ℕ) (P : Fin m → Prop) : IsIntervalProduct (boxes n m P) := by
  classical
  let B := radix n m
  let X (s : {q : Fin m // P q} × Fin n) := band (B ^ 2) (digit s.1.val * B + digit s.2)
  let Y (a : Fin n) := band B (digit a)
  have hb : 0 < (B : ℝ) := radix_pos n m
  have hb2 : 0 < ((B ^ 2 : ℕ) : ℝ) := by simpa only [Nat.cast_pow] using pow_pos hb 2
  refine ⟨Finset.univ.image X, Finset.univ.image Y, ?_⟩
  ext p
  simp only [Set.mem_prod, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨q, s, a⟩, u, v, hq, hu, hv, rfl⟩
    let i : {q : Fin m // P q} × Fin n := (⟨q, hq⟩, s)
    exact ⟨⟨X i, ⟨i, rfl⟩, (mem_band hb2).mpr ⟨u, hu, scaled_cell (q, s, a) u v false⟩⟩,
      ⟨Y a, ⟨a, rfl⟩, (mem_band hb).mpr ⟨v, hv, scaled_cell (q, s, a) u v true⟩⟩⟩
  · rintro ⟨⟨_, ⟨⟨⟨q, hq⟩, s⟩, rfl⟩, hx⟩, ⟨_, ⟨a, rfl⟩, hy⟩⟩
    obtain ⟨u, hu, he⟩ := (mem_band hb2).mp hx
    obtain ⟨v, hv, hf⟩ := (mem_band hb).mp hy
    let r : Tag n m := (q, s, a)
    exact ⟨r, u, v, hq, hu, hv, Prod.ext
      (mul_left_cancel₀ hb2.ne' (he.trans (scaled_cell r u v false).symm))
      (mul_left_cancel₀ hb.ne' (hf.trans (scaled_cell r u v true).symm))⟩

private theorem origin_bound {n m : ℕ} (r : Tag n m) {u v : ℝ} (hv : v ∈ unitI) :
    1 / (radix n m : ℝ) ≤ dist (cell r u v) 0 := by
  have hb := radix_pos n m
  have hs : 1 ≤ (digit r.2.2 : ℝ) := by exact_mod_cast (show 1 ≤ digit r.2.2 by unfold digit; omega)
  have hy : 1 / (radix n m : ℝ) ≤ push (radix n m) r.2.2 v := by
    apply (div_le_div_iff_of_pos_right hb).mpr
    linarith [hv.1]
  rw [Prod.dist_eq]
  apply le_trans _ (le_max_right _ _)
  rw [Real.dist_eq, Prod.snd_zero, sub_zero]
  exact hy.trans (le_abs_self _)

/-- **Unit square.** The set $[0,1]\times[0,1]$ in the real plane. -/
def square : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- **Every Turing machine is simulated by four saturated affine layers.** For $n,m>0$,
there are a planar map $g$, a decoder $\nu:[0,1]^2\to C$, closed-box sets $N,T$ with
$N_\infty=E(C)\subseteq N\subseteq[0,1]^2$ and $T\subseteq N$, such that:

* $g$ has four rational saturated affine layers, $g(N_\infty)\subseteq N_\infty$, and
  $\nu(N_\infty)=C$;
* $N$ and $T$ are Cartesian products of finite unions of closed intervals, and
  $\operatorname{dist}(x,0)\ge 1/(2\max(n,m)+3)$ for every $x\in T$;
* on $N$, the decoded state is nonzero exactly on $T$;
* $g(T)\subseteq[0,1]^2$ and $\nu(g(x))=M(\nu(x))$ on all of $T$, including points outside
  the Cantor code. On the code itself $\nu(E(c))=c$ and $g(E(c))=E(M(c))$, fixing halted codes.

Here $E$ denotes the planar encoding and $M(c)$ the successor with the halted-state convention.
The quantitative bound and depth are features of the construction given here.

Source: [V. Blondel, O. Bournez, P. Koiran and J. Tsitsiklis, *The stability of saturated
linear dynamical systems is undecidable* (§§2–4, Lemma 4.3)][blondelBournezKoiranTsitsiklis2001]
(not read; unverified). -/
theorem exists_simulation {n m : ℕ} [NeZero n] [NeZero m] (M : Machine n m) :
    ∃ (g : ℝ × ℝ → ℝ × ℝ) (ν : square → Configuration n m) (N T : Set (ℝ × ℝ))
      (hE : Set.range (encode (n := n) (m := m)) ⊆ N) (hN : N ⊆ square) (hT : T ⊆ N)
      (hgT : Set.MapsTo g T square),
      Network 4 (fun (x : Bool → ℝ) (j : Bool) ↦ if j then (g (x false, x true)).2 else
        (g (x false, x true)).1) ∧
      Set.MapsTo g (Set.range (encode (n := n) (m := m))) (Set.range (encode (n := n) (m := m))) ∧
      ν '' (Subtype.val ⁻¹' Set.range (encode (n := n) (m := m))) = Set.univ ∧
      IsIntervalProduct N ∧ IsIntervalProduct T ∧
      (∀ p ∈ T, 1 / ((2 * max n m + 3 : ℕ) : ℝ) ≤ dist p 0) ∧
      (∀ p (h : p ∈ N), (ν ⟨p, hN h⟩).2.2 ≠ 0 ↔ p ∈ T) ∧
      (∀ p (h : p ∈ T), ν ⟨g p, hgT h⟩ = step M (ν ⟨p, hN (hT h)⟩)) ∧
      (∀ c, ν ⟨encode c, hN (hE ⟨c, rfl⟩)⟩ = c ∧ g (encode c) = encode (step M c)) := by
  let N := boxes n m (fun _ ↦ True)
  let T := boxes n m (· ≠ 0)
  have hE : Set.range (encode (n := n) (m := m)) ⊆ N := by
    rintro p ⟨c, rfl⟩
    exact ⟨_, _, _, trivial, tape_mem _, tape_mem _, encoded_cell c⟩
  have hN : N ⊆ square := by
    rintro p ⟨r, u, v, _, hu, hv, rfl⟩
    exact cell_mem r hu hv
  have hT : T ⊆ N := by
    rintro p ⟨r, u, v, _, hu, hv, rfl⟩
    exact ⟨r, u, v, trivial, hu, hv, rfl⟩
  have hg : Set.MapsTo (planeMap M) T square := by
    rintro p ⟨r, u, v, _, hu, hv, rfl⟩
    rw [plane_cell M r hu hv]
    exact target_mem _ _ hu hv
  refine ⟨planeMap M, fun p ↦ decode n m p.val, N, T, hE, hN, hT, hg, ?_, ?_, ?_,
    boxes_product n m _, boxes_product n m _, ?_, ?_, ?_, ?_⟩
  · convert net_four M using 1
    funext x j
    have he : xy (x false, x true) = x := by funext i; cases i <;> rfl
    cases j <;> simp [planeMap, he]
  · rintro p ⟨c, rfl⟩
    exact ⟨step M c, (plane_encode M c).symm⟩
  · apply Set.eq_univ_of_forall
    intro c
    exact ⟨⟨encode c, hN (hE ⟨c, rfl⟩)⟩, ⟨c, rfl⟩, decode_encode c⟩
  · rintro p ⟨r, u, v, _, _, hv, rfl⟩
    exact origin_bound r hv
  · intro p hp
    constructor
    · obtain ⟨r, u, v, _, hu, hv, rfl⟩ := hp
      intro hn
      exact ⟨r, u, v, (by simpa only [cell_decode r hu hv] using hn), hu, hv, rfl⟩
    · rintro ⟨r, u, v, hn, hu, hv, rfl⟩
      simpa only [cell_decode r hu hv] using hn
  · rintro p ⟨r, u, v, _, hu, hv, rfl⟩
    exact (congrArg (decode n m) (plane_cell M r hu hv)).trans (dest_decode M r hu hv)
  · exact fun c ↦ ⟨decode_encode c, plane_encode M c⟩

end SaturatedAffine
