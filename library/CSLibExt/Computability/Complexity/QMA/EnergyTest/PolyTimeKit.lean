/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Raw polynomial-time maps with a shared context

Closure lemmas for raw polynomial-time maps written over a context type $\alpha$: every lemma
takes raw polynomial-time maps $\alpha \to \beta_i$ as arguments and returns the raw
polynomial-time map $\alpha \to \gamma$ built from them by one operation. In this form a program
over encoded data is checked to be polynomial-time one operation at a time, and the lemmas apply
unchanged inside the body of a list map, whose context is the pair of the outer context and the
current element.

## Main declarations

* `PolyTime.add`, `PolyTime.sub`, `PolyTime.lt`, `PolyTime.eq`: binary arithmetic and
  comparison.
* `PolyTime.testBit`: binary digits of a natural number.
* `PolyTime.filter`, `PolyTime.take`, `PolyTime.drop`, `PolyTime.reverse`, `PolyTime.isEmpty`,
  `PolyTime.zip`: list operations.

All results are derived here from the raw polynomial-time maps of
`CSLibExt/Computability/Complexity/PolynomialEncoding/PolyRaw.lean` and the binary arithmetic of
`CSLibExt/Computability/Complexity/PolynomialEncoding/BinaryNatArith.lean`.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.EnergyTest.PolyTime

set_option autoImplicit false

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding

variable {α β δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding δ]

/-! ### Natural numbers -/

/-- **Sum of raw polynomial-time naturals.** If $f, g : \alpha \to \mathbb{N}$ are raw
polynomial-time, then so is $a \mapsto f(a) + g(a)$, with values in binary.

Source: derived here. -/
theorem add {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => f a + g a) :=
  PolyRaw.comp (PolyRaw.pair hf hg)
    (BinaryNatArith.natAdd_raw : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2))

-- Truncated subtraction, strict comparison and equality of raw polynomial-time naturals.
theorem sub {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => f a - g a) :=
  PolyRaw.comp (PolyRaw.pair hf hg)
    (BinaryNatArith.natSub_raw : PolyRaw (fun p : ℕ × ℕ => p.1 - p.2))

theorem lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) :=
  PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natLt

theorem eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) :=
  PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natEq

-- The binary digits of a natural number, least significant first, as a list of Booleans.
private theorem bits : PolyRaw (fun n : ℕ => encodeNat n) :=
  ⟨fun x => bitEncode x, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
    fun _ => rfl⟩

private theorem getD_eq (l : List Bool) (k : ℕ) :
    l.getD k false = ((l.drop k).take 1).foldl (fun c b => c || b) false := by
  induction l generalizing k with
  | nil => simp
  | cons b l ih =>
    cases k with
    | zero => simp
    | succ k => rw [List.getD_cons_succ, ih]; rfl

private theorem testBit_eq_getD (n k : ℕ) : n.testBit k = (encodeNat n).getD k false := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst hn; rfl
    · rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons hn, Nat.testBit_zero]; rfl
  | succ k ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons hn, Nat.testBit_succ, ih,
        List.getD_cons_succ]

-- The disjunction of a list of Booleans.
private theorem anyBits : PolyRaw (fun l : List Bool => l.foldl (fun c b => c || b) false) := by
  have hf : PolyRaw (fun p : Bool × Bool => p.1 || p.2) :=
    PolyRaw.boolOp Bool.or PolyRaw.fst PolyRaw.snd
  have h := PolyRaw.foldl hf (Polynomial.C 1) (fun c l => by
    simp only [PolyRaw.encode_bool, List.length_singleton, Polynomial.eval_C, le_refl])
  exact (PolyRaw.comp (PolyRaw.pair (PolyRaw.const false) PolyRaw.id) h).congr fun _ => rfl

/-- **Binary digits of raw polynomial-time naturals.** If $f, g : \alpha \to \mathbb{N}$ are raw
polynomial-time, then so is the map sending $a$ to binary digit $g(a)$ of $f(a)$.

Source: derived here. -/
theorem testBit {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => (f a).testBit (g a)) := by
  have h := PolyRaw.comp (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp hf bits) hg)
    PolyRaw.dropTakeOne) anyBits
  exact h.congr fun a => by rw [testBit_eq_getD, getD_eq]

/-! ### Lists -/

omit [BitstringEncoding δ] in
private theorem flatMap_filter (p : δ → Bool) (l : List δ) :
    l.flatMap (fun d => if p d then [d] else []) = l.filter p := by
  induction l with
  | nil => simp
  | cons x l ih => cases h : p x <;> simp [h, ih]

/-- **Filtering a list with a shared context.** If $h : \alpha \to \mathrm{List}\,\delta$ is raw
polynomial-time and $(a, d) \mapsto p(a, d) \in \mathrm{Bool}$ is raw polynomial-time, then so is
the map sending $a$ to the sublist of the elements $d$ of $h(a)$ with $p(a, d)$ true.

Source: derived here. -/
theorem filter {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw (fun x : α × δ => p x.1 x.2)) : PolyRaw (fun a => (h a).filter (p a)) := by
  have hf : PolyRaw (fun x : α × δ => if p x.1 x.2 then [x.2] else []) :=
    PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil
  exact (PolyRaw.listFlatMap (f := fun a d => if p a d then [d] else []) hh hf).congr
    fun a => flatMap_filter (p a) (h a)

omit [BitstringEncoding δ] in
private theorem flatMap_take (k : ℕ) (l : List δ) : ∀ s,
    (l.zipIdx s).flatMap (fun x => if x.2 < k then [x.1] else []) = l.take (k - s) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    intro s
    rw [List.zipIdx_cons, List.flatMap_cons, ih]
    by_cases h : s < k
    · rw [show k - s = (k - (s + 1)) + 1 by omega]
      simp [h]
    · rw [show k - s = 0 by omega, show k - (s + 1) = 0 by omega]
      simp [h]

omit [BitstringEncoding δ] in
private theorem flatMap_drop (k : ℕ) (l : List δ) : ∀ s,
    (l.zipIdx s).flatMap (fun x => if x.2 < k then [] else [x.1]) = l.drop (k - s) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    intro s
    rw [List.zipIdx_cons, List.flatMap_cons, ih]
    by_cases h : s < k
    · rw [show k - s = (k - (s + 1)) + 1 by omega]
      simp [h]
    · rw [show k - s = 0 by omega, show k - (s + 1) = 0 by omega]
      simp [h]

/-- **Prefixes of raw polynomial-time lists.** If $l : \alpha \to \mathrm{List}\,\delta$ and
$k : \alpha \to \mathbb{N}$ are raw polynomial-time, then so is the map sending $a$ to the first
$k(a)$ elements of $l(a)$.

Source: derived here. -/
theorem take {l : α → List δ} {k : α → ℕ} (hl : PolyRaw l) (hk : PolyRaw k) :
    PolyRaw (fun a => (l a).take (k a)) := by
  have hf : PolyRaw (fun x : α × (δ × ℕ) => if decide (x.2.2 < k x.1) then [x.2.1] else []) :=
    PolyRaw.ite (lt (PolyRaw.comp PolyRaw.snd PolyRaw.snd) (PolyRaw.comp PolyRaw.fst hk))
      (PolyRaw.singleton (PolyRaw.comp PolyRaw.snd PolyRaw.fst)) PolyRaw.nil
  refine (PolyRaw.listFlatMapIdx (f := fun a x => if decide (x.2 < k a) then [x.1] else [])
    hl hf).congr fun a => ?_
  have := flatMap_take (k a) (l a) 0
  simpa using this

/-- **Suffixes of raw polynomial-time lists.** If $l : \alpha \to \mathrm{List}\,\delta$ and
$k : \alpha \to \mathbb{N}$ are raw polynomial-time, then so is the map sending $a$ to $l(a)$
without its first $k(a)$ elements.

Source: derived here. -/
theorem drop {l : α → List δ} {k : α → ℕ} (hl : PolyRaw l) (hk : PolyRaw k) :
    PolyRaw (fun a => (l a).drop (k a)) := by
  have hf : PolyRaw (fun x : α × (δ × ℕ) => if decide (x.2.2 < k x.1) then [] else [x.2.1]) :=
    PolyRaw.ite (lt (PolyRaw.comp PolyRaw.snd PolyRaw.snd) (PolyRaw.comp PolyRaw.fst hk))
      PolyRaw.nil (PolyRaw.singleton (PolyRaw.comp PolyRaw.snd PolyRaw.fst))
  refine (PolyRaw.listFlatMapIdx (f := fun a x => if decide (x.2 < k a) then [] else [x.1])
    hl hf).congr fun a => ?_
  have := flatMap_drop (k a) (l a) 0
  simpa using this

private theorem length_encode_foldl_cons (l c : List δ) :
    (bitEncode (l.foldl (fun c a => a :: c) c)).length =
      (bitEncode c).length + (bitEncode l).length := by
  induction l generalizing c with
  | nil => simp [PolyRaw.encode_nil]
  | cons x l ih =>
    rw [List.foldl_cons, ih, PolyRaw.encode_cons, PolyRaw.encode_cons]
    simp only [List.length_append]
    omega

/-- **Reversal of raw polynomial-time lists.** If $l : \alpha \to \mathrm{List}\,\delta$ is raw
polynomial-time, then so is $a \mapsto \mathrm{reverse}(l(a))$.

Source: derived here. -/
theorem reverse {l : α → List δ} (hl : PolyRaw l) : PolyRaw (fun a => (l a).reverse) := by
  have hf : PolyRaw (fun p : List δ × δ => p.2 :: p.1) := PolyRaw.cons PolyRaw.snd PolyRaw.fst
  have h := PolyRaw.foldl hf Polynomial.X (fun c m => by
    change (bitEncode (m.foldl (fun c a => a :: c) c)).length ≤ _
    rw [length_encode_foldl_cons, PolyRaw.encode_pair, Polynomial.eval_X]
    simp only [List.length_append, length_delimit]
    omega)
  refine (PolyRaw.comp (PolyRaw.pair PolyRaw.nil hl) h).congr fun a => ?_
  simp

-- Emptiness, length and zipping of raw polynomial-time lists.
theorem isEmpty {l : α → List δ} (hl : PolyRaw l) : PolyRaw (fun a => (l a).isEmpty) :=
  (eq (PolyRaw.comp hl PolyRaw.length) (PolyRaw.const 0)).congr fun a => by
    cases l a <;> simp

theorem length {l : α → List δ} (hl : PolyRaw l) : PolyRaw (fun a => (l a).length) :=
  PolyRaw.comp hl PolyRaw.length

theorem zip {l : α → List δ} {m : α → List β} (hl : PolyRaw l) (hm : PolyRaw m) :
    PolyRaw (fun a => (l a).zip (m a)) :=
  PolyRaw.comp (PolyRaw.pair hl hm) PolyRaw.zip

end Cslib.Complexity.Classes.QMA.EnergyTest.PolyTime
