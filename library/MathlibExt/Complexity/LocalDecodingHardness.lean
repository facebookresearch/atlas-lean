/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic

/-!
# Worst-case hardness amplified by local decoding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Proposition 7.36, pp. 241–242; §7.6.2, Proposition 7.55, p. 255; the book gives the t/tDec
hardness transfer for local and list decoding; here it is proved for binary truth tables with
explicit gate counts. -/

public section

namespace MathlibExt.Complexity.LocalDecodingHardness

open Finset
local notation "Bits" n:max => Fin n → Bool

/-- **Boolean circuits with an optional truth-table oracle.** The indices are input and output
widths. A routing gate selects constants or input wires, `nand` has two inputs, and `ask` has
one output and address width $n$. Serial composition connects whole buses. Parallel composition
feeds the same input bus to both children and concatenates the outputs. Setting the flag to
`false` rules out oracle gates statically. Queries later in a circuit can depend on earlier answers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Proposition 7.36, pp. 241–242; §7.6.2, Proposition 7.55, p. 255; the reductions use oracle
circuits; the NAND, routing, composition, and address-query syntax is defined here. -/
inductive Net (n : ℕ) (enabled : Bool) : ℕ → ℕ → Type where
  | route {i o} (pins : Fin o → Bool ⊕ Fin i) : Net n enabled i o
  | nand : Net n enabled 2 1
  | ask (h : enabled = true) : Net n enabled n 1
  | seq {i j o} (p : Net n enabled i j) (q : Net n enabled j o) : Net n enabled i o
  | fork {i j l} (p : Net n enabled i j) (q : Net n enabled i l) : Net n enabled i (j + l)

namespace Net
variable {n i o : ℕ} {b : Bool}

/-- **Evaluation with a fixed received word.** Interpret an oracle circuit against the function
$g$ from binary addresses to received bits. A circuit with flag `false` never consults $g$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Proposition 7.36, pp. 241–242; §7.6.2, Proposition 7.55, p. 255; the received word serves
as the decoder oracle; evaluation against a fixed binary table is defined here. -/
def eval (g : Bits n → Bool) : {i o : ℕ} → Net n b i o → Bits i → Bits o
  | _, _, .route h, x => fun j ↦ (h j).elim id x
  | _, _, .nand, x => fun _ ↦ !(x 0 && x 1)
  | _, _, .ask _, x => fun _ ↦ g x
  | _, _, .seq p q, x => eval g q (eval g p x)
  | _, _, .fork p q, x => Fin.append (eval g p x) (eval g q x)

/-- **Gate count at specified prices.** For a fixed circuit, assign natural costs $a,b$ to each
NAND and each oracle occurrence. Wiring is free, and subcircuits in distinct syntax branches
are counted separately. Prices $(1,0)$ and $(0,1)$ count the two gate kinds exactly.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Proposition 7.36, pp. 241–242; §7.6.2, Proposition 7.55, p. 255; the book bounds
nonuniform simulation time multiplicatively; separate prices for NAND and query occurrences with
free wiring are defined here. -/
def charge (a q : ℕ) : {i o : ℕ} → Net n b i o → ℕ
  | _, _, .route _ => 0
  | _, _, .nand => a
  | _, _, .ask _ => q
  | _, _, .seq p r => charge a q p + charge a q r
  | _, _, .fork p r => charge a q p + charge a q r

/-- **Compile out oracle gates.** Substitute a deterministic ordinary circuit with $n$ input
wires and one output at each query of the decoder. Preserve the circuit connections, rather
than evaluating a query with a fresh random word or reusing the wrong address.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Proposition 7.36, pp. 241–242; the proof substitutes an evaluator at every query; here
that substitution is implemented recursively on circuits. -/
def compile (A : Net n false n 1) : {i o : ℕ} → Net n b i o → Net n false i o
  | _, _, .route h => .route h
  | _, _, .nand => .nand
  | _, _, .ask _ => A
  | _, _, .seq p r => .seq (compile A p) (compile A r)
  | _, _, .fork p r => .fork (compile A p) (compile A r)

private abbrev dummy (_ : Bits n) := false

/-- **Correctness and exact size of substitution.** For any ordinary evaluator $A$ and decoder
circuit $D$, the compiled ordinary circuit agrees on every input with the oracle circuit using
the truth table of $A$. Its NAND count is exactly the decoder NAND count plus the number of
query gates times the evaluator NAND count. Constants, bus wiring and hardwired bits cost zero
in this model; this is not a sequential running-time estimate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Proposition 7.36, pp. 241–242; §7.6.2, Proposition 7.55, p. 255; the book gives a product
cost bound; semantic agreement and the exact count (decoder NANDs plus calls times evaluator
NANDs) are proved here. -/
theorem compile_spec (A : Net n false n 1) (D : Net n b i o) :
    (∀ x, (compile A D).eval (fun _ ↦ false) x = D.eval (fun j ↦ A.eval (fun _ ↦ false) j 0) x) ∧
    (compile A D).charge 1 0 = D.charge 1 0 + D.charge 0 1 * A.charge 1 0 := by
  induction D with
  | route => exact ⟨fun _ ↦ rfl, by simp [compile, charge]⟩
  | nand => exact ⟨fun _ ↦ rfl, by simp [compile, charge]⟩
  | ask =>
    exact ⟨fun x ↦ funext fun j ↦ congrArg (A.eval (fun _ ↦ false) x) (Subsingleton.elim j 0),
      by simp [compile,charge]⟩
  | seq p q hp hq =>
    refine ⟨fun x ↦ ?_, ?_⟩
    · simp only [compile, eval, hp.1, hq.1]
    · simp only [compile, charge, hp.2, hq.2]; ring
  | fork p q hp hq =>
    refine ⟨fun x ↦ ?_, ?_⟩
    · simp only [compile, eval, hp.1, hq.1]
    · simp only [compile, charge, hp.2, hq.2]; ring

private theorem gate_sum (D : Net n b i o) : D.charge 1 1 = D.charge 1 0 + D.charge 0 1 := by
  induction D <;> simp_all [charge] <;> omega

/-- **Fix a randomized evaluator's coins without additional gates.** A circuit on an address
and $r$ coin bits becomes a circuit on the address by routing the old address wires and the
chosen constants into its input. Its NAND count is unchanged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Proposition 7.36 and its argument, pp. 240–242; the evaluator’s coins are fixed
nonuniformly; here hardwired tape bits add no NANDs under free routing. -/
def fixCoins {r : ℕ} (A : Net n false (i + r) o) (z : Bits r) : Net n false i o :=
  .seq (.route (Fin.append Sum.inr (fun j ↦ Sum.inl (z j)))) A

private theorem fixed_eval {r : ℕ} (A : Net n false (i + r) o) (z : Bits r) (x : Bits i) :
    (A.fixCoins z).eval dummy x = A.eval dummy (Fin.append x z) := by
  change A.eval _ _ = A.eval _ _; congr 1; funext j; refine Fin.addCases ?_ ?_ j <;> simp [eval]

end Net

/-- **Pointwise local decoding success.** At a single message address $x$, count the uniformly
chosen $r$-bit decoder tapes yielding the correct output when the oracle is $g$. The input
address is fixed before the probability is taken.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Definition 7.35, p. 241; §7.6.2, Definition 7.54, p. 254; success is pointwise over
decoder coins; here it is a fraction of equally likely binary tapes. -/
noncomputable def success {n l r b} (D : Net n b (l + r) 1) (g : Bits n → Bool)
    (f : Bits l → Bool) (x : Bits l) : ℝ :=
  (univ.filter fun z : Bits r ↦ D.eval g (Fin.append x z) 0 = f x).card / (2 : ℝ)^r

/-- **Relative disagreement of two binary truth tables.** On addresses of width $n$, count
where the output bits differ and divide by the number of addresses $2^n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Proposition 7.36, pp. 240–241; the reduction identifies average error with relative
Hamming disagreement; here it is a fraction over binary addresses. -/
noncomputable def error {n} (g h : Bits n → Bool) : ℝ :=
  (univ.filter fun j ↦ g j ≠ h j).card / (2 : ℝ)^n

/-- **Worst-case hardness against randomized circuits.** For each ordinary circuit of at
most $t$ NAND gates, with any finite number of independent uniform coin inputs, some message
address has success strictly below $2 / 3$. This hypothesis is randomized worst-case hardness,
not just failure of a deterministic circuit on some input.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Definition 7.34, pp. 239–240, and Proposition 7.36, p. 241; worst-case hardness uses
randomized error >1/3 on some input; here the budget counts NANDs. -/
def WorstHard {l : ℕ} (n : ℕ) (f : Bits l → Bool) (t : ℕ) :=
  ∀ (r : ℕ) (D : Net n false (l + r) 1), D.charge 1 0 ≤ t →
    ∃ x, success D (fun _ ↦ false) f x < 2 / 3

open Classical in
/-- **Local list-decoder certificate with its two probabilities.** The first phase, modeled
by its returned finite list on a uniformly sampled tape, receives the word but not a message
address. Whenever relative corruption is strictly below $\delta$, at least two thirds of the
first-phase tapes yield a list containing one advice item that works at *every* address. Its
success at each address is measured over fresh second-phase coins. The first phase is not
charged to the nonuniform simulation; no efficient way of finding good advice is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.6.2, Definition 7.54 and Proposition 7.55, pp. 254–255; below δ error, with probability ≥2/3
a list contains one advice good at every address with success ≥2/3; here both coin spaces are
finite. -/
def ListDecodes {n l r h : ℕ} {A : Type*} (Enc : (Bits l → Bool) → Bits n → Bool) (δ : ℝ)
    (lists : (Bits n → Bool) → Bits h → Finset A) (D : A → Net n true (l + r) 1) :=
  ∀ f g, error (Enc f) g < δ → (2 / 3 : ℝ) ≤ (univ.filter fun z : Bits h ↦
    ∃ a ∈ lists g z, ∀ x, 2 / 3 ≤ success (D a) g f x).card / (2 : ℝ)^h

/-- **One fixed advice choice and a small ordinary circuit.** Given a local list decoder
satisfying `ListDecodes` at radius $\delta$, if a deterministic evaluator $E$ is strictly
closer than $\delta$ to the encoding of $f$, a successful first-phase tape
and one advice item in its list certify a single compiled circuit. It succeeds with probability
at least $2 / 3$ at every message address and has the exact gate count from substitution.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.6.2, Proposition 7.55, p. 255; the proof hardwires good list advice for a close evaluator.
Here one tape and advice suffice at all addresses, with exact substitution cost. -/
theorem reconstruct {n l r h : ℕ} {A : Type*} {Enc : (Bits l → Bool) → Bits n → Bool} {δ : ℝ}
    {lists : (Bits n → Bool) → Bits h → Finset A} {D : A → Net n true (l + r) 1}
    (H : ListDecodes Enc δ lists D) (f : Bits l → Bool) (E : Net n false n 1)
    (hclose : error (Enc f) (fun j ↦ E.eval (fun _ ↦ false) j 0) < δ) :
    let g j := E.eval (fun _ ↦ false) j 0
    ∃ z a, a ∈ lists g z ∧ (∀ x, 2 / 3 ≤ success (Net.compile E (D a)) (fun _ ↦ false) f x) ∧
      (Net.compile E (D a)).charge 1 0 = (D a).charge 1 0 + (D a).charge 0 1 * E.charge 1 0 := by
  classical
  intro g
  let good := univ.filter fun z ↦ ∃ a ∈ lists g z, ∀ x, 2 / 3 ≤ success (D a) g f x
  have hn : good.Nonempty := by
    by_contra hn; have hh := H f g hclose
    change (2 / 3 : ℝ) ≤ good.card / (2 : ℝ)^h at hh
    rw [not_nonempty_iff_eq_empty.mp hn] at hh; norm_num at hh
  obtain ⟨z,hz⟩ := hn; obtain ⟨a,ha,hs⟩ := (mem_filter.mp hz).2
  refine ⟨z,a,ha,fun x ↦ ?_, (Net.compile_spec E (D a)).2⟩
  simpa only [success, (Net.compile_spec E (D a)).1] using hs x

/-- **List-local decoding amplifies worst-case hardness on average.** Suppose the local list
decoder handles all words at relative error strictly below $\delta$. Every advice-specialized
second phase has at most $d$ charged gates counting both NANDs and oracle calls. For an input
function hard at budget $t$, any ordinary randomized evaluator of size at most $s\ge1$ with
$ds\le t$ has error at least $\delta$ on the encoded truth table, averaged jointly over a
uniform address and independent uniform evaluator coins. Both simulation and averaging use
the actual evaluator, not an assumption of hardness on encoded inputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Proposition 7.36, pp. 241–242; §7.6.2, Proposition 7.55, p. 255; the encoded function is
(t/tDec, δ)-average-case hard; here ds ≤ t suffices, counting gates and averaging over addresses
and evaluator coins. -/
theorem average_hard {n l r h : ℕ} {A : Type*} {Enc : (Bits l → Bool) → Bits n → Bool} {δ : ℝ}
    {lists : (Bits n → Bool) → Bits h → Finset A} {D : A → Net n true (l + r) 1}
    (H : ListDecodes Enc δ lists D) (f : Bits l → Bool) {t d s : ℕ} (hard : WorstHard n f t)
    (hd : ∀ a, (D a).charge 1 1 ≤ d) (hs : 1 ≤ s) (ht : d * s ≤ t)
    {u : ℕ} (E : Net n false (n + u) 1) (hE : E.charge 1 0 ≤ s) :
    δ ≤ (∑ z : Bits u, error (Enc f) (fun j ↦ E.eval (fun _ ↦ false) (Fin.append j z) 0)) /
      (2 : ℝ)^u := by
  apply (le_div_iff₀ (by positivity)).mpr
  calc _ = ∑ _z : Bits u, δ := by simp [mul_comm]
       _ ≤ _ := sum_le_sum fun z _ ↦ by
         by_contra! he
         let E' := E.fixCoins z
         have hc : error (Enc f) (fun j ↦ E'.eval (fun _ ↦ false) j 0) < δ := by
           simpa only [E', Net.fixed_eval] using he
         obtain ⟨_,a,_,hp,hn⟩ := reconstruct H f E' hc
         have hb : (Net.compile E' (D a)).charge 1 0 ≤ t := by
           rw [hn]; apply le_trans (b := (D a).charge 1 1 * s)
           · rw [Net.gate_sum, add_mul]
             have hE' : E'.charge 1 0 ≤ s := by simpa [E', Net.fixCoins, Net.charge] using hE
             exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hs) (Nat.mul_le_mul_left _ hE')
           · exact (Nat.mul_le_mul_right s (hd a)).trans ht
         obtain ⟨x,hx⟩ := hard r _ hb; exact (not_le.mpr hx) (hp x)

/-- **One decoder is the singleton-list case.** Suppose a single local oracle circuit recovers
every message position with probability at least $2 / 3$ under strict relative corruption below
$\delta$. Then the constant singleton first-phase list, with this circuit as its only
second-phase circuit, satisfies the local list-decoder certificate `ListDecodes` at the same
$\delta$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5, Definition 7.35, p. 241, for the hypothesis on the decoder; the singleton-list
embedding is made here. -/
theorem singleton_decodes {n l r : ℕ} (Enc : (Bits l → Bool) → Bits n → Bool) (δ : ℝ)
    (D : Net n true (l + r) 1) (H : ∀ f g, error (Enc f) g < δ → ∀ x, 2 / 3 ≤ success D g f x) :
    ListDecodes Enc δ (fun _ (_ : Bits 0) ↦ {()}) (fun _ ↦ D) := by
  classical
  intro f g hc; simp [H f g hc]; norm_num

end MathlibExt.Complexity.LocalDecodingHardness
