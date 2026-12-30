/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Circuit.AvoidDescription
public import CSLibExt.Computability.Complexity.TFSigma2P
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists

/-!
# Range avoidance on encoded gate lists

Range avoidance with one extra output bit as a total search relation on bitstrings, and the class
of total search relations with a polynomial-time reduction to it.

## Main declarations

* `totalAvoid`: Avoid on encoded gate lists, with a fixed answer on every input that does not
  describe a circuit with one more output than inputs.
* `APEPP`: the class of total relations on bitstrings with a polynomial-time reduction to Avoid
  that maps every input to a circuit with one more output than inputs.
* `totalAvoid_mem_tfSigma2P`: `totalAvoid` belongs to `TFSigma2P`.

This formalisation makes no claim of independence or priority.

## References

* [O. Korten, *The Hardest Explicit Construction* (arXiv:2106.00875v3, §2,
  Observation 1, p. 8)][korten2021hardest] for the short-witness version of
  `totalAvoid_mem_tfSigma2P`. The source does not address this encoding or the convention on
  invalid inputs.
-/

public section

namespace Cslib.RangeAvoidanceWanted

open Cslib.Circuits Cslib.KortenHardTruthTableWanted Cslib.SearchProblemsWanted
open Cslib.Complexity MetaMathlibExt.BitstringEncoding

/-- **Avoid on encoded gate lists.** Decode the input bitstring as a gate-list description
using the canonical pair and list encodings. The description specifies a De Morgan circuit
(constants, negation, binary conjunction and disjunction) with $n$ inputs and $m$ outputs by
listing the two counts, the gates in order and the output wires, using binary numerals with
low bits first. For a valid circuit $C$ with $m=n+1$, the answers are the strings $y$ of length
$m$ such that $C(u)\ne y$ for every $n$-bit input $u$, in output-wire order. This includes
$n=0$, with one possible input. For a decoding error, an invalid description or $m\ne n+1$,
the only answer is the one-bit string $1$, as for a zero-input circuit outputting $0$.

Source: [O. Korten, *The Hardest Explicit Construction* (arXiv:2106.00875v3, §2,
Definition 3, p. 8)][korten2021hardest], restricted here to one extra output bit. The encoding
and the convention outside the instance domain are fixed here. -/
noncomputable def totalAvoid : SearchRel := by
  classical
  exact fun s y =>
    match (bitDecode (α := CircuitDescription) s).bind ofDescription with
    | some I => if I.m = I.n + 1 then decide (ValidAnswer Boolean.interpretation I y)
      else decide (y = [true])
    | none => decide (y = [true])

/-- **The explicit-construction class APEPP.** A bitstring relation $R$ belongs to APEPP
if every input has an answer and there are polynomial-time maps $A$ and $g$ with the
following property. For every input $x$, $A(x)$ describes a valid De Morgan circuit with
$n$ inputs and $n+1$ outputs for some $n\ge 0$. For every missing output $y$ of this circuit,
$R(x,g(x,y))$ holds. The maps use the canonical encodings of gate lists and bitstrings.

Source: [O. Korten, *The Hardest Explicit Construction* (arXiv:2106.00875v3, §2, p. 8,
Definition 3 and discussion following Observation 2)][korten2021hardest] for the reduction
framework. Here the target has one extra output bit and the domain is all total relations. -/
def APEPP : Set SearchRel :=
  {R | (∀ x, ∃ y, R x y = true) ∧
    ∃ A : List Bool → CircuitDescription, ∃ g : List Bool × List Bool → List Bool,
      IsPolyTime A ∧ IsPolyTime g ∧ ∀ x, ∃ I : AvoidInstance Boolean.signature,
        ofDescription (A x) = some I ∧ I.m = I.n + 1 ∧
        ∀ y, totalAvoid (bitEncode (A x)) y = true → R x (g (x, y)) = true}

/-! ### Values of the wires of a gate list -/

-- Whether the gate `g`, an operation code and two wire indices, describes a gate when exactly the
-- wires with index below `k` are available.
private def gateOk (k : ℕ) (g : ℕ × ℕ × ℕ) : Bool :=
  if g.1 < 2 then true
  else if g.1 = 2 then decide (g.2.1 < k)
  else decide (g.1 < 5) && (decide (g.2.1 < k) && decide (g.2.2 < k))

-- The value of the well-formed gate `g` when `vs` lists the values of the wires before it.
private def gateValue (vs : List Bool) (g : ℕ × ℕ × ℕ) : Bool :=
  if g.1 = 0 then false
  else if g.1 = 1 then true
  else if g.1 = 2 then !vs.getD g.2.1 false
  else if g.1 = 3 then vs.getD g.2.1 false && vs.getD g.2.2 false
  else vs.getD g.2.1 false || vs.getD g.2.2 false

-- The values of all wires on the input bits `w`: these bits, then the values of the gates `gs`.
private def wireValues (w : List Bool) (gs : List (ℕ × ℕ × ℕ)) : List Bool :=
  gs.foldl (fun vs g => vs ++ [gateValue vs g]) w

private theorem wireOf_isSome (n g k : ℕ) : (wireOf n g k).isSome = decide (k < n + g) := by
  unfold wireOf
  split_ifs with h₁ h₂ <;> simp <;> omega

private theorem wireOf_castSucc {n g k : ℕ} {w : Wire n g} (h : wireOf n g k = some w) :
    wireOf n (g + 1) k = some w.castSucc := by
  unfold wireOf at h ⊢
  split_ifs at h with h₁ h₂
  · cases h
    simp [h₁]
  · cases h
    simp [h₁, show k - n < g + 1 by omega]

private theorem wireOf_last (n g : ℕ) : wireOf n (g + 1) (n + g) = some (.gate (Fin.last g)) := by
  simp [wireOf, Fin.last]

private theorem lineOf_isSome (n g : ℕ) (t : ℕ × ℕ × ℕ) :
    (lineOf n g t.1 t.2.1 t.2.2).isSome = gateOk (n + g) t := by
  obtain ⟨op, a, b⟩ := t
  have ha := wireOf_isSome n g a
  have hb := wireOf_isSome n g b
  match op with
  | 0 => rfl
  | 1 => rfl
  | 2 => simp [lineOf, gateOk, ha]
  | 3 =>
    cases h₁ : wireOf n g a <;> cases h₂ : wireOf n g b <;> simp_all [lineOf, gateOk]
  | 4 =>
    cases h₁ : wireOf n g a <;> cases h₂ : wireOf n g b <;> simp_all [lineOf, gateOk]
  | op + 5 => simp [lineOf, gateOk]

private theorem gateValue_eq_eval {n g : ℕ} {t : ℕ × ℕ × ℕ} {line : Line Boolean.signature n g}
    (hl : lineOf n g t.1 t.2.1 t.2.2 = some line) (p : Program Boolean.signature n g)
    (u : Fin n → Bool) (vs : List Bool)
    (h : ∀ k w, wireOf n g k = some w → vs.getD k false = p.trace Boolean.interpretation u w) :
    gateValue vs t = line.eval Boolean.interpretation u (p.eval Boolean.interpretation u) := by
  obtain ⟨op, a, b⟩ := t
  match op with
  | 0 => cases hl; rfl
  | 1 => cases hl; rfl
  | 2 =>
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hl
    simp only [gateValue, h a w hw]
    rfl
  | 3 =>
    obtain ⟨wa, hwa, hl⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨wb, hwb, rfl⟩ := Option.map_eq_some_iff.mp hl
    simp only [gateValue, h a wa hwa, h b wb hwb]
    rfl
  | 4 =>
    obtain ⟨wa, hwa, hl⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨wb, hwb, rfl⟩ := Option.map_eq_some_iff.mp hl
    simp only [gateValue, h a wa hwa, h b wb hwb]
    rfl
  | op + 5 => simp [lineOf] at hl

private theorem wireValues_concat (w : List Bool) (gs : List (ℕ × ℕ × ℕ)) (g : ℕ × ℕ × ℕ) :
    wireValues w (gs ++ [g]) = wireValues w gs ++ [gateValue (wireValues w gs) g] := by
  simp [wireValues]

private theorem length_wireValues (w : List Bool) (gs : List (ℕ × ℕ × ℕ)) :
    (wireValues w gs).length = w.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [wireValues_concat, ih, Nat.add_assoc]

private theorem wireValues_eq_trace {n : ℕ} (u : Fin n → Bool) {gs : List (ℕ × ℕ × ℕ)}
    {p : Program Boolean.signature n gs.length} (hp : programOfReversed n gs = some p)
    {k : ℕ} {w : Wire n gs.length} (hw : wireOf n gs.length k = some w) :
    (wireValues (List.ofFn u) gs.reverse).getD k false = p.trace Boolean.interpretation u w := by
  induction gs generalizing k with
  | nil =>
    unfold wireOf at hw
    split_ifs at hw with h₁ h₂
    · cases hw
      simp [wireValues, h₁]
    · simp at h₂
  | cons t gs ih =>
    obtain ⟨op, a, b⟩ := t
    obtain ⟨q, hq, hp⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨line, hline, rfl⟩ := Option.map_eq_some_iff.mp hp
    have hlen : (wireValues (List.ofFn u) gs.reverse).length = n + gs.length := by
      simp [length_wireValues]
    have hk : k < n + (gs.length + 1) := by
      have := wireOf_isSome n (gs.length + 1) k
      rw [show wireOf n (gs.length + 1) k = some w from hw] at this
      simpa using this
    rw [List.reverse_cons, wireValues_concat]
    by_cases hk' : k < n + gs.length
    · obtain ⟨w', hw'⟩ : ∃ w', wireOf n gs.length k = some w' := by
        have := wireOf_isSome n gs.length k
        rw [decide_eq_true hk'] at this
        exact Option.isSome_iff_exists.mp this
      obtain rfl : w = w'.castSucc := Option.some.inj (hw.symm.trans (wireOf_castSucc hw'))
      rw [List.getD_append _ _ _ _ (by omega), ih hq hw']
      exact (Program.trace_gate_castSucc q line _ u w').symm
    · obtain rfl : k = n + gs.length := by omega
      obtain rfl : w = .gate (Fin.last gs.length) :=
        Option.some.inj (hw.symm.trans (wireOf_last n gs.length))
      rw [← hlen, List.getD_append_right _ _ _ _ le_rfl]
      simp only [Nat.sub_self, List.getD_cons_zero]
      rw [gateValue_eq_eval hline q u _ fun _ _ => ih hq]
      exact (Program.eval_gate_last q line _ u).symm

private theorem programOfReversed_isSome (n : ℕ) (gs : List (ℕ × ℕ × ℕ)) :
    (programOfReversed n gs).isSome =
      gs.reverse.zipIdx.all fun t => gateOk (n + t.2) t.1 := by
  induction gs with
  | nil => rfl
  | cons t gs ih =>
    obtain ⟨op, a, b⟩ := t
    have h : (programOfReversed n ((op, a, b) :: gs)).isSome =
        ((programOfReversed n gs).isSome && (lineOf n gs.length op a b).isSome) := by
      rw [programOfReversed]
      cases programOfReversed n gs <;> cases lineOf n gs.length op a b <;> rfl
    rw [h, ih, lineOf_isSome n gs.length (op, a, b), List.reverse_cons, List.zipIdx_append,
      List.all_append]
    simp

/-! ### Values of the outputs of a description -/

section Description

open Cslib.Complexity.Classes

-- The gates of a description in order, as operation codes and wire indices.
private abbrev gates (d : CircuitDescription) : List (ℕ × ℕ × ℕ) :=
  d.2.1.map fun r => (qNumOf r.1, qNumOf r.2.1, qNumOf r.2.2)

-- Whether a description describes an instance.
private def wellFormed (d : CircuitDescription) : Bool :=
  (gates d).zipIdx.all (fun t => gateOk (qNumOf d.1.1 + t.2) t.1) &&
    (d.2.2.all (fun o => decide (qNumOf o < qNumOf d.1.1 + (gates d).length)) &&
      decide (d.2.2.length = qNumOf d.1.2))

-- For a well-formed description `d` and an input `w` of length `qNumOf d.1.1`, the output bits of
-- the circuit that `d` describes, in order.
private def outputValues (d : CircuitDescription) (w : List Bool) : List Bool :=
  d.2.2.map fun o => (wireValues w (gates d)).getD (qNumOf o) false

private theorem ofDescription_isSome (d : CircuitDescription) :
    (ofDescription d).isSome = wellFormed d := by
  have h₁ := programOfReversed_isSome (qNumOf d.1.1) (gates d).reverse
  have h₂ : (d.2.2.mapM fun w =>
      wireOf (qNumOf d.1.1) (gates d).reverse.length (qNumOf w)).isSome =
        d.2.2.all fun o => decide (qNumOf o < qNumOf d.1.1 + (gates d).length) := by
    rw [Bool.eq_iff_iff, List.isSome_mapM]
    simp [wireOf_isSome]
  rw [List.reverse_reverse] at h₁
  unfold wellFormed
  rw [← h₁, ← h₂]
  change (Option.bind (programOfReversed (qNumOf d.1.1) (gates d).reverse) _).isSome = _
  cases programOfReversed (qNumOf d.1.1) (gates d).reverse with
  | none => rfl
  | some p =>
    simp only [Option.bind_some, Option.isSome_some, Bool.true_and]
    change (Option.bind (d.2.2.mapM fun w =>
      wireOf (qNumOf d.1.1) (gates d).reverse.length (qNumOf w)) _).isSome = _
    cases ho : d.2.2.mapM fun w =>
        wireOf (qNumOf d.1.1) (gates d).reverse.length (qNumOf w) with
    | none => rfl
    | some outs =>
      have hlen : d.2.2.length = outs.length := (List.mapM_eq_some_iff_forall₂.mp ho).length_eq
      simp only [Option.bind_some, Option.isSome_some, Bool.true_and, hlen]
      split_ifs with hm <;> simp [hm]

private theorem ofDescription_spec {d : CircuitDescription} {I : AvoidInstance Boolean.signature}
    (h : ofDescription d = some I) :
    I.n = qNumOf d.1.1 ∧ I.m = qNumOf d.1.2 ∧ I.m = d.2.2.length ∧
      ∀ u, List.ofFn (I.circuit.eval Boolean.interpretation u) =
        outputValues d (List.ofFn u) := by
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨outs, ho, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hm
  obtain rfl := Option.some.inj h
  have hf := List.mapM_eq_some_iff_forall₂.mp ho
  refine ⟨rfl, rfl, hm.symm.trans hf.length_eq.symm, fun u => ?_⟩
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp [outputValues, ← hm, hf.length_eq]
  · have hi := (List.forall₂_iff_get.mp hf).2 i (by simpa [outputValues] using h₂)
      (by simpa [← hm] using h₁)
    have hw := wireValues_eq_trace u hp hi
    rw [List.reverse_reverse] at hw
    simp only [List.getElem_ofFn, outputValues, List.getElem_map]
    exact hw.symm

end Description

/-! ### A polynomial-time test for wrong answers -/

section Verifier

open MetaMathlibExt MetaMathlibExt.ComplexityTheory Cslib.Complexity.Classes
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

-- Whether the certificate `w` shows that `y` is not an answer to an input that decodes as `d`.
private def refutes (d : CircuitDescription) (y w : List Bool) : Bool :=
  if wellFormed d ∧ qNumOf d.1.2 = qNumOf d.1.1 + 1 then
    !decide (y.length = qNumOf d.1.2) ||
      (decide (w.length = qNumOf d.1.1) && decide (outputValues d w = y))
  else !decide (y = [true])

-- Whether the certificate `q.2` shows that `q.1` does not encode an input and an answer to it.
private def verifier (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := List Bool × List Bool) q.1).elim true fun p =>
    (bitDecode (α := CircuitDescription) p.1).elim (!decide (p.2 = [true])) fun d =>
      refutes d p.2 q.2

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

@[fun_prop]
private theorem polyRaw_qNumOf {f : α → List Bool} (hf : PolyRaw f) :
    PolyRaw fun a => qNumOf (f a) := by
  have hs : PolyRaw fun p : α × ℕ × Bool => (if p.2.2 then 1 else 0) + 2 * p.2.1 := by
    fun_prop
  refine (PolyRaw.foldl_delimit (c := fun _ => 0) (.const 0) (hf.comp .reverse) hs
    fun _ s b => ?_).congr fun a => ?_
  · have h := Nat.lt_size_self s
    have h' : ((if b then 1 else 0) + 2 * s).size ≤ s.size + 1 := by
      rw [Nat.size_le, pow_succ]
      split <;> omega
    simp only [BinaryNatEncoding.length_bitEncode]
    omega
  · rw [List.foldl_reverse]
    induction f a with
    | nil => rfl
    | cons b x ih => rw [List.foldr_cons, ih, qNumOf]

@[fun_prop]
private theorem polyRaw_wireValues {f : α → List Bool} {g : α → List (ℕ × ℕ × ℕ)}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => wireValues (f a) (g a) := by
  refine PolyRaw.foldl_delimit (f := fun p => p.2.1 ++ [gateValue p.2.1 p.2.2]) hf hg
    (by unfold gateValue; fun_prop) fun _ vs t => ?_
  have h : (bitEncode [gateValue vs t]).length = 3 := rfl
  rw [PolyRaw.encode_append, List.length_append, h, PolyRaw.length_encode_prod t,
    PolyRaw.length_encode_prod t.2]
  dsimp only
  omega

private theorem polyRaw_refutes :
    PolyRaw fun p : CircuitDescription × List Bool × List Bool => refutes p.1 p.2.1 p.2.2 := by
  unfold refutes wellFormed gateOk outputValues gates
  fun_prop

-- Given `PolyCanonical β`, `PolyDecodable β`, a default `b₀ : β` and raw polynomial-time maps `s`,
-- `e` and `g`, decoding `s a` and returning `g a b` when it decodes as `b`, or `e a` when decoding
-- fails, is raw polynomial-time.
private theorem polyRaw_decode (hc : PolyCanonical β) (hd : PolyDecodable β) (b₀ : β)
    {s : α → List Bool} {e : α → γ} {g : α → β → γ} (hs : PolyRaw s) (he : PolyRaw e)
    (hg : PolyRaw fun p : α × β => g p.1 p.2) :
    PolyRaw fun a => (bitDecode (α := β) (s a)).elim (e a) (g a) := by
  have h₁ : PolyRaw fun x : List Bool => (bitDecode (α := β) x).isSome := .of_bits (hd _ polyId)
  have h₂ : PolyRaw fun x : List Bool => (bitDecode (α := β) x).elim b₀ fun b => b :=
    .of_bits (PolyRaw.decodeElim hc hd .id b₀)
  refine (PolyRaw.ite (hs.comp h₁) ((PolyRaw.pair .id (hs.comp h₂)).comp hg) he).congr fun a => ?_
  cases bitDecode (α := β) (s a) <;> simp

private theorem isPolyTime_verifier : IsPolyTime verifier := by
  have hb := polyCanonical_list polyCanonical_bool
  have hb' := polyDecodable_list polyDecodable_bool
  have hc : PolyCanonical CircuitDescription := polyCanonical_prod (polyCanonical_prod hb hb)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hb (polyCanonical_prod hb hb)))
      (polyCanonical_list hb))
  have hc' : PolyDecodable CircuitDescription := polyDecodable_prod (polyDecodable_prod hb' hb')
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hb' (polyDecodable_prod hb' hb')))
      (polyDecodable_list hb'))
  refine PolyRaw.isPolyTime (polyRaw_decode (polyCanonical_prod hb hb) (polyDecodable_prod hb' hb')
    ([], []) .fst (.const true) (polyRaw_decode hc hc' (([], []), [], []) (by fun_prop)
      (by fun_prop) ?_))
  exact PolyRaw.comp (f := fun p : ((List Bool × List Bool) × List Bool × List Bool) ×
    CircuitDescription => (p.2, p.1.2.2, p.1.1.2)) (by fun_prop) polyRaw_refutes

end Verifier

/-! ### Membership in `TFSigma2P` -/

private theorem totalAvoid_of_none {x : List Bool}
    (h : (bitDecode (α := CircuitDescription) x).bind ofDescription = none) (y : List Bool) :
    totalAvoid x y = decide (y = [true]) := by
  simp [totalAvoid, h]

private theorem totalAvoid_of_some {x : List Bool} {I : AvoidInstance Boolean.signature}
    (h : (bitDecode (α := CircuitDescription) x).bind ofDescription = some I) (y : List Bool) :
    totalAvoid x y = true ↔
      if I.m = I.n + 1 then ValidAnswer Boolean.interpretation I y else y = [true] := by
  classical
  simp only [totalAvoid, h]
  split_ifs <;> exact decide_eq_true_iff

private theorem length_outputs_le {x : List Bool} {d : CircuitDescription}
    (h : bitDecode x = some d) : d.2.2.length ≤ x.length := by
  obtain ⟨p, r, rfl, -, hr⟩ := PolynomialEncoding.decoded_pair_parts (a := d.1) (b := d.2) h
  have := PolynomialEncoding.decoded_snd_list_length_le (a := d.2.1) (bs := d.2.2) hr
  simp only [List.length_append]
  omega

private theorem totalAvoid_eq_false_iff {x : List Bool} {d : CircuitDescription}
    (hx : bitDecode x = some d) (y : List Bool) {N : ℕ} (hN : x.length ≤ N) :
    totalAvoid x y = false ↔ ∃ w : List Bool, w.length ≤ N ∧ refutes d y w = true := by
  have hd := length_outputs_le hx
  have hwf := ofDescription_isSome d
  have hconst {b : Bool} (h : ∀ w, refutes d y w = b) :
      (∃ w : List Bool, w.length ≤ N ∧ refutes d y w = true) ↔ b = true :=
    ⟨fun ⟨w, _, hw⟩ => h w ▸ hw, fun hb => ⟨[], by simp, by rw [h, hb]⟩⟩
  cases hI : ofDescription d with
  | none =>
    rw [hI] at hwf
    rw [totalAvoid_of_none (by simp [hx, hI]), hconst (b := !decide (y = [true])) fun w => by
      simp [refutes, ← hwf]]
    simp
  | some I =>
    obtain ⟨hn, hm, hl, he⟩ := ofDescription_spec hI
    rw [hI] at hwf
    have ht := totalAvoid_of_some (x := x) (I := I) (by simp [hx, hI]) y
    rw [← Bool.not_eq_true, ht]
    by_cases hmn : I.m = I.n + 1
    · have hr (w : List Bool) : refutes d y w = (!decide (y.length = I.m) ||
          (decide (w.length = I.n) && decide (outputValues d w = y))) := by
        simp [refutes, ← hwf, ← hn, ← hm, hmn]
      rw [ite_eq_left hmn]
      constructor
      · intro h
        by_cases hy : y.length = I.m
        · obtain ⟨u, hu⟩ : ∃ u, List.ofFn (I.circuit.eval Boolean.interpretation u) = y := by
            by_contra hc
            exact h ⟨hy, fun u hu => hc ⟨u, hu⟩⟩
          exact ⟨List.ofFn u, by rw [List.length_ofFn]; omega, by simp [hr, ← he, hu]⟩
        · exact ⟨[], by simp, by simp [hr, hy]⟩
      · rintro ⟨w, -, hw⟩ ⟨hy, hv⟩
        simp only [hr, hy, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          decide_eq_true_eq] at hw
        obtain ⟨hwn, hwy⟩ := hw
        refine hv (fun i => w[i.val]'(by omega)) ?_
        exact (he _).trans
          ((congrArg _ (List.ext_getElem (by simp [hwn]) (by simp))).trans hwy)
    · rw [ite_eq_right hmn, hconst (b := !decide (y = [true])) fun w => by
        simp [refutes, ← hwf, ← hn, ← hm, hmn]]
      simp

/-- **Avoid belongs to TFΣ₂P.** For one-bit-stretch Avoid on encoded gate lists, including
its fixed answer on invalid inputs, every input has a solution, one polynomial in the input
length bounds the lengths of all solutions, and the language of canonically encoded valid
input-answer pairs belongs to $\mathrm{coNP}$. Malformed pair encodings are rejected.

Source: [O. Korten, *The Hardest Explicit Construction* (arXiv:2106.00875v3, §2,
Observation 1, p. 8)][korten2021hardest] for the short-witness version. The source does not
address this encoding or the convention on invalid inputs. -/
theorem totalAvoid_mem_tfSigma2P : totalAvoid ∈ TFSigma2P := by
  rw [mem_tfSigma2P_iff]
  refine ⟨fun x => ?_, ⟨Polynomial.X + 1, fun x y h => ?_⟩,
    Polynomial.X, verifier, isPolyTime_verifier, fun s => ?_⟩
  · -- Every input has an answer: a circuit with `I.n + 1` outputs misses a string of that length.
    cases hI : (bitDecode (α := CircuitDescription) x).bind ofDescription with
    | none => exact ⟨[true], by simp [totalAvoid_of_none hI]⟩
    | some I =>
      by_cases hm : I.m = I.n + 1
      · have hs : ¬ Function.Surjective (I.circuit.eval Boolean.interpretation) := fun hs => by
          have h := Fintype.card_le_of_surjective _ hs
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
          have := (Nat.pow_le_pow_iff_right one_lt_two).mp h
          omega
        obtain ⟨z, hz⟩ := not_forall.mp hs
        refine ⟨List.ofFn z, (totalAvoid_of_some hI _).mpr ?_⟩
        rw [ite_eq_left hm]
        exact ⟨List.length_ofFn, fun u hu => hz ⟨u, List.ofFn_injective hu⟩⟩
      · exact ⟨[true], (totalAvoid_of_some hI _).mpr (by rw [ite_eq_right hm])⟩
  · -- An answer has one bit for each output wire that the description lists, or it is `[true]`.
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have hone (hy : y = [true]) : y.length ≤ x.length + 1 := by simp [hy]
    cases hI : (bitDecode (α := CircuitDescription) x).bind ofDescription with
    | none => exact hone (by simpa [totalAvoid_of_none hI] using h)
    | some I =>
      have h := (totalAvoid_of_some hI y).mp h
      split_ifs at h with hm
      · obtain ⟨d, hd, hI⟩ := Option.bind_eq_some_iff.mp hI
        have := length_outputs_le hd
        have := (ofDescription_spec hI).2.2.1
        have := h.1
        omega
      · exact hone h
  · -- `s` is outside the language exactly when `verifier` accepts it with a certificate no longer
    -- than `s`.
    rw [Polynomial.eval_X]
    change (!(match bitDecode (α := List Bool × List Bool) s with
      | some (x, y) => totalAvoid x y
      | none => false)) = true ↔ _
    cases hs : bitDecode (α := List Bool × List Bool) s with
    | none => exact ⟨fun _ => ⟨[], by simp, by simp [verifier, hs]⟩, fun _ => rfl⟩
    | some q =>
      obtain ⟨x, y⟩ := q
      have hxs : x.length ≤ s.length := PolynomialEncoding.decoded_fst_list_length_le hs
      simp only [verifier, hs, Option.elim_some, Bool.not_eq_true']
      cases hx : bitDecode (α := CircuitDescription) x with
      | none =>
        rw [totalAvoid_of_none (by simp [hx])]
        exact ⟨fun h => ⟨[], by simp, by simpa using h⟩, fun ⟨_, _, h⟩ => by simpa using h⟩
      | some d => exact totalAvoid_eq_false_iff hx y hxs

end Cslib.RangeAvoidanceWanted
