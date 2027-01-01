/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalityReduction.PolyTimeStages
import CSLibExt.Computability.Complexity.MapFirst

/-!
# The locality reduction is computable in polynomial time

The locality reduction (`Cslib.Complexity.Classes.QMA.LocalityReduction.reduce`) sends a number
$n$ of qubits, a rational accuracy $\varepsilon$ and a Pauli Hamiltonian $H$ to a number $n'$ of
qubits, a list of encoded two-local terms, a scale $\sigma$ and a shift $\tau$. Its encoded form
`reduceEnc` takes the accuracy as an encoded rational and the Hamiltonian as an encoded Pauli
Hamiltonian (`decodeHam`), and returns $n'$, the same list of two-local terms, and $\sigma$, $\tau$
as canonical encodings (`ratEncOfRat`). It agrees with the reduction exactly: the number of qubits
and the list of terms are equal to those of the reduction of the decoded input
(`reduceEnc_fst`, `reduceEnc_terms`), and the scale and shift have the same values
(`toRat_reduceEnc_scale`, `toRat_reduceEnc_shift`).

* `polyRaw_reduce`: if $n$, $\varepsilon$ and $H$ are raw polynomial-time maps on canonical
  encodings of some data, then so are the four outputs of the reduction. This is the form used to
  compose the reduction with other polynomial-time maps.
* `polyRaw_reduceEnc`, `isPolyTime_reduceEnc`: the encoded reduction is polynomial-time
  computable.
* `length_reduceEnc_le`: the encoding of the output has length polynomial in the length of the
  encoding of the input.

No bound on the input is needed. Every rational is kept in lowest terms; the bit length of every
intermediate value is polynomial because each stage is a constant number of arithmetic operations
and sums over the terms, and a sum of $k$ rationals has a canonical encoding at most three times
as long as the summands together (`length_encode_sum_le`). The lower rational square roots of the
subdivision rounds use the binary integer square root of the reduced numerator times the reduced
denominator, and every emitted entry is the canonical encoding of its value, as in the reduction.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalityReduction.PolyTime

set_option autoImplicit false

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.RatNormalize
open Cslib.Complexity.PolynomialEncoding.BinaryNatGcd (pcomp add2)
open Cslib.Complexity.Classes.QuantumGates (ratEncOfRat toRat_ratEncOfRat)

/-- **Encoded locality reduction.** For a number $n$ of qubits, an encoded accuracy $e$ and an
encoded Pauli Hamiltonian $H$: the number of qubits and the two-local terms of the locality
reduction of the decoded input, and its scale and shift in lowest terms. -/
def reduceEnc (n : ℕ) (e : RatEnc) (H : PauliHamEnc) : ℕ × List LocalTerm × RatEnc × RatEnc :=
  ((reduce n (toRat e) (decodeHam H)).1, (reduce n (toRat e) (decodeHam H)).2.1,
    ratEncOfRat (reduce n (toRat e) (decodeHam H)).2.2.1,
    ratEncOfRat (reduce n (toRat e) (decodeHam H)).2.2.2)

theorem reduceEnc_fst (n : ℕ) (e : RatEnc) (H : PauliHamEnc) :
    (reduceEnc n e H).1 = (reduce n (toRat e) (decodeHam H)).1 := rfl

theorem reduceEnc_terms (n : ℕ) (e : RatEnc) (H : PauliHamEnc) :
    (reduceEnc n e H).2.1 = (reduce n (toRat e) (decodeHam H)).2.1 := rfl

theorem toRat_reduceEnc_scale (n : ℕ) (e : RatEnc) (H : PauliHamEnc) :
    toRat (reduceEnc n e H).2.2.1 = (reduce n (toRat e) (decodeHam H)).2.2.1 :=
  toRat_ratEncOfRat _

theorem toRat_reduceEnc_shift (n : ℕ) (e : RatEnc) (H : PauliHamEnc) :
    toRat (reduceEnc n e H).2.2.2 = (reduce n (toRat e) (decodeHam H)).2.2.2 :=
  toRat_ratEncOfRat _

/-- **The encoded reduction on encoded data.** On the canonical encodings of $\varepsilon$ and
$H$, the encoded reduction returns the reduction of $(n, \varepsilon, H)$ with the scale and the
shift in lowest terms. -/
theorem reduceEnc_encHam (n : ℕ) (ε : ℚ) (H : PauliHam) :
    reduceEnc n (ratEncOfRat ε) (encHam H) =
      ((reduce n ε H).1, (reduce n ε H).2.1, ratEncOfRat (reduce n ε H).2.2.1,
        ratEncOfRat (reduce n ε H).2.2.2) := by
  rw [reduceEnc, toRat_ratEncOfRat, decodeHam_encHam]

/-- **The locality reduction is polynomial-time.** Let $n$, $\varepsilon$ and $H$ be maps from a
type $\alpha$ with a canonical bitstring encoding to numbers of qubits, rationals and Pauli
Hamiltonians that are raw polynomial-time on canonical encodings. Then the number of qubits and
the list of two-local terms of the locality reduction of $(n(a), \varepsilon(a), H(a))$ are raw
polynomial-time, and its scale and shift are raw polynomial-time on canonical encodings.

Source: derived here. -/
theorem polyRaw_reduce {α : Type} [BitstringEncoding α] {n : α → ℕ} {ε : α → ℚ}
    {H : α → PauliHam} (hn : PolyRaw n) (hε : PolyRat ε) (hH : PolyHam H) :
    PolyRaw (fun a => (reduce (n a) (ε a) (H a)).1) ∧
      PolyRaw (fun a => (reduce (n a) (ε a) (H a)).2.1) ∧
      PolyRat (fun a => (reduce (n a) (ε a) (H a)).2.2.1) ∧
      PolyRat (fun a => (reduce (n a) (ε a) (H a)).2.2.2) := by
  have hδ : PolyRat (fun a => reduceAcc (ε a)) :=
    (PolyRat.div (PolyRat.min hε (PolyRat.const 1)) (PolyRat.const 4)).congr fun _ => rfl
  obtain ⟨h1n, h1H⟩ := polyHam_subdivisionStep (add2 hn (PolyRaw.const 2)) hδ hH
  obtain ⟨h2n, h2H⟩ := polyHam_subdivisionStep h1n hδ h1H
  obtain ⟨h3n, h3H⟩ := polyHam_threeBodyStep h2n hδ h2H
  exact ⟨h3n.congr fun _ => rfl, (polyRaw_emit h3H).congr fun _ => rfl,
    (polyRat_emitScale h3H).congr fun _ => rfl,
    (PolyRat.add (PolyRat.add (polyRat_emitShift h3H) (polyRat_subdivisionShift hH))
      (polyRat_subdivisionShift h1H)).congr fun _ => rfl⟩

/-- **The encoded locality reduction is raw polynomial-time.** The map sending $(n, e, H)$ to the
encoded output of the locality reduction on $(n, e, H)$ is computed on encodings by a
polynomial-time map of bit strings.

Source: derived here. -/
theorem polyRaw_reduceEnc :
    PolyRaw (fun p : ℕ × RatEnc × PauliHamEnc => reduceEnc p.1 p.2.1 p.2.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := polyRaw_reduce (α := ℕ × RatEnc × PauliHamEnc)
    (n := fun p => p.1) (ε := fun p => toRat p.2.1) (H := fun p => decodeHam p.2.2)
    PolyRaw.fst (PolyRat.of_enc (pcomp PolyRaw.snd PolyRaw.fst))
    (PolyHam.ofEnc (pcomp PolyRaw.snd PolyRaw.snd))
  exact (PolyRaw.pair h1 (PolyRaw.pair h2 (PolyRaw.pair h3 h4))).congr fun _ => rfl

/-- **The encoded locality reduction is polynomial-time computable.** The map sending a number
$n$ of qubits in binary, an encoded accuracy and an encoded Pauli Hamiltonian to the number of
qubits, the two-local terms, the scale and the shift of the locality reduction is polynomial-time
computable.

Source: derived here. -/
theorem isPolyTime_reduceEnc :
    IsPolyTime (fun p : ℕ × RatEnc × PauliHamEnc => reduceEnc p.1 p.2.1 p.2.2) :=
  polyRaw_reduceEnc.isPolyTime

/-- **The encoded locality reduction has polynomial size.** There is a polynomial $q$ such that
for every input $(n, e, H)$ the encoding of the output of the encoded locality reduction has
length at most $q$ of the length of the encoding of $(n, e, H)$.

Source: derived here. -/
theorem length_reduceEnc_le :
    ∃ q : Polynomial ℕ, ∀ (n : ℕ) (e : RatEnc) (H : PauliHamEnc),
      (bitEncode (reduceEnc n e H)).length ≤ q.eval (bitEncode (n, e, H)).length := by
  obtain ⟨F, hF, hFe⟩ := polyRaw_reduceEnc
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hF
  exact ⟨q, fun n e H => hFe (n, e, H) ▸ hq _⟩

end Cslib.Complexity.Classes.QMA.LocalityReduction.PolyTime
