# The class number formula for quadratic orders (Cox, Theorem 7.24)

Let `K` be a quadratic
field (`[K : ℚ] = 2`), `f ≥ 1` an integer and `O = ℤ + f𝒪_K` the order of conductor `f`. Then

$$h(O)\,[\mathcal{O}_K^\times : O^\times] = h(\mathcal{O}_K)\, f
\prod_{p \mid f} \left(1 - \frac{\chi(p)}{p}\right),$$

where `h(O) = Nat.card (ClassGroup O)` is the order of the group of invertible fractional ideals
of `O` modulo principal ones, `h(𝒪_K) = NumberField.classNumber K`, `[𝒪_Kˣ : Oˣ]` is the index of
the image of `Oˣ` in `𝒪_Kˣ`, and `χ(p) = NumberField.quadraticSplittingSign K p` is `1`, `-1` or
`0` as `p` splits, is inert or ramifies in `K`.

Cox states it for imaginary quadratic fields with the Kronecker symbol `(d_K/p)` in place of
`χ(p)`; these agree by the decomposition of rational primes in a quadratic field, which is not
proved here. The proof combines Conrad's Theorem 5.3
(`NumberField.IsOrder.natCard_classGroup_mul_index`), the conductor `f𝒪_K` of `ℤ + f𝒪_K` with
`(O/f𝒪_K)ˣ ≅ (ℤ/fℤ)ˣ` of order `φ(f)`, and the count
`#(𝒪_K/f𝒪_K)ˣ = f² ∏_{p ∣ f}(1 - 1/p)(1 - χ(p)/p)`.

## Sources

- D. A. Cox, *Primes of the form* `x² + ny²`, Theorem 7.24 (as stated on the planned page of the class number formula for orders); K. Conrad, *The conductor ideal of an order*, Theorem 5.3, p. 16, Example 2.2, p. 2, and Remark 2.3, p. 3.
